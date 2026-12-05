#!/usr/bin/env python3
"""Deriv digit SIGNALS: Python engine + HTML dashboard. Never places orders.

Keep deriv_server.py and dashboard.html in the same folder.
Run:  python deriv_server.py     then open http://127.0.0.1:8000
Stop: Ctrl+C
"""
import base64, csv, json, math, os, socket, ssl, struct, threading, time, webbrowser
from datetime import datetime
from urllib.parse import urlparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# ---------- settings ----------
STAKE = 1.0                  # used for payout quotes and the result record
MAX_DAILY_LOSS = 5.0
MAX_LOSSES_IN_ROW = 3
MAX_TRADES_PER_DAY = 30
COOLDOWN_SECONDS = 30
SHOW_WEAK = False            # True = also alert weak signals (testing only)
URL = os.environ.get("DERIV_URL", "wss://api.derivws.com/trading/v1/options/ws/public")
PORT = 8000
HERE = os.path.dirname(os.path.abspath(__file__))
RECORD_FILE = os.path.join(HERE, "deriv_signals.csv")

MARKETS = {"R_10": "Volatility 10", "R_25": "Volatility 25", "R_50": "Volatility 50",
           "R_75": "Volatility 75", "R_100": "Volatility 100",
           "1HZ10V": "Volatility 10 (1s)", "1HZ25V": "Volatility 25 (1s)",
           "1HZ50V": "Volatility 50 (1s)", "1HZ75V": "Volatility 75 (1s)",
           "1HZ100V": "Volatility 100 (1s)"}
CONTRACTS = {"Over 2": ("DIGITOVER", "2", lambda d: d > 2),
             "Under 7": ("DIGITUNDER", "7", lambda d: d < 7)}
WINDOWS = (20, 100, 300, 500)
DURATIONS = (1, 2, 3, 5)
Z, MIN_SAMPLE = 3.2, 300     # strict: 80 combinations are compared at once
FIELDS = ["time", "market", "contract", "ticks", "signal", "stake", "exit_digit", "result", "profit"]


# ---------- small WebSocket client (standard library only) ----------
class WebSocket:
    def __init__(self, url):
        u = urlparse(url)
        port = u.port or (443 if u.scheme == "wss" else 80)
        self.sock = socket.create_connection((u.hostname, port), timeout=15)
        if u.scheme == "wss":
            self.sock = ssl.create_default_context().wrap_socket(self.sock, server_hostname=u.hostname)
        key = base64.b64encode(os.urandom(16)).decode()
        path = (u.path or "/") + ("?" + u.query if u.query else "")
        self.sock.sendall((f"GET {path} HTTP/1.1\r\nHost: {u.hostname}\r\nUpgrade: websocket\r\n"
                           f"Connection: Upgrade\r\nSec-WebSocket-Key: {key}\r\n"
                           "Sec-WebSocket-Version: 13\r\n\r\n").encode())
        self.buf, self.parts = b"", b""
        while b"\r\n\r\n" not in self.buf:
            self._fill()
        head, self.buf = self.buf.split(b"\r\n\r\n", 1)
        if b" 101 " not in head.split(b"\r\n")[0]:
            raise ConnectionError(head.split(b"\r\n")[0].decode())
        self.sock.settimeout(0.1)

    def _fill(self):
        chunk = self.sock.recv(65536)
        if not chunk:
            raise ConnectionError("connection closed")
        self.buf += chunk

    def send(self, text, opcode=1):
        data = text.encode() if isinstance(text, str) else text
        n, mask = len(data), os.urandom(4)
        if n < 126:
            head = bytes([0x80 | opcode, 0x80 | n])
        elif n < 65536:
            head = bytes([0x80 | opcode, 0xFE]) + struct.pack(">H", n)
        else:
            head = bytes([0x80 | opcode, 0xFF]) + struct.pack(">Q", n)
        self.sock.settimeout(15)
        self.sock.sendall(head + mask + bytes(b ^ mask[i % 4] for i, b in enumerate(data)))
        self.sock.settimeout(0.1)

    def _frame(self):
        b = self.buf
        if len(b) < 2:
            return None
        n, i = b[1] & 0x7F, 2
        if n == 126:
            if len(b) < 4:
                return None
            n, i = struct.unpack(">H", b[2:4])[0], 4
        elif n == 127:
            if len(b) < 10:
                return None
            n, i = struct.unpack(">Q", b[2:10])[0], 10
        if len(b) < i + n:
            return None
        self.buf = b[i + n:]
        return b[0] & 0x80, b[0] & 0x0F, b[i:i + n]

    def receive(self):
        """Return all complete messages currently available (may be empty)."""
        try:
            self._fill()
            while getattr(self.sock, "pending", lambda: 0)():
                self._fill()
        except socket.timeout:
            pass
        out = []
        while (f := self._frame()) is not None:
            fin, op, data = f
            if op == 8:
                raise ConnectionError("server closed the connection")
            if op == 9:
                self.send(data, 10)
            elif op in (0, 1):
                self.parts += data
                if fin:
                    out.append(self.parts.decode())
                    self.parts = b""
        return out


# ---------- analysis ----------
def last_digit(quote, pip):
    return int(f"{float(quote):.{pip}f}"[-1])

def wilson_low(wins, n):
    if not n:
        return 0.0
    p, z2 = wins / n, Z * Z
    return (p + z2 / (2 * n) - Z * math.sqrt(p * (1 - p) / n + z2 / (4 * n * n))) / (1 + z2 / n)

def shift_score(digits):
    """Chi-square: latest 100 ticks against the 400 before them."""
    a, b = digits[-100:], digits[-500:-100]
    score = 0.0
    for k in range(10):
        x, y = a.count(k), b.count(k)
        p = (x + y) / 500
        if p:
            score += (x - 100 * p) ** 2 / (100 * p) + (y - 400 * p) ** 2 / (400 * p)
    return score

def prefix(digits, win):
    s = [0]
    for d in digits:
        s.append(s[-1] + win(d))
    return s

def windows_pass(s, end, break_even):
    return all((s[end + 1] - s[end + 1 - n]) / n >= break_even for n in WINDOWS)

def summarise(results, ratio):
    n, wins = len(results), sum(results)
    streak_w = streak_l = max_w = max_l = 0
    for won in results:
        streak_w, streak_l = (streak_w + 1, 0) if won else (0, streak_l + 1)
        max_w, max_l = max(max_w, streak_w), max(max_l, streak_l)
    return {"n": n, "rate": wins / n if n else 0, "max_w": max_w, "max_l": max_l,
            "ev": wins / n * ratio - 1 if n else None,
            "low": wilson_low(wins, n) * ratio - 1 if n else None}

def evaluate(digits, contract, ticks, ratio):
    """Signal at tick i, entry spot i+1, exit `ticks` after entry. No overlapping trades."""
    if len(digits) < 600:
        return None
    win = CONTRACTS[contract][2]
    s, be = prefix(digits, win), 1 / ratio
    split = int(499 + (len(digits) - 499) * 0.7)
    results, recent, i = [], [], 499
    while i + 1 + ticks < len(digits):
        if windows_pass(s, i, be):
            won = win(digits[i + 1 + ticks])
            results.append(won)
            if i >= split:
                recent.append(won)
            i += ticks
        i += 1
    total, check = summarise(results, ratio), summarise(recent, ratio)
    now = windows_pass(s, len(digits) - 1, be)
    stable = shift_score(digits) <= 21.67
    confirmed = bool(now and stable and total["n"] >= MIN_SAMPLE and total["low"] > 0
                     and check["n"] >= 50 and check["ev"] > 0)
    return {"contract": contract, "ticks": ticks, "ratio": ratio, "all": total, "check": check,
            "stable": stable, "confirmed": confirmed, "weak": bool(now and stable and not confirmed)}


# ---------- bot ----------
class Bot:
    def __init__(self):
        self.trades = []
        if os.path.exists(RECORD_FILE):
            with open(RECORD_FILE, newline="") as f:
                self.trades = list(csv.DictReader(f))
        self.last_trade = 0
        self.next_status = 0
        self.state = {"updated": 0, "message": "Connecting to Deriv...", "markets": {}, "results": [],
                      "signal": None, "last": None}

    def risk(self):
        day = datetime.now().date().isoformat()
        today = [t for t in self.trades if t["time"].startswith(day)]
        pl = sum(float(t["profit"]) for t in today)
        streak = 0
        for t in reversed(today):
            if float(t["profit"]) >= 0:
                break
            streak += 1
        reason = ""
        if STAKE - pl > MAX_DAILY_LOSS:
            reason = "daily loss limit (next stake could exceed it)"
        elif streak >= MAX_LOSSES_IN_ROW:
            reason = "consecutive loss limit"
        elif len(today) >= MAX_TRADES_PER_DAY:
            reason = "daily trade limit"
        return len(today), pl, streak, reason

    def record(self, trade):
        new = not os.path.exists(RECORD_FILE)
        with open(RECORD_FILE, "a", newline="") as f:
            w = csv.DictWriter(f, FIELDS)
            if new:
                w.writeheader()
            w.writerow(trade)
        self.trades.append(trade)

    def run_session(self):
        ws = WebSocket(URL)
        print("Connected to", URL)
        data = {s: {"digits": [], "pip": None, "epoch": 0, "seen": 0} for s in MARKETS}
        payouts, pending, queue = {}, {}, []
        open_trade, req_id = None, 0
        queue += [({"ticks_history": s, "end": "latest", "count": 5000, "style": "ticks",
                    "subscribe": 1}, s) for s in MARKETS]
        next_send = next_quotes = 0
        next_report = time.time() + 30
        last_message = time.time()
        while True:
            now = time.time()
            if now >= next_quotes:
                for s in MARKETS:
                    for c, (ctype, barrier, _) in CONTRACTS.items():
                        for t in DURATIONS:
                            queue.append(({"proposal": 1, "amount": STAKE, "basis": "stake",
                                           "contract_type": ctype, "barrier": barrier,
                                           "currency": "USD", "duration": t, "duration_unit": "t",
                                           "underlying_symbol": s}, (s, c, t)))
                next_quotes = now + 60
            if queue and now >= next_send:
                msg, meta = queue.pop(0)
                req_id += 1
                pending[req_id] = meta
                ws.send(json.dumps({**msg, "req_id": req_id}))
                next_send = now + 0.25
            for raw in ws.receive():
                last_message = time.time()
                m = json.loads(raw)
                meta = pending.get(m.get("req_id"))
                if "error" in m:
                    print("Deriv error:", m["error"].get("message"), "|", meta)
                    self.state["message"] = f"Deriv error: {m['error'].get('message')}"
                    payouts.pop(meta, None)
                elif m.get("msg_type") == "history":
                    h, d = m["history"], data[meta]
                    pip = m.get("pip_size")
                    if pip is None:
                        pip = max(len(str(p).partition(".")[2]) for p in h["prices"])
                    d.update(pip=int(pip), digits=[last_digit(p, int(pip)) for p in h["prices"]],
                             epoch=h["times"][-1], seen=time.time())
                    print(f"Loaded {len(d['digits'])} ticks: {MARKETS[meta]}")
                elif m.get("msg_type") == "tick":
                    t = m["tick"]
                    symbol = t.get("symbol") or t.get("underlying_symbol")
                    d = data.get(symbol)
                    if not d or d["pip"] is None or t["epoch"] <= d["epoch"]:
                        continue
                    digit = last_digit(t["quote"], int(t.get("pip_size", d["pip"])))
                    d["digits"] = (d["digits"] + [digit])[-5000:]
                    d["epoch"], d["seen"] = t["epoch"], time.time()
                    if open_trade and open_trade["symbol"] == symbol:
                        open_trade["count"] += 1
                        if open_trade["count"] == open_trade["ticks"] + 1:
                            self.settle(open_trade, digit)
                            open_trade = None
                elif m.get("msg_type") == "proposal":
                    ask, pay = float(m["proposal"]["ask_price"]), float(m["proposal"]["payout"])
                    if ask > 0 and pay > 0:
                        payouts[meta] = (ask, pay, time.time())
            if time.time() - last_message > 30:
                raise ConnectionError("no data for 30 seconds")
            if now >= next_report:
                open_trade = self.analyse(data, payouts, open_trade)
                next_report = time.time() + 5

    def analyse(self, data, payouts, open_trade):
        found = []
        for (s, c, t), (ask, pay, at) in payouts.items():
            if time.time() - at < 150 and time.time() - data[s]["seen"] < 5 and abs(ask - STAKE) < 0.005:
                r = evaluate(data[s]["digits"], c, t, pay / ask)
                if r:
                    found.append({**r, "symbol": s, "stake": ask, "pay": pay})
        self.publish(data, found)
        if open_trade:
            return open_trade          # wait for the current signal's result
        count, pl, streak, reason = self.risk()
        usable = [r for r in found if r["confirmed"] or (SHOW_WEAK and r["weak"])]
        usable.sort(key=lambda r: (r["confirmed"], r["all"]["low"] if r["all"]["low"] is not None else -9),
                    reverse=True)
        if usable and not reason and time.time() - self.last_trade >= COOLDOWN_SECONDS:
            r, a = usable[0], usable[0]["all"]
            strength = "confirmed" if r["confirmed"] else "weak"
            rate = f"{a['rate']:.1%} of {a['n']} past tests" if a["n"] else "no past tests"
            print("\a\n" + "=" * 52)
            print(f"  SIGNAL ({strength.upper()})   {datetime.now():%H:%M:%S}")
            print(f"  Market:    {MARKETS[r['symbol']]}")
            print(f"  Contract:  {r['contract']}")
            print(f"  Duration:  {r['ticks']} tick(s)")
            print(f"  Won:       {rate}  (needs {1 / r['ratio']:.1%} to break even)")
            print("=" * 52, flush=True)
            self.state["signal"] = {"time": f"{datetime.now():%H:%M:%S}", "strength": strength,
                                    "market": MARKETS[r["symbol"]], "contract": r["contract"],
                                    "ticks": r["ticks"], "rate": a["rate"], "tests": a["n"],
                                    "need": 1 / r["ratio"]}
            return {**r, "strength": strength, "count": 0}
        if time.time() >= self.next_status:
            state = f"paused: {reason}" if reason else (
                "no signal" if found else "waiting for data and payout quotes")
            wins = sum(t["result"] == "WIN" for t in self.trades)
            total = sum(float(t["profit"]) for t in self.trades)
            print(f"{datetime.now():%H:%M:%S}  {state} | signals so far: {len(self.trades)}, "
                  f"won {wins}, result {total:+.2f} USD", flush=True)
            self.next_status = time.time() + 30
        return None

    def publish(self, data, found):
        markets = {}
        for s, d in data.items():
            digits = d["digits"]
            if len(digits) < 500:
                continue
            windows = []
            for n in WINDOWS:
                part = digits[-n:]
                windows.append({"n": n, "digits": [part.count(k) / n for k in range(10)],
                                "over2": sum(x > 2 for x in part) / n, "under7": sum(x < 7 for x in part) / n})
            markets[s] = {"name": MARKETS[s], "windows": windows, "recent": digits[-20:],
                          "shift": shift_score(digits)}
        results = [{k: r[k] for k in ("symbol", "contract", "ticks", "ratio", "stake", "pay",
                                      "all", "check", "confirmed", "weak")} for r in found]
        results.sort(key=lambda r: (r["confirmed"], r["all"]["low"] if r["all"]["low"] is not None else -9),
                     reverse=True)
        self.state.update(updated=time.time(), markets=markets, results=results,
                          message="Live" if results else "Waiting for payout quotes...")

    def snapshot(self):
        count, pl, streak, reason = self.risk()
        wins = sum(t["result"] == "WIN" for t in self.trades)
        age = time.time() - self.state["updated"]
        return {**self.state, "age": age,
                "risk": {"today": count, "pl": pl, "streak": streak, "reason": reason},
                "total": {"count": len(self.trades), "wins": wins,
                          "pl": sum(float(t["profit"]) for t in self.trades)},
                "record": self.trades[-30:][::-1],
                "settings": {"stake": STAKE, "maxLoss": MAX_DAILY_LOSS, "maxStreak": MAX_LOSSES_IN_ROW,
                             "maxTrades": MAX_TRADES_PER_DAY, "cooldown": COOLDOWN_SECONDS, "weak": SHOW_WEAK}}

    def settle(self, t, digit):
        won = CONTRACTS[t["contract"]][2](digit)
        profit = t["pay"] - t["stake"] if won else -t["stake"]
        self.record({"time": datetime.now().isoformat(timespec="seconds"), "market": MARKETS[t["symbol"]],
                     "contract": t["contract"], "ticks": t["ticks"], "signal": t["strength"],
                     "stake": f"{t['stake']:.2f}", "exit_digit": digit,
                     "result": "WIN" if won else "LOSS", "profit": f"{profit:.2f}"})
        self.last_trade = time.time()
        if self.state["signal"]:
            self.state["last"] = {**self.state["signal"], "result": "WIN" if won else "LOSS", "digit": digit}
            self.state["signal"] = None
        print(f"RESULT of that signal: {'WIN' if won else 'LOSS'} (digit {digit}), "
              f"{profit:+.2f} USD if traded on time", flush=True)


def apply_settings(new):
    global STAKE, MAX_DAILY_LOSS, MAX_LOSSES_IN_ROW, MAX_TRADES_PER_DAY, COOLDOWN_SECONDS, SHOW_WEAK
    values = [float(new[k]) for k in ("stake", "maxLoss", "maxStreak", "maxTrades", "cooldown")]
    if not all(math.isfinite(v) and v >= 0 for v in values) or values[0] < 0.35:
        raise ValueError("invalid setting")
    STAKE, MAX_DAILY_LOSS, COOLDOWN_SECONDS = values[0], values[1], values[4]
    MAX_LOSSES_IN_ROW, MAX_TRADES_PER_DAY = int(values[2]), int(values[3])
    SHOW_WEAK = bool(new["weak"])


def start_web(bot):
    class Handler(BaseHTTPRequestHandler):
        def reply(self, code, body, kind="application/json"):
            self.send_response(code)
            self.send_header("Content-Type", kind)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def local(self):
            return self.headers.get("Host") in (f"127.0.0.1:{PORT}", f"localhost:{PORT}")

        def do_GET(self):
            if not self.local():
                return self.reply(403, b"{}")
            if self.path == "/":
                try:
                    with open(os.path.join(HERE, "dashboard.html"), "rb") as f:
                        return self.reply(200, f.read(), "text/html; charset=utf-8")
                except FileNotFoundError:
                    return self.reply(404, b"Put dashboard.html in the same folder as deriv_server.py", "text/plain")
            if self.path == "/state":
                return self.reply(200, json.dumps(bot.snapshot()).encode())
            if self.path == "/record.csv" and os.path.exists(RECORD_FILE):
                with open(RECORD_FILE, "rb") as f:
                    return self.reply(200, f.read(), "text/csv")
            self.reply(404, b"Nothing recorded yet", "text/plain")

        def do_POST(self):
            if (not self.local() or self.path != "/settings"
                    or self.headers.get("Content-Type") != "application/json"):
                return self.reply(403, b"{}")
            try:
                apply_settings(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
            except (ValueError, KeyError, TypeError):
                return self.reply(400, b"{}")
            self.reply(200, b"{}")

        def log_message(self, *args):
            pass

    server = ThreadingHTTPServer(("127.0.0.1", PORT), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()


def main():
    bot = Bot()
    start_web(bot)
    address = f"http://127.0.0.1:{PORT}"
    print("SIGNALS ONLY. No orders are placed.")
    print("Dashboard:", address)
    webbrowser.open(address)
    while True:
        try:
            bot.run_session()
        except KeyboardInterrupt:
            print("\nStopped.")
            return
        except (OSError, ConnectionError) as e:
            print(f"Connection problem: {e}. Retrying in 5 seconds...")
            bot.state.update(message=f"Connection problem: {e}. Retrying...", updated=0, results=[], signal=None)
            try:
                time.sleep(5)
            except KeyboardInterrupt:
                return

if __name__ == "__main__":
    main()