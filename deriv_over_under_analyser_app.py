"""
DERIV OVER 2 / UNDER 7 MARKET ANALYSER
- Real public Deriv tick data only (new Deriv public WebSocket, no auth / app_id)
- Analysis only: does NOT authorize, buy, sell, or place trades
- Markets: R_10, R_25, R_50, R_75, R_100
- Tests expiry durations of 1, 2, 3 and 5 ticks
- Saves live ticks and periodic analysis to CSV

Install:
    py -m pip install websocket-client certifi

Run:
    py deriv_over_under_analyser_app.py
"""

import csv
import json
import os
import ssl
import time
from collections import deque
from datetime import datetime, timezone
from decimal import Decimal, InvalidOperation
from threading import Lock

import certifi
import websocket


# New Deriv public market-data gateway (no authentication, no app_id needed)
WS_URL = "wss://api.derivws.com/trading/v1/options/ws/public"

MARKETS = ["R_10", "R_25", "R_50", "R_75", "R_100"]
DEFAULT_PRECISION = {
    "R_10": 3,
    "R_25": 3,
    "R_50": 4,
    "R_75": 4,
    "R_100": 2,
}

HISTORY_TICKS = 500
ROLLING_WINDOW = 100
DURATIONS = [1, 2, 3, 5]
MIN_ENTRY_SAMPLES = 20
FLOW_STABLE_THRESHOLD = 0.20  # percentage points
PRINT_EVERY_TICKS = 10

TICK_CSV = "deriv_over_under_ticks.csv"
ANALYSIS_CSV = "deriv_over_under_analysis.csv"

data_lock = Lock()
digits = {symbol: deque(maxlen=HISTORY_TICKS) for symbol in MARKETS}
quotes = {symbol: deque(maxlen=HISTORY_TICKS) for symbol in MARKETS}
precisions = DEFAULT_PRECISION.copy()
last_snapshot = {}
last_delta = {}
tick_counts = {symbol: 0 for symbol in MARKETS}
connected = False


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def ensure_csv_files():
    if not os.path.exists(TICK_CSV):
        with open(TICK_CSV, "w", newline="", encoding="utf-8") as f:
            csv.writer(f).writerow(
                ["timestamp_utc", "symbol", "quote", "last_digit"]
            )

    if not os.path.exists(ANALYSIS_CSV):
        with open(ANALYSIS_CSV, "w", newline="", encoding="utf-8") as f:
            csv.writer(f).writerow([
                "timestamp_utc", "symbol", "sample_size",
                "over2_pct", "under7_pct",
                "flow_increasing", "flow_decreasing", "flow_stable",
                "flow_reversing", "best_contract", "best_duration_ticks",
                "baseline_win_rate_pct", "candidate_entry_digit",
                "candidate_entry_win_rate_pct", "candidate_samples"
            ])


def get_precision(pip_size, symbol):
    """Number of decimal places from pip_size (accepts 0.001 or 3)."""
    try:
        if pip_size is None:
            raise ValueError("no pip_size")
        value = Decimal(str(pip_size))
        if value >= 1 and value == value.to_integral_value():
            return int(value)  # pip_size given as a count of decimals
        return max(0, -value.as_tuple().exponent)
    except Exception:
        return DEFAULT_PRECISION.get(symbol, 2)


def get_last_digit(quote, precision):
    try:
        value = Decimal(str(quote))
        formatted = f"{value:.{precision}f}"
        return int(formatted[-1])
    except (InvalidOperation, ValueError, TypeError):
        return None


def percentages(sequence):
    if not sequence:
        return {d: 0.0 for d in range(10)}
    total = len(sequence)
    return {
        d: (sum(1 for x in sequence if x == d) / total) * 100.0
        for d in range(10)
    }


def flow_status(symbol, pct):
    """Compare current digit frequencies with the previous snapshot."""
    increasing = decreasing = stable = reversing = 0

    for d in range(10):
        current = pct[d]
        previous = last_snapshot.get((symbol, d))
        old_delta = last_delta.get((symbol, d))

        if previous is None:
            delta = 0.0
            stable += 1
        else:
            delta = current - previous
            reversed_now = old_delta is not None and (
                (old_delta > FLOW_STABLE_THRESHOLD
                 and delta < -FLOW_STABLE_THRESHOLD)
                or (old_delta < -FLOW_STABLE_THRESHOLD
                    and delta > FLOW_STABLE_THRESHOLD)
            )
            if reversed_now:
                reversing += 1
            elif abs(delta) <= FLOW_STABLE_THRESHOLD:
                stable += 1
            elif delta > 0:
                increasing += 1
            else:
                decreasing += 1

        last_snapshot[(symbol, d)] = current
        last_delta[(symbol, d)] = delta

    return increasing, decreasing, stable, reversing


def contract_stats(sequence, contract, duration):
    """
    For each historical entry tick i, evaluate the digit exactly at i+duration.
    Entry digit is the last digit observed at i.
    """
    wins = 0
    total = 0
    by_entry = {d: [0, 0] for d in range(10)}

    if len(sequence) <= duration:
        return 0.0, 0, None, 0.0, 0

    for i in range(len(sequence) - duration):
        entry_digit = sequence[i]
        expiry_digit = sequence[i + duration]
        won = expiry_digit > 2 if contract == "OVER2" else expiry_digit < 7

        total += 1
        wins += int(won)
        by_entry[entry_digit][1] += 1
        by_entry[entry_digit][0] += int(won)

    baseline = (wins / total * 100.0) if total else 0.0

    candidates = []
    for entry_digit, (entry_wins, samples) in by_entry.items():
        if samples >= MIN_ENTRY_SAMPLES:
            rate = entry_wins / samples * 100.0
            candidates.append((rate, samples, entry_digit))

    if candidates:
        candidates.sort(key=lambda item: (item[0], item[1]), reverse=True)
        best_rate, best_samples, best_digit = candidates[0]
    else:
        best_rate, best_samples, best_digit = 0.0, 0, None

    return baseline, total, best_digit, best_rate, best_samples


def best_setup(sequence):
    results = []
    for contract in ("OVER2", "UNDER7"):
        for duration in DURATIONS:
            baseline, count, entry_digit, entry_rate, entry_samples = (
                contract_stats(sequence, contract, duration)
            )
            if count:
                results.append({
                    "contract": contract,
                    "duration": duration,
                    "baseline": baseline,
                    "count": count,
                    "entry_digit": entry_digit,
                    "entry_rate": entry_rate,
                    "entry_samples": entry_samples,
                })

    if not results:
        return None

    # Descriptive ranking by historical win rate, not a forecast.
    results.sort(key=lambda r: (r["baseline"], r["count"]), reverse=True)
    return results[0]


def save_tick(symbol, quote, digit):
    with open(TICK_CSV, "a", newline="", encoding="utf-8") as f:
        csv.writer(f).writerow([utc_now(), symbol, str(quote), digit])


def save_analysis(symbol, sequence, pct, flow, setup):
    if setup is None:
        return
    inc, dec, stable, rev = flow
    with open(ANALYSIS_CSV, "a", newline="", encoding="utf-8") as f:
        csv.writer(f).writerow([
            utc_now(),
            symbol, len(sequence),
            round(sum(pct[d] for d in range(3, 10)), 2),
            round(sum(pct[d] for d in range(0, 7)), 2),
            inc, dec, stable, rev,
            setup["contract"], setup["duration"],
            round(setup["baseline"], 2),
            setup["entry_digit"],
            round(setup["entry_rate"], 2),
            setup["entry_samples"]
        ])


def print_market_report(symbol):
    with data_lock:
        sequence = list(digits[symbol])
        count = tick_counts[symbol]

    if len(sequence) < 50:
        print(f"{symbol}: collecting ticks ({len(sequence)}/{HISTORY_TICKS})")
        return

    recent = sequence[-ROLLING_WINDOW:]
    pct = percentages(recent)
    flow = flow_status(symbol, pct)
    setup = best_setup(sequence)

    over2 = sum(pct[d] for d in range(3, 10))
    under7 = sum(pct[d] for d in range(0, 7))

    print("\n" + "=" * 76)
    print(f"{symbol} | LIVE TICKS: {count} | SAMPLE: {len(sequence)}")
    print("-" * 76)
    print(f"DIGIT FREQUENCY (last {len(recent)} ticks)")
    print("  " + "  ".join(f"{d}:{pct[d]:5.1f}%" for d in range(10)))
    print(f"OVER 2: {over2:5.1f}% | UNDER 7: {under7:5.1f}%")
    print(
        "FLOW: "
        f"INCREASING {flow[0]} | DECREASING {flow[1]} | "
        f"STABLE {flow[2]} | REVERSING {flow[3]}"
    )

    if setup:
        entry = (
            str(setup["entry_digit"])
            if setup["entry_digit"] is not None else "NOT ENOUGH DATA"
        )
        print(
            f"BEST HISTORICAL TEST: {setup['contract']} | "
            f"DURATION: {setup['duration']} tick(s) | "
            f"BASELINE: {setup['baseline']:.1f}%"
        )
        print(
            f"ENTRY DIGIT CANDIDATE: {entry} | "
            f"CONDITIONAL RATE: {setup['entry_rate']:.1f}% "
            f"({setup['entry_samples']} samples)"
        )
        if (setup["entry_digit"] is not None and
                setup["entry_rate"] > setup["baseline"]):
            print(
                "RESEARCH NOTE: this entry digit had a higher historical "
                "rate in this sample; verify on unseen ticks."
            )
        else:
            print("RESEARCH NOTE: no supported entry-digit advantage found.")
    print("STATUS: ANALYSIS ONLY - NO TRADES")
    print("=" * 76)

    save_analysis(symbol, recent, pct, flow, setup)


def on_open(ws):
    global connected
    connected = True
    print("\nConnected to Deriv public market data.")
    print(f"Requesting {HISTORY_TICKS} historical ticks and live "
          "subscriptions...\n")

    for index, symbol in enumerate(MARKETS, start=1):
        request = {
            "ticks_history": symbol,
            "count": HISTORY_TICKS,
            "end": "latest",
            "style": "ticks",
            "subscribe": 1,
            "req_id": index
        }
        ws.send(json.dumps(request))


def resolve_symbol(response):
    """Find which market a response belongs to."""
    echo = response.get("echo_req") or {}
    symbol = echo.get("ticks_history")
    if symbol in MARKETS:
        return symbol
    req_id = response.get("req_id")
    if isinstance(req_id, int) and 1 <= req_id <= len(MARKETS):
        return MARKETS[req_id - 1]
    return None


def on_message(ws, message):
    try:
        response = json.loads(message)
    except json.JSONDecodeError:
        return

    if response.get("error"):
        error = response["error"]
        print("DERIV API ERROR:", error.get("message", str(error)))
        return

    msg_type = response.get("msg_type")

    if msg_type == "history" or "history" in response:
        symbol = resolve_symbol(response)
        history = response.get("history") or {}
        prices = history.get("prices") or []
        if symbol and prices:
            precision = get_precision(response.get("pip_size"), symbol)
            with data_lock:
                precisions[symbol] = precision
                digits[symbol].clear()
                quotes[symbol].clear()
                for quote in prices:
                    digit = get_last_digit(quote, precision)
                    if digit is not None:
                        digits[symbol].append(digit)
                        quotes[symbol].append(str(quote))
            print(
                f"{symbol}: loaded {len(prices)} historical ticks "
                f"(decimal places: {precision})"
            )
        return

    tick = response.get("tick")
    if tick:
        symbol = tick.get("symbol")
        if symbol not in MARKETS:
            return
        quote = tick.get("quote")
        pip = tick.get("pip_size")
        with data_lock:
            if pip is not None:
                precisions[symbol] = get_precision(pip, symbol)
            precision = precisions[symbol]
        digit = get_last_digit(quote, precision)
        if digit is None:
            return

        with data_lock:
            digits[symbol].append(digit)
            quotes[symbol].append(str(quote))
            tick_counts[symbol] += 1
            count = tick_counts[symbol]

        save_tick(symbol, quote, digit)

        if count % PRINT_EVERY_TICKS == 0:
            print_market_report(symbol)


def on_error(ws, error):
    print("\nWebSocket error:", error)


def on_close(ws, close_status_code, close_msg):
    global connected
    connected = False
    print(f"\nConnection closed: {close_status_code} {close_msg or ''}")


def main():
    ensure_csv_files()
    print("=" * 76)
    print("DERIV OVER 2 / UNDER 7 MARKET ANALYSER")
    print("REAL DERIV DATA | NO RANDOM FALLBACK | NO TRADES")
    print("Endpoint:", WS_URL)
    print("Markets:", ", ".join(MARKETS))
    print("Historical sample:", HISTORY_TICKS, "ticks per market")
    print("Expiry tests:", DURATIONS, "ticks")
    print("CSV:", TICK_CSV, "and", ANALYSIS_CSV)
    print("=" * 76)

    while True:
        try:
            app = websocket.WebSocketApp(
                WS_URL,
                on_open=on_open,
                on_message=on_message,
                on_error=on_error,
                on_close=on_close
            )
            app.run_forever(
                sslopt={"ca_certs": certifi.where(),
                        "cert_reqs": ssl.CERT_REQUIRED},
                ping_interval=30,
                ping_timeout=10
            )
        except KeyboardInterrupt:
            print("\nStopped by user. No trades were placed.")
            break
        except Exception as exc:
            print("Connection problem:", exc)

        print("Reconnecting in 5 seconds...")
        try:
            time.sleep(5)
        except KeyboardInterrupt:
            print("\nStopped by user. No trades were placed.")
            break


if __name__ == "__main__":
    main()