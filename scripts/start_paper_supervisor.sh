#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PID_FILE="$ROOT/data/supervisor.pid"
LOG_FILE="$ROOT/data/supervisor.log"
mkdir -p "$ROOT/data"

if [[ -f "$PID_FILE" ]]; then
  OLD_PID="$(cat "$PID_FILE")"
  if kill -0 "$OLD_PID" 2>/dev/null; then
    echo "semarb paper supervisor is already running (PID $OLD_PID)."
    exit 0
  fi
  rm -f "$PID_FILE"
fi

cd "$ROOT"
nohup "$ROOT/.venv/bin/python" -u -m semarb.live.supervisor \
  --max-sessions 0 \
  --latency-ms 350 \
  --max-notional 250 \
  --rollover-sleep 12 \
  >> "$LOG_FILE" 2>&1 < /dev/null &

NEW_PID=$!
echo "$NEW_PID" > "$PID_FILE"
echo "Started semarb PAPER_ONLY supervisor (PID $NEW_PID)."
echo "Logs:      $LOG_FILE"
echo "Scorecard: $ROOT/reports/live_paper_scorecard.md"
