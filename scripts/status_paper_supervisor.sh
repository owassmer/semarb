#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PID_FILE="$ROOT/data/supervisor.pid"
SCORECARD="$ROOT/reports/live_paper_scorecard.md"

if [[ -f "$PID_FILE" ]]; then
  PID="$(cat "$PID_FILE")"
  if kill -0 "$PID" 2>/dev/null; then
    echo "Status: RUNNING (PID $PID, mode=PAPER_ONLY)"
  else
    echo "Status: STOPPED (stale PID $PID)"
  fi
else
  echo "Status: STOPPED"
fi

echo ""
if [[ -f "$SCORECARD" ]]; then
  cat "$SCORECARD"
else
  echo "No scorecard generated yet ($SCORECARD)."
fi
