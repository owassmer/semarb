#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PID_FILE="$ROOT/data/supervisor.pid"

if [[ ! -f "$PID_FILE" ]]; then
  echo "No supervisor PID file found ($PID_FILE)."
  exit 0
fi

PID="$(cat "$PID_FILE")"
if kill -0 "$PID" 2>/dev/null; then
  echo "Sending SIGTERM to semarb paper supervisor (PID $PID)..."
  kill -TERM "$PID"
  for _ in $(seq 1 15); do
    if ! kill -0 "$PID" 2>/dev/null; then
      break
    fi
    sleep 1
  done
  if kill -0 "$PID" 2>/dev/null; then
    echo "Still running; sending SIGKILL to PID $PID."
    kill -KILL "$PID" || true
  fi
  echo "Stopped."
else
  echo "Process $PID is not running."
fi
rm -f "$PID_FILE"
