#!/usr/bin/env python3
"""Pre-gate the workspace's newest work: submit each work branch's newest commit to gate-1's idle time.

Every worktree of this repository shares one object store, so a commit any worker makes is seen
here the moment it is made. A commit on a `work/*` branch made within WINDOW_S, that integration
does not already hold and that no earlier pass submitted, goes to gate-1 as a pre-gate
(`ci.py <branch> --pregate`): the runner replays it onto the integration tip and runs the land gate
on it in its own checkout and target, but only while nothing else is queued, and gives way to any
other job. The land that follows then finds its tests' passes recorded under the keys it looks up
and its build warm. Nothing moves: a pre-gate's verdict is informational.

Run it once (`pregate.py`) or as a loop (`pregate.py --every 60`); `--dry-run` lists what it would
submit. What it has submitted is kept in ~/.cache/semarb-pregate.json, by branch.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[2]
CI = REPO / ".agents" / "tools" / "ci.py"
STATE = Path.home() / ".cache" / "semarb-pregate.json"
INTEGRATION = "integration/one-state"
# A branch's commit older than this is not work in progress: its branch is idle or abandoned.
WINDOW_S = 3 * 60 * 60
# The newest branches only: gate-1 has one slot, and a land of any of them supersedes the rest.
PER_PASS = 3
# A commit younger than this is left for its own land, which a worker usually sends at once.
SETTLE_S = 120


def git(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True, check=False)


def candidates(now: float, submitted: dict[str, str]) -> list[tuple[str, str]]:
    """The work branches whose newest commit is recent, not in integration, and not yet submitted,
    newest first."""
    listed = git("for-each-ref", "--sort=-committerdate", "--format=%(refname:short) %(objectname) %(committerdate:unix)", "refs/heads/work")
    if listed.returncode != 0:
        raise SystemExit(f"git for-each-ref: {listed.stderr.strip()}")
    out: list[tuple[str, str]] = []
    for line in listed.stdout.splitlines():
        fields = line.split()
        if len(fields) != 3:
            continue
        branch, sha, at = fields
        if now - int(at) > WINDOW_S:
            break
        if now - int(at) < SETTLE_S:
            continue
        if submitted.get(branch) == sha:
            continue
        if git("merge-base", "--is-ancestor", sha, INTEGRATION).returncode == 0:
            continue
        out.append((branch, sha))
    return out[:PER_PASS]


def one_pass(dry_run: bool) -> list[dict[str, str]]:
    submitted: dict[str, str] = json.loads(STATE.read_text(encoding="utf-8")) if STATE.is_file() else {}
    report = []
    for branch, sha in candidates(time.time(), submitted):
        if dry_run:
            report.append({"branch": branch, "sha": sha, "state": "would submit"})
            continue
        sent = subprocess.run(
            [sys.executable, str(CI), branch, "--pregate", "--json"],
            cwd=REPO, capture_output=True, text=True, check=False,
        )
        state = "submitted" if sent.returncode == 0 else f"failed: {(sent.stderr or sent.stdout).strip()[-300:]}"
        report.append({"branch": branch, "sha": sha, "state": state})
        if sent.returncode == 0:
            submitted[branch] = sha
    if not dry_run:
        STATE.parent.mkdir(parents=True, exist_ok=True)
        STATE.write_text(json.dumps(submitted, indent=2, sort_keys=True), encoding="utf-8")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--every", type=float, default=0.0, help="Repeat every this many seconds")
    parser.add_argument("--dry-run", action="store_true", help="List what would be submitted")
    args = parser.parse_args(argv)
    while True:
        for row in one_pass(args.dry_run):
            print(json.dumps(row, sort_keys=True), flush=True)
        if args.every <= 0:
            return 0
        time.sleep(args.every)


if __name__ == "__main__":
    raise SystemExit(main())
