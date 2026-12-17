#!/usr/bin/env python3
"""Single worker command for SemArb CI on gate-1.

Replaces tar+scp+rm-rf syncs and 8 private full builds with one git-backed serialized runner:
  python3 .agents/tools/ci.py                          # check HEAD as it would land: replayed onto the tip and run
                                                       # through the land gate (its warm target, each test whose reach
                                                       # changed, its record of passing binaries), moving nothing; any
                                                       # queued land goes first and the check is put back after it
  python3 .agents/tools/ci.py --wip                    # the same check of the dirty working tree, via an immutable commit
  python3 .agents/tools/ci.py --release                # the same check, filed under `release`
  python3 .agents/tools/ci.py --release-gate           # full xtask gate (Charon/Aeneas/Lean/bins/controls)
  python3 .agents/tools/ci.py --detach                 # push + enqueue and return immediately
  python3 .agents/tools/ci.py --all-lanes              # run every lane to its end (default: a red lane stops the others)
  python3 .agents/tools/ci.py --land                   # land HEAD: replay it onto integration/one-state, run the
                                                       # land gate on the result (incremental, linted in its build,
                                                       # each test whose reach changed) and move integration to it on
                                                       # green; the release gate of the new tip follows, behind lands
  python3 .agents/tools/ci.py --land --next            # the release lane (integrator): gate HEAD alone, ahead of every
                                                       # queued job, after only the job already running
  python3 .agents/tools/ci.py queue                    # the queue in the order the runner takes it, with holds
  python3 .agents/tools/ci.py hold <commit|branch> --reason ...   # stop its land jobs at the queue (integrator)
  python3 .agents/tools/ci.py unhold <commit|branch>
  python3 .agents/tools/ci.py <candidate> --release-gate --merge
                                                       # a candidate that already contains the tip: on PASS, fast-forward
  python3 .agents/tools/ci.py --status [ref]           # read cached verdict or queue status
  python3 .agents/tools/ci.py build <name> [--example] [-p pkg] [ref]
                                                       # build a cached release binary into gate-1:/work/ci/bins/<sha>/<name>
  python3 .agents/tools/ci.py sync <name>              # git-sync commit to gate-1:/work/src/<name> (zero mtime wipe)

Every call fast-forwards this repository's integration/one-state to gate-1's, and every submission
pushes it (fast-forward only). The runner drops a queued branch job whose changes are already in
it, keeps only the newest queued job per branch and mode, and reports a dropped job with exit
status 3 and the reason.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import time
from typing import Any


GATE_HOST = os.environ.get("SEMARB_GATE_HOST", "owenwassmer@35.196.244.215")
GATE_KEY = os.environ.get("SEMARB_GATE_KEY", str(Path.home() / ".ssh" / "google_compute_engine"))
GATE_REPO = os.environ.get("SEMARB_GATE_REPO", "/work/ci/repo.git")
GATE_RUNNER = os.environ.get("SEMARB_GATE_RUNNER", "/work/ci/ci_runner.py")


def ssh_base() -> list[str]:
    return [
        "ssh",
        "-i",
        GATE_KEY,
        "-o",
        "ConnectTimeout=8",
        "-o",
        "BatchMode=yes",
        "-o",
        "StrictHostKeyChecking=no",
        "-o",
        "UserKnownHostsFile=/dev/null",
        "-o",
        "LogLevel=ERROR",
    ]


def ssh_cmd_str() -> str:
    return " ".join(ssh_base())


def git_out(args: list[str], cwd: Path) -> str:
    proc = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {proc.stderr.strip()}")
    return proc.stdout.strip()


def resolve_commit(repo: Path, ref: str | None, wip: bool) -> tuple[str, str]:
    if wip:
        if ref:
            raise RuntimeError("--wip cannot be combined with an explicit ref")
        head = git_out(["rev-parse", "HEAD"], repo)
        dirty = git_out(["status", "--porcelain"], repo)
        if not dirty:
            return head, f"refs/ci/commit-{head[:12]}"
        # Build an immutable commit object of the exact working tree (including untracked files)
        # using a temporary index so the real index and working tree are never touched.
        import tempfile

        git_dir = Path(git_out(["rev-parse", "--git-dir"], repo))
        if not git_dir.is_absolute():
            git_dir = repo / git_dir
        real_index = git_dir / "index"
        with tempfile.TemporaryDirectory(prefix="semarb-ci-idx-") as tmp:
            tmp_idx = Path(tmp) / "index"
            if real_index.is_file():
                tmp_idx.write_bytes(real_index.read_bytes())
            env = dict(os.environ, GIT_INDEX_FILE=str(tmp_idx))
            add = subprocess.run(["git", "add", "-A"], cwd=repo, env=env, capture_output=True, text=True, check=False)
            if add.returncode != 0:
                raise RuntimeError(f"git add -A (temp index) failed: {add.stderr.strip()}")
            tree_p = subprocess.run(["git", "write-tree"], cwd=repo, env=env, capture_output=True, text=True, check=False)
            if tree_p.returncode != 0:
                raise RuntimeError(f"git write-tree failed: {tree_p.stderr.strip()}")
            tree = tree_p.stdout.strip()
            commit_p = subprocess.run(
                ["git", "commit-tree", tree, "-p", head, "-m", f"ci-wip snapshot of {head[:12]}"],
                cwd=repo,
                capture_output=True,
                text=True,
                check=False,
            )
            if commit_p.returncode != 0:
                raise RuntimeError(f"git commit-tree failed: {commit_p.stderr.strip()}")
            wip_sha = commit_p.stdout.strip()
            return wip_sha, f"refs/ci/wip-{wip_sha[:12]}"
    target = ref or "HEAD"
    sha = git_out(["rev-parse", f"{target}^{{commit}}"], repo)
    branch = ""
    if ref is None:
        branch = git_out(["rev-parse", "--abbrev-ref", "HEAD"], repo)
    if branch == "integration/one-state":
        return sha, "refs/heads/integration/one-state"
    return sha, f"refs/ci/commit-{sha[:12]}"


def check_clean_unless_wip(repo: Path, ref: str | None, wip: bool) -> None:
    if wip or ref is not None:
        return
    dirty = git_out(["status", "--porcelain", "--untracked-files=no"], repo)
    if dirty:
        lines = dirty.splitlines()
        preview = ", ".join(line.strip() for line in lines[:5])
        raise RuntimeError(
            f"working tree has {len(lines)} modified tracked file(s) ({preview}); "
            "commit first or pass --wip to test your uncommitted edits cleanly."
        )


INTEGRATION_REF = "refs/heads/integration/one-state"


def push_commit(repo: Path, sha: str, remote_ref: str) -> float:
    """Push the commit under its CI ref, and with it this repository's integration/one-state.

    The runner drops branch jobs whose
    changes are already in it, so every submission carries the integration tip along. That ref
    moves fast-forward only: a clone whose integration is behind the mirror's cannot rewind it.
    """
    t0 = time.monotonic()
    env = dict(os.environ, GIT_SSH_COMMAND=ssh_cmd_str())
    url = f"ssh://{GATE_HOST}{GATE_REPO}"
    refspecs = [f"+{sha}:{remote_ref}"]
    has_integration = (
        remote_ref != INTEGRATION_REF
        and subprocess.run(
            ["git", "rev-parse", "--verify", "-q", INTEGRATION_REF],
            cwd=repo,
            capture_output=True,
            check=False,
        ).returncode
        == 0
    )
    if has_integration:
        refspecs.append(f"{INTEGRATION_REF}:{INTEGRATION_REF}")
    proc = subprocess.run(
        ["git", "push", "--porcelain", url, *refspecs],
        cwd=repo,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    rejected = {
        line.split("\t")[1].split(":", 1)[-1]
        for line in proc.stdout.splitlines()
        if line.startswith("!\t") and line.count("\t") >= 2
    }
    if remote_ref in rejected or (proc.returncode != 0 and not rejected):
        raise RuntimeError(f"git push to {url} failed: {proc.stderr.strip() or proc.stdout.strip()}")
    if INTEGRATION_REF in rejected:
        print(
            f"note: gate-1's {INTEGRATION_REF} is not an ancestor of this repository's; left as it is",
            file=sys.stderr,
        )
    return time.monotonic() - t0


def _git(repo: Path, *args: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=repo, env=env, capture_output=True, text=True, check=False)


def _worktree_on(repo: Path, ref: str) -> Path | None:
    """The worktree, if any, that has `ref` checked out."""
    listing = _git(repo, "worktree", "list", "--porcelain").stdout
    path: Path | None = None
    for line in listing.splitlines():
        if line.startswith("worktree "):
            path = Path(line[len("worktree ") :])
        elif line == f"branch {ref}" and path is not None:
            return path
    return None


def _worktree_busy(worktree: Path) -> str:
    """Why a fast-forward must not touch this worktree now, or "" if it may."""
    if _git(worktree, "status", "--porcelain", "--untracked-files=no").stdout.strip():
        return "it has uncommitted changes"
    for name in ("MERGE_HEAD", "CHERRY_PICK_HEAD", "REVERT_HEAD", "rebase-merge", "rebase-apply"):
        marker = _git(worktree, "rev-parse", "--git-path", name).stdout.strip()
        if marker and (worktree / marker).exists():
            return f"a {name} is in progress there"
    return ""


def sync_integration(repo: Path, url: str | None = None) -> str:
    """Fast-forward this repository's integration/one-state to gate-1's.

    The merge queue moves gate-1's integration/one-state when a candidate passes its release gate,
    so every ci.py call brings the workers' copy up to it. Only a fast-forward: a local
    integration ahead of gate-1's is pushed up by push_commit instead, and two that diverged are
    reported and left alone. If a worktree has the branch checked out, it is fast-forwarded there
    (`merge --ff-only`) so its files follow, and only when it is clean and nothing is in progress.
    Returns a line to print, or "" when there was nothing to do.
    """
    url = url or f"ssh://{GATE_HOST}{GATE_REPO}"
    env = dict(os.environ, GIT_SSH_COMMAND=ssh_cmd_str())
    local = _git(repo, "rev-parse", "--verify", "-q", f"{INTEGRATION_REF}^{{commit}}").stdout.strip()
    if not local:
        return ""
    listed = _git(repo, "ls-remote", url, INTEGRATION_REF, env=env)
    remote = listed.stdout.split("\t", 1)[0].strip() if listed.returncode == 0 else ""
    if not remote:
        return f"note: could not read gate-1's {INTEGRATION_REF}: {listed.stderr.strip()}"
    if remote == local:
        return ""
    if _git(repo, "cat-file", "-e", f"{remote}^{{commit}}").returncode != 0:
        fetched = _git(repo, "fetch", "--quiet", "--no-tags", url, INTEGRATION_REF, env=env)
        if fetched.returncode != 0:
            return f"note: could not fetch gate-1's {INTEGRATION_REF}: {fetched.stderr.strip()}"
    if _git(repo, "merge-base", "--is-ancestor", local, remote).returncode != 0:
        if _git(repo, "merge-base", "--is-ancestor", remote, local).returncode == 0:
            return ""
        return f"note: {INTEGRATION_REF} here ({local[:12]}) and on gate-1 ({remote[:12]}) have diverged; left as they are"
    worktree = _worktree_on(repo, INTEGRATION_REF)
    if worktree is not None:
        busy = _worktree_busy(worktree)
        if busy:
            return f"note: gate-1's {INTEGRATION_REF} is {remote[:12]}; {worktree} stays at {local[:12]} because {busy}"
        merged = _git(worktree, "merge", "--ff-only", "--quiet", remote)
        if merged.returncode != 0:
            return f"note: fast-forward of {worktree} to {remote[:12]} failed: {merged.stderr.strip()}"
    else:
        moved = _git(repo, "update-ref", "-m", "ci.py: gate-1's integration/one-state", INTEGRATION_REF, remote, local)
        if moved.returncode != 0:
            return f"note: {INTEGRATION_REF} moved here meanwhile; left at it: {moved.stderr.strip()}"
    return f"{INTEGRATION_REF}: {local[:12]} -> {remote[:12]} (gate-1's merge queue)"


def remote_run(command: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [*ssh_base(), "-n", GATE_HOST, command],
        capture_output=True,
        text=True,
        check=False,
    )


def ensure_runner_alive() -> None:
    """Start the independently installed scheduler when it is idle."""
    remote_run(
        f"if [ ! -f /work/ci/runner.pid ] || ! kill -0 $(cat /work/ci/runner.pid) 2>/dev/null; then "
        f"nohup python3 {GATE_RUNNER} daemon </dev/null >/work/data/ci/runner.log 2>&1 & fi"
    )


def print_verdict(verdict: dict[str, Any], *, cached: bool = False) -> None:
    sha = str(verdict.get("sha", ""))[:12]
    mode = verdict.get("mode", "")
    status = verdict.get("status", "UNKNOWN")
    wall_s = float(verdict.get("wall_ms", 0)) / 1000.0
    tag = " (CACHED)" if cached else ""
    if mode == "land":
        wall_s = float(verdict.get("land_wall_ms", verdict.get("wall_ms", 0))) / 1000.0
    print(f"CI {status}{tag}  sha={sha}  mode={mode}  wall={wall_s:.2f}s  linker={verdict.get('linker', '?')}")
    if mode == "land":
        base = str(verdict.get("base_tip", ""))[:12]
        candidate = str(verdict.get("candidate", ""))[:12]
        if verdict.get("reason"):
            print(f"  not landed: {verdict['reason']}")
        elif candidate:
            print(f"  replayed {verdict.get('replayed', 0)} commit(s) onto integration {base} as {candidate}; the gate ran on {candidate}")
    elif verdict.get("base_tip"):
        if verdict.get("reason"):
            print(f"  not checked: {verdict['reason']}")
        else:
            tested = str(verdict.get("tested_as", ""))[:12]
            print(
                f"  checked as it would land: {verdict.get('replayed', 0)} commit(s) replayed onto integration "
                f"{str(verdict['base_tip'])[:12]} as {tested}"
            )
    if verdict.get("log_dir"):
        print(f"  logs: gate-1:{verdict.get('log_dir', '')}")
    if "load_start" in verdict:
        print(f"  load: start={verdict.get('load_start', '')}  end={verdict.get('load_end', '')}")
    artifact = verdict.get("artifact")
    if isinstance(artifact, dict) and artifact.get("path"):
        print(f"  artifact: gate-1:{artifact['path']}  sha256={artifact.get('sha256', '')}  bytes={artifact.get('bytes', 0)}")
    integ = verdict.get("integration")
    if isinstance(integ, dict):
        if integ.get("advanced"):
            print(f"  merge queue: {INTEGRATION_REF} {str(integ.get('from', ''))[:12]} -> {str(integ.get('to', ''))[:12]}")
        else:
            print(f"  merge queue: not merged ({integ.get('reason', '')})")
    if verdict.get("stopped_by"):
        red = ", ".join(verdict.get("red_lanes") or [])
        stopped = ", ".join(verdict.get("stopped_lanes") or []) or "none"
        print(f"  red: {red} ({verdict['stopped_by']}); stopped early: {stopped} (--all-lanes runs every lane)")
    lanes = verdict.get("lanes", {})
    for lane_name, lane in lanes.items():
        if not isinstance(lane, dict):
            continue
        ms = float(lane.get("elapsed_ms", 0)) / 1000.0
        rc = lane.get("exit_code", "?")
        if lane.get("stopped"):
            rc = "stopped"
        print(f"  lane {lane_name:12s}: rc={rc}  {ms:.2f}s")
        lane_timings = lane.get("build_timings")
        if isinstance(lane_timings, dict) and "slowest" not in lane_timings and "error" not in lane_timings:
            for build_name, timings in lane_timings.items():
                print_build_timings(f"{build_name} build", timings)
        steps = lane.get("steps", {})
        if isinstance(steps, dict):
            for step_name, step in steps.items():
                sms = float(step.get("elapsed_ms", 0)) / 1000.0
                src = "stopped" if step.get("stopped") else step.get("exit_code", "?")
                extra = ""
                details = step.get("details")
                if isinstance(details, dict) and details.get("summary"):
                    extra = f"  [{details['summary']}]"
                print(f"    - {step_name:18s}: rc={src}  {sms:.2f}s{extra}")
                if isinstance(details, dict):
                    failed = details.get("failed") or []
                    for f in failed[:10]:
                        print(f"        not passed: {f}")
                    if len(failed) > 10:
                        print(f"        ... and {len(failed) - 10} more not passed (gate-1:{step.get('log', '')})")
                    if details.get("unaccounted"):
                        print(
                            f"        {details['unaccounted']} more counted as not passed by the summary "
                            f"and named nowhere in the log (gate-1:{step.get('log', '')})"
                        )
                    slowest = details.get("slowest") or []
                    if slowest:
                        top = ", ".join(f"{s['seconds']:.1f}s {s['test'].split()[-1]}" for s in slowest[:5])
                        print(f"        slowest: {top}")
                print_build_timings("build", step.get("build_timings"))
                ast_audit = step.get("ast_audit")
                if isinstance(ast_audit, dict):
                    total = ast_audit.get("total_remaining", 0)
                    shrink = ast_audit.get("shrinkable", 0)
                    by_owner = ast_audit.get("by_owner") or {}
                    owners_str = ", ".join(f"{k}={v}" for k, v in sorted(by_owner.items()))
                    print(f"        ast_audit: remaining={total} shrinkable={shrink} ({owners_str})")


def print_build_timings(label: str, timings: Any) -> None:
    """One line from a build's Cargo timing summary: its span and the units that took longest."""
    if not isinstance(timings, dict):
        return
    if timings.get("error"):
        print(f"        {label}: timings unavailable ({timings['error']})")
        return
    slowest = timings.get("slowest") or []
    top = ", ".join(f"{u['s']:.1f}s {u['unit']}" for u in slowest[:5])
    chain = timings.get("unlimited_slots_span_s")
    chain_text = f" (its dependency chain {chain:.1f}s)" if isinstance(chain, (int, float)) else ""
    print(
        f"        {label}: {timings.get('units', 0)} units compiled, span {timings.get('span_s', 0):.1f}s{chain_text}, "
        f"sum {timings.get('compile_s', 0):.1f}s; slowest: {top}"
    )


def print_dropped(record: dict[str, Any]) -> int:
    """A dropped job has no verdict; say why and what answers instead. Exit status 3."""
    sha = str(record.get("sha", ""))[:12]
    mode = record.get("mode", "")
    if record.get("reason") == "in-integration":
        tip = str(record.get("integration_tip", ""))
        verdicts = record.get("integration_verdicts") or {}
        shown = ", ".join(f"{m}={s}" for m, s in sorted(verdicts.items())) or "none yet"
        print(
            f"CI DROPPED  sha={sha}  mode={mode}: every change it makes is already in "
            f"integration/one-state {tip[:12]} (its verdicts: {shown}); --force runs it anyway"
        )
    else:
        newer = str(record.get("superseded_by", ""))[:12]
        print(
            f"CI DROPPED  sha={sha}  mode={mode}: superseded by {newer}, a newer job from "
            f"{record.get('branch', '?')} in the same mode"
        )
    return 3


def cmd_sync(repo: Path, name: str, ref: str | None, wip: bool) -> int:
    check_clean_unless_wip(repo, ref, wip)
    sha, remote_ref = resolve_commit(repo, ref, wip)
    dt = push_commit(repo, sha, remote_ref)
    dest = f"/work/src/{name}"
    cmd = (
        f"set -e; "
        f"if [ ! -d {dest}/.git ]; then rm -rf {dest}; git clone --no-checkout {GATE_REPO} {dest}; fi; "
        f"git -C {dest} fetch --quiet {GATE_REPO} '+refs/heads/*:refs/remotes/ci/heads/*' '+refs/ci/*:refs/remotes/ci/ci/*'; "
        f"git -C {dest} checkout --quiet --force {sha}; "
        f"git -C {dest} clean -fdxq -e lean/.lake -e rows/evidence/captures; "
        f"git -C {dest} rev-parse --short HEAD"
    )
    res = remote_run(cmd)
    if res.returncode != 0:
        print(f"sync failed: {res.stderr.strip()}", file=sys.stderr)
        return res.returncode
    print(f"synced {sha[:12]} -> gate-1:{dest} in {dt:.2f}s (git checkout, mtimes preserved)")
    return 0


def detect_submitter(repo: Path, ref: str | None = None) -> str:
    """`<branch>@<worktree>`: the branch the submission is of. With no target that is the branch
    checked out; with a target, the local branch the target names, and none ("detached") when it
    names a commit. A branch's newer submission replaces its older, so a submission of one branch
    must never be filed under the branch that happens to be checked out where it was made."""
    branch = "detached"
    try:
        if ref:
            full = subprocess.run(
                ["git", "rev-parse", "--verify", "-q", "--symbolic-full-name", ref],
                cwd=repo,
                capture_output=True,
                text=True,
                check=False,
            ).stdout.strip()
            if full.startswith("refs/heads/"):
                branch = full[len("refs/heads/"):]
        else:
            raw_branch = git_out(["rev-parse", "--abbrev-ref", "HEAD"], repo)
            if raw_branch and raw_branch != "HEAD":
                branch = raw_branch
    except RuntimeError:
        pass
    raw = f"{branch}@{repo.name}"
    cleaned = "".join(ch if (ch.isalnum() or ch in "-_/.@") else "_" for ch in raw)
    return cleaned[:96]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Single command for SemArb CI on gate-1")
    parser.add_argument("target", nargs="?", help="Git ref/SHA to verify, 'sync', or 'build'")
    parser.add_argument("sync_name", nargs="?", help="Destination name for 'sync' or binary/example name for 'build'")
    parser.add_argument("build_ref", nargs="?", help="Optional git ref/SHA for 'build' (default HEAD)")
    parser.add_argument("--wip", action="store_true", help="Test uncommitted working tree via immutable git commit")
    parser.add_argument("--release", action="store_true", help="The per-commit land-gate check, filed under `release`")
    parser.add_argument("--release-gate", action="store_true", help="Run full xtask gate + shipping binaries + Lean")
    parser.add_argument("--example", action="store_true", help="With 'build': build an --example target instead of --bin")
    parser.add_argument("-p", "--package", default="", help="With 'build': Cargo package name")
    parser.add_argument("--features", default="", help="With 'build': comma-separated Cargo features (e.g. cuda)")
    parser.add_argument("--force", action="store_true", help="Ignore cached verdict and re-run")
    parser.add_argument(
        "--land",
        action="store_true",
        help="Land this commit: replay it onto integration/one-state, run the land gate, move integration on green (the new tip's release gate follows)",
    )
    parser.add_argument(
        "--next",
        action="store_true",
        help="With --land: the release lane. Gate this commit alone, ahead of every queued job (the integrator's call)",
    )
    parser.add_argument("--reason", default="", help="With 'hold': why")
    parser.add_argument(
        "--merge",
        action="store_true",
        help="With --release-gate: on PASS, fast-forward integration/one-state to this commit (the merge queue)",
    )
    parser.add_argument(
        "--all-lanes",
        action="store_true",
        help="Run every lane to its end; by default a red lane stops the others",
    )
    parser.add_argument(
        "--priority",
        type=int,
        default=None,
        help="Queue priority (0=integration, 1=build-bin, 2=branch)",
    )
    parser.add_argument(
        "--pregate",
        action="store_true",
        help="Pre-gate this commit in gate-1's idle time: the land gate on it replayed onto the tip, giving way to any other job; nothing moves (implies --detach)",
    )
    parser.add_argument("--detach", action="store_true", help="Enqueue and return immediately without waiting")
    parser.add_argument("--status", action="store_true", help="Check verdict/queue status without enqueuing")
    parser.add_argument("--json", action="store_true", help="Print raw JSON verdict")
    args = parser.parse_args(argv)

    repo = Path(git_out(["rev-parse", "--show-toplevel"], Path.cwd()))
    if args.land and (args.wip or args.release or args.release_gate or args.merge):
        print("--land takes a commit as it is: no --wip, --release, --release-gate or --merge", file=sys.stderr)
        return 2
    if args.next and not args.land:
        print("--next goes with --land: it puts a land job in the release lane", file=sys.stderr)
        return 2
    if args.merge and not args.release_gate:
        print("--merge goes with --release-gate: the merge queue takes a candidate on its release gate", file=sys.stderr)
        return 2
    synced = sync_integration(repo)
    if synced:
        print(synced, file=sys.stderr)
    if args.target in ("hold", "unhold"):
        if not args.sync_name:
            print(f"usage: ci.py {args.target} <commit (7+ hex) or branch> [--reason ...]", file=sys.stderr)
            return 2
        extra = f" --by {shlex.quote(detect_submitter(repo))} --reason {shlex.quote(args.reason)}" if args.target == "hold" else ""
        res = remote_run(f"python3 {GATE_RUNNER} {args.target} {shlex.quote(args.sync_name)}{extra}")
        print(res.stdout.strip() or res.stderr.strip())
        return res.returncode
    if args.target == "queue":
        res = remote_run(f"python3 {GATE_RUNNER} queue")
        if res.returncode != 0:
            print(res.stderr.strip(), file=sys.stderr)
            return res.returncode
        data = json.loads(res.stdout)
        active = data.get("active")
        if active:
            print(f"running: {str(active.get('sha', ''))[:12]} {active.get('mode', '')} since {active.get('started_utc', '')}")
        for i, row in enumerate(data.get("queue", []), 1):
            held = row.get("held")
            note = f"  HELD by {held.get('by', '')}: {held.get('reason', '')}" if held else ""
            print(f"{i:3d}. {row['sha'][:12]} {row['mode']:14s} {row.get('branch', ''):40s} {row.get('submitted_utc', '')}{note}")
        for hold in data.get("holds", []):
            print(f"hold: {hold.get('key')} by {hold.get('by', '')} at {hold.get('at_utc', '')}: {hold.get('reason', '')}")
        return 0
    if args.target == "sync":
        if not args.sync_name:
            print("usage: ci.py sync <name> [--wip]", file=sys.stderr)
            return 2
        return cmd_sync(repo, args.sync_name, None, args.wip)

    is_build = args.target == "build"
    if is_build:
        if not args.sync_name:
            print("usage: ci.py build <bin_or_example> [ref] [--example] [-p pkg] [--detach]", file=sys.stderr)
            return 2
        bin_name = args.sync_name
        bin_kind = "example" if args.example else "bin"
        mode = "build-bin"
        feat_suffix = f"+{args.features.replace(',', '+')}" if args.features else ""
        status_mode = f"build-{bin_kind}-{bin_name}{feat_suffix}"
        ref_arg = args.build_ref
    else:
        bin_name = ""
        bin_kind = "bin"
        mode = (
            "land"
            if args.land
            else "pregate"
            if args.pregate
            else "release-gate" if args.release_gate else ("release" if args.release else "fast")
        )
        if args.pregate:
            args.detach = True
        status_mode = mode
        ref_arg = args.target

    if args.status:
        sha, _ = resolve_commit(repo, ref_arg, args.wip)
        res = remote_run(f"python3 {GATE_RUNNER} status {sha} --mode {status_mode}")
        if res.returncode != 0:
            print(res.stderr.strip(), file=sys.stderr)
            return res.returncode
        data = json.loads(res.stdout)
        if args.json:
            print(json.dumps(data, indent=2, sort_keys=True))
        elif data.get("state") == "done":
            print_verdict(data["verdict"], cached=True)
            return int(data["verdict"]["exit_code"])
        elif data.get("state") == "dropped":
            return print_dropped(data["record"])
        else:
            print(json.dumps(data))
        return 0

    check_clean_unless_wip(repo, ref_arg, args.wip)
    sha, remote_ref = resolve_commit(repo, ref_arg, args.wip)
    dt_push = push_commit(repo, sha, remote_ref)

    prio = args.priority
    if prio is None:
        if remote_ref == "refs/heads/integration/one-state" or args.merge or args.land:
            prio = 0
        elif is_build:
            prio = 1
        elif args.pregate:
            prio = 3
        else:
            prio = 2
    submitter = detect_submitter(repo, ref_arg)
    force_flag = (
        (" --force" if args.force else "")
        + (" --all-lanes" if args.all_lanes else "")
        + (" --merge" if args.merge else "")
        + (" --next" if args.next else "")
    )
    extra_build = ""
    if is_build:
        extra_build = f" --bin-name {shlex.quote(bin_name)} --bin-kind {shlex.quote(bin_kind)}"
        if args.package:
            extra_build += f" --package {shlex.quote(args.package)}"
        if args.features:
            extra_build += f" --features {shlex.quote(args.features)}"
    # Enqueue BEFORE ensuring the daemon is alive so priority-0 jobs are never raced by lower tiers.
    enq = remote_run(
        f"python3 {GATE_RUNNER} enqueue {shlex.quote(sha)} --mode {shlex.quote(mode)}{extra_build} "
        f"--priority {prio}{force_flag} --ref {shlex.quote(remote_ref)} --by {shlex.quote(submitter)}"
    )
    if enq.returncode != 0:
        print(f"enqueue failed: {enq.stderr.strip()}", file=sys.stderr)
        return enq.returncode
    info = json.loads(enq.stdout)
    if info.get("state") == "cached":
        verdict = info["verdict"]
        if (verdict.get("integration") or {}).get("advanced"):
            synced = sync_integration(repo)
            if synced:
                print(synced, file=sys.stderr)
        if args.json:
            print(json.dumps(verdict, indent=2, sort_keys=True))
        else:
            print_verdict(verdict, cached=True)
        return int(verdict["exit_code"])
    if info.get("state") == "dropped":
        if args.json:
            print(json.dumps(info["record"], indent=2, sort_keys=True))
            return 3
        return print_dropped(info["record"])

    ensure_runner_alive()

    if args.detach:
        out = {
            "state": info["state"],
            "sha": sha,
            "mode": status_mode,
            "push_s": round(dt_push, 2),
            "check_cmd": f"python3 .agents/tools/ci.py --status {sha}" + (f" --{mode}" if mode not in ("fast", "build-bin") else ""),
            "verdict_path": f"gate-1:/work/ci/verdicts/{status_mode}/{sha}.json",
        }
        print(json.dumps(out, indent=2))
        return 0

    print(f"pushed {sha[:12]} in {dt_push:.2f}s -> queued on gate-1 (mode={status_mode}, prio={prio})", flush=True)
    t_wait = time.monotonic()
    last_state = ""
    while True:
        time.sleep(2.0)
        st = remote_run(f"python3 {GATE_RUNNER} status {sha} --mode {status_mode}")
        if st.returncode != 0:
            continue
        data = json.loads(st.stdout)
        state = str(data.get("state", ""))
        if state == "done":
            verdict = data["verdict"]
            if (verdict.get("integration") or {}).get("advanced"):
                synced = sync_integration(repo)
                if synced:
                    print(synced, file=sys.stderr)
            if args.json:
                print(json.dumps(verdict, indent=2, sort_keys=True))
            else:
                print_verdict(verdict, cached=False)
            return int(verdict["exit_code"])
        if state == "dropped":
            if args.json:
                print(json.dumps(data["record"], indent=2, sort_keys=True))
                return 3
            return print_dropped(data["record"])
        if state != last_state:
            print(f"  [{time.monotonic() - t_wait:5.1f}s] state={state}", flush=True)
            last_state = state


if __name__ == "__main__":
    raise SystemExit(main())
