"""Release observations joined to the exact gate verdict and market run."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import inspect
import json
from pathlib import Path
import sys
import time

import release


def summarize(rows, start_ns):
    """Keep the raw order and custody distinctions visible across restarts."""
    cuts = []
    successful = 0
    calls = 0
    selected = 0
    failures = []
    latest = None
    for row in rows:
        decision = row.get("decision", {})
        market = decision.get("evidence", {}).get("market")
        if not market or market["wall_ns"] < start_ns:
            continue
        if cuts and market["run"] != cuts[-1]["run"]:
            raise ValueError("market writer restarted during observation")
        recorded = row.get("recorded", {}).get("Ok", "")
        if not recorded.startswith("recorded:"):
            failures.append(decision["cut"])
            continue
        receipt = int(recorded.split(":")[1])
        if receipt < decision["cut"] or (cuts and (
            decision["cut"] <= cuts[-1]["cut"] or receipt <= cuts[-1]["receipt"]
        )):
            raise ValueError("decision or recording sequence regressed")
        timing = row["timing"]
        calls += len(row["sent"])
        successful += sum("Ok" in reply["reply"] for reply in row["sent"])
        selected += len(decision["acts"])
        cuts.append({
            "run": market["run"], "cut": decision["cut"], "receipt": receipt,
            "read_ns": market["wall_ns"], "market_gaps": market["gaps"],
            "columns": decision["columns_total"], "interrupted": decision["search_interrupted"],
            "stage_seconds": {key: timing[key] for key in ("menus", "credal", "searches")},
            "selected": len(decision["acts"]), "orders": len(decision["orders"]),
            "calls": len(row["sent"]), "economics": decision["economics"],
        })
        latest = decision
    report = {
        "cuts": cuts, "recording_failures": failures, "selected_actions": selected,
        "submission_results": calls, "successful_replies": successful,
        "multiple_recorded_cuts": len(cuts) >= 2 and not failures,
    }
    if latest:
        report.update(
            liquid_usd=float(Fraction(latest["cash"])),
            sleeves=latest["sleeves"],
            pools=[{"origin": pool["origin"], "asset": pool["asset"],
                    "liquid": pool.get("owned_liquid"), "cause": pool["keeper"].get("cause")}
                   for pool in latest["capital"]["ledgers"]],
        )
    return report


def observe(host, verdict):
    import hashlib
    import subprocess

    desk = host["desk"]
    root = Path(desk["root"])
    current = Path(desk["current"]).resolve(strict=True)
    if current.name != verdict["sha"]:
        raise ValueError("release moved")
    config = root / "config"
    env = dict(line.split("=", 1) for line in (config / "capture.env").read_text().splitlines())
    manifest = current / "binaries.sha256"
    digest = hashlib.sha256(manifest.read_bytes()).hexdigest()
    if digest != env["SEMARB_RELEASE_SHA256"]:
        raise ValueError("launcher manifest mismatch")
    subprocess.run(["sha256sum", "-c", "--quiet", manifest], cwd=current, check=True)
    services = {}
    for service, binary in [("semarb-capture", "capture"), ("semarb-desk", "decide")]:
        raw = subprocess.check_output([
            "systemctl", "show", service, "-p", "MainPID", "-p", "NRestarts",
            "-p", "ActiveEnterTimestamp", "-p", "ActiveState",
        ], text=True)
        fields = dict(line.split("=", 1) for line in raw.splitlines())
        pid = fields["MainPID"]
        exe = Path("/proc") / pid / "exe"
        if fields["ActiveState"] != "active" or not exe.samefile(current / binary):
            raise ValueError(f"{service} is not executing {current / binary}")
        if hashlib.sha256(exe.read_bytes()).hexdigest() != verdict["published_bins"][binary]["sha256"]:
            raise ValueError(f"{binary} differs from the gate")
        services[service] = fields
    starts = [datetime.strptime(s["ActiveEnterTimestamp"], "%a %Y-%m-%d %H:%M:%S UTC")
                .replace(tzinfo=timezone.utc) for s in services.values()]
    began = max(starts)
    start_ns = int(began.timestamp()) * 1_000_000_000
    with (root / "desk-decisions.jsonl").open("rb") as log:
        report = summarize((json.loads(line) for line in log if line.endswith(b"\n")), start_ns)
    if report["cuts"]:
        report["last_read_age_seconds"] = (datetime.now(timezone.utc).timestamp()
                                           - report["cuts"][-1]["read_ns"] / 1e9)
    report.update(sha=current.name, manifest=digest, tape=env["SEMARB_TAPE"],
                  units=services, observed_at=datetime.now(timezone.utc).isoformat(),
                  gate_seconds=verdict["wall_ms"] / 1000,
                  gate_to_start_seconds=(began - datetime.fromisoformat(
                      verdict["finished_utc"].replace("Z", "+00:00"))).total_seconds())
    mandate = json.loads((config / "mandate.json").read_bytes())
    report["mandate_pinned"] = (
        mandate["tape"] == env["SEMARB_TAPE"]
        and hashlib.sha256((config / "mandate.json").read_bytes()).hexdigest()
        in env["SEMARB_MANDATE_ARGS"]
        and (Path(env["SEMARB_TAPE"]) / "submissions").is_socket()
    )
    if report["cuts"]:
        state = json.loads((root / "desk-decisions.state.json").read_bytes())
        parent = state["source"]["parent"]
        if parent:
            seed = json.loads((root / ("seed-" + bytes(parent).hex() + ".json")).read_bytes())
            before = seed["sleeves"]["seen_fills"]
            after = state["sleeves"]["seen_fills"]
            capture_ns = int(starts[0].timestamp()) * 1_000_000_000
            if state["source"]["first_ns"] >= capture_ns and set(map(tuple, before)) <= set(map(tuple, after)):
                report["new_fill_ids_since_seed"] = len(after) - len(before)
        report["checkpoint_cut"] = state["source"]["cut"]
        report["checkpoint_pending_orders"] = len(state["sleeves"]["pending_orders"])
        report["checkpoint_open_lots"] = len(state["sleeves"]["open_lots"])
    for service, fields in services.items():
        now = subprocess.check_output(["systemctl", "show", service, "-p", "MainPID", "--value"], text=True)
        if now.strip() != fields["MainPID"]:
            raise ValueError(f"{service} restarted during verification")
    return report


def tip(host):
    return release.on_gate(host, """
import subprocess, sys
print(subprocess.check_output(["git", "--git-dir", sys.argv[1], "rev-parse",
                               "refs/heads/integration/one-state"], text=True).strip())
""", host["gate"]["mirror"]).strip()


def scoreboard(host, sha):
    status = json.loads(release.ci("--status", "--release-gate", sha, "--json"))
    if status["state"] != "done" or status["verdict"]["exit_code"]:
        raise SystemExit("no passing release gate")
    verdict = status["verdict"]
    required = {key: verdict[key] for key in ("sha", "published_bins", "wall_ms", "finished_utc")}
    code = """from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
import json, sys
"""
    code += inspect.getsource(summarize) + inspect.getsource(observe)
    code += "print(json.dumps(observe(json.loads(sys.argv[1]), json.loads(sys.argv[2]))))"
    return json.loads(release.on_desk(host, code, json.dumps(host), json.dumps(required)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("--promote", metavar="COMMIT", help="gate, integrate and upgrade the current tape")
    args = parser.parse_args()
    host = json.loads(args.host.read_bytes())
    live = release.on_desk(host, """from pathlib import Path
import sys
print(Path(sys.argv[1]).resolve(strict=True).name)
""", host["desk"]["current"]).strip()
    sha = live
    if args.promote:
        sha = release.run(["git", "-C", str(release.REPO), "rev-parse", "--verify",
                           "--end-of-options", args.promote + "^{commit}"]).strip()
        if sha != live:
            release.run(["git", "-C", str(release.REPO), "merge-base", "--is-ancestor", live, sha])
            release.ci(sha, "--release-gate", "--merge", "--priority", "-1")
            if tip(host) != sha:
                raise SystemExit("superseded before staging")
            staged = release.stage(host, sha)
            if tip(host) != sha:
                raise SystemExit("superseded before activation")
            release.on_desk(host, release.UPGRADE, json.dumps(host), sha, staged["manifest"], live)
            release.on_desk(host, release.PLACE, json.dumps(host))
    while True:
        report = scoreboard(host, sha)
        print(json.dumps(report), flush=True)
        if not args.promote or report["multiple_recorded_cuts"]:
            break
        if report["recording_failures"] or any(int(s["NRestarts"]) for s in report["units"].values()):
            raise SystemExit("decision recording or service failure")
        time.sleep(10)
    return 0 if report["multiple_recorded_cuts"] and report["mandate_pinned"] else 1


if __name__ == "__main__":
    sys.exit(main())
