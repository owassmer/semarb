"""Release observations joined to the exact gate verdict and market run."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import inspect
import json
from pathlib import Path
import subprocess
import sys
import time

import release
from desk_health import decision_outcome, follows, grant_status
from execution import attach_execution


def summarize(rows, start_ns, reactions=(), *, journal=None):
    """Keep the raw order and custody distinctions visible across restarts."""
    cuts = []
    successful = 0
    calls = 0
    selected = 0
    failures = []
    latest = None
    proposals = {}
    grants = {}
    decisions = {}
    preparations = {}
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
        if receipt < decision["cut"] or (cuts and not follows(
            latest, cuts[-1]["receipt"], decision, receipt
        )):
            raise ValueError("decision or recording sequence regressed")
        timing = row["timing"]
        decisions[receipt] = decision
        calls += len(row["sent"])
        successful += sum("Ok" in reply["reply"] for reply in row["sent"])
        selected += len(decision["acts"])
        cuts.append({
            "run": market["run"], "cut": decision["cut"], "receipt": receipt,
            "read_ns": market["wall_ns"], "market_gaps": market["gaps"],
            "columns": decision["columns_total"], "interrupted": decision["search_interrupted"],
            "comparison": decision["columns_total"] > 0 and not decision["search_interrupted"]
                          and decision.get("holding") is not None
                          and decision.get("chosen") is not None,
            "stage_seconds": {key: timing[key] for key in ("menus", "credal", "searches")},
            "menu_stages": timing.get("menu_stages"),
            "outcome": decision_outcome(row),
            "rounds": decision.get("rounds"),
            "proposals": [], "authorizations": [],
            "selected": len(decision["acts"]), "orders": len(decision["orders"]),
            "calls": len(row["sent"]), "economics": decision["economics"],
        })
        cut = cuts[-1]
        cut["combined_seconds"] = sum(cut["stage_seconds"].values())
        published = row.get("published_ns")
        status = grant_status(row)
        if activation := (row.get("preparation") or {}).get("Ok"):
            preparations[receipt] = (activation, row.get("recording_finished_ns"), published)
        cancels = set()
        for grant in decision.get("authorizations", []):
            order_id = grant["client_order_id"]
            if order_id in proposals:
                raise ValueError("ambiguous order authorization")
            deadline = grant["expires_monotonic_ns"]
            entry = {"id": order_id, "status": status[order_id],
                     "window_at_read_ns": deadline - market["monotonic_ns"]}
            proposals[order_id] = entry
            cut["proposals"].append(entry)
            if status[order_id] != "authorized":
                continue
            # OrderRequest::pin_target is explicitly null only for Act::Cancel.
            if "pin" in grant and grant["pin"] is None:
                cancels.add(order_id)
            if published is not None:
                entry["window_at_publication_ns"] = deadline - published
            grants[order_id] = entry
            cut["authorizations"].append(entry)
        if "recording_started_ns" in row:
            read = market["monotonic_ns"]
            started = row["recording_started_ns"]
            finished = row["recording_finished_ns"]
            if not read <= started <= finished:
                raise ValueError("decision clock regressed")
            cuts[-1]["read_to_recording_ns"] = started - read
            cuts[-1]["recording_ns"] = finished - started
            if published is not None:
                if published < finished:
                    raise ValueError("publication clock regressed")
                cut["read_to_publication_ns"] = published - read
            orders = []
            for result in row["sent"]:
                begin = result["submission_started_ns"]
                end = result["capture_reply_ns"]
                # arm() starts prepared cancels before the publication timestamp.
                # Entry submissions still require publication first.
                earliest = finished if result["id"] in cancels or published is None else published
                if not earliest <= begin <= end:
                    raise ValueError("submission clock regressed")
                deadline = result["deadline_ns"]
                orders.append({"id": result["id"], "read_to_submission_ns": begin - read,
                               "capture_round_trip_ns": end - begin,
                               "remaining_ns": deadline - begin if deadline else None})
            cuts[-1]["direct_submissions"] = orders
        latest = decision
    conditional = []
    for reaction in reactions:
        order_id = reaction["conditional_order"]
        if order_id not in grants:
            continue
        timing = reaction["monotonic"]
        newest = timing["newest_input_ns"]
        trigger = timing["triggered_ns"]
        written = timing["ipc_written_ns"]
        if not (0 < newest <= trigger <= timing["encoded_ns"] <= timing["ipc_begin_ns"]):
            raise ValueError("conditional clock regressed")
        if written is not None and written < timing["ipc_begin_ns"]:
            raise ValueError("conditional submission clock regressed")
        conditional.append({"id": order_id, "newest_input_ns": newest, "input_to_trigger_ns": trigger - newest,
                            "input_to_ipc_write_ns": written - newest if written is not None else None,
                            "successful_reply": "Ok" in reaction["reply"]})
    report = {
        "cuts": cuts, "recording_failures": failures, "selected_actions": selected,
        "conditional_submissions": conditional,
        "proposed_orders": len(proposals),
        "custody_ready_orders": sum(entry["status"] in ("authorized", "unavailable", "unpublished")
                                    for entry in proposals.values()),
        "authorized_orders": len(grants),
        "expired_at_publication": sum(entry["window_at_publication_ns"] <= 0
                                      for entry in grants.values() if "window_at_publication_ns" in entry),
        "timely_comparisons": sum(cut["outcome"] == "compared" for cut in cuts),
        "completed_comparisons": sum(cut["comparison"] for cut in cuts),
        "interrupted_searches": sum(cut["interrupted"] for cut in cuts),
        "submission_results": calls, "successful_replies": successful,
        "multiple_recorded_decisions": len(cuts) >= 2 and not failures,
    }
    if latest:
        report.update(
            liquid_usd=float(Fraction(latest["cash"])),
            sleeves=latest["sleeves"],
            pools=[{"origin": pool["origin"], "asset": pool["asset"],
                    "liquid": pool.get("owned_liquid"), "cause": pool["keeper"].get("cause"),
                    "conservation": pool["keeper"]["conservation"]}
                   for pool in latest["capital"]["ledgers"]],
        )
    if journal is not None:
        attach_execution(report, journal, decisions, preparations)
    return report


def release_snapshot(desk, proc=Path("/proc")):
    """Take the same role and process witnesses on both sides of verification."""
    def identity(info):
        return [info.st_dev, info.st_ino, info.st_ctime_ns]

    root = Path(desk["releases"]).resolve(strict=True)
    result = {}
    for binary, link, service in (("capture", "current", "semarb-capture"),
                                  ("decide", "decide", "semarb-desk")):
        path = Path(desk[link])
        target = path.resolve(strict=True)
        if (not path.is_symlink() or target.parent != root or len(target.name) != 40
                or any(c not in "0123456789abcdef" for c in target.name)):
            raise ValueError(f"invalid {binary} release link")
        raw = subprocess.check_output([
            "systemctl", "show", service, "-p", "MainPID", "-p", "NRestarts",
            "-p", "ActiveEnterTimestamp", "-p", "ActiveState", "-p", "ExecMainStartTimestampMonotonic",
        ], text=True)
        fields = dict(line.split("=", 1) for line in raw.splitlines())
        pid = fields["MainPID"]
        if fields["ActiveState"] != "active" or not pid.isdecimal() or int(pid) == 0:
            raise ValueError(f"inactive {service}")
        exe = proc / pid / "exe"
        if not exe.samefile(target / binary):
            raise ValueError(f"{service} is not executing its staged {binary}")
        result[binary] = dict(sha=target.name, service=service, unit=fields,
                              link=identity(path.lstat()), directory=identity(target.stat()),
                              manifest=identity((target / "binaries.sha256").lstat()),
                              executable=identity(exe.stat()))
    return result


def gate_manifests(host, publications):
    """Reproduce the staged bytes from the pinned sources and published binary hashes."""
    import hashlib

    result = {}
    for sha, binaries in publications.items():
        files = release_sources(host["gate"]["mirror"], sha, host["files"], host["trees"])
        hashes = {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
        hashes.update(binaries)
        lines = "".join(f"{hashes[name]}  {name}\n" for name in sorted(hashes))
        result[sha] = hashlib.sha256(lines.encode()).hexdigest()
    return result


def verify_releases(desk, env, snapshot, verdicts, proc=Path("/proc")):
    import hashlib

    checked = set()
    for binary, role in snapshot.items():
        sha = role["sha"]
        target = Path(desk["releases"]) / sha
        verdict = verdicts[sha]
        digest = verdict["manifest"]
        if binary == "capture" and digest != env["SEMARB_RELEASE_SHA256"]:
            raise ValueError("launcher manifest mismatch")
        if sha not in checked:
            lines = (target / "binaries.sha256").read_bytes()
            if hashlib.sha256(lines).hexdigest() != digest:
                raise ValueError(f"{binary} manifest differs from the release gate")
            names = {line.split("  ", 1)[1] for line in lines.decode().splitlines()}
            found = set()
            for item in target.rglob("*"):
                if item.is_symlink() or not (item.is_dir() or item.is_file()):
                    raise ValueError("unexpected release member")
                if item.is_file():
                    found.add(str(item.relative_to(target)))
            if found != names | {"binaries.sha256"}:
                raise ValueError("release membership differs from the manifest")
            subprocess.run(["sha256sum", "-c", "--quiet", "-"], input=lines, cwd=target, check=True)
            checked.add(sha)
        process = proc / role["unit"]["MainPID"]
        if hashlib.sha256((process / "exe").read_bytes()).hexdigest() != verdict["binaries"][binary]:
            raise ValueError(f"{binary} differs from the gate")
        argv = (process / "cmdline").read_bytes().split(b"\0")
        tape = env["SEMARB_TAPE"].encode()
        if binary == "capture":
            correct = argv[1:2] == [tape]
        else:
            correct = (argv[1:2] == [b"live"] and argv.count(b"--tape") == 1
                       and argv[argv.index(b"--tape") + 1:][:1] == [tape])
        if not correct:
            raise ValueError(f"unexpected {binary} role or tape")


def observe(host, snapshot, verdicts):
    import hashlib

    desk = host["desk"]
    root = Path(desk["root"])
    config = root / "config"
    config_bytes = (config / "capture.env").read_bytes()
    env = dict(line.split("=", 1) for line in config_bytes.decode().splitlines())
    if release_snapshot(desk) != snapshot:
        raise ValueError("release or process moved before verification")
    verify_releases(desk, env, snapshot, verdicts)
    services = {role["service"]: role["unit"] for role in snapshot.values()}
    starts = [datetime.strptime(s["ActiveEnterTimestamp"], "%a %Y-%m-%d %H:%M:%S UTC")
                .replace(tzinfo=timezone.utc) for s in services.values()]
    began = max(starts)
    start_ns = int(began.timestamp()) * 1_000_000_000
    with (root / "desk-decisions.jsonl").open("rb") as log, (root / "desk.err").open("rb") as err:
        reactions = (json.loads(line) for line in err
                     if line.startswith(b'{') and b'"conditional_order":' in line and line.endswith(b"\n"))
        report = summarize((json.loads(line) for line in log if line.endswith(b"\n")), start_ns,
                           reactions, journal=Path(env["SEMARB_TAPE"]) / "write_ahead")
    availability = inspect_desk(root, Path(env["SEMARB_TAPE"]), 120_000_000_000, False)
    report["availability"] = availability
    if report["cuts"]:
        report["last_read_age_seconds"] = (datetime.now(timezone.utc).timestamp()
                                           - report["cuts"][-1]["read_ns"] / 1e9)
    releases = {}
    for (binary, role), start in zip(snapshot.items(), starts):
        verdict = verdicts[role["sha"]]
        releases[binary] = dict(sha=role["sha"], manifest=verdict["manifest"],
                                gate_seconds=verdict["wall_ms"] / 1000,
                                gate_to_start_seconds=(start - datetime.fromisoformat(
                                    verdict["finished_utc"].replace("Z", "+00:00"))).total_seconds())
    capture = releases["capture"]
    verdict = verdicts[capture["sha"]]
    report.update(sha=capture["sha"], manifest=capture["manifest"], releases=releases, tape=env["SEMARB_TAPE"],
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
    if (release_snapshot(desk) != snapshot or (config / "capture.env").read_bytes() != config_bytes):
        raise ValueError("release or process moved during verification")
    return report


def tip(host):
    return release.on_gate(host, """
import subprocess, sys
print(subprocess.check_output(["git", "--git-dir", sys.argv[1], "rev-parse",
                               "refs/heads/integration/one-state"], text=True).strip())
""", host["gate"]["mirror"]).strip()


def scoreboard(host, sha, *, promoted=False):
    import desk_health
    import execution

    probe = "from pathlib import Path\nimport sys, json, subprocess\n" + inspect.getsource(release_snapshot)
    probe += "print(json.dumps(release_snapshot(json.loads(sys.argv[1]))))"
    snapshot = json.loads(release.on_desk(host, probe, json.dumps(host["desk"])))
    if snapshot["capture"]["sha"] != sha or (promoted and snapshot["decide"]["sha"] != sha):
        raise SystemExit("release moved")
    verdicts = {}
    for revision in dict.fromkeys(role["sha"] for role in snapshot.values()):
        status = json.loads(release.ci("--status", "--release-gate", revision, "--json"))
        verdict = status.get("verdict") or {}
        if (status.get("state") != "done" or verdict.get("sha") != revision
                or verdict.get("mode") != "release-gate" or verdict.get("exit_code") != 0):
            raise SystemExit(f"no passing release gate for {revision}")
        binaries = {}
        for binary in host["binaries"]:
            name = binary["name"]
            digest = verdict["published_bins"].get(name, {}).get("sha256", "")
            if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
                raise SystemExit(f"missing release digest for {name}")
            binaries[name] = digest
        verdicts[revision] = dict(binaries=binaries, wall_ms=verdict["wall_ms"],
                                  finished_utc=verdict["finished_utc"])
    gate = "import sys, json\n" + inspect.getsource(release.release_sources) + inspect.getsource(gate_manifests)
    gate += "print(json.dumps(gate_manifests(json.loads(sys.argv[1]), json.loads(sys.argv[2]))))"
    publications = {key: value["binaries"] for key, value in verdicts.items()}
    manifests = json.loads(release.on_gate(host, gate, json.dumps(host), json.dumps(publications)))
    for key, value in verdicts.items():
        value["manifest"] = manifests[key]
    code = """from datetime import datetime, timezone
from fractions import Fraction
"""
    code += inspect.getsource(desk_health).split("def main():", 1)[0]
    code += inspect.getsource(execution) + "\n"
    code += inspect.getsource(release_snapshot) + inspect.getsource(verify_releases)
    code += inspect.getsource(summarize) + inspect.getsource(observe)
    code += "print(json.dumps(observe(*map(json.loads, sys.argv[1:]))))"
    return json.loads(release.on_desk(host, code, json.dumps(host), json.dumps(snapshot), json.dumps(verdicts)))


def live_commit(host):
    return release.on_desk(host, """from pathlib import Path
import sys
print(Path(sys.argv[1]).resolve(strict=True).name)
""", host["desk"]["current"]).strip()


def activate(host, live, sha):
    """Only a descendant still at the head of integration can replace this release."""
    git = ["git", "-C", str(release.REPO)]
    release.run([*git, "merge-base", "--is-ancestor", live, sha])
    if tip(host) != sha:
        return False
    staged = release.stage(host, sha)
    if tip(host) != sha:
        return False
    release.on_desk(host, release.UPGRADE, json.dumps(host), sha, staged["manifest"], live)
    release.on_desk(host, release.PLACE, json.dumps(host))
    return True


def verify(host, sha, wait, deadline):
    until = time.monotonic() + deadline
    while True:
        report = scoreboard(host, sha, promoted=wait)
        print(json.dumps(report), flush=True)
        if report["recording_failures"] or not report["mandate_pinned"]:
            return False
        if report["multiple_recorded_decisions"] and report["availability"]["health"] == "advancing":
            return True
        if not wait or time.monotonic() >= until:
            return False
        time.sleep(5)


def follow(host, deadline):
    """Follow integrated releases. Fetch code as data, run this controller throughout."""
    gate = host["gate"]
    git = ["git", "-C", str(release.REPO)]
    live = live_commit(host)
    observed = live
    while True:
        sha = tip(host)
        if sha != observed:
            if subprocess.run([*git, "cat-file", "-e", sha + "^{commit}"],
                              stderr=subprocess.DEVNULL).returncode:
                release.run([*git, "-c", "core.sshCommand=ssh -o BatchMode=yes -i " + gate["key"],
                             "fetch", "--quiet", "--no-tags", gate["ssh"] + ":" + gate["mirror"],
                             "refs/heads/integration/one-state"])
                if tip(host) != sha:
                    continue
            status = json.loads(release.ci("--status", "--release-gate", sha, "--json"))
            if status["state"] == "unknown":
                release.ci(sha, "--release-gate", "--priority", "-1", "--detach")
            if status["state"] == "dropped":
                raise SystemExit("release gate dropped for integration tip")
            if status["state"] != "done":
                time.sleep(3)
                continue
            verdict = status["verdict"]
            if verdict["sha"] != sha or verdict["exit_code"]:
                raise SystemExit("integration tip lacks its own passing release gate")
            # Controller-only changes require no interruption on the operating tape.
            diff = subprocess.run([*git, "diff", "--quiet", live, sha, "--", "rust", "deploy/systemd",
                                   *host["files"].values(), *host["trees"].values(), "deploy/hosts"])
            if diff.returncode == 1:
                if not activate(host, live, sha):
                    continue
                live = sha
                if not verify(host, sha, True, deadline):
                    raise SystemExit("release failed to establish advancing recorded decisions")
            elif diff.returncode:
                raise SystemExit("could not compare production inputs")
            observed = sha
        time.sleep(3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--promote", metavar="COMMIT", help="gate, integrate and upgrade the current tape")
    action.add_argument("--follow", action="store_true", help="advance green integration releases")
    parser.add_argument("--deadline", type=int, default=300, help="decision verification deadline in seconds")
    args = parser.parse_args()
    host = json.loads(args.host.read_bytes())
    if args.follow:
        follow(host, args.deadline)
    live = live_commit(host)
    sha = live
    if args.promote:
        sha = release.run(["git", "-C", str(release.REPO), "rev-parse", "--verify",
                           "--end-of-options", args.promote + "^{commit}"]).strip()
        if sha != live:
            release.ci(sha, "--release-gate", "--merge", "--priority", "-1")
            if not activate(host, live, sha):
                raise SystemExit("release superseded")
    return 0 if verify(host, sha, bool(args.promote), args.deadline) else 1


if __name__ == "__main__":
    sys.exit(main())
