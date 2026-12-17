"""The release tool's manifest is the one the launcher holds a release to."""
import importlib.util
import inspect
import json
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


release = load(ROOT / "deploy" / "release.py", "release")


def lay_out(tmp_path, files):
    for name, data in files.items():
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    (tmp_path / "capture").chmod(0o700)
    lines = release.manifest(files)
    (tmp_path / "binaries.sha256").write_bytes(lines)
    return release.hashlib.sha256(lines).hexdigest()


def test_the_launcher_accepts_a_release_laid_out_by_this_manifest_and_refuses_one_changed_file(tmp_path):
    files = {
        "capture": b"#!/bin/sh\n",
        "start_capture.py": (ROOT / "deploy" / "start_capture.py").read_bytes(),
        "rows/sources/kalshi.json": b"{}",
        "rows/evidence/sources/a.yaml": b"terms",
        "systemd/semarb-capture.service": b"[Unit]\n",
    }
    digest = lay_out(tmp_path, files)
    launcher = load(tmp_path / "start_capture.py", "start_capture_under_test")
    launcher.verify(tmp_path, digest)
    (tmp_path / "rows" / "sources" / "kalshi.json").write_bytes(b"{ }")
    with pytest.raises(ValueError):
        launcher.verify(tmp_path, digest)


def test_a_manifest_names_only_files_inside_the_release():
    for name in ("/etc/passwd", "../capture", "", "a\nb"):
        with pytest.raises(ValueError):
            release.manifest({name: b""})


def test_the_remote_scripts_compile_and_the_gate_gets_this_manifest_definition():
    for name in ("ASSEMBLE", "UNPACK", "START", "UPGRADE", "STATUS", "RETIRE"):
        compile(getattr(release, name), name, "exec")
    compile(inspect.getsource(release.manifest) + inspect.getsource(release.release_sources) + release.ASSEMBLE, "assemble", "exec")


def test_every_program_a_unit_starts_is_in_the_release_and_runs_there():
    """A unit's ExecStart names a file under the release; the host file must ship it, and ship
    it executable where the unit runs it directly. The desk unit was once shipped without its
    binary and restart-looped; a script was once shipped without its bit."""
    import json

    repo = Path(__file__).resolve().parent.parent
    host = json.loads((repo / "deploy/hosts/ashburn.json").read_text())
    binaries = {b["name"] for b in host["binaries"]}
    shipped = binaries | set(host["files"])
    runnable = binaries | set(host["executable"])
    assert set(host["executable"]) <= set(host["files"])
    # A unit starts a release's file through one of the host's links to a release: the one every
    # unit follows (current), or decide's own, which a decide-only release moves alone.
    links = [host["desk"]["current"] + "/", host["desk"]["decide"] + "/"]
    started = set()
    for unit in sorted((repo / "deploy/systemd").glob("*.service")):
        for line in unit.read_text().splitlines():
            if not line.startswith("ExecStart="):
                continue
            words = line.split("=", 1)[1].split()
            names = [w.removeprefix(link) for w in words for link in links if w.startswith(link)]
            assert names, f"{unit.name} starts nothing of the release"
            assert set(names) <= shipped, f"{unit.name} starts {names}, not all in the release"
            for link in links:
                if words[0].startswith(link):
                    assert words[0].removeprefix(link) in runnable, f"{unit.name} runs {words[0]}, shipped without its bit"
            started.update(names)
    assert {"decide", "order_audit", "start_capture.py", "recorder.py"} <= started


def test_the_desk_follows_the_ring_by_its_path_not_by_captures_bus_argument():
    """capture takes its bus as PATH=BYTES; a follower takes the path. The start script states
    both, and the desk unit reads the path."""
    repo = Path(__file__).resolve().parent.parent
    unit = (repo / "deploy/systemd/semarb-desk.service").read_text()
    assert "--ring ${SEMARB_RING}" in unit and "SEMARB_BUS" not in unit
    assert "'SEMARB_RING': ring," in release.START and "'SEMARB_BUS': bus," in release.START


def test_checkpoint_units_cover_the_two_operating_stores_at_their_host_spacing():
    """Each timer must run exactly one command targeting its own split store."""
    repo = Path(__file__).resolve().parent.parent
    host = json.loads((repo / "deploy/hosts/ashburn.json").read_text())
    assert host["ops"]["receipts"] > 0 and host["ops"]["states"]
    unit = (repo / "deploy/systemd/semarb-capture.service").read_text()
    assert "--ops ${SEMARB_OPS}" not in unit
    batch = next(plane["units"] for plane in host["cores"]["planes"] if plane.get("batch"))
    for name, args in (
        # Both stores promote every carried snapshot: a reader that falls behind or restarts
        # resumes from a checkpoint seconds old, never from receipt 0 of a fresh tape.
        ("semarb-checkpoint", "--plane catalog --ops ${SEMARB_OPS_CARRY} --keep 5 --keep-steps"),
        ("semarb-custody-checkpoint", "--plane custody --ops ${SEMARB_OPS_CARRY} --keep 5"),
    ):
        oneshot = (repo / f"deploy/systemd/{name}.service").read_text().splitlines()
        timer = (repo / f"deploy/systemd/{name}.timer").read_text().splitlines()
        assert f"{name}.service" in batch
        assert "EnvironmentFile=/data/operating/config/capture.env" in oneshot
        assert [line for line in oneshot if line.startswith("ExecStart=")] == [
            "ExecStart=/opt/semarb/current/capture checkpoint ${SEMARB_TAPE} " + args
        ]
        assert "Type=oneshot" in oneshot and "OOMScoreAdjust=1000" in oneshot and "MemoryMax=25%" in oneshot
        assert "OnActiveSec=30s" in timer and "OnUnitInactiveSec=30s" in timer
        assert "WantedBy=timers.target" in timer
    assert "'SEMARB_OPS': host['ops']['receipts']," in release.START
    assert "env['SEMARB_OPS'] = str(host['ops']['receipts'])" in release.UPGRADE
    assert "'--ops', str(host['ops']['receipts'])" not in release.START
    assert host["ops"]["carry"] > 0 and "--ops-carry ${SEMARB_OPS_CARRY}" in unit
    assert "'SEMARB_OPS_CARRY': host['ops']['carry']," in release.START
    assert "env['SEMARB_OPS_CARRY'] = str(host['ops']['carry'])" in release.UPGRADE
    assert "'--ops-carry', str(host['ops']['carry'])" in release.START


def test_the_kernel_takes_decide_before_capture_when_memory_runs_out():
    """decide's memory is bounded by its own cgroup and it is the kernel's first choice when the
    machine runs out; capture is its last, so a follower's growth never kills custody."""
    repo = Path(__file__).resolve().parent.parent
    desk = (repo / "deploy/systemd/semarb-desk.service").read_text().splitlines()
    capture = (repo / "deploy/systemd/semarb-capture.service").read_text().splitlines()
    assert "MemoryMax=30%" in desk and "OOMScoreAdjust=900" in desk
    assert "MemoryMax=90%" in capture and "OOMScoreAdjust=-900" in capture


def test_each_plane_of_the_desk_holds_whole_cores_of_its_own():
    """The host file draws each plane of the desk on whole physical cores (both hyperthreads of
    each), with no CPU in two planes and every CPU in one. The placement reads the kernel's own
    sibling groups on the box and refuses a plan drawn on others, and the start and the upgrade
    place the planes once their units are written."""
    import json

    repo = Path(__file__).resolve().parent.parent
    cores = json.loads((repo / "deploy/hosts/ashburn.json").read_text())["cores"]

    def cpulist(text):
        cpus = set()
        for part in text.split(","):
            first, _, last = part.partition("-")
            cpus.update(range(int(first), int(last or first) + 1))
        return frozenset(cpus)

    groups = [cpulist(group) for group in cores["siblings"]]
    planes = [cpulist(plane["cpus"]) for plane in cores["planes"]]
    assert frozenset().union(*planes) == frozenset().union(*groups)
    for i, plane in enumerate(planes):
        assert all(not plane & other for other in planes[i + 1 :])
        assert all(not group & plane or group <= plane for group in groups)
    desk = next(cpulist(plane["cpus"]) for plane in cores["planes"] if "semarb-desk.service" in plane["units"])
    assert len([group for group in groups if group <= desk]) >= 2, "reaction and strategy share a core"
    batch = [plane for plane in cores["planes"] if plane.get("batch")]
    assert len(batch) == 1 and "semarb-checkpoint.service" in batch[0]["units"]
    assert "thread_siblings_list" in release.PLACE and "the host file states sibling groups" in release.PLACE
    assert "AllowedCPUs=" in release.PLACE and "'set-property', '--runtime'" in release.PLACE
    assert "Nice=19" in release.PLACE and "IOSchedulingClass=idle" in release.PLACE


def test_a_new_tape_removes_the_former_tapes_ops_store_once_its_capture_is_up():
    """A closed tape never restarts and is archived whole, so its ops store is a cache: the start
    reads the former tape from capture's environment before rewriting it, and removes that tape's
    store once the new tape's capture has stated its first envelope, never the new tape's own."""
    assert "former_tape = Path(former_env['SEMARB_TAPE'])" in release.START
    # The tape has a name no other step of the start reuses (a unit loop once rebound `former`).
    assert release.START.count("former_tape = ") == 1
    assert "former_env = {}" in release.START.split("tape.mkdir()")[0]
    removal = release.START.split("former_store = None")[1]
    assert "first is not None and former_tape is not None and former_tape != tape" in removal
    assert "shutil.rmtree(former_tape / 'ops')" in removal
    # Its market history goes on the same condition: it is never archived and serves only
    # restarts on that tape. The new tape's own history is never named.
    history = release.START.split("former_history = None")[1]
    assert "first is not None and former_tape is not None and former_tape != tape" in history.split("\n")[1]
    assert "shutil.rmtree(former_tape / 'market-publications')" in history
    assert "rmtree(tape" not in release.START
    # Every shared-memory file named for the former tape goes (ring, cells, series and the cells'
    # segments), by the tape's name rather than a list of suffixes, and none named for this tape.
    assert "named = former_ring.with_suffix('').name + '.'" in removal
    assert "for kept in sorted(former_ring.parent.iterdir()):" in removal
    assert "kept.name.startswith(named) and not kept.name.startswith(own)" in removal


def test_a_decide_only_release_moves_decide_alone_and_switches_back_on_a_refused_ring():
    """decide runs from a link of its own, which start and upgrade point with the release and
    `desk` points alone. `desk` restarts only decide (capture is only asked whether it records),
    and a decide that does not stay up on the running capture's ring has its link put back."""
    import json

    repo = Path(__file__).resolve().parent.parent
    host = json.loads((repo / "deploy/hosts/ashburn.json").read_text())
    unit = (repo / "deploy/systemd/semarb-desk.service").read_text().splitlines()
    assert f"ExecStart={host['desk']['decide']}/decide live --ring ${{SEMARB_RING}} --tape ${{SEMARB_TAPE}} --report /data/operating/desk-decisions.jsonl" in unit
    for script in (release.START, release.UPGRADE):
        assert "decide_link = Path(desk['decide'])" in script
        assert "os.replace(decide_staged, decide_link)" in script
    assert release.DESK.count("semarb-capture") == 1
    assert "sh('systemctl', 'is-active', 'semarb-capture', check=False)" in release.DESK
    assert "sh('systemctl', 'restart', 'semarb-desk')" in release.DESK
    rollback = release.DESK.split("if refused is not None:")[1]
    assert rollback.index("point(before)") < rollback.index("switch_and_check(before, False)")
    assert "sh('systemctl', 'reload', 'semarb-desk')" in release.DESK
    assert "old_pid == current_pid" in rollback
    assert "NotifyAccess=all" in unit
    assert any("handoff.py %n" in line for line in unit)
    assert "status['health'] == 'advancing'" in release.DESK
    assert "fcntl.flock(lock, fcntl.LOCK_EX)" in release.DESK


def test_captures_threads_are_placed_by_role_on_captures_own_cores():
    """The host file states capture's thread roles; every role's CPUs are capture's own, the start
    and the upgrade state them in capture's environment, the unit and the launcher hand them to
    capture as --thread-cpus, and the placement refuses a role outside capture's plane."""
    import json

    repo = Path(__file__).resolve().parent.parent
    cores = json.loads((repo / "deploy/hosts/ashburn.json").read_text())["cores"]

    def cpulist(text):
        cpus = set()
        for part in text.split(","):
            first, _, last = part.partition("-")
            cpus.update(range(int(first), int(last or first) + 1))
        return frozenset(cpus)

    capture = next(cpulist(p["cpus"]) for p in cores["planes"] if "semarb-capture.service" in p["units"])
    roles = cores["threads"]["roles"]
    assert roles and all(cpulist(cpus) <= capture for cpus in roles.values())
    assert {"applier", "custody", "order-boundary", "*"} <= set(roles)
    recorder = cpulist(roles["market-record"])
    assert recorder == {3, 15} and recorder in map(cpulist, cores["siblings"])
    assert all(recorder.isdisjoint(cpulist(cpus)) for role, cpus in roles.items()
               if role != "market-record")
    assert all(cpulist(roles[role]) == {2, 14} for role in ("live-archive", "ops", "tape-compactor"))
    assert '.name("market-record".into())' in (ROOT / "rust/tape/src/shm/changes/history.rs").read_text()
    unit = (repo / "deploy/systemd/semarb-capture.service").read_text()
    assert "--thread-cpus ${SEMARB_THREAD_CPUS}" in unit
    assert "'SEMARB_THREAD_CPUS': " in release.START and "env['SEMARB_THREAD_CPUS'] = " in release.UPGRADE
    assert "outside capture's plane" in release.PLACE


def test_consumers_wait_for_publication_under_their_own_release():
    """The binary that reads the mappings also checks their forms and run identity."""
    for service, binary in (("catalog", "current/catalog"), ("desk", "decide/decide")):
        unit = (ROOT / f"deploy/systemd/semarb-{service}.service").read_text().splitlines()
        wait = f"ExecStartPre=/opt/semarb/{binary} wait --ring ${{SEMARB_RING}}"
        assert [line for line in unit if line.startswith("ExecStartPre=")] == [wait]
        assert "TimeoutStartSec=infinity" in unit
        assert "Requires=semarb-capture.service" in unit
        assert "After=semarb-capture.service" in unit
        assert any(line.startswith(f"ExecStart=/opt/semarb/{binary} ") for line in unit)


def test_stage_requires_gate_digests_without_building_again(monkeypatch):
    host = json.loads((ROOT / "deploy/hosts/ashburn.json").read_text())
    sha = "a" * 40
    published = {}
    calls = []

    def status(*args):
        calls.append(args)
        return json.dumps({"state": "done", "verdict": {"exit_code": 0, "published_bins": published}})

    monkeypatch.setattr(release, "ci", status)
    for binary in host["binaries"]:
        name = binary["name"]
        published[name] = {"sha256": release.hashlib.sha256(name.encode()).hexdigest()}
    example = published.pop("quotes")
    with pytest.raises(SystemExit, match="did not publish quotes"):
        release.stage(host, sha)
    published["quotes"] = example

    def assemble(host, script, profile, commit, digests):
        assert commit == sha
        assert json.loads(digests) == {k: v["sha256"] for k, v in published.items()}
        return json.dumps({"manifest": "b" * 64})

    monkeypatch.setattr(release, "on_gate", assemble)
    monkeypatch.setattr(release, "on_desk", lambda *args: "{}")
    assert release.stage(host, sha)["sha"] == sha
    assert calls == [("--release-gate", "--status", sha, "--json")] * 2


def test_tape_switch_retires_timer_and_its_running_job_before_changing_environment(tmp_path):
    units = ROOT / "deploy/systemd"
    calls = []
    namespace = dict(Path=Path, units=units, desk={"current": str(units.parent)},
                     sh=lambda *args: calls.append(args), former_tape=tmp_path)
    block = release.START[release.START.index("if former_tape is not None:"):release.START.index("tape.mkdir()")]
    exec(block, namespace)
    expected = {name for timer in units.glob("*.timer")
                for name in (timer.name, timer.with_suffix(".service").name)}
    assert len(calls) == 1 and calls[0][:2] == ("systemctl", "stop")
    assert set(calls[0][2:]) == expected
    namespace["former_tape"] = None
    exec(block, namespace)
    assert len(calls) == 1


def test_catalog_follows_capture_and_retires_only_removed_timer_jobs(tmp_path):
    systemd = ROOT / "deploy/systemd"
    catalog = (systemd / "semarb-catalog.service").read_text()
    assert "--ring ${SEMARB_RING}" in catalog and "--capture" not in catalog
    assert "--carry-every" not in catalog
    current = tmp_path / "old"
    prior = current / "systemd"
    prior.mkdir(parents=True)
    units = tmp_path / "installed"
    units.mkdir()
    removed = "semarb-catalog-checkpoint"
    for name in (removed, "semarb-checkpoint", "unrelated"):
        for ext in ("timer", "service"):
            filename = f"{name}.{ext}"
            (units / filename).touch()
            if name != "unrelated":
                (prior / filename).touch()
    calls = []
    namespace = dict(Path=Path, desk={"current": current}, units=units, release=systemd.parent,
                     sh=lambda *args: calls.append(args))
    for script in (release.START, release.UPGRADE):
        assert script.index(release.RETIRE_TIMERS) < script.index("os.replace(staged, current)")
        exec(release.RETIRE_TIMERS, namespace)
    assert calls == [("systemctl", "disable", "--now", removed + ".timer"),
                     ("systemctl", "stop", removed + ".service")]
    assert {item.name for item in units.iterdir()} == {
        f"{name}.{ext}" for name in ("semarb-checkpoint", "unrelated") for ext in ("timer", "service")
    }


def test_release_score_uses_the_current_run_and_requires_recorded_progress(monkeypatch):
    import sys
    monkeypatch.setitem(sys.modules, "release", release)
    monkeypatch.syspath_prepend(str(ROOT / "deploy"))
    advance = load(ROOT / "deploy" / "advance.py", "advance")
    # Cut and receipt numbers from the first two valuations of the 163330Z run.
    def row(cut, receipt, at, run=1):
        return {
            "decision": {"cut": cut, "evidence": {"market": {"run": run, "wall_ns": at, "gaps": []}},
                         "columns_total": 0, "search_interrupted": False, "acts": [], "orders": [],
                         "economics": {}, "sleeves": {}, "cash": "204919/10000",
                         "capital": {"ledgers": []}},
            "recorded": {"Ok": f"recorded:{receipt}"}, "sent": [],
            "timing": {"menus": 0.0, "credal": 0.0, "searches": 0.0},
        }

    first, second = row(1988, 21299, 20), row(11499, 45835, 30)
    report = advance.summarize([row(5103018, 13644102, 10, 0), first, second], 20)
    assert report["multiple_recorded_decisions"]
    assert len(report["cuts"]) == 2
    assert report["liquid_usd"] == 20.4919
    first["decision"]["evidence"]["market"]["monotonic_ns"] = 1_000
    first.update(recording_started_ns=1_300, recording_finished_ns=1_400,
                 sent=[dict(id="order", submission_started_ns=1_600, capture_reply_ns=1_720,
                            deadline_ns=1_700, reply={"Ok": "recorded"})])
    cut = advance.summarize([first], 20)["cuts"][0]
    assert cut["read_to_recording_ns"] == 300 and cut["recording_ns"] == 100
    assert cut["direct_submissions"] == [dict(id="order", read_to_submission_ns=600,
                                               capture_round_trip_ns=120, remaining_ns=100)]
    first["sent"][0]["capture_reply_ns"] = 1_500
    with pytest.raises(ValueError, match="submission clock"):
        advance.summarize([first], 20)
    first["sent"] = []
    with pytest.raises(ValueError, match="regressed"):
        advance.summarize([second, first], 20)
    with pytest.raises(ValueError, match="restarted"):
        advance.summarize([first, row(11499, 45835, 30, 2)], 20)
    second["recorded"] = {"Err": "closed"}
    assert not advance.summarize([first, second], 20)["multiple_recorded_decisions"]


def test_both_activations_replace_running_and_dormant_recorders_with_one_service(tmp_path):
    wants = tmp_path / 'multi-user.target.wants'
    wants.mkdir()
    (wants / 'semarb-recorder@old.service').touch()
    (tmp_path / 'semarb-recorder@.service').touch()
    calls = []

    def sh(*args):
        calls.append(args)
        if args[1] == 'list-units':
            return 'semarb-recorder@live.service loaded active running'

    for script in (release.START, release.UPGRADE):
        assert release.START_FOLLOWERS in script
        exec(release.START_FOLLOWERS, dict(units=tmp_path, release=ROOT / 'deploy', sh=sh))
    assert calls[1] == ('systemctl', 'disable', '--now', 'semarb-recorder@live.service',
                        'semarb-recorder@old.service')
    assert not (tmp_path / 'semarb-recorder@.service').exists()
    for call in calls:
        if call[1] in ('enable', 'restart'):
            assert [name for name in call if 'recorder' in name] == ['semarb-recorder']


def test_release_sources_read_exact_committed_bytes_in_one_batch(tmp_path):
    import subprocess

    git = ['git', '-C', str(tmp_path)]
    subprocess.check_call([*git, 'init', '-q'])
    (tmp_path / 'nested').mkdir()
    (tmp_path / 'nested/raw data').write_bytes(b'\0\nbytes\xff')
    (tmp_path / 'launcher').write_bytes(b'original')
    subprocess.check_call([*git, 'add', '.'])
    tree = subprocess.check_output([*git, 'write-tree'], text=True).strip()
    (tmp_path / 'launcher').write_bytes(b'uncommitted')
    mirror = tmp_path / '.git'
    assert release.release_sources(mirror, tree, {'start': 'launcher'}, {'rows': 'nested'}) == {
        'start': b'original', 'rows/raw data': b'\0\nbytes\xff'}
    with pytest.raises(ValueError, match='expected a blob'):
        release.release_sources(mirror, tree, {'missing': 'missing'}, {})


def test_desk_health_requires_both_publications_of_the_same_tape(tmp_path):
    health = load(ROOT / "deploy/desk_health.py", "desk_health")
    stem = tmp_path / "semarb-tape.12.ring"
    catalog = tmp_path / "semarb-tape.12.catalog.ring"
    custody = tmp_path / "semarb-tape.12.custody.ring"
    assert not health.publication_rings_present(stem)
    stem.touch()
    assert not health.publication_rings_present(stem)
    catalog.touch()
    (tmp_path / "semarb-tape.11.custody.ring").touch()
    assert not health.publication_rings_present(stem)
    custody.touch()
    stem.unlink()
    assert health.publication_rings_present(stem)
    catalog.unlink()
    assert not health.publication_rings_present(stem)
    catalog.mkdir()
    assert not health.publication_rings_present(stem)


def test_recorded_holds_must_advance_and_belong_to_this_process(tmp_path):
    health = load(ROOT / "deploy/desk_health.py", "desk_health")
    # Recorded cut, recording receipt and CLOCK_BOOTTIME of the 164452Z tape.
    def row(cut, receipt, when):
        return {"decision": {"cut": cut, "acts": [], "search_interrupted": True, "rounds": 0,
                             "chosen": None, "holding": None, "evidence": {"market": {
            "run": 1797353112188909723, "monotonic_ns": when}}},
            "recorded": {"Ok": f"recorded:{receipt}"}}

    first = row(84097, 805962, 2467374400939)
    second = row(336577, 6061301, 2482594225504)
    log = tmp_path / 'decisions'
    log.write_text("x" * 70000 + "\n" + json.dumps(first) + "\n" + json.dumps(second) + "\n{")
    rows, partial = health.latest(log)
    assert partial and rows == [first, second]
    started = 2459962558000
    now = 2482594225505
    limit = 120_000_000_000

    def judged(at=now):
        verdict, last = health.assess(rows, started, at, limit)
        return verdict, last["outcome"]

    # Every row of a continuous chain keeps the writer healthy; its worth is the outcome.
    assert judged() == ("advancing", "search_interrupted")
    rows[-1]["decision"]["search_interrupted"] = False
    assert judged() == ("advancing", "no_comparison")
    value = {"lower": "1", "upper": "1"}
    rows[-1]["decision"].update(chosen=value, holding=value, rounds=1, columns_total=0)
    assert judged() == ("advancing", "empty_menu")
    rows[-1]["decision"]["columns_total"] = 25206
    assert judged() == ("advancing", "publication_unverified")
    rows[-1]["decision"]["authorizations"] = []
    rows[-1]["decision"]["orders"] = []
    rows[-1]["published_ns"] = now
    assert judged() == ("advancing", "compared")
    rows[0]["decision"].update(chosen=value, holding=value, rounds=1, columns_total=25206,
                               search_interrupted=False, orders=[], authorizations=[])
    rows[0]["published_ns"] = 2467374400940
    assert judged() == ("advancing", "compared")
    assert judged(now + 999_999_999) == ("advancing", "compared")
    rows[-1]["published_ns"] = now + 999_999_999
    assert judged(now + 999_999_999) == ("advancing", "late_comparison")
    # A publication before its own read is a fault in the record.
    rows[-1]["published_ns"] = rows[-1]["decision"]["evidence"]["market"]["monotonic_ns"] - 1
    assert health.assess(rows, started, now, limit)[0] == "clock_error"
    rows[-1]["published_ns"] = now
    assert health.assess(rows, started, now + limit, limit)[0] == "stalled"
    assert health.assess(rows, now, now, limit)[0] == "starting"
    assert health.assess(rows, now, now + limit + 1, limit)[0] == "stalled"
    assert health.assess([second, first], started, now, limit)[0] == "discontinuous"
    # A market-only decision and a subsequent clock crossing both have
    # new durable identities at the same underlying ledger frontier.
    rows[-1]["decision"]["cut"] = rows[0]["decision"]["cut"]
    earlier = rows[0]["decision"]["evidence"]["market"]
    later = rows[1]["decision"]["evidence"]["market"]
    earlier.update(begin=0, end=79445)
    later.update(begin=79445, end=85075)
    assert health.assess(rows, started, now, limit)[0] == "advancing"
    later.update(end=79445)
    assert health.assess(rows, started, now, limit)[0] == "advancing"
    later.update(begin=79446)
    assert health.assess(rows, started, now, limit)[0] == "discontinuous"
    later.update(begin=79445, monotonic_ns=earlier["monotonic_ns"])
    assert health.assess(rows, started, now, limit)[0] == "discontinuous"
    rows[-1]["recorded"] = {"Err": "closed"}
    assert health.assess(rows, started, now, limit)[0] == "recording_failed"


def test_release_superseded_while_staging_cannot_activate(monkeypatch):
    import sys
    monkeypatch.setitem(sys.modules, "release", release)
    monkeypatch.syspath_prepend(str(ROOT / "deploy"))
    advance = load(ROOT / "deploy" / "advance.py", "advance")
    tips = iter(["candidate", "newer"])
    monkeypatch.setattr(advance, "tip", lambda host: next(tips))
    monkeypatch.setattr(release, "run", lambda argv: "")
    monkeypatch.setattr(release, "stage", lambda host, sha: {"manifest": "verified"})
    monkeypatch.setattr(release, "on_desk", lambda *a: pytest.fail("stale promotion"))
    assert not advance.activate({}, "live", "candidate")

def btc_proposal():
    # 0735Z cut 7653. Preserve the actual order identity and grant lifetime.
    read = 24941840381153
    expires = 24942227637614
    order = "1701f0d9dce313ee4ffaf11a2e78e120"
    grant = dict(client_order_id=order, cut=7653, expires_monotonic_ns=expires, alternative=7,
                 pin=["kalshi", [[1], [2]]])
    market = dict(run=1797320105231880462, wall_ns=1797320108471377940, monotonic_ns=read, gaps=[])
    decision = dict(cut=7653, evidence=dict(market=market), columns_total=21655,
                    search_interrupted=False, acts=[{}], orders=[order], economics={}, sleeves={},
                    cash="0", capital=dict(ledgers=[]), chosen={}, holding={}, authorizations=[grant])
    ack = dict(seq=139235, through=139236, orders=1, ready=[order], failed={},
               binding=dict(owner=dict(run=market["run"], epoch=0), policy=dict(owner_epoch=0)))
    return dict(decision=decision, recorded={"Ok": "recorded:139235"}, sent=[],
                recording_started_ns=read+100, recording_finished_ns=read+200,
                preparation={"Ok": ack}, unavailable_columns={}, published_ns=read+300,
                timing=dict(menus=1.033939976, credal=0.395560068, searches=1.396495344))


def test_btc_execution_window_and_conditional_submission(monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT / "deploy"))
    advance = load(ROOT / "deploy" / "advance.py", "advance")
    row = btc_proposal()
    grant = row["decision"]["authorizations"][0]
    read = row["decision"]["evidence"]["market"]["monotonic_ns"]
    expires, order = grant["expires_monotonic_ns"], grant["client_order_id"]
    receipt = row.pop("preparation")
    row.pop("published_ns")
    report = advance.summarize([row], 0)
    cut = report["cuts"][0]
    assert cut["combined_seconds"] == pytest.approx(2.825995388)
    assert cut["proposals"][0]["window_at_read_ns"] == 387256461
    assert report["authorized_orders"] == 0 and not cut["authorizations"]
    assert report["completed_comparisons"] == 1 and report["timely_comparisons"] == 0
    row.update(preparation=receipt, published_ns=expires)
    expired = advance.summarize([row], 0)
    assert expired["expired_at_publication"] == 1 and expired["timely_comparisons"] == 0
    row["published_ns"] = read + 300
    timing = dict(newest_input_ns=read + 500, triggered_ns=read + 600,
                  encoded_ns=read + 700, ipc_begin_ns=read + 800, ipc_written_ns=read + 900)
    reaction = dict(conditional_order=order, monotonic=timing, reply={"Err": "refused"})
    report = advance.summarize([row], 0, [reaction])
    assert report["timely_comparisons"] == 1 and report["successful_replies"] == 0
    assert report["conditional_submissions"] == [
        dict(id=order, newest_input_ns=read + 500, input_to_trigger_ns=100,
             input_to_ipc_write_ns=400, successful_reply=False)]
    timing["ipc_written_ns"] = read + 799
    with pytest.raises(ValueError, match="conditional submission clock"):
        advance.summarize([row], 0, [reaction])


def test_score_counts_only_accepted_and_locally_available_alternatives(monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT / "deploy"))
    advance = load(ROOT / "deploy" / "advance.py", "advance")
    row = btc_proposal()
    grant, = row["decision"]["authorizations"]
    ack = row["preparation"]["Ok"]
    for identity, column in [("paired", 7), ("refused", 8), ("live", 9)]:
        row["decision"]["orders"].append(identity)
        row["decision"]["authorizations"].append(dict(grant, client_order_id=identity, alternative=column))
    ack.update(orders=4, ready=[grant["client_order_id"], "paired", "live"], failed={"refused": "insufficient"})
    row["unavailable_columns"] = {"7": "prepared socket expired"}
    report = advance.summarize([row], 0)
    assert report["authorized_orders"] == 1
    assert report["proposed_orders"] == 4 and report["custody_ready_orders"] == 3
    assert [a["id"] for a in report["cuts"][0]["authorizations"]] == ["live"]
    assert not report["timely_comparisons"]
    for change in (dict(seq=139234), dict(through=139235), dict(orders=3),
                   dict(ready=["live", "live", "paired"]), dict(ready=["live", "foreign", "paired"]),
                   dict(ready=["live", "paired"], failed={grant["client_order_id"]: "failed", "refused": "failed"})):
        with pytest.raises(ValueError, match="custody"):
            advance.summarize([dict(row, preparation={"Ok": dict(ack, **change)})], 0)
    for preparation in (None, {"Err": "not prepared"}):
        failed = dict(row, preparation=preparation, published_ns=None, unavailable_columns={})
        report = advance.summarize([failed], 0, [{"conditional_order": "live"}])
        assert not report["authorized_orders"] and not report["conditional_submissions"]


def test_direct_cancel_can_start_during_arming_but_no_entry_can(monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT / "deploy"))
    advance = load(ROOT / "deploy" / "advance.py", "advance")
    row = btc_proposal()
    grant, = row["decision"]["authorizations"]
    start = row["published_ns"] - 20
    result = dict(id=grant["client_order_id"], submission_started_ns=start, capture_reply_ns=start+45,
                  deadline_ns=grant["expires_monotonic_ns"], reply={"Ok": "recorded"})
    row["sent"].append(result)
    with pytest.raises(ValueError, match="submission clock"):
        advance.summarize([row], 0)
    grant["pin"] = None
    cut, = advance.summarize([row], 0)["cuts"]
    assert cut["direct_submissions"][0]["read_to_submission_ns"] == 280
    for change in [dict(id="foreign"), dict(submission_started_ns=row["recording_finished_ns"]-1),
                   dict(capture_reply_ns=start-1)]:
        with pytest.raises(ValueError, match="submission clock"):
            advance.summarize([dict(row, sent=[dict(result, **change)])], 0)


def test_authorizations_match_the_durable_activation_and_actual_submission_clock(tmp_path, monkeypatch):
    import hashlib
    import struct
    monkeypatch.syspath_prepend(str(ROOT / "deploy"))
    advance = load(ROOT / "deploy" / "advance.py", "advance")
    journal = tmp_path / "write_ahead"
    row = btc_proposal()
    grant, = row["decision"]["authorizations"]
    grant["pin"] = None
    read = row["decision"]["evidence"]["market"]["monotonic_ns"]
    run = row["decision"]["evidence"]["market"]["run"]
    ack = row["preparation"]["Ok"]
    row["sent"].append(dict(id=grant["client_order_id"], submission_started_ns=read+280,
                            capture_reply_ns=read+310, deadline_ns=grant["expires_monotonic_ns"],
                            reply={"Ok": "recorded"}))

    def envelope(seq, stamp, tag, data):
        body = struct.pack("<QQQB", seq, 0, stamp, tag) + data
        framed = struct.pack("<I", len(body)) + body
        return framed + hashlib.sha256(framed).digest()

    def field(data):
        return struct.pack("<I", len(data)) + data

    payload = json.dumps(row["decision"]).encode()
    prefix = envelope(0, read-1, 1, struct.pack("<Q", run))
    prefix += envelope(139235, read+140, 8, struct.pack("<QH", 7653, 1) + field(payload))
    channel = bytes(8) + field(b"capture") + field(b"order/verifier") + field(b"") + bytes([0, 2, 0])

    def activation(receipt, seq=139236, delay=260):
        return envelope(seq, read+delay, 2, channel + field(json.dumps(receipt).encode()))

    journal.write_bytes(prefix + activation(ack))
    report = advance.summarize([row], 0, journal=journal)
    assert report["authorized_orders"] == 1
    cut, = report["cuts"]
    assert cut["read_to_activation_ns"] == 260 and cut["read_to_custody_ns"] == 140
    assert cut["authorizations"][0]["window_at_activation_ns"] == 387256201
    for suffix in (b"", activation(ack, delay=199), activation(ack, delay=305),
                   activation(ack, delay=281), activation(dict(ack, ready=["foreign"])),
                   activation(ack) + activation(ack, seq=139237)):
        journal.write_bytes(prefix + suffix)
        with pytest.raises(ValueError, match="activation"):
            advance.summarize([row], 0, journal=journal)


def test_execution_journal_rejects_corrupt_or_misattributed_receipts(tmp_path):
    import hashlib
    import struct

    execution = load(ROOT / "deploy/execution.py", "execution")
    journal = tmp_path / "write_ahead"
    run = 1797320105231880462
    market = dict(run=run, monotonic_ns=24941840381153)
    decision = dict(cut=7653, evidence=dict(market=market))
    payload = json.dumps(decision).encode()

    def frame(seq, stamp, tag, data):
        body = struct.pack("<QQQB", seq, 0, stamp, tag) + data
        framed = struct.pack("<I", len(body)) + body
        return framed + hashlib.sha256(framed).digest()

    began = frame(0, 24938601620360, 1, struct.pack("<Q", run))
    record = frame(139235, 24945044063574, 8, struct.pack("<QHI", 7653, 1, len(payload)) + payload)
    journal.write_bytes(began + record + b"\x01")
    stamps, writes = execution.execution(journal, {139235: decision})
    assert stamps[139235] - market["monotonic_ns"] == 3203682421 and not writes
    with pytest.raises(ValueError, match="differs"):
        execution.execution(journal, {139235: dict(decision, cut=7654)})
    with pytest.raises(ValueError, match="missing"):
        execution.execution(journal, {139234: decision})
    journal.write_bytes(began + record[:-1] + bytes([record[-1] ^ 1]))
    with pytest.raises(ValueError, match="checksum"):
        execution.execution(journal, {139235: decision})


@pytest.mark.parametrize("case", [
    "shared", "split", "wrong_gate", "failed_gate", "wrong_mode", "changed_tree",
    "forged_manifest", "wrong_exe", "wrong_role", "wrong_launcher", "relinked", "restarted", "promotion",
])
def test_scoreboard_checks_each_running_release_in_isolation(tmp_path, monkeypatch, case):
    import hashlib
    import subprocess
    import sys

    monkeypatch.setitem(sys.modules, "release", release)
    monkeypatch.syspath_prepend(str(ROOT / "deploy"))
    advance = load(ROOT / "deploy" / "advance.py", "advance")
    root = tmp_path.resolve()
    desk = {name: str(root / name) for name in ("current", "decide", "releases")}
    desk["root"] = str(root)
    host = dict(desk=desk, gate={"mirror": str(root / ".git")},
                files={"start_capture.py": "launcher"}, trees={},
                binaries=[{"name": name} for name in ("capture", "decide")])

    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args], text=True).strip()

    git("init", "-q")
    verdicts = {}
    manifests = {}
    for index in (1, 2):
        launcher = (ROOT / "deploy" / "start_capture.py").read_bytes() + b"\n" * index
        (root / "launcher").write_bytes(launcher)
        git("add", "launcher")
        git("-c", "user.name=release", "-c", "user.email=test@example.org", "commit", "-qm", str(index))
        sha = git("rev-parse", "HEAD")
        bins = {name: f"{name}-{index}".encode() for name in ("capture", "decide")}
        manifests[sha] = lay_out(root / "releases" / sha, dict(bins, **{"start_capture.py": launcher}))
        verdicts[sha] = dict(sha=sha, mode="release-gate", exit_code=0, wall_ms=index * 1000,
                             finished_utc="2026-12-16T00:00:00Z", published_bins={
                                 name: {"sha256": hashlib.sha256(data).hexdigest()} for name, data in bins.items()})
    capture, decide = verdicts
    if case == "shared":
        decide = capture
    tape = root / "tape"
    tape.mkdir()
    (tape / "write_ahead").touch()
    (root / "desk.err").touch()
    (root / "desk-decisions.jsonl").touch()
    (root / "config").mkdir()
    digest = manifests[decide if case == "wrong_launcher" else capture]
    (root / "config" / "capture.env").write_text(
        f"SEMARB_RELEASE_SHA256={digest}\nSEMARB_TAPE={tape}\nSEMARB_RING={root}/ring\n")
    (root / "config" / "mandate.json").write_text(json.dumps({"tape": "other"}))
    for pid, binary, link, revision in (("1", "capture", "current", capture), ("2", "decide", "decide", decide)):
        target = root / "releases" / revision
        (root / link).symlink_to(target)
        proc = root / "proc" / pid
        proc.mkdir(parents=True)
        (proc / "exe").symlink_to(target / ("capture" if binary == "decide" and case == "wrong_exe" else binary))
        mode = "shadow" if case == "wrong_role" else "live"
        args = [binary, str(tape)] if pid == "1" else [binary, mode, "--tape", str(tape)]
        (proc / "cmdline").write_bytes("\0".join(args).encode() + b"\0")
    if case == "wrong_gate":
        verdicts[decide]["sha"] = capture
    if case == "failed_gate":
        verdicts[decide]["exit_code"] = 1
    if case == "wrong_mode":
        verdicts[decide]["mode"] = "build-bin"
    if case in {"changed_tree", "forged_manifest"}:
        target = root / "releases" / decide
        (target / "start_capture.py").write_bytes(b"changed")
        if case == "forged_manifest":
            lay_out(target, {name: (target / name).read_bytes() for name in ("capture", "decide", "start_capture.py")})

    calls = []

    def ci(status, mode, revision, output):
        assert (status, mode, output) == ("--status", "--release-gate", "--json")
        calls.append(revision)
        return json.dumps({"state": "done", "verdict": verdicts[revision]})

    def remote(host, script, *args):
        # Run the transmitted source with the real isolation flags, git and
        # checksum program. Only systemd and procfs belong to the test image.
        if "def release_snapshot" in script:
            script = script.replace('Path("/proc")', f"Path({str(root / 'proc')!r})")
            script = f"""
import subprocess
from pathlib import Path
root = Path({str(root)!r})
case = {case!r}
def show(argv, text):
    pid = '1' if argv[2] == 'semarb-capture' else '2'
    if argv[3].startswith('--property=') and pid == '2':
        if case == 'relinked':
            link = root / 'decide'
            before = link.resolve()
            link.unlink()
            link.symlink_to(before)
        if case == 'restarted':
            (root / 'restarted').touch()
    start = 3 if pid == '2' and (root / 'restarted').exists() else int(pid)
    return f'''MainPID={{pid}}
ActiveState=active
ActiveEnterTimestamp=Wed 2026-12-16 00:00:0{{start}} UTC
ExecMainStartTimestampMonotonic={{start}}
NRestarts=0'''
subprocess.check_output = show
""" + script
        return subprocess.check_output([sys.executable, "-IS", "-", *args], input=script, text=True,
                                       stderr=subprocess.PIPE)

    monkeypatch.setattr(release, "ci", ci)
    monkeypatch.setattr(release, "on_gate", remote)
    monkeypatch.setattr(release, "on_desk", remote)
    if case in {"wrong_gate", "failed_gate", "wrong_mode", "promotion"}:
        with pytest.raises(SystemExit, match="release moved" if case == "promotion" else "no passing release gate"):
            advance.scoreboard(host, capture, promoted=case == "promotion")
        return
    errors = {
        "wrong_exe": "not executing its staged", "wrong_role": "unexpected decide role",
        "changed_tree": "sha256sum", "forged_manifest": "manifest differs",
        "wrong_launcher": "launcher manifest mismatch", "relinked": "moved during verification",
        "restarted": "moved during verification",
    }
    if case in errors:
        with pytest.raises(subprocess.CalledProcessError) as failure:
            advance.scoreboard(host, capture)
        assert errors[case] in failure.value.stderr
        return
    report = advance.scoreboard(host, capture)
    assert calls == list(dict.fromkeys([capture, decide]))
    assert (report["sha"], report["manifest"]) == (capture, manifests[capture])
    assert report["gate_seconds"] == 1 and report["gate_to_start_seconds"] == 2
    for role, revision, delay in (("capture", capture, 1), ("decide", decide, 2)):
        assert report["releases"][role] == dict(
            sha=revision, manifest=manifests[revision], gate_seconds=verdicts[revision]["wall_ms"] / 1000,
            gate_to_start_seconds=delay)
