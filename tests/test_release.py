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
    unit = (repo / "deploy/systemd/semarb-desk@.service").read_text()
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
    desk = (repo / "deploy/systemd/semarb-desk@.service").read_text().splitlines()
    capture = (repo / "deploy/systemd/semarb-capture.service").read_text().splitlines()
    assert "MemoryMax=45%" in desk and "OOMScoreAdjust=900" in desk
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
    desk = next(cpulist(plane["cpus"]) for plane in cores["planes"] if "semarb-desk@.service" in plane["units"])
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
    unit = (repo / "deploy/systemd/semarb-desk@.service").read_text().splitlines()
    assert f"ExecStart={host['desk']['decide']}/decide live --ring ${{SEMARB_RING}} --tape ${{SEMARB_TAPE}} --report /data/operating/desk-decisions.jsonl $SEMARB_DESK_ZSTAR $SEMARB_DESK_STANDBY" in unit
    for script in (release.START, release.UPGRADE):
        assert "decide_link = Path(desk['decide'])" in script
        assert "os.replace(decide_staged, decide_link)" in script
    assert release.DESK.count("semarb-capture") == 1
    assert "sh('systemctl', 'is-active', 'semarb-capture', check=False)" in release.DESK
    assert "sh('systemctl', 'restart', writer)" in release.DESK
    rollback = release.DESK.split("if refused is not None:")[1]
    assert rollback.index("point(before)") < rollback.index("switch_and_check(before, False)")
    assert "systemctl', 'reload'" not in release.DESK
    assert "str(target / 'handoff.py'), writer, standby, str(tape)" in release.DESK
    assert "old_pid == current_pid" in rollback
    # Each instance is its own process tree: no reload helper adopts a process into it.
    assert "NotifyAccess=all" not in unit and not any(line.startswith("ExecReload=") for line in unit)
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
    for service, binary, dep in (
        ("catalog", "current/catalog", "Wants=semarb-capture.service"),
        ("desk@", "decide/decide", "Requires=semarb-capture.service"),
    ):
        unit = (ROOT / f"deploy/systemd/semarb-{service}.service").read_text().splitlines()
        wait = f"ExecStartPre=/opt/semarb/{binary} wait --ring ${{SEMARB_RING}}"
        assert [line for line in unit if line.startswith("ExecStartPre=")] == [wait]
        assert "TimeoutStartSec=infinity" in unit
        assert dep in unit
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
    # The desk's unit before it became the template semarb-desk@.service, with its drop-ins.
    for place in (prior, units):
        (place / "semarb-desk.service").touch()
    (units / "semarb-desk.service.d").mkdir()
    (units / "semarb-desk.service.d" / "cores.conf").touch()
    calls = []
    namespace = dict(Path=Path, shutil=__import__("shutil"), desk={"current": current}, units=units,
                     release=systemd.parent, sh=lambda *args: calls.append(args))
    for script in (release.START, release.UPGRADE):
        assert script.index(release.RETIRE_UNITS) < script.index("os.replace(staged, current)")
        exec(release.RETIRE_UNITS, namespace)
    assert calls == [("systemctl", "disable", "--now", removed + ".timer"),
                     ("systemctl", "stop", removed + ".service"),
                     ("systemctl", "disable", "--now", "semarb-desk.service")]
    assert {item.name for item in units.iterdir()} == {
        f"{name}.{ext}" for name in ("semarb-checkpoint", "unrelated") for ext in ("timer", "service")
    }


def test_both_activations_replace_running_and_dormant_recorders_with_one_service(tmp_path):
    wants = tmp_path / 'multi-user.target.wants'
    wants.mkdir()
    (wants / 'semarb-recorder@old.service').touch()
    (tmp_path / 'semarb-recorder@.service').touch()
    calls = []

    def sh(*args, **kwargs):
        calls.append(args)
        if args[1] == 'list-units':
            return 'semarb-recorder@live.service loaded active running'
        return ''

    for script in (release.START, release.UPGRADE):
        assert release.START_FOLLOWERS in script
        exec(release.START_FOLLOWERS, dict(units=tmp_path, release=ROOT / 'deploy', sh=sh, restart=None))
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
    day = 86_400_000_000_000

    def judged(at=now):
        verdict, last = health.assess(rows, started, at)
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
    assert health.assess(rows, started, now)[0] == "clock_error"
    rows[-1]["published_ns"] = now
    # Time since the last decision is no verdict: an intact chain stays advancing however long
    # the next decision takes, and a process with no decision of its own yet is starting.
    assert health.assess(rows, started, now + day)[0] == "advancing"
    assert health.assess(rows, now, now)[0] == "starting"
    assert health.assess(rows, now, now + day)[0] == "starting"
    assert health.assess([second, first], started, now)[0] == "discontinuous"
    # A market-only decision and a subsequent clock crossing both have
    # new durable identities at the same underlying ledger frontier.
    rows[-1]["decision"]["cut"] = rows[0]["decision"]["cut"]
    earlier = rows[0]["decision"]["evidence"]["market"]
    later = rows[1]["decision"]["evidence"]["market"]
    earlier.update(begin=0, end=79445)
    later.update(begin=79445, end=85075)
    assert health.assess(rows, started, now)[0] == "advancing"
    later.update(end=79445)
    assert health.assess(rows, started, now)[0] == "advancing"
    later.update(begin=79446)
    assert health.assess(rows, started, now)[0] == "discontinuous"
    later.update(begin=79445, monotonic_ns=earlier["monotonic_ns"])
    assert health.assess(rows, started, now)[0] == "discontinuous"
    rows[-1]["recorded"] = {"Err": "closed"}
    assert health.assess(rows, started, now)[0] == "recording_failed"


HOST = json.loads((ROOT / "deploy/hosts/ashburn.json").read_text())
CURRENT, DECIDE = HOST["desk"]["current"], HOST["desk"]["decide"]
BINARIES = {binary["name"] for binary in HOST["binaries"]}
# A timer's job reads the release each time it runs (the checkpoints read capture's binary), so
# an upgrade restarts only the services that keep running.
CAPTURE_BINARY = {"semarb-capture.service"}


def restarted(current=(), decide=None, edited=None):
    units = {path.name: path.read_bytes() for path in (ROOT / "deploy/systemd").iterdir()}
    installed = dict(units)
    if edited:
        installed[edited] = b"[Unit]\n"
    changed = {CURRENT: set(current), DECIDE: set(current if decide is None else decide)}
    return release.units_to_restart(units, installed, changed, BINARIES)


def test_an_upgrade_restarts_only_the_units_whose_release_inputs_changed():
    assert restarted() == set()
    assert restarted(["decide"]) == {"semarb-desk@.service"}
    assert restarted(["catalog"]) == {"semarb-catalog.service"}
    assert restarted(["capture"]) == CAPTURE_BINARY
    assert restarted(["start_capture.py"]) == {"semarb-capture.service"}
    assert restarted(["recorder.py"]) == {"semarb-recorder.service"}
    # The health check is a timer job: its next run reads the new desk_health.py.
    assert restarted(["desk_health.py"]) == set()
    # A helper the manager runs only on reload or stop is read when it runs.
    assert restarted(["handoff.py"]) == set()
    # Every release binary finds rows/sources beside itself (codec terms.rs).
    assert restarted(["rows/sources/kalshi.json"]) == CAPTURE_BINARY | {
        "semarb-catalog.service", "semarb-order-audit.service", "semarb-desk@.service"}
    assert restarted(edited="semarb-catalog.service") == {"semarb-catalog.service"}
    assert restarted(edited="semarb-checkpoint.timer") == {"semarb-checkpoint.timer"}
    # `release.py desk` already moved decide to this build: the upgrade leaves it running.
    assert restarted(["decide", "catalog"], decide=[]) == {"semarb-catalog.service"}


def test_an_upgrade_restarts_a_changed_catalog_directly_without_shadow_or_cold_gate():
    # No --cold-catalog gate and no competing shadow-catalog replay remain in release tooling.
    src = inspect.getsource(release)
    for gone in ("cold_catalog", "--cold-catalog", "SystemExit(refusal)", "catalog_plan",
                 "semarb-catalog-shadow", "semarb-catalog-cutover", "catalog_cutover"):
        assert gone not in src
    systemd = ROOT / "deploy/systemd"
    for gone in ("semarb-catalog-shadow.service", "semarb-catalog-cutover.path",
                 "semarb-catalog-cutover.service"):
        assert not (systemd / gone).exists()
    assert not (ROOT / "deploy/catalog_cutover.py").exists()
    assert "catalog_cutover.py" not in HOST["files"]
    assert restarted(["catalog", "decide"]) == {"semarb-catalog.service", "semarb-desk@.service"}


def test_catalog_starts_after_capture_and_never_restarts_with_it():
    catalog = (ROOT / "deploy/systemd/semarb-catalog.service").read_text().splitlines()
    assert "Wants=semarb-capture.service" in catalog
    assert "After=semarb-capture.service" in catalog
    for line in catalog:
        key, _, units = line.partition("=")
        if key.strip() in ("Requires", "BindsTo", "PartOf", "Requisite"):
            assert "semarb-capture" not in units, line


def test_a_fresh_tape_restarts_every_follower_and_an_upgrade_only_those_chosen(tmp_path):
    def run(restart):
        calls = []
        exec(release.START_FOLLOWERS, dict(units=tmp_path, release=ROOT / "deploy", restart=restart,
                                           sh=lambda *argv, **k: calls.append(argv) or ""))
        return [call for call in calls if call[1] == "restart"]

    everything = run(None)
    assert len(everything) == 1 and "semarb-catalog" in everything[0] and "semarb-desk@a" in everything[0]
    assert run({"semarb-catalog.service"}) == [("systemctl", "restart", "semarb-catalog")]
    assert run(set()) == []
    assert "restart = None" in release.START and "restart = units_to_restart(" in release.UPGRADE
    assert release.UPGRADE.index("if 'semarb-capture.service' in restart:") < release.UPGRADE.index(
        "sh('systemctl', 'restart', 'semarb-capture')")


def test_capture_starts_after_its_keys_and_never_restarts_with_them():
    capture = (ROOT / "deploy/systemd/semarb-capture.service").read_text().splitlines()
    secrets = (ROOT / "deploy/systemd/semarb-secrets.service").read_text().splitlines()
    # Started at a boot or with capture, ordered first, so the tmpfs file exists before capture reads it.
    assert "Wants=network-online.target semarb-secrets.service" in capture
    assert "After=network-online.target semarb-secrets.service" in capture
    # Requires=, BindsTo= and PartOf= carry a stop or restart of the keys' unit to capture: a refetch
    # (a changed fetch_secrets.py, or by hand) would take the market feeds down with it.
    for line in capture:
        key, _, units = line.partition("=")
        if key.strip() in ("Requires", "BindsTo", "PartOf", "Requisite"):
            assert "semarb-secrets" not in units, line
    assert not any(line.startswith(("PropagatesStopTo=", "PropagatesReloadTo=", "ReloadPropagatedFrom="))
                   for line in secrets)
    assert any("--bindings /run/semarb/secrets.json" in line for line in capture)
    assert "Type=oneshot" in secrets and "Before=semarb-capture.service" in secrets
    assert "ExecStart=/usr/bin/python3 -IS /opt/semarb/current/fetch_secrets.py" in secrets
    assert HOST["files"]["fetch_secrets.py"] == "deploy/fetch_secrets.py"
    assert '"/run/semarb/secrets.json"' in (ROOT / "deploy/fetch_secrets.py").read_text()
    # A changed fetch refreshes the keys; a changed binary does not refetch them.
    assert restarted(["fetch_secrets.py"]) == {"semarb-secrets.service"}
    assert "semarb-secrets.service" not in restarted(["capture", "rows/sources/kalshi.json"])


def test_every_unit_the_host_places_is_one_the_release_ships():
    shipped = {path.name for path in (ROOT / "deploy/systemd").iterdir()}
    placed = {unit for plane in HOST["cores"]["planes"] for unit in plane["units"]}
    external = {"semarb-ibgateway.service", "semarb-ibgateway-display.service"}
    assert placed - external <= shipped, placed - external - shipped


def test_decide_states_its_stage_timings_from_its_own_unit():
    assert "Environment=SEMARB_DESK_PROFILE=1" in (ROOT / "deploy/systemd/semarb-desk@.service").read_text()


def test_catalog_binary_is_isolated_from_desk_and_upgrade_uses_warm_handoff(tmp_path):
    import tomllib
    bins = {b["name"]: b["package"] for b in HOST["binaries"]}
    assert bins["catalog"] == "catalog"
    assert bins["decide"] == "desk"
    catalog_toml = tomllib.loads((ROOT / "rust/catalog/Cargo.toml").read_text())
    deps = set(catalog_toml.get("dependencies", {}).keys())
    assert deps.isdisjoint({"proposer", "latent", "desk"})

    # Positive: when capture stays up and decide is active, upgrade runs warm handoff.py instead
    # of cold-restarting the writer instance.
    handoff_calls = []
    restart_calls = []
    class FakeResult:
        def __init__(self, rc):
            self.returncode = rc
            self.stdout = b""
    class FakeSubprocess:
        PIPE = -1
        STDOUT = -2
        @staticmethod
        def run(argv, **kwargs):
            handoff_calls.append(argv)
            return FakeResult(0)
    def fake_sh(*argv, **kwargs):
        if argv[:2] == ("systemctl", "is-active"):
            return "active\n"
        if argv[:2] == ("systemctl", "restart"):
            restart_calls.append(argv)
        return ""
    ns = dict(
        units=tmp_path,
        release=ROOT / "deploy",
        restart={"semarb-desk@.service", "semarb-catalog.service"},
        root=tmp_path,
        tape=tmp_path / "tape-test",
        sh=fake_sh,
        subprocess=FakeSubprocess,
    )
    exec(release.START_FOLLOWERS, ns)
    assert len(handoff_calls) == 1
    assert handoff_calls[0][2].endswith("handoff.py")
    assert handoff_calls[0][3:5] == ["semarb-desk@a", "semarb-desk@b"]
    assert restart_calls == [("systemctl", "restart", "semarb-catalog")]
    assert "semarb-desk@b" in ns["followers"]

    # Adversarial / fallback: when capture ALSO restarts, decide restarts cold without handoff.py.
    handoff_calls.clear()
    restart_calls.clear()
    ns2 = dict(
        units=tmp_path,
        release=ROOT / "deploy",
        restart={"semarb-capture.service", "semarb-desk@.service"},
        root=tmp_path,
        tape=tmp_path / "tape-test",
        sh=fake_sh,
        subprocess=FakeSubprocess,
    )
    exec(release.START_FOLLOWERS, ns2)
    assert handoff_calls == []
    assert restart_calls == [("systemctl", "restart", "semarb-desk@a")]
