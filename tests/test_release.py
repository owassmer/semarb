"""The release tool's manifest is the one the launcher holds a release to."""
import importlib.util
import inspect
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
    compile(inspect.getsource(release.manifest) + release.ASSEMBLE, "assemble", "exec")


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
    current = "/opt/semarb/current/"
    started = set()
    for unit in sorted((repo / "deploy/systemd").glob("*.service")):
        for line in unit.read_text().splitlines():
            if not line.startswith("ExecStart="):
                continue
            words = line.split("=", 1)[1].split()
            names = [w.removeprefix(current) for w in words if w.startswith(current)]
            assert names, f"{unit.name} starts nothing of the release"
            assert set(names) <= shipped, f"{unit.name} starts {names}, not all in the release"
            if words[0].startswith(current):
                assert words[0].removeprefix(current) in runnable, f"{unit.name} runs {words[0]}, shipped without its bit"
            started.update(names)
    assert {"decide", "order_audit", "start_capture.py", "recorder.py"} <= started


def test_the_desk_follows_the_ring_by_its_path_not_by_captures_bus_argument():
    """capture takes its bus as PATH=BYTES; a follower takes the path. The start script states
    both, and the desk unit reads the path."""
    repo = Path(__file__).resolve().parent.parent
    unit = (repo / "deploy/systemd/semarb-desk.service").read_text()
    assert "--ring ${SEMARB_RING}" in unit and "SEMARB_BUS" not in unit
    assert "'SEMARB_RING': ring," in release.START and "'SEMARB_BUS': bus," in release.START


def test_capture_keeps_its_ops_store_and_a_oneshot_checkpoints_it_at_the_spacing_the_host_states():
    """The host file states how many receipts apart a full checkpoint is and how many apart a
    carried one. Capture keeps the store with carried checkpoints alone (`--ops-carry`), and the
    checkpoint oneshot, run by its timer, builds the full ones at the host's spacing from the
    store. Both are stated in capture's environment by the start script, and an upgrade keeps them."""
    import json

    repo = Path(__file__).resolve().parent.parent
    host = json.loads((repo / "deploy/hosts/ashburn.json").read_text())
    assert host["ops"]["receipts"] > 0 and host["ops"]["states"]
    unit = (repo / "deploy/systemd/semarb-capture.service").read_text()
    oneshot = (repo / "deploy/systemd/semarb-checkpoint.service").read_text().splitlines()
    timer = (repo / "deploy/systemd/semarb-checkpoint.timer").read_text().splitlines()
    assert "--ops ${SEMARB_OPS}" not in unit
    assert "ExecStart=/opt/semarb/current/capture checkpoint ${SEMARB_TAPE} --ops ${SEMARB_OPS}" in oneshot
    assert "Type=oneshot" in oneshot and "OOMScoreAdjust=1000" in oneshot and "MemoryMax=25%" in oneshot
    assert "OnUnitInactiveSec=1min" in timer and "WantedBy=timers.target" in timer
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
    batch = [plane for plane in cores["planes"] if plane.get("batch")]
    assert len(batch) == 1 and "semarb-checkpoint.service" in batch[0]["units"]
    assert "thread_siblings_list" in release.PLACE and "the host file states sibling groups" in release.PLACE
    assert "AllowedCPUs=" in release.PLACE and "'set-property', '--runtime'" in release.PLACE
    assert "Nice=19" in release.PLACE and "IOSchedulingClass=idle" in release.PLACE


def test_a_new_tape_removes_the_former_tapes_ops_store_once_its_capture_is_up():
    """A closed tape never restarts and is archived whole, so its ops store is a cache: the start
    reads the former tape from capture's environment before rewriting it, and removes that tape's
    store once the new tape's capture has stated its first envelope, never the new tape's own."""
    assert "former = Path(former_env['SEMARB_TAPE'])" in release.START
    assert "former_env = {}" in release.START.split("tape.mkdir()")[0]
    removal = release.START.split("former_store = None")[1]
    assert "first is not None and former is not None and former != tape" in removal
    assert "shutil.rmtree(former / 'ops')" in removal


def test_the_desk_waits_for_the_ring_instead_of_failing_on_it():
    """decide follows a ring capture makes only once its fold holds the tape; its unit waits for
    the ring's path to exist, with no start timeout, before decide runs."""
    repo = Path(__file__).resolve().parent.parent
    unit = (repo / "deploy/systemd/semarb-desk.service").read_text()
    assert "ExecStartPre=/bin/sh -c 'while [ ! -e \"$$SEMARB_RING\" ]; do sleep 1; done'" in unit
    assert "TimeoutStartSec=infinity" in unit
