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
