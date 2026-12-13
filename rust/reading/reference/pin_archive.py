"""Export only publisher artifacts known in a specified pre-recording commit.

pin_archive.py REVISION BEFORE_EPOCH_NS REGISTRY NEW_DIRECTORY

Run under the intended repository. The printed pin digest belongs in the
replay inputs; it commits to the manifest, source namespace and commit, not
the current checkout, local mtime, or any later copies of venue terms.
"""
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def git(*args):
    return subprocess.check_output(["git", *args])


def export(revision, before_ns, registry, out):
    if not registry:
        raise ValueError("missing source registry")
    commit = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    # Git timestamps are in seconds, so admit only a completed second.
    through_ns = (int(git("show", "-s", "--format=%ct", commit)) + 1) * 10**9
    if through_ns > before_ns:
        raise ValueError("archive commit does not precede the recording")
    root = f"{commit}:rows/evidence/sources/"
    data = git("show", root + "manifest.json")
    documents = json.loads(data)["documents"]
    out.mkdir(parents=True, exist_ok=False)
    objects = {}
    for d in documents:
        name = d["file"]
        if Path(name).name != name or Path(name).stem != d["sha256"]:
            raise ValueError("not a digest-addressed public object")
        stamp = datetime.datetime.fromisoformat(d["fetched_utc"])
        if stamp.tzinfo is None or stamp.timestamp() * 10**9 >= through_ns:
            raise ValueError("artifact later than its commit")
        if name not in objects:
            body = git("show", root + name)
            if hashlib.sha256(body).hexdigest() != d["sha256"]:
                raise ValueError("unmatched source bytes")
            (out / name).write_bytes(body)
            objects[name] = len(body)
        if d["bytes"] != objects[name]:
            raise ValueError("source length mismatch")
    (out / "manifest.json").write_bytes(data)
    pin = json.dumps(dict(commit=commit, registry=registry, available_ns=through_ns,
                          manifest_sha256=hashlib.sha256(data).hexdigest()),
                     sort_keys=True, separators=(",", ":")).encode()
    (out / "pin.json").write_bytes(pin)
    print(json.dumps(dict(pin=hashlib.sha256(pin).hexdigest(), objects=len(objects),
                          documents=len(documents), bytes=sum(objects.values()))))


if __name__ == "__main__":
    export(sys.argv[1], int(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))
