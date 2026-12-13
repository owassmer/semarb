"""Stream verified payloads in the order expected by zstar pretrain.

Usage: python replay.py ZSTAR COHORTS MODE [ARGS ...]
"""

import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def run(binary, manifest, command):
    with subprocess.Popen([binary, "pretrain", manifest, *command], stdin=subprocess.PIPE) as proc:
        try:
            with Path(manifest).open() as src, proc.stdin as out:
                for line in src:
                    page = json.loads(line)
                    if "totals" in page:
                        continue
                    # The binary decides which role may train and rechecks
                    # lengths and digests independently before decoding.
                    packed = Path(page["path"]).read_bytes()
                    if hashlib.sha256(packed).hexdigest() != page["packed_sha256"]:
                        raise ValueError("compressed page changed")
                    raw = gzip.decompress(packed)
                    if len(raw) != page["bytes"] or hashlib.sha256(raw).hexdigest() != page["sha256"]:
                        raise ValueError("payload changed")
                    out.write(raw)
        except BrokenPipeError:
            if proc.wait() == 0:
                raise ValueError("early end of receipt stream")
        return proc.wait()


if __name__ == "__main__":
    raise SystemExit(run(sys.argv[1], sys.argv[2], sys.argv[3:]))
