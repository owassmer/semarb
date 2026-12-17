"""Move the serving catalog onto the shadow catalog's build once the shadow is live.

semarb-catalog-cutover.path runs this when the shadow states its ready file. Stopping the shadow
writes the Meaning root it built (its stop file: catalog.rs flush_and_join) before it exits. If
the new build can then restore warm (`catalog identity` names a compatible root), the serving
catalog restarts on it and is away only for a warm restore. If it cannot, nothing that serves is
touched: the shadow starts again from its own root and the serving catalog keeps its build.
"""
import json
import os
from pathlib import Path
import subprocess

READY = Path("/data/operating/catalog-next.ready")
SHADOW, SERVING = "semarb-catalog-shadow.service", "semarb-catalog.service"


def systemctl(*argv):
    subprocess.run(["systemctl", *argv], check=True)


def compatible(binary, tape):
    stated = subprocess.run([str(binary), "identity", "--tape", str(tape)], stdout=subprocess.PIPE,
                            check=True).stdout
    return json.loads(stated).get("compatible_root") is not None


def cut_over(systemctl, compatible, ready=READY):
    systemctl("stop", SHADOW)
    ready.unlink(missing_ok=True)
    if compatible():
        systemctl("restart", SERVING)
        return "serving catalog restarted on the shadow's build"
    systemctl("start", SHADOW)
    return "no compatible Meaning root after the shadow stopped: the serving catalog keeps its build"


if __name__ == "__main__":
    tape = Path(os.environ["SEMARB_TAPE"])
    print(cut_over(systemctl, lambda: compatible(Path("/opt/semarb/current/catalog"), tape)), flush=True)
