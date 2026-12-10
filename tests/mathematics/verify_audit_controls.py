#!/usr/bin/env python3
"""Check that the foundation audit rejects deliberately invalid proof dependencies.

Run from a configured Lean project with:
    lake env python3 ../tests/mathematics/verify_audit_controls.py

The temporary declarations are compiled outside the repository and removed on exit.
Each audit must fail through its own rejection condition, not an import or syntax error.
"""

from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shutil
import subprocess


ROOT = Path(__file__).resolve().parents[2]
AUDIT = ROOT / "lean" / "FoundationsAudit.lean"


def main():
    lean = shutil.which("lean")
    if lean is None:
        raise RuntimeError("Run this script inside `lake env` with the pinned Lean toolchain.")
    base = AUDIT.read_text()
    controls = {
        "custom_axiom": (
            "axiom unsupportedOracle : False\n"
            "theorem inheritedOracle : False := unsupportedOracle\n",
            "CUSTOM_AXIOM",
        ),
        "admitted_theorem": ("theorem admittedTheorem : False := by sorry\n", "sorryAx"),
        "admitted_definition": ("def admittedDefinition : False := by sorry\n", "sorryAx"),
        "admitted_opaque": ("opaque admittedOpaque : False := by sorry\n", "sorryAx"),
        "compiler_backed_proof": (
            "import Mathlib.Tactic\n"
            "theorem compiledDecision : (1 : Nat) = 1 := by native_decide\n",
            "native_decide.ax_",
        ),
    }
    results = {}
    with TemporaryDirectory(prefix="semarb-foundation-audit-") as temporary:
        scratch = Path(temporary)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(scratch) + os.pathsep + env.get("LEAN_PATH", "")
        for index, (name, (source, marker)) in enumerate(controls.items()):
            module = f"SemArbAuditNegative{index}"
            fixture = scratch / f"{module}.lean"
            fixture.write_text(source)
            compiled = subprocess.run(
                [lean, f"--root={scratch}", "-o", str(scratch / f"{module}.olean"), str(fixture)],
                env=env, text=True, capture_output=True,
            )
            if compiled.returncode != 0:
                raise AssertionError(f"Control fixture did not compile: {name}\n{compiled.stdout}{compiled.stderr}")
            check = scratch / f"AuditNegative{index}.lean"
            check.write_text(f"import {module}\n" + base)
            tested = subprocess.run([lean, str(check)], env=env, text=True, capture_output=True)
            output = tested.stdout + tested.stderr
            if tested.returncode == 0 or "Mathematical foundation audit failed" not in output or marker not in output:
                raise AssertionError(f"Audit did not reject its intended control: {name}\n{output}")
            results[name] = {"fixture_compiled": True, "audit_exit_code": tested.returncode,
                             "rejection_evidence": marker}

        missing = scratch / "AuditMissingModule.lean"
        needle = '"SemArb.World.FeeAccumulator"'
        if base.count(needle) != 1:
            raise AssertionError("Expected-module control no longer matches the audit declaration.")
        missing.write_text(base.replace(needle, '"SemArb.World.ExpectedButAbsent"'))
        tested = subprocess.run([lean, str(missing)], env=env, text=True, capture_output=True)
        output = tested.stdout + tested.stderr
        if tested.returncode == 0 or "Mathematical foundation audit failed" not in output or \
                "Missing modules: [SemArb.World.ExpectedButAbsent]" not in output:
            raise AssertionError(f"Audit did not reject the missing expected module\n{output}")
        results["missing_expected_module"] = {
            "audit_exit_code": tested.returncode,
            "rejection_evidence": "Missing modules: [SemArb.World.ExpectedButAbsent]",
        }
    print(json.dumps({"status": "pass", "negative_control_count": len(results),
                      "controls_rejected": results}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
