"""Mechanical roadmap lock verifier and negative controls.

Enforces two invariants on `docs/ROADMAP.md` against `docs/roadmap.lock.json`:
1. Zero acceptance drift: Tracks B..F (`B1`..`F2`) must keep their exact frozen item IDs,
   order, and verbatim acceptance body SHA-256 digests from commit `2c00f90`.
2. Zero premature check-off: No frozen item (`B1`..`F2`) may be marked `[x]` unless its
   dedicated executable acceptance targets exist and pass (plus structural Cargo feature
   checks where required by the frozen criterion). Zero substring-grep proxies.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import tomllib

REPO_ROOT = Path(__file__).resolve().parent.parent
ROADMAP_PATH = REPO_ROOT / "docs" / "ROADMAP.md"
LOCK_PATH = REPO_ROOT / "docs" / "roadmap.lock.json"

PINNED_LOCK_SHA256 = "4668f64c64a043788a02262d863fa44c262679c938dd8e033d8befe9c8d1e025"

# Frozen executable acceptance suites required before any item in Tracks B..F may be checked `[x]`.
REQUIRED_ACCEPTANCE_TESTS: dict[str, list[tuple[str, str]]] = {
    "B1": [("codec", "acceptance_b1"), ("capture", "acceptance_b1")],
    "B2": [("intake", "acceptance_b2")],
    "B3": [("capture", "acceptance_b3")],
    "C1": [("exact", "acceptance_c1"), ("proposer", "acceptance_c1")],
    "C2": [("proposer", "acceptance_c2_soplex"), ("desk", "acceptance_c2")],
    "C3": [("capture", "acceptance_c3_drill")],
    "D1": [("reading", "acceptance_d1")],
    "D2": [("reading", "acceptance_d2")],
    "D3": [("reading", "acceptance_d3"), ("judge", "acceptance_d3")],
    "D4": [("reading", "acceptance_d4")],
    "E1": [("latent", "acceptance_e1")],
    "E2": [("latent", "acceptance_e2")],
    "E3": [("desk", "acceptance_e3")],
    "F2": [("desk", "acceptance_f2")],
}


def parse_frozen_roadmap_items(roadmap_text: str, marker: str) -> list[dict[str, object]]:
    """Parse every checkbox item under `marker` into `(id, checked, body_sha256)`."""
    if marker not in roadmap_text:
        raise ValueError(f"missing frozen section marker {marker!r}")
    tail = roadmap_text[roadmap_text.index(marker) :]
    lines = tail.splitlines(keepends=True)
    items: list[dict[str, object]] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        is_unchecked = line.startswith("- [ ] **")
        is_checked = line.startswith("- [x] **")
        if is_unchecked or is_checked:
            rest = line[len("- [ ] ") :]
            if not rest.startswith("**") or "." not in rest:
                raise ValueError(f"malformed roadmap item header: {line!r}")
            item_id = rest[2 : rest.index(".")]
            body_lines = [rest]
            i += 1
            while i < len(lines) and not (
                lines[i].startswith("- [ ] **")
                or lines[i].startswith("- [x] **")
                or lines[i].startswith("## ")
                or lines[i] == "---\n"
                or lines[i] == "---"
            ):
                body_lines.append(lines[i])
                i += 1
            body = "".join(body_lines).rstrip("\n") + "\n"
            items.append(
                {
                    "id": item_id,
                    "checked": is_checked,
                    "body_sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(),
                }
            )
        else:
            i += 1
    return items


def check_item_requirements(
    item_id: str,
    root: Path,
    *,
    execute_tests: bool = True,
) -> list[str]:
    """Return unmet executable acceptance requirements for marking `item_id` `[x]`."""
    unmet: list[str] = []

    if item_id == "C2":
        desk_toml = tomllib.loads((root / "rust" / "desk" / "Cargo.toml").read_text())
        deps = desk_toml.get("dependencies", {})
        if "proposer" not in deps:
            unmet.append("rust/desk/Cargo.toml missing `proposer` dependency")
        if "judge" not in deps:
            unmet.append("rust/desk/Cargo.toml missing `judge` dependency")
        reading_dep = deps.get("reading")
        if not isinstance(reading_dep, dict) or reading_dep.get("default-features") is False:
            unmet.append("rust/desk/Cargo.toml disables `reading` default features (encoder off)")

    if item_id == "C3":
        receipt_path = root / "data" / "live_launch_receipt.json"
        if not receipt_path.is_file():
            unmet.append("missing live --word launch receipt (data/live_launch_receipt.json)")

    if item_id == "F1":
        lean_acc = root / "lean" / "SemArb" / "Realization" / "AcceptanceF1.lean"
        if not lean_acc.is_file():
            unmet.append("missing lean/SemArb/Realization/AcceptanceF1.lean refinement suite")
        elif execute_tests:
            proc = subprocess.run(
                ["lake", "env", "lean", str(lean_acc)],
                cwd=root / "lean",
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                unmet.append(f"AcceptanceF1.lean failed to typecheck: {proc.stderr.strip()}")
        return unmet

    targets = REQUIRED_ACCEPTANCE_TESTS.get(item_id, [])
    if not targets:
        unmet.append(f"no acceptance test suite registered for {item_id}")
        return unmet

    cargo = Path.home() / ".cargo" / "bin" / "cargo"
    cargo_cmd = str(cargo) if cargo.exists() else "cargo"
    for crate, test_name in targets:
        test_file = root / "rust" / crate / "tests" / f"{test_name}.rs"
        if not test_file.is_file():
            unmet.append(f"missing executable acceptance test `rust/{crate}/tests/{test_name}.rs`")
            continue
        if execute_tests:
            proc = subprocess.run(
                [
                    cargo_cmd,
                    "test",
                    "--manifest-path",
                    str(root / "rust" / "Cargo.toml"),
                    "--release",
                    "--locked",
                    "--offline",
                    "-p",
                    crate,
                    "--test",
                    test_name,
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                unmet.append(f"acceptance test `{crate}::{test_name}` failed (rc={proc.returncode})")
            elif "0 passed; 0 failed;" in proc.stdout:
                unmet.append(f"acceptance test `{crate}::{test_name}` executed 0 tests")

    return unmet


def verify_roadmap_lock(
    roadmap_text: str,
    lock_bytes: bytes,
    root: Path,
    *,
    execute_tests: bool = True,
) -> list[str]:
    """Verify frozen text digests and executable checkbox gates."""
    violations: list[str] = []
    actual_lock_sha = hashlib.sha256(lock_bytes).hexdigest()
    if actual_lock_sha != PINNED_LOCK_SHA256:
        violations.append(
            f"docs/roadmap.lock.json digest mismatch: expected {PINNED_LOCK_SHA256}, got {actual_lock_sha}"
        )

    lock = json.loads(lock_bytes.decode("utf-8"))
    marker = str(lock["section_marker"])
    expected_items: list[dict[str, str]] = list(lock["items"])

    try:
        actual_items = parse_frozen_roadmap_items(roadmap_text, marker)
    except ValueError as exc:
        return [str(exc)]

    expected_ids = [it["id"] for it in expected_items]
    actual_ids = [str(it["id"]) for it in actual_items]
    if actual_ids != expected_ids:
        violations.append(f"frozen item list/order drifted: expected {expected_ids}, got {actual_ids}")
        return violations

    for exp, act in zip(expected_items, actual_items):
        item_id = exp["id"]
        if act["body_sha256"] != exp["body_sha256"]:
            violations.append(
                f"frozen acceptance criteria modified for {item_id}: "
                f"expected sha256 {exp['body_sha256'][:16]}, got {str(act['body_sha256'])[:16]}"
            )
        if act["checked"]:
            unmet = check_item_requirements(item_id, root, execute_tests=execute_tests)
            for reason in unmet:
                violations.append(f"item {item_id} marked [x] while acceptance unmet: {reason}")

    return violations


def test_roadmap_matches_frozen_lock_and_checkbox_gates() -> None:
    violations = verify_roadmap_lock(
        ROADMAP_PATH.read_text(),
        LOCK_PATH.read_bytes(),
        REPO_ROOT,
        execute_tests=True,
    )
    assert violations == [], "Roadmap lock violated:\n  - " + "\n  - ".join(violations)


def test_negative_control_rejects_narrowing_acceptance_text() -> None:
    tampered = ROADMAP_PATH.read_text().replace(
        "IBKR `$59.00` live",
        "IBKR `$59.00` unestablished",
    )
    violations = verify_roadmap_lock(
        tampered, LOCK_PATH.read_bytes(), REPO_ROOT, execute_tests=False
    )
    assert any("modified for B2" in v for v in violations), f"expected B2 drift refusal, got {violations}"


def test_negative_control_rejects_splitting_track_item() -> None:
    tampered = ROADMAP_PATH.read_text().replace("- [ ] **C3.", "- [ ] **C3a.")
    violations = verify_roadmap_lock(
        tampered, LOCK_PATH.read_bytes(), REPO_ROOT, execute_tests=False
    )
    assert any("list/order drifted" in v for v in violations), f"expected split refusal, got {violations}"


def test_negative_control_rejects_premature_checkoff_on_every_open_item() -> None:
    base = ROADMAP_PATH.read_text()
    lock_bytes = LOCK_PATH.read_bytes()
    lock = json.loads(lock_bytes.decode("utf-8"))
    for it in lock["items"]:
        item_id = it["id"]
        token = f"- [ ] **{item_id}."
        checked_token = f"- [x] **{item_id}."
        assert token in base
        tampered = base.replace(token, checked_token, 1)
        violations = verify_roadmap_lock(tampered, lock_bytes, REPO_ROOT, execute_tests=False)
        assert any(
            f"item {item_id} marked [x] while acceptance unmet" in v for v in violations
        ), f"expected premature checkoff refusal for {item_id}, got {violations}"
