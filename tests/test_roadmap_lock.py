"""Mechanical acceptance lock verifier and negative controls.

Enforces two invariants across `docs/ACCEPTANCE.md`, `docs/ROADMAP.md`, and `docs/roadmap.lock.json`:
1. Zero acceptance drift: `docs/ACCEPTANCE.md` must match its full-document SHA-256 and
   every locked section (`HEADER`, `META_LAW`, `FOUNDATION_0A`, `B1`..`F2`) in `docs/roadmap.lock.json`,
   which is itself pinned by `PINNED_LOCK_SHA256`.
2. Zero premature check-off: No item (`B1`..`F2`) in `docs/ROADMAP.md` may be marked `[x]`
   unless its dedicated executable acceptance targets exist and pass (plus structural Cargo
   feature checks where required). Zero substring-grep proxies.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import tomllib

REPO_ROOT = Path(__file__).resolve().parent.parent
ACCEPTANCE_PATH = REPO_ROOT / "docs" / "ACCEPTANCE.md"
ROADMAP_PATH = REPO_ROOT / "docs" / "ROADMAP.md"
LOCK_PATH = REPO_ROOT / "docs" / "roadmap.lock.json"

PINNED_LOCK_SHA256 = "8f1dfc9a03520511dcac508e62acb6e229dce5db2d3b520c01565355b38a5cc6"

TRACK_ITEM_IDS: tuple[str, ...] = (
    "B1",
    "B2",
    "B3",
    "C1",
    "C2",
    "C3",
    "D1",
    "D2",
    "D3",
    "D4",
    "E1",
    "E2",
    "E3",
    "F1",
    "F2",
)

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


def parse_roadmap_checkboxes(roadmap_text: str) -> list[tuple[str, bool]]:
    """Parse every `- [ ] **ID.` / `- [x] **ID.` item under Tracks B..F in `docs/ROADMAP.md`."""
    marker = "## Track B"
    if marker not in roadmap_text:
        raise ValueError(f"missing Track B header {marker!r} in docs/ROADMAP.md")
    tail = roadmap_text[roadmap_text.index(marker) :]
    items: list[tuple[str, bool]] = []
    for line in tail.splitlines():
        is_unchecked = line.startswith("- [ ] **")
        is_checked = line.startswith("- [x] **")
        if is_unchecked or is_checked:
            rest = line[len("- [ ] ") :]
            if not rest.startswith("**") or "." not in rest:
                raise ValueError(f"malformed roadmap item header: {line!r}")
            item_id = rest[2 : rest.index(".")]
            items.append((item_id, is_checked))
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
        desk_toml_path = root / "rust" / "desk" / "Cargo.toml"
        if not desk_toml_path.is_file():
            unmet.append("missing rust/desk/Cargo.toml")
        else:
            desk_toml = tomllib.loads(desk_toml_path.read_text())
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


def verify_acceptance_and_roadmap_lock(
    acceptance_bytes: bytes,
    roadmap_text: str,
    lock_bytes: bytes,
    root: Path,
    *,
    execute_tests: bool = True,
) -> list[str]:
    """Verify frozen `docs/ACCEPTANCE.md` digests and `docs/ROADMAP.md` checkbox gates."""
    violations: list[str] = []
    actual_lock_sha = hashlib.sha256(lock_bytes).hexdigest()
    if actual_lock_sha != PINNED_LOCK_SHA256:
        violations.append(
            f"docs/roadmap.lock.json digest mismatch: expected {PINNED_LOCK_SHA256}, got {actual_lock_sha}"
        )

    lock = json.loads(lock_bytes.decode("utf-8"))
    if lock.get("locked_document") != "docs/ACCEPTANCE.md":
        violations.append(f"unexpected locked_document: {lock.get('locked_document')!r}")

    full_sha = hashlib.sha256(acceptance_bytes).hexdigest()
    if full_sha != lock.get("full_document_sha256"):
        violations.append(
            f"docs/ACCEPTANCE.md full sha256 mismatch: expected {lock.get('full_document_sha256')}, got {full_sha}"
        )

    lines = acceptance_bytes.decode("utf-8").splitlines(keepends=True)
    sections: list[dict[str, str]] = list(lock.get("locked_sections", []))
    starts: list[int] = []
    cursor = 0
    for sec in sections:
        marker = sec["section_marker"]
        found = None
        for idx in range(cursor, len(lines)):
            if lines[idx].startswith(marker):
                found = idx
                break
        if found is None:
            violations.append(
                f"locked section `{sec['id']}` marker {marker!r} missing or out of order in docs/ACCEPTANCE.md"
            )
            return violations
        starts.append(found)
        cursor = found + 1

    for i, sec in enumerate(sections):
        start_idx = starts[i]
        end_idx = starts[i + 1] if i + 1 < len(sections) else len(lines)
        body = "".join(lines[start_idx:end_idx])
        act_sha = hashlib.sha256(body.encode("utf-8")).hexdigest()
        if act_sha != sec["body_sha256"]:
            violations.append(
                f"locked acceptance section modified for {sec['id']}: "
                f"expected sha256 {sec['body_sha256'][:16]}, got {act_sha[:16]}"
            )

    try:
        roadmap_items = parse_roadmap_checkboxes(roadmap_text)
    except ValueError as exc:
        violations.append(str(exc))
        return violations

    actual_ids = tuple(item_id for item_id, _ in roadmap_items)
    if actual_ids != TRACK_ITEM_IDS:
        violations.append(
            f"roadmap item list/order drifted: expected {list(TRACK_ITEM_IDS)}, got {list(actual_ids)}"
        )
        return violations

    for item_id, is_checked in roadmap_items:
        if is_checked:
            unmet = check_item_requirements(item_id, root, execute_tests=execute_tests)
            for reason in unmet:
                violations.append(f"item {item_id} marked [x] while acceptance unmet: {reason}")

    return violations


def test_acceptance_matches_frozen_lock_and_checkbox_gates() -> None:
    violations = verify_acceptance_and_roadmap_lock(
        ACCEPTANCE_PATH.read_bytes(),
        ROADMAP_PATH.read_text(),
        LOCK_PATH.read_bytes(),
        REPO_ROOT,
        execute_tests=True,
    )
    assert violations == [], "Acceptance lock violated:\n  - " + "\n  - ".join(violations)


def test_negative_control_rejects_narrowing_acceptance_text() -> None:
    tampered = ACCEPTANCE_PATH.read_text().replace(
        "Exact conservation from trading inception is the universal real-time standard",
        "Reconciliation from a later opening is acceptable",
    )
    assert tampered != ACCEPTANCE_PATH.read_text()
    violations = verify_acceptance_and_roadmap_lock(
        tampered.encode("utf-8"),
        ROADMAP_PATH.read_text(),
        LOCK_PATH.read_bytes(),
        REPO_ROOT,
        execute_tests=False,
    )
    assert any("modified for B2" in v for v in violations), f"expected B2 drift refusal, got {violations}"


def test_negative_control_rejects_splitting_track_item() -> None:
    tampered = ROADMAP_PATH.read_text().replace("- [ ] **C3.", "- [ ] **C3a.")
    violations = verify_acceptance_and_roadmap_lock(
        ACCEPTANCE_PATH.read_bytes(),
        tampered,
        LOCK_PATH.read_bytes(),
        REPO_ROOT,
        execute_tests=False,
    )
    assert any("list/order drifted" in v for v in violations), f"expected split refusal, got {violations}"


def test_negative_control_rejects_premature_checkoff_on_every_open_item(tmp_path: Path) -> None:
    acc_bytes = ACCEPTANCE_PATH.read_bytes()
    base = ROADMAP_PATH.read_text()
    lock_bytes = LOCK_PATH.read_bytes()
    # 1. Against a clean root lacking executable acceptance tests, EVERY item must be refused.
    for item_id in TRACK_ITEM_IDS:
        tampered = base.replace(f"- [ ] **{item_id}.", f"- [x] **{item_id}.", 1)
        violations = verify_acceptance_and_roadmap_lock(
            acc_bytes, tampered, lock_bytes, tmp_path, execute_tests=False
        )
        assert any(
            f"item {item_id} marked [x] while acceptance unmet" in v for v in violations
        ), f"expected empty-root premature checkoff refusal for {item_id}, got {violations}"
    # 2. Against the live repo, every still-unimplemented item lacking suites must also be refused.
    for item_id in TRACK_ITEM_IDS:
        if item_id == "C1":
            continue
        token = f"- [ ] **{item_id}."
        if token not in base:
            continue
        tampered = base.replace(token, f"- [x] **{item_id}.", 1)
        violations = verify_acceptance_and_roadmap_lock(
            acc_bytes, tampered, lock_bytes, REPO_ROOT, execute_tests=False
        )
        assert any(
            f"item {item_id} marked [x] while acceptance unmet" in v for v in violations
        ), f"expected live-repo premature checkoff refusal for {item_id}, got {violations}"
