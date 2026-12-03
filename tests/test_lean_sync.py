"""The Python algebra against tables evaluated by Lean from lean/SemArb/Epistemic.lean.

``tests/fixtures/lean_tables.json`` is written by ``lean/tools/export_tables.py``,
which has Lean check the file's finite-algebra section and then evaluate every
operator on every argument tuple.  Regenerate it whenever the Lean file changes;
the hash check below fails until that is done.
"""

from __future__ import annotations

import hashlib
import json
import pathlib

from semarb.core.epistemic import (
    ALL_B3_SUBSETS,
    N4,
    V5,
    and5,
    and_k,
    and_m,
    guard,
    if5,
    if_m,
    kand5,
    lift,
    neg5,
    neg_m,
    op_norm,
    or5,
    or_m,
    override,
    q5,
)

ROOT = pathlib.Path(__file__).resolve().parents[1]
FIXTURE = json.loads((ROOT / "tests" / "fixtures" / "lean_tables.json").read_text())
LEAN = FIXTURE["tables"]

N4S = [N4.uGap, N4.top, N4.bot, N4.kRule]
V5S = [V5.top, V5.bot, V5.U, V5.D, V5.K]
SUBSETS = list(ALL_B3_SUBSETS)  # mask order 0..7, mask = hasT + 2 hasF + 4 hasDisp


def test_fixture_was_generated_from_the_current_lean_file():
    source = (ROOT / FIXTURE["source"]).read_bytes()
    assert hashlib.sha256(source).hexdigest() == FIXTURE["source_sha256"]
    assert [s.mask for s in SUBSETS] == list(range(8))


def test_n4_tables_equal_lean():
    assert [op_norm(x, y).name for x in N4S for y in N4S] == LEAN["op_norm"]
    assert [override(x, y).name for x in N4S for y in N4S] == LEAN["override"]
    assert [guard(True, c).name for c in N4S] == LEAN["guard_true"]
    assert [guard(False, c).name for c in N4S] == LEAN["guard_false"]


def test_v5_tables_equal_lean():
    assert [q5(s).name for s in SUBSETS] == LEAN["q5"]
    assert [neg5(x).name for x in V5S] == LEAN["neg5"]
    assert [and5(x, y).name for x in V5S for y in V5S] == LEAN["and5"]
    assert [or5(x, y).name for x in V5S for y in V5S] == LEAN["or5"]
    assert [kand5(x, y).name for x in V5S for y in V5S] == LEAN["kand5"]
    assert [if5(c, t, e).name for c in V5S for t in V5S for e in V5S] == LEAN["if5"]


def test_collecting_lifts_equal_leans_bitmask_formulas():
    """Python lifts by taking images; Lean writes each lift as a bit formula.  They agree on all 648."""
    assert [str(lift(neg_m, s).mask) for s in SUBSETS] == LEAN["negM"]
    assert [str(lift(and_m, a, b).mask) for a in SUBSETS for b in SUBSETS] == LEAN["andM"]
    assert [str(lift(or_m, a, b).mask) for a in SUBSETS for b in SUBSETS] == LEAN["orM"]
    assert [str(lift(and_k, a, b).mask) for a in SUBSETS for b in SUBSETS] == LEAN["kandM"]
    assert [
        str(lift(if_m, c, t, e).mask) for c in SUBSETS for t in SUBSETS for e in SUBSETS
    ] == LEAN["ifM"]
    assert sum(len(LEAN[k]) for k in ("negM", "andM", "orM", "ifM")) == 648
