from fractions import Fraction as F
from pathlib import Path

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.s1_cash_projection import S1CashRelation, price_cash_relation
from semarb.growth.s1_seam import SeamContract
from semarb.growth.s1_seam_consumer import credal_state_to_s1_belief_packet


@pytest.fixture
def s1_solver(monkeypatch):
    source = Path(__file__).resolve().parents[2] / "s1-lab" / "src"
    if source.is_dir():
        monkeypatch.syspath_prepend(str(source))
    pytest.importorskip("s1lab.smt_eval")


def test_cash_program_uses_correlated_cash_for_both_sides(s1_solver):
    relation = S1CashRelation({"raw_inputs": [
        {"id": "outcome", "domain": "number", "unit": "1"},
        {"id": "yes", "domain": "number", "unit": "USD", "record": "yes payout", "equals": "outcome"},
        {"id": "no", "domain": "number", "unit": "USD", "record": "no payout", "equals": "1 - outcome"},
    ], "domain_constraints": ["outcome in (0, 1)"]}, {}, ("yes", "no"))
    result = relation.counterexample((F(-1), F(-1)), F(-1), timeout_ms=2000)
    assert result.status == "exhausted"
    result = relation.counterexample((F(-1), F(-1)), F(-9, 10), timeout_ms=2000)
    assert sum(result.witness.cash) == 1

    for books, expected_positions in (
        ((OrderBookLadder(asks=(PriceLevel(F(2, 5), F(2)),)),) * 2, (F(2), F(2))),
        ((OrderBookLadder(bids=(PriceLevel(F(3, 5), F(2)),)),) * 2, (F(-2), F(-2))),
    ):
        bracket = price_cash_relation(relation, books, valuation_seconds=5, total_cash=True)
        assert bracket.lower == bracket.upper == F(2, 5)
        assert bracket.portfolio == expected_positions
        assert {w.cash for w in bracket.witnesses} == {(0, 1), (1, 0)}
        assert bracket.dual.upper_bound == bracket.upper
        partial = price_cash_relation(relation, books, valuation_seconds=5, total_cash=False)
        assert partial.lower == 0 and partial.upper == F(2, 5)


def test_s1_packet_retains_joint_law_and_symbolic_quantities():
    state = {
        "support": [[("winner", "north")], [("winner", "south")]],
        "marginal_constraints": [["winner", [["north", [1, 3]], ["south", [2, 3]]]]],
        "evidence_likelihood": [[[("winner", "north")], [1, 1]], [[("winner", "south")], [1, 2]]],
        "symbolic_constraints": [["recovery", '{"kind":"interval","lo":0,"hi":1}']],
        "pbox_specs": [["credit", '{"kind":"distribution"}']],
    }
    contract = SeamContract("north", VenueKind.PMUS, (F(1), F(0)))
    packet = credal_state_to_s1_belief_packet(packet_id="p", credal_state=state, contracts=(contract,))
    assert packet.credal_state == state
    assert packet.p_s1 is None
    assert not packet.ambiguity.include_p_s1
