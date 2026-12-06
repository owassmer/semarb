from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import Mock

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.s1_cash_projection import S1CashRelation, price_cash_relation
from semarb.growth.s1_record_observations import StructuredRecordSpanBinder
from semarb.growth.s1_seam import SeamContract
from semarb.growth.s1_seam_consumer import credal_state_to_s1_belief_packet
from semarb.growth.s1_workspace_cash import CASH_COMPILER_MODEL, CashWorkspaceClient, WorkspaceCashReader, cash_symbol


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


def test_cash_baskets_share_native_publications_and_reprice_without_model_calls(s1_solver, monkeypatch):
    pytest.importorskip("s1lab.pdf_ingest", exc_type=ImportError)
    from s1lab import rule_program
    from s1lab.closure import ClosureState

    first = ("first venue", "up")
    second = ("second venue", "down")
    formulas = {cash_symbol(first): "outcome", cash_symbol(second): "1 - outcome"}
    requests = []
    revisions = []
    description = "Outcome in the shared official record"

    def compile_cash(client, corpus, facts, question, *, workspace, question_id, compiler_model, **options):
        requested = [symbol for symbol in formulas if symbol in question]
        symbol, = requested
        requests.append((workspace, compiler_model, symbol))
        shared_id = workspace.register_quantity(
            domain="number", dimension="count", unit="1", description=description,
        )["qid"]
        state = ClosureState(corpus, facts, question, store_cids={0})
        program = {
            "quantities": [
                {"id": shared_id, "domain": "number", "dimension": "count", "unit": "1", "record": description},
                {"id": symbol, "domain": "number", "dimension": "currency", "unit": "USD",
                 "equals": formulas[symbol].replace("outcome", shared_id), "chunk_ids": [0]},
                {"id": "answer", "domain": "bool", "unit": "", "equals": f"{symbol} == {symbol}", "chunk_ids": [0]},
            ],
            "constraints": [f"{shared_id} in (0, 1)"], "answer": "answer",
        }
        artifact = rule_program.CompiledArtifact(
            state, rule_program.link_program(program, state), {}, written_program=program,
            last_result={"record": facts, "intervals": {}},
        )
        workspace.register(question_id, artifact)
        return artifact

    def revise_cash(client, artifact, facts, *, workspace, question_id, **opts):
        shared, = workspace.quantities
        revisions.append(question_id)
        revised = replace(artifact, last_result={"record": facts, "intervals": {
            shared: {"kind": "exact", "value": 1, "support": []},
        }})
        workspace.register(question_id, revised)
        return revised, revised.last_result, {}

    monkeypatch.setattr(rule_program, "build_compiled_program", compile_cash)
    monkeypatch.setattr(rule_program, "resolve_referent_and_execute", lambda client, artifact, facts, **opts:
                        (artifact, artifact.last_result, False))
    monkeypatch.setattr(rule_program, "revise_and_execute", revise_cash)
    client = Mock()
    reader = WorkspaceCashReader(client, timeout_ms=2000)
    docs = ({"doc_id": "terms", "text": "The two positions pay in complementary outcomes."},)
    reader.observe(docs, {first: (), second: ()})
    reader.read((first,))
    relation = reader.read((first, second))
    reader.observe(docs, {first: (), second: ()})

    assert reader.read((first, second)) is relation
    assert [row[2] for row in requests] == [cash_symbol(first), cash_symbol(second)]
    assert all((ws, model) == (reader.workspace, CASH_COMPILER_MODEL) for ws, model, _ in requests)
    assert len({pub.publisher_qid for pub in relation.publications}) == 2
    for price, surplus in ((F(2, 5), F(2, 5)), (F(3, 5), F(0))):
        books = (OrderBookLadder(asks=(PriceLevel(price, F(2)),)),) * 2
        result = price_cash_relation(relation.relation, books, valuation_seconds=3, total_cash=True)
        assert result.lower == result.upper == surplus

    reader.observe(docs, {first: ('{"outcome": 1}',)})
    other = reader.read((second,))
    assert other.relation.witness(timeout_ms=1000).witness.cash == (F(0),)
    assert revisions == [reader.coordinate_owners[first]]
    assert len(requests) == 2
    assert client.mock_calls == []


def test_cash_workspace_client_uses_chat_only_for_governing_compilation():
    upstream = Mock()
    upstream.ask_chat_json.return_value.ok = False
    client = CashWorkspaceClient(upstream)
    client.ask_chat_json(CASH_COMPILER_MODEL, "compiler", "source", tag="compile_program_v1")
    with pytest.raises(ValueError, match="typed evidence read"):
        client.ask_chat_json(CASH_COMPILER_MODEL, "record", "document", tag="record_bind_v4")
    with pytest.raises(ValueError, match="typed evidence read"):
        client.ask_chat_json("deepseek_v41_1017", "compiler", "source", tag="compile_program_v1")
    upstream.ask_chat_json.assert_called_once_with(CASH_COMPILER_MODEL, "compiler", "source", tag="compile_program_v1")


def test_standing_source_names_keep_distinct_authorities(s1_solver):
    import json

    from s1lab.client import Result

    upstream = Mock()
    source = {"name": "Settlement value", "quote": "It pays $1.", "kind": "exact", "value": 1}
    result = Result(CASH_COMPILER_MODEL, {"json": {"quantities": [
        {"id": "amount_a", "source": {**source, "chunk_id": 0}},
        {"id": "amount_b", "source": {**source, "chunk_id": 1}},
    ]}})
    upstream.ask_chat_json.return_value = result
    client = CashWorkspaceClient(upstream)
    prompt = json.dumps({"passages": [{"cid": 0, "document": "rule A"}, {"cid": 1, "document": "rule B"}]})
    qualified = client.ask_chat_json(CASH_COMPILER_MODEL, "compiler", prompt, tag="compile_program_v1")
    assert [q["source"]["name"] for q in qualified.answers["json"]["quantities"]] == [
        "rule A Settlement value", "rule B Settlement value",
    ]
    assert result.answers["json"]["quantities"][0]["source"]["name"] == "Settlement value"


def test_structured_record_recovers_an_exact_span_read_with_a_decision(s1_solver):
    import json

    pytest.importorskip("s1lab.pdf_ingest", exc_type=ImportError)
    from s1lab.client import Result
    from s1lab.closure import ClosureConfig

    binder = StructuredRecordSpanBinder(ClosureConfig())
    slot = {"id": "credit", "domain": "number", "dimension": "currency", "unit": "USD",
            "description": "The final credit for the listed position"}
    binder.binder.bind_direct_slots = Mock(return_value=({}, [slot], {
        "verify_calls": 0, "verify_tokens": 0, "verify_usd": 0.0, "verify_latency": 0.0,
        "direct_bound": 0, "direct_unstated": 0,
    }))
    facts = json.dumps({"listing": ["a", "b"], "venue_record": {"final_credit_usd": "0.0000"}}, sort_keys=True)
    client = Mock()

    def decide(requests):
        request, = requests
        assert request.model == "groundhog"
        assert "final_credit_usd" in request.questions["credit"]["criteria"]["field_0"]
        return [Result("groundhog", {"credit": {"probs": {"field_0": 1.0}}})]

    client.ask_many.side_effect = decide
    bound, pending, stats = binder.bind_direct_slots(client, facts, [slot], {"credit": slot})
    assert bound == {"credit": {"kind": "exact", "value": 0, "support": [{"start": 0, "end": len(facts)}]}}
    assert pending == []
    assert stats["direct_bound"] == 1
