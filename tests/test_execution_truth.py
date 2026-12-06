"""Execution truth on recorded exchange data.

The fixtures in `tests/fixtures/exchange_truth/` are raw GET responses from our own accounts, captured
2026-12-05 (the whole Polymarket US activity history, 1,418 entries; Kalshi's fills, orders, settlements
and in-window deposits for the Dec 3 session). Each tie-out compares the ledger with a number the venue
computed itself, and each has a control showing the check fails when a fact is removed.

The two `POST` order responses have never been recorded, because this code has never sent an order. The
tests for them are built from the venues' published schemas and say so.
"""

from __future__ import annotations

from fractions import Fraction as F
import gzip
import json
from pathlib import Path
import random

import pytest

from semarb.dynamic.dated_filtration import VenueKind
from semarb.live import venue_schema as vs
from semarb.live.execution_state import (
    CashEvent,
    ExecutionLedger,
    FeeAssertion,
    Fill,
    OrderLifecycleState,
    OrderObservation,
    SubmissionOutcome,
    UncertainOrderExposure,
    compute_dual_outcome_risk,
    merge_observations,
)

FIX = Path(__file__).parent / "fixtures" / "exchange_truth"
PMUS, KALSHI = VenueKind.PMUS, VenueKind.KALSHI


def _gz(name: str) -> list:
    return json.loads(gzip.decompress((FIX / name).read_bytes()))


def _json(name: str) -> dict:
    return json.loads((FIX / name).read_text())


@pytest.fixture(scope="module")
def pmus_activities() -> list:
    return _gz("pmus_activities.json.gz")


def _ingest_pmus(ledger: ExecutionLedger, activities: list) -> dict[str, int]:
    seen = {"trade": 0, "settlement": 0, "cash": 0, "unrecognized": 0, "duplicate_fill": 0}
    for a in activities:
        d = vs.decode_pmus_activity(a)
        if isinstance(d, vs.PmusTradeActivity):
            seen["trade"] += 1
            seen["duplicate_fill"] += not ledger.ingest_fill(d.fill)
            ledger.record_order_observation(d.order.observation)
        elif isinstance(d, vs.UnrecognizedActivity):
            seen["unrecognized"] += 1
        elif hasattr(d, "yes_value"):
            seen["settlement"] += 1
            ledger.ingest_settlement(d)
        else:
            seen["cash"] += 1
            ledger.ingest_cash_event(d)
    return seen


def _pmus_tie_out(ledger: ExecutionLedger):
    bal = vs.decode_pmus_balance(_json("pmus_account_balances.json"))
    pos = vs.decode_pmus_positions(_json("pmus_portfolio_positions.json"))
    return bal, ledger.tie_out(PMUS, exchange_balance_usd=bal.current_balance_usd, exchange_positions=pos, balance_is_net_of_collateral=False)


# --------------------------------------------------------------------------- #
# Tie-outs against the venues' own balances
# --------------------------------------------------------------------------- #


def test_pmus_whole_account_history_ties_out_to_the_cent(pmus_activities: list) -> None:
    ledger = ExecutionLedger(":memory:")
    seen = _ingest_pmus(ledger, pmus_activities)
    assert seen == {"trade": 1258, "settlement": 154, "cash": 6, "unrecognized": 0, "duplicate_fill": 0}
    bal, tie = _pmus_tie_out(ledger)
    assert bal.current_balance_usd == F("155.4499")
    assert tie.derived_balance_usd == F("155.4499")
    assert tie.ok and tie.cash_diff_usd == 0 and tie.position_diffs == ()
    view = ledger.cash(PMUS)
    assert view.fees_usd == F("31.17") and view.fills_with_unknown_fee == 0
    assert view.short_collateral_usd == 0 == bal.margin_requirement_usd
    # The account's cash in: three credited deposits, the fee rebate and the referral bonus.
    assert view.cash_events_usd == F(10) + F(65) + F(10) + F("21.5") + F(25)


def test_pmus_tie_out_fails_when_one_fact_is_missing(pmus_activities: list) -> None:
    """Control: the tie-out is not vacuous. Removing one trade breaks it by that trade's cash."""
    trades = [i for i, a in enumerate(pmus_activities) if a["type"] == "ACTIVITY_TYPE_TRADE"]
    drop = trades[len(trades) // 2]
    dropped = vs.decode_pmus_activity(pmus_activities[drop])
    assert isinstance(dropped, vs.PmusTradeActivity)
    ledger = ExecutionLedger(":memory:")
    _ingest_pmus(ledger, pmus_activities[:drop] + pmus_activities[drop + 1 :])
    _, tie = _pmus_tie_out(ledger)
    f = dropped.fill
    assert not tie.ok
    settled = ledger.settlements(PMUS).get(f.instrument_id, F(0))
    assert tie.cash_diff_usd == -(-f.yes_qty * f.yes_price - f.fee_usd + f.yes_qty * settled)


def test_kalshi_session_ties_out_to_the_cent() -> None:
    """Dec 3 session: the balance read before the first order was $100.31, and $5 arrived by USDC."""
    ledger = ExecutionLedger(":memory:")
    for f in _gz("kalshi_fills.json.gz"):
        assert ledger.ingest_fill(vs.decode_kalshi_fill(f))
    for s in _gz("kalshi_settlements.json.gz"):
        ledger.ingest_settlement(vs.decode_kalshi_settlement(s))
    for d in _json("kalshi_deposits_in_window.json")["deposits"]:
        ledger.ingest_cash_event(vs.decode_kalshi_deposit(d))
    bal = vs.decode_kalshi_balance(_json("kalshi_balance.json"))
    assert bal.balance_usd == F("22.6911") and bal.by_exchange_index == {0: F(0), 1: F(0), 2: F("22.6911"), 3: F(0)}
    tie = ledger.tie_out(
        KALSHI, exchange_balance_usd=bal.balance_usd, exchange_positions={}, balance_is_net_of_collateral=True, opening_balance_usd=F("100.31")
    )
    assert tie.ok and tie.derived_balance_usd == F("22.6911")
    view = ledger.cash(KALSHI)
    assert (view.cash_events_usd, view.fees_usd) == (F(5), F("13.5917"))
    # Kalshi's own settlement records state the same per-market quantities the fills fold to.
    net = ledger.net_positions(KALSHI, include_settled=True)
    for s in _gz("kalshi_settlements.json.gz"):
        assert net[s["ticker"]] == F(s["yes_count_fp"]) - F(s["no_count_fp"])


def test_ledger_is_invariant_to_arrival_order_and_repeats(pmus_activities: list) -> None:
    """Observations form a grow-only set: shuffling and repeating them changes nothing."""
    base = ExecutionLedger(":memory:")
    _ingest_pmus(base, pmus_activities)
    want = (base.cash(PMUS), base.net_positions(PMUS, include_settled=True))
    rng = random.Random(20261205)
    for _ in range(2):
        stream = pmus_activities + rng.sample(pmus_activities, 300)
        rng.shuffle(stream)
        other = ExecutionLedger(":memory:")
        seen = _ingest_pmus(other, stream)
        assert seen["duplicate_fill"] > 0
        assert (other.cash(PMUS), other.net_positions(PMUS, include_settled=True)) == want


def test_old_journal_zero_fill_is_six_contracts_in_the_venue_record(pmus_activities: list) -> None:
    """`data/order_events.jsonl` logged order E3RJWNQ055P4 as submitted with nothing filled."""
    ledger = ExecutionLedger(":memory:")
    _ingest_pmus(ledger, pmus_activities)
    fills = [f for f in ledger.fills(PMUS) if f.order_id == "E3RJWNQ055P4"]
    assert sorted(f.yes_qty for f in fills) == [F(2), F(4)]
    assert {f.yes_price for f in fills} == {F("0.78")} and all(f.is_taker for f in fills)
    assert sum(f.fee_usd for f in fills) == F("0.07")
    k = ledger.order_knowledge(PMUS, "E3RJWNQ055P4")
    assert k.fill_interval == (F(6), F(6)) and k.state is OrderLifecycleState.FILLED


# --------------------------------------------------------------------------- #
# Decoders on recorded messages
# --------------------------------------------------------------------------- #


def test_pmus_fee_is_read_from_the_field_the_venue_sends(pmus_activities: list) -> None:
    decoded = [vs.decode_pmus_activity(a) for a in pmus_activities if a["type"] == "ACTIVITY_TYPE_TRADE"]
    takers = [d.fill for d in decoded if d.fill.is_taker]
    makers = [d.fill for d in decoded if d.fill.is_taker is False]
    assert takers and makers
    assert all(f.fee_usd is not None for f in takers + makers)
    assert sum(f.fee_usd for f in takers) > 0 and sum(f.fee_usd for f in makers) == 0
    assert any(d.exec_type == "EXECUTION_TYPE_PARTIAL_FILL" and d.order.observation.leaves_qty > 0 for d in decoded)
    assert any(f.yes_qty.denominator != 1 for f in takers + makers)  # fractional contracts occur


def test_pmus_short_side_orders_carry_the_yes_book_sign(pmus_activities: list) -> None:
    """`side` is the YES book side whatever the customer intent: buying NO is ORDER_SIDE_SELL."""
    for a in pmus_activities:
        if a["type"] != "ACTIVITY_TYPE_TRADE":
            continue
        tr = a["trade"]
        raw = (tr["aggressorExecution"] if tr["isAggressor"] else tr["passiveExecution"])["order"]
        d = vs.decode_pmus_activity(a)
        expect = {"ORDER_INTENT_BUY_LONG": 1, "ORDER_INTENT_SELL_SHORT": 1, "ORDER_INTENT_SELL_LONG": -1, "ORDER_INTENT_BUY_SHORT": -1}[raw["intent"]]
        assert (d.fill.yes_qty > 0) == (expect > 0)


def test_pmus_order_lookup_found_and_not_found() -> None:
    found = vs.decode_pmus_get_order_response(200, _json("pmus_order_found.json"))
    assert found is not None
    o = found.observation
    assert (o.state, o.cum_qty, o.leaves_qty, o.avg_px, o.fee_total_usd) == (OrderLifecycleState.FILLED, F(3), F(0), F("0.85"), F("0.03"))
    assert found.side_sign == -1
    # "Order not found" is a statement that the venue has no such order for us. It is not a fill count.
    assert vs.decode_pmus_get_order_response(200, _json("pmus_order_not_found.json")) is None
    with pytest.raises(vs.LookupUnavailable):
        vs.decode_pmus_get_order_response(503, {})


def test_kalshi_orders_decode_and_status_never_stands_in_for_quantity() -> None:
    orders = _gz("kalshi_orders.json.gz")
    assert len(orders) == 568 and not any(k in o for o in orders for k in ("fill_count", "remaining_count", "taker_fees"))
    states: dict[OrderLifecycleState, int] = {}
    for o in orders:
        obs, _ = vs.decode_kalshi_order(o)
        states[obs.state] = states.get(obs.state, 0) + 1
        assert obs.cum_qty + obs.leaves_qty <= obs.requested_qty
    assert states == {OrderLifecycleState.FILLED: 168, OrderLifecycleState.CANCELED: 400}
    obs, sign = vs.decode_kalshi_order(_json("kalshi_order_canceled_partial.json")["order"])
    assert (obs.state, obs.requested_qty, obs.cum_qty, obs.leaves_qty) == (OrderLifecycleState.CANCELED, F(11), F("10.37"), F(0))
    assert sign == 1 and obs.avg_px == F("0.52") and obs.fee_total_usd == 0


def test_kalshi_fills_agree_with_their_orders() -> None:
    ledger = ExecutionLedger(":memory:")
    for f in _gz("kalshi_fills.json.gz"):
        ledger.ingest_fill(vs.decode_kalshi_fill(f))
    for o in _gz("kalshi_orders.json.gz"):
        ledger.record_order_observation(vs.decode_kalshi_order(o)[0])
    assert ledger.tie_out(KALSHI, exchange_balance_usd=F(0), exchange_positions={}, balance_is_net_of_collateral=True).unbacked_fill_orders == ()
    k = ledger.order_knowledge(KALSHI, _json("kalshi_order_canceled_partial.json")["order"]["order_id"])
    assert k.fill_interval == (F("10.37"), F("10.37")) and k.filled_by_trades == F("10.37")


# --------------------------------------------------------------------------- #
# What an order response establishes (built from the published schemas; never recorded)
# --------------------------------------------------------------------------- #


def _v2_order(state: str, cum: str, leaves: str, **extra: object) -> dict:
    return {
        "id": "ORD1",
        "marketSlug": "mkt",
        "side": "BID",
        "type": "ORDER_TYPE_LIMIT",
        "price": {"value": "0.40", "currency": "USD"},
        "quantity": "10",
        "cumQuantity": cum,
        "leavesQuantity": leaves,
        "state": state,
        "avgPx": {"value": "0.0000" if cum == "0" else "0.39", "currency": "USD"},
        "commissionNotionalTotalCollected": {"value": "0.02" if cum != "0" else "0", "currency": "USD"},
        **extra,
    }


def _v2_fill(order: dict, shares: str, trade_id: str, kind: str = "EXECUTION_TYPE_PARTIAL_FILL") -> dict:
    return {
        "id": "X" + trade_id,
        "order": order,
        "lastShares": shares,
        "lastPx": {"value": "0.39", "currency": "USD"},
        "type": kind,
        "tradeId": trade_id,
        "aggressor": True,
        "commissionNotionalCollected": {"value": "0.01", "currency": "USD"},
    }


def _post(status: int, body: object):
    return vs.decode_pmus_create_order_response(status, body, requested_qty=F(10), instrument_id="mkt")


def test_executor_submit_decodes_recorded_pmus_executions(pmus_activities: list, tmp_path: Path) -> None:
    """The POST envelope is simulated. Both executions are from the account's activity history."""
    from unittest.mock import Mock

    import httpx

    from semarb.growth.coverable_policy import ConcreteOrderLeg
    from semarb.live.auth import CredentialBundle, ExecutionMode, PolymarketUSSigner
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    order_id = "E3RJWNQ055P4"
    executions = []
    for activity in pmus_activities:
        trade = activity.get("trade")
        if trade:
            execution = trade["aggressorExecution" if trade["isAggressor"] else "passiveExecution"]
            if execution["order"]["id"] == order_id:
                executions.append(execution)
    instrument = executions[0]["order"]["marketSlug"]
    leg = ConcreteOrderLeg(PMUS, instrument, "buy_yes", F(6), F("0.78"), post_only=False)
    signer = Mock(spec=PolymarketUSSigner)
    signer.sign_headers.return_value = {}

    opening = vs.decode_pmus_balance(_json("pmus_account_balances.json")).current_balance_usd
    initial = ExecutionLedger(tmp_path / "execution.sqlite")
    initial.ingest_cash_event(CashEvent(PMUS, "test-opening", "deposit", opening, "completed", (opening, opening), None))
    initial.close()

    def respond(request: httpx.Request) -> httpx.Response:
        if request.method == "GET":
            return httpx.Response(200, json={
                "/v1/account/balances": _json("pmus_account_balances.json"),
                "/v1/portfolio/positions": _json("pmus_portfolio_positions.json"),
                "/v2/orders/open": {"orders": []},
            }[request.url.path])
        assert (request.method, request.url.path) == ("POST", "/v2/orders")
        other = ExecutionLedger(tmp_path / "execution.sqlite")
        try:
            pending = other.outstanding_exposures(PMUS)
            assert len(pending) == 1 and pending[0].knowledge.fill_interval == (0, 6)
            key, wire, policy = other.conn.execute(
                "SELECT client_key, request_json, policy FROM orders JOIN decisions USING(decision_id)"
            ).fetchone()
            assert key == request.headers["Idempotency-Key"] and json.loads(wire) == json.loads(request.content)
            assert policy == "recorded-eth"
        finally:
            other.close()
        return httpx.Response(200, json={"id": order_id, "executions": executions})

    with httpx.Client(transport=httpx.MockTransport(respond)) as client:
        engine = UniversalExecutionEngine(
            creds=CredentialBundle(pmus=signer), execution_mode=ExecutionMode.LIVE_ARMED,
            arm_token=LIVE_ARM_TOKEN, http_client=client, ledger_path=tmp_path / "execution.sqlite",
        )
        _, submission = engine._submit_pmus_v2_order(leg, time_in_force="ioc", dry_run=False, policy_id="recorded-eth")
    assert submission.order_id == order_id and submission.confirmed_filled_qty == 6
    assert submission.avg_fill_price == F("0.78") and submission.fee_usd == F("0.07")
    assert {f.trade_id for f in submission.fills} == {e["tradeId"] for e in executions}
    engine.close()
    reopened = ExecutionLedger(tmp_path / "execution.sqlite")
    try:
        assert reopened.outstanding_exposures(PMUS) == ()
        assert reopened.net_positions(PMUS) == {instrument: F(6)}
        assert reopened.cash(PMUS).cash_excl_collateral_usd == opening - F("4.75")
    finally:
        reopened.close()


@pytest.mark.parametrize("case", ["shared-cash", "shared-inventory", "same-authorization", "losing-read"])
def test_concurrent_admission_rechecks_the_shared_ledger_before_transport(tmp_path, case):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Barrier, Event
    from unittest.mock import Mock

    import httpx
    from semarb.growth.coverable_policy import ConcreteOrderLeg
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    path = tmp_path / "concurrent.sqlite"
    ledger = ExecutionLedger(path)
    balance = _json("pmus_account_balances.json")
    amount = vs.decode_pmus_balance(balance).buying_power_usd
    pos = _json("pmus_portfolio_positions.json")
    closing = case == "shared-inventory"
    same_decision = case in ("same-authorization", "losing-read")
    qty = F(6) if closing else (F(20) if same_decision else F(200))
    if closing:
        pos["positions"] = {"eth": {"netPositionDecimal": "10"}}
        ledger.ingest_fill(Fill(PMUS, "opening-order", "opening-trade", "eth", F(10), F("0.5"), frozenset({FeeAssertion(F(0))}), False, 1))
    opening = amount + (5 if closing else 0)
    ledger.ingest_cash_event(CashEvent(PMUS, "opening", "deposit", opening, "completed", (opening, opening), 1))
    ledger.close()
    same_read = Barrier(2)
    dispatched = Event()
    sent = []

    def submit(worker, quantity, simultaneous, *, is_exit=closing):
        def reply(request):
            if request.method == "POST":
                sent.append(worker)
                dispatched.set()
                return httpx.Response(200, json={"id": f"venue-{worker}", "pending": True})
            if request.url.path == "/v1/account/balances" and simultaneous:
                same_read.wait(timeout=10)
                if case == "losing-read" and worker == 1:
                    assert dispatched.wait(timeout=10)
                    raise httpx.ReadTimeout("snapshot lost while the other worker dispatched")
            return httpx.Response(200, json={
                "/v1/account/balances": balance, "/v1/portfolio/positions": pos, "/v2/orders/open": {"orders": []},
            }[request.url.path])

        signer = Mock()
        signer.sign_headers.return_value = {}
        with httpx.Client(transport=httpx.MockTransport(reply)) as client:
            eng = UniversalExecutionEngine(creds=CredentialBundle(pmus=signer), ledger_path=path, http_client=client,
                                          execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
            try:
                leg = ConcreteOrderLeg(PMUS, "eth", "sell_yes" if closing else "buy_yes", quantity, F("0.5"), True)
                return eng._submit_pmus_v2_order(leg, dry_run=False, time_in_force="gtc", closing=is_exit,
                                                 policy_id="shared" if same_decision and simultaneous else f"worker-{worker}")[1]
            finally:
                eng.close()

    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = [pool.submit(submit, i, qty, True) for i in range(2)]
        results = [f.result() for f in futures]
    assert len(sent) == 1
    if same_decision:
        assert results[0].instruction_id == results[1].instruction_id and results[0].instruction_id is not None
        assert sum(r.recovered for r in results) == 1
    else:
        assert {r.outcome for r in results} == {SubmissionOutcome.NOT_SENT, SubmissionOutcome.ACCEPTED}
    if closing:
        assert submit(3, F(5), False, is_exit=False).outcome is SubmissionOutcome.NOT_SENT
    # New process, same account snapshot. Remaining buying power or free inventory can still be used.
    assert submit(2, F(4), False).outcome is SubmissionOutcome.ACCEPTED and len(sent) == 2
    ledger = ExecutionLedger(path)
    try:
        assert len(ledger.outstanding_exposures(PMUS)) == 2
        assert ledger.conn.execute("SELECT count(*) FROM decisions").fetchone() == (2,)
    finally:
        ledger.close()


def test_funded_policy_carries_lost_response_into_next_sizing_budget(tmp_path, pmus_activities):
    from unittest.mock import Mock
    import httpx
    from semarb.growth.coverable_policy import CalibrationKind, ConcreteOrderLeg, FundedPolicy, PartialFillContingency
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    responses = {
        "/v1/account/balances": _json("pmus_account_balances.json"),
        "/v1/portfolio/positions": _json("pmus_portfolio_positions.json"),
        "/v2/orders/open": {"orders": []},
    }
    writes = []
    def reply(request):
        if request.method == "POST":
            writes.append(request.url.path)
            raise httpx.ReadTimeout("ambiguous send")
        if request.url.path == "/v1/portfolio/activities":
            start = int(request.url.params.get("cursor", "0"))
            end = start + 100
            return httpx.Response(200, json={"activities": pmus_activities[start:end],
                "nextCursor": str(end) if end < len(pmus_activities) else "", "eof": end >= len(pmus_activities)})
        return httpx.Response(200, json=responses[request.url.path])

    signer = Mock()
    signer.sign_headers.return_value = {}
    policy = FundedPolicy.from_scenario_payoffs(
        policy_id="recorded-balance-test", strategy_family="structural", category="test",
        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED, existing_lots=(),
        order_legs=(ConcreteOrderLeg(PMUS, "test-instrument", "buy_yes", F(20), F("0.5"), True,
                                    buying_power_usd=F(10)),),
        partial_fill_plan=PartialFillContingency("single_leg_atomic", 0, ""), scenario_net_pnls_usd=(2,),
        reference_law=(1,), initial_wealth_usd=155.4499,
    )
    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        kwargs = dict(creds=CredentialBundle(pmus=signer), http_client=client, execution_mode=ExecutionMode.LIVE_ARMED,
                      ledger_path=tmp_path / "execution.sqlite", arm_token=LIVE_ARM_TOKEN)
        eng = UniversalExecutionEngine(**kwargs)
        try:
            assert eng.pmus_sizing_budget() == F("155.4499")
            receipt = eng.execute_subbasket_or_structural_policy(policy, dry_run=False)
            assert receipt.status == "awaiting_order_evidence" and receipt.accepted is None
            assert receipt.pending_instruction_id and receipt.realized_or_simulated_pnl_usd is None
            assert eng.scoreboard.completed_trades_count == 0
        finally:
            eng.close()
        restarted = UniversalExecutionEngine(**kwargs)
        try:
            assert restarted.pmus_sizing_budget() == F("145.4499")
            assert restarted.execution_ledger.instruction_knowledge(receipt.pending_instruction_id).fill_interval == (0, 20)
            replayed = restarted.execute_subbasket_or_structural_policy(policy, dry_run=False)
            assert replayed.pending_instruction_id == receipt.pending_instruction_id
            changed = restarted.execute_subbasket_or_structural_policy(
                policy, dry_run=False, max_unwind_slippage_usd_per_contract=0.25,
            )
            assert changed.status == "funding_declined" and "different terms" in changed.block_reason
            restarted.free_bp_by_venue[PMUS] = 0.0
            blocked = restarted.execute_subbasket_or_structural_policy(policy, dry_run=False)
            assert blocked.pending_instruction_id == receipt.pending_instruction_id
            assert blocked.submitted_payloads == receipt.submitted_payloads
            assert blocked.realized_or_simulated_pnl_usd is None and "insufficient_buying_power" in blocked.block_reason
            assert writes == ["/v2/orders"]
        finally:
            restarted.close()


@pytest.mark.parametrize("failure", [None, "first-post", "second-funding-read"])
def test_policy_reserves_all_legs_before_first_send_and_replays_by_authorization(tmp_path, failure):
    from dataclasses import replace
    from unittest.mock import Mock
    import httpx
    from semarb.growth.coverable_policy import CalibrationKind, ConcreteOrderLeg, FundedPolicy, PartialFillContingency
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    path = tmp_path / "basket.sqlite"
    ledger = ExecutionLedger(path)
    cash = vs.decode_pmus_balance(_json("pmus_account_balances.json")).current_balance_usd
    ledger.ingest_cash_event(CashEvent(PMUS, "opening", "deposit", cash, "completed", (cash, cash), 1))
    ledger.close()
    legs = tuple(ConcreteOrderLeg(PMUS, name, "buy_yes", F(qty), F("0.5"), True)
                 for name, qty in [("first", 4), ("second", 6)])
    policy = FundedPolicy.from_scenario_payoffs(
        policy_id="two-makers", strategy_family="passive", category="test",
        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED, existing_lots=(), order_legs=legs,
        partial_fill_plan=PartialFillContingency("hold_covered_residual", 0, ""), scenario_net_pnls_usd=(1,),
        reference_law=(1,), initial_wealth_usd=155.4499,
    )
    sent = []
    failed_reads = []

    def reply(request):
        if request.method == "GET":
            if failure == "second-funding-read" and sent.count("first") > len(failed_reads):
                failed_reads.append(request.url.path)
                raise httpx.ReadTimeout("account snapshot unavailable")
            return httpx.Response(200, json={
                "/v1/account/balances": _json("pmus_account_balances.json"),
                "/v1/portfolio/positions": _json("pmus_portfolio_positions.json"),
                "/v2/orders/open": {"orders": []},
            }[request.url.path])
        wire = json.loads(request.content)
        if not sent:
            inspector = ExecutionLedger(path)
            try:
                rows = inspector.conn.execute(
                    "SELECT decision_id,instruction_id,dispatch_started,request_json FROM orders ORDER BY instruction_slot"
                ).fetchall()
                assert len(rows) == 2 and rows[0][0] == rows[1][0]
                assert [r[2] for r in rows] == [1, 0] and json.loads(rows[1][3])["marketSlug"] == "second"
                assert inspector.instruction_knowledge(rows[1][1]).fill_interval == (0, 0)
                assert {e.instrument_id:e.knowledge.fill_interval for e in inspector.outstanding_exposures(PMUS)} == {
                    "first": (0, 4), "second": (0, 6),
                }
            finally:
                inspector.close()
        sent.append(wire["marketSlug"])
        if failure == "first-post":
            raise httpx.ReadTimeout("ambiguous")
        oid = f"order-{len(sent)}"
        order = _v2_order("ORDER_STATE_NEW", "0", wire["quantity"], id=oid, marketSlug=wire["marketSlug"],
                          quantity=wire["quantity"])
        return httpx.Response(200, json={"id": oid, "executions": [{"order": order, "type": "EXECUTION_TYPE_NEW"}]})

    signer = Mock()
    signer.sign_headers.return_value = {}
    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        kwargs = dict(creds=CredentialBundle(pmus=signer), http_client=client, ledger_path=path,
                      execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
        def execute(pol, key):
            engine = UniversalExecutionEngine(**kwargs)
            try:
                return engine.execute_passive_shared_bp_policy(pol, dry_run=False, authorization_id=key)
            finally:
                engine.close()

        # Two individually affordable $90 orders cannot be committed together.
        too_large = replace(policy, order_legs=tuple(replace(l, quantity=F(180)) for l in legs))
        assert execute(too_large, "large").status == "funding_declined" and not sent
        original = execute(policy, "decision-one")
        expected = ["first"] if failure else ["first", "second"]
        assert sent == expected
        if failure == "second-funding-read":
            assert original.status == "funding_declined" and original.order_ids == ("order-1",)
        recovered = execute(policy, "decision-one")
        assert sent == expected and recovered.order_ids == original.order_ids
        assert "different terms" in execute(too_large, "decision-one").block_reason
        reader = ExecutionLedger(path)
        try:
            assert reader.conn.execute("SELECT count(*) FROM decisions").fetchone()[0] == 1
            assert {e.instrument_id for e in reader.outstanding_exposures(PMUS)} == set(expected)
        finally:
            reader.close()
        execute(policy, "decision-two")
        assert sent == expected * 2


def test_order_schema_migration_preserves_preexisting_acknowledged_instructions(tmp_path):
    import sqlite3

    path = tmp_path / "execution.sqlite"
    db = sqlite3.connect(path)
    db.executescript("""
        CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT NOT NULL);
        INSERT INTO meta VALUES ('schema_version', '1');
        CREATE TABLE orders (
            venue TEXT, order_id TEXT NOT NULL, client_key TEXT, instrument_id TEXT, side TEXT,
            limit_price TEXT, requested_qty TEXT, time_in_force TEXT, post_only INTEGER, book TEXT,
            submitted_recv_ts_ms INTEGER, decision_id INTEGER, PRIMARY KEY (venue, order_id)
        );
        INSERT INTO orders VALUES ('pmus', 'first', NULL, 'eth', 'buy_yes', '39/50', '6', 'ioc', 0, 'exchange', 1, NULL);
        INSERT INTO orders VALUES ('pmus', 'second', 'key', 'eth', 'sell_yes', '4/5', '1/2', 'gtc', 1, 'exchange', 2, 17);
    """)
    db.close()
    for _ in range(2):
        ledger = ExecutionLedger(path)
        try:
            assert ledger.order_ids(PMUS) == ["first", "second"]
            assert ledger.order_knowledge(PMUS, "second").fill_interval == (0, F("1/2"))
            assert ledger.conn.execute(
                "SELECT decision_id, client_key, submitted_recv_ts_ms FROM orders WHERE order_id='second'"
            ).fetchone() == (17, "key", 2)
        finally:
            ledger.close()


def test_recovery_reopens_raw_ack_and_finds_recorded_trades_across_pages(tmp_path, pmus_activities, monkeypatch):
    from unittest.mock import Mock

    import httpx
    from semarb.growth.coverable_policy import CalibrationKind, ConcreteOrderLeg, FundedPolicy, PartialFillContingency
    from semarb.live.auth import CredentialBundle, ExecutionMode, PolymarketUSSigner
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    oid = "E3RJWNQ055P4"
    records = [a for a in pmus_activities if a.get("trade", {}).get("id") in {"E3RJWNQGH688", "E3RJWNQGH68B"}]
    assert len(records) == 2
    instrument = vs.decode_pmus_activity(records[0]).fill.instrument_id
    db = tmp_path / "execution.sqlite"
    opening = vs.decode_pmus_balance(_json("pmus_account_balances.json")).current_balance_usd
    policy = FundedPolicy.from_scenario_payoffs(
        policy_id="recorded-eth", strategy_family="structural", category="test",
        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED, existing_lots=(),
        order_legs=(ConcreteOrderLeg(PMUS, instrument, "buy_yes", F(6), F("0.78"), False, buying_power_usd=F(5)),),
        partial_fill_plan=PartialFillContingency("single_leg_atomic", 0, ""), scenario_net_pnls_usd=(1,),
        reference_law=(1,), initial_wealth_usd=float(opening),
    )
    signer = Mock(spec=PolymarketUSSigner)
    signer.sign_headers.return_value = {}
    kwargs = dict(creds=CredentialBundle(pmus=signer), ledger_path=db, execution_mode=ExecutionMode.LIVE_ARMED,
                  arm_token=LIVE_ARM_TOKEN)

    def crash_before_decode(*args):
        raise RuntimeError("simulated process exit after raw response commit")

    def original_transport(request):
        if request.method == "POST":
            return httpx.Response(200, json={"id": oid, "pending": True})
        return httpx.Response(200, json={
            "/v1/account/balances": _json("pmus_account_balances.json"),
            "/v1/portfolio/positions": _json("pmus_portfolio_positions.json"),
            "/v2/orders/open": {"orders": []},
        }[request.url.path])

    with httpx.Client(transport=httpx.MockTransport(original_transport)) as client:
        engine = UniversalExecutionEngine(http_client=client, **kwargs)
        try:
            ledger = engine.execution_ledger
            ledger.ingest_cash_event(CashEvent(PMUS, "opening", "deposit", opening, "completed", (opening, opening), 1))
            monkeypatch.setattr(ledger, "record_submission_result", crash_before_decode)
            with pytest.raises(RuntimeError, match="simulated process exit"):
                engine.execute_subbasket_or_structural_policy(policy, dry_run=False)
            intent, = ledger.tie_out(PMUS, exchange_balance_usd=opening, exchange_positions={},
                                     balance_is_net_of_collateral=False).unidentified_instructions
            assert ledger.instruction_knowledge(intent).fill_interval == (0, 6)
        finally:
            engine.close()
    calls = []

    def reply(request):
        assert request.method == "GET"
        calls.append(request.url.path)
        if request.url.path == f"/v2/order/{oid}":
            raise httpx.ReadTimeout("lookup timed out")
        assert request.url.path == "/v1/portfolio/activities"
        if "cursor" in request.url.params:
            assert request.url.params["cursor"] == "p2"
            return httpx.Response(200, json={"activities": records, "eof": True})
        return httpx.Response(200, json={"activities": [None, records[0]], "nextCursor": "p2"})

    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        engine = UniversalExecutionEngine(http_client=client, **kwargs)
        try:
            # A restart can deny new funding while the original instruction still requires reconciliation.
            for budget in (0.0, float(opening)):
                engine.free_bp_by_venue[PMUS] = budget
                receipt = engine.execute_subbasket_or_structural_policy(policy, dry_run=False)
                assert receipt.order_ids == (oid,) and receipt.pending_instruction_id is None
                assert receipt.upfront_fees_usd == pytest.approx(0.07)
            ledger = engine.execution_ledger
            assert len(calls) == 3 and ledger.instruction_knowledge(intent).fill_interval == (6, 6)
            assert ledger.outstanding_exposures(PMUS) == () and ledger.unsettled_order_ids(PMUS) == []
            assert ledger.net_positions(PMUS) == {instrument: F(6)}
            assert ledger.cash(PMUS).fees_usd == F("0.07")
            assert ledger.tie_out(PMUS, exchange_balance_usd=opening - F("4.75"), exchange_positions={instrument: F(6)},
                                  balance_is_net_of_collateral=False).ok
        finally:
            engine.close()


def test_terminal_status_without_cumulative_count_keeps_partial_fill_as_floor():
    partial = _v2_fill(_v2_order("ORDER_STATE_PARTIALLY_FILLED", "2", "8"), "2", "T1")
    cancel = _v2_order("ORDER_STATE_CANCELED", "2", "0")
    del cancel["cumQuantity"]
    for events in ([partial, {"order": cancel, "type": "EXECUTION_TYPE_CANCELED"}],
                   [{"order": cancel, "type": "EXECUTION_TYPE_CANCELED"}, partial]):
        sub = _post(200, {"id": "ORD1", "executions": events})
        assert sub.state is OrderLifecycleState.CANCELED and not sub.is_final
        assert sub.confirmed_filled_qty is None and sub.avg_fill_price is None
        ledger = ExecutionLedger(":memory:")
        _acknowledge_order(ledger, "ORD1", "buy_yes", "0.40", "ioc", False)
        ledger.ingest_submission(sub)
        assert ledger.order_knowledge(PMUS, "ORD1").fill_interval == (2, 10)
        assert ledger.unsettled_order_ids(PMUS) == ["ORD1"]
        ledger.close()


def test_private_stream_and_activity_replay_share_recorded_fill_identity(tmp_path, pmus_activities, monkeypatch):
    from unittest.mock import Mock

    from semarb.live import feeds

    records = [a for a in pmus_activities if a.get("trade", {}).get("id") in {"E3RJWNQGH688", "E3RJWNQGH68B"}]
    executions = [a["trade"]["aggressorExecution" if a["trade"]["isAggressor"] else "passiveExecution"] for a in records]
    assert len(executions) == 2
    signer = Mock()
    signer.sign_headers.return_value = {}
    path = tmp_path / "execution.sqlite"
    stream = feeds.PMUSPrivateRFQStream(signer, execution_ledger_path=path)
    # Both WebSocket envelopes are simulated around the exchange's recorded order/trade objects.
    frames = [{"orderSubscriptionSnapshot": {"orders": [None, executions[0]["order"]]}}]
    frames.extend({"orderSubscriptionUpdate": {"execution": ex}} for ex in (*executions, executions[0]))
    subscribed = []

    class Socket:
        async def __aenter__(self):
            return self

        async def __aexit__(self, *exc):
            pass

        async def send(self, data):
            subscribed.append(json.loads(data)["subscribe"]["subscriptionType"])

        async def recv(self):
            frame = frames.pop(0)
            if not frames:
                stream._stop_evt.set()
            return json.dumps(frame)

    monkeypatch.setattr(feeds.websockets, "connect", lambda *a, **kw: Socket())
    # Use the stream's actual worker entry point, including its own SQLite connection.
    stream.start()
    stream._thread.join(timeout=5)
    assert not stream._thread.is_alive()
    assert subscribed == ["SUBSCRIPTION_TYPE_RFQ", "SUBSCRIPTION_TYPE_ORDER", "SUBSCRIPTION_TYPE_ORDER_SNAPSHOT"]
    ledger = ExecutionLedger(path)
    try:
        assert ledger.conn.execute("SELECT COUNT(*) FROM observations WHERE channel='ws_order'").fetchone() == (4,)
        assert ledger.order_knowledge(PMUS, "E3RJWNQ055P4").fill_interval == (6, 6)
        assert _ingest_pmus(ledger, records)["duplicate_fill"] == 2
        assert ledger.cash(PMUS).cash_excl_collateral_usd == F("-4.75")
    finally:
        ledger.close()


def test_pmus_post_with_fills_reports_them_by_trade_id() -> None:
    body = {
        "id": "ORD1",
        "executions": [
            {"id": "X0", "order": _v2_order("ORDER_STATE_NEW", "0", "10"), "type": "EXECUTION_TYPE_NEW"},
            _v2_fill(_v2_order("ORDER_STATE_PARTIALLY_FILLED", "4", "6"), "4", "T1"),
        ],
    }
    sub = _post(200, body)
    assert sub.outcome is SubmissionOutcome.ACCEPTED and sub.state is OrderLifecycleState.PARTIALLY_FILLED
    assert sub.confirmed_filled_qty == F(4) and not sub.is_final
    assert [(f.trade_id, f.yes_qty, f.yes_price, f.fee_usd) for f in sub.fills] == [("T1", F(4), F("0.39"), F("0.01"))]


@pytest.mark.parametrize(
    "status, body, outcome",
    [
        (200, {"id": "ORD1", "executions": [], "pending": True}, SubmissionOutcome.ACCEPTED),
        (200, {"id": "ORD1", "executions": []}, SubmissionOutcome.ACCEPTED),
        (200, {"id": "ORD1"}, SubmissionOutcome.ACCEPTED),
        (200, {"executions": []}, SubmissionOutcome.UNKNOWN),
        (503, {"details": [{"reason": "ORDER_OUTCOME_UNKNOWN"}]}, SubmissionOutcome.UNKNOWN),
        (504, {}, SubmissionOutcome.UNKNOWN),
        (-1, None, SubmissionOutcome.UNKNOWN),
    ],
)
def test_pmus_post_without_a_fill_statement_is_unknown_never_zero(status: int, body: object, outcome: SubmissionOutcome) -> None:
    sub = _post(status, body)
    assert sub.outcome is outcome
    assert sub.confirmed_filled_qty is None and not sub.is_final and sub.fills == ()
    assert sub.state is OrderLifecycleState.UNKNOWN


def test_pmus_post_rejection_is_a_confirmed_zero() -> None:
    sub = _post(400, {"message": "rejected", "details": [{"reason": "POST_ONLY_WOULD_CROSS"}]})
    assert sub.outcome is SubmissionOutcome.REJECTED and sub.reason == "POST_ONLY_WOULD_CROSS"
    assert sub.confirmed_filled_qty == 0 and sub.is_final and sub.fee_usd == 0


def test_pmus_post_missing_or_contradictory_fields_do_not_decode() -> None:
    order = _v2_order("ORDER_STATE_PARTIALLY_FILLED", "4", "6")
    del order["cumQuantity"]
    sub = _post(200, {"id": "ORD1", "executions": [{"id": "X0", "order": order, "type": "EXECUTION_TYPE_NEW"}]})
    assert sub.confirmed_filled_qty is None  # the venue did not state a fill count
    with pytest.raises(vs.SchemaMismatch):
        vs.decode_pmus_order(_v2_order("ORDER_STATE_FILLED", "4", "6"), channel="t")
    with pytest.raises(vs.SchemaMismatch):
        vs.decode_pmus_order(_v2_order("ORDER_STATE_SOMETHING_NEW", "0", "10"), channel="t")
    no_trade_id = _v2_fill(_v2_order("ORDER_STATE_FILLED", "10", "0"), "10", "T9", "EXECUTION_TYPE_FILL")
    del no_trade_id["tradeId"]
    sub = _post(200, {"id": "ORD1", "executions": [no_trade_id]})
    assert sub.confirmed_filled_qty == 10 and not sub.fills
    assert sub.reason and "tradeId" in sub.reason


def test_partial_trade_history_preserves_quantity_scope_and_valid_siblings() -> None:
    prior = _v2_order("ORDER_STATE_PARTIALLY_FILLED", "2", "8")
    full = _v2_order("ORDER_STATE_FILLED", "10", "0")
    del full["avgPx"], full["commissionNotionalTotalCollected"]
    first = _v2_fill(prior, "2", "T1")
    last = _v2_fill(full, "8", "T2", "EXECUTION_TYPE_FILL")
    last["lastPx"] = {"value": "0.60"}
    damaged = dict(last)
    del damaged["tradeId"]
    for events in ([first, damaged, first], [damaged, first]):
        sub = _post(200, {"id": "ORD1", "pending": True, "executions": events})
        assert sub.confirmed_filled_qty == 10 and [f.trade_id for f in sub.fills] == ["T1"]
        assert sub.avg_fill_price is None and sub.fee_usd is None
    sub = _post(200, {"id": "ORD1", "executions": [last, first, last]})
    assert len(sub.fills) == 2 and sub.avg_fill_price == F("0.558") and sub.fee_usd == F("0.02")


def test_pmus_fill_without_a_fee_field_keeps_the_fee_unknown() -> None:
    ex = _v2_fill(_v2_order("ORDER_STATE_FILLED", "10", "0"), "10", "T2", "EXECUTION_TYPE_FILL")
    del ex["commissionNotionalCollected"]
    del ex["order"]["commissionNotionalTotalCollected"]
    sub = _post(200, {"id": "ORD1", "executions": [ex]})
    assert sub.fills[0].fee_usd is None and sub.fee_usd is None
    ledger = ExecutionLedger(":memory:")
    ledger.ingest_submission(sub)
    assert ledger.cash(PMUS).fills_with_unknown_fee == 1
    assert not ledger.tie_out(PMUS, exchange_balance_usd=F("-3.9"), exchange_positions={"mkt": F(10)}, balance_is_net_of_collateral=False).ok


def test_kalshi_create_response_states_counts_and_leaves_trades_to_the_fills_feed() -> None:
    def post(status: int, body: object, ioc: bool = False):
        return vs.decode_kalshi_create_order_response(status, body, requested_qty=F(10), instrument_id="KX", immediate_or_cancel=ioc)

    resting = post(201, {"order_id": "K1", "fill_count": "0.00", "remaining_count": "10.00", "ts_ms": 1715793600123})
    assert (resting.state, resting.confirmed_filled_qty, resting.fee_usd) == (OrderLifecycleState.WORKING, F(0), F(0))
    part = post(201, {"order_id": "K1", "fill_count": "4.00", "remaining_count": "0.00", "average_fill_price": "0.4100", "average_fee_paid": "0.0100", "ts_ms": 1}, ioc=True)
    assert (part.state, part.confirmed_filled_qty, part.avg_fill_price, part.fee_usd) == (OrderLifecycleState.CANCELED, F(4), F("0.41"), None)
    assert part.is_final and part.fills == ()
    ledger = ExecutionLedger(":memory:")
    ledger.ingest_submission(part)
    assert ledger.order_knowledge(KALSHI, "K1").unbacked_fill_qty == F(4)  # counts stated, trades not yet read
    assert ledger.net_positions(KALSHI) == {}
    assert post(400, {"code": "insufficient_balance"}).confirmed_filled_qty == 0
    assert post(409, {}).confirmed_filled_qty is None
    assert post(503, {}).confirmed_filled_qty is None
    assert post(201, {"order_id": "K1", "remaining_count": "10.00"}).confirmed_filled_qty is None


@pytest.mark.parametrize("first_outcome", ["raw_ack", "lost_reply", "client_key_conflict"])
def test_kalshi_create_is_claimed_once_and_recovers_recorded_fractional_trade(
    tmp_path, monkeypatch, first_outcome,
):
    from concurrent.futures import ThreadPoolExecutor
    from unittest.mock import Mock

    import httpx

    from semarb.growth.coverable_policy import ConcreteOrderLeg
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    stored = _json("kalshi_order_canceled_partial.json")["order"]
    oid, instrument, index = stored["order_id"], stored["ticker"], stored["exchange_index"]
    trades = [f for f in _gz("kalshi_fills.json.gz") if f["order_id"] == oid]
    balance = _json("kalshi_balance.json")
    db = tmp_path / "kalshi-create.sqlite"
    sent = []
    signer = Mock()
    signer.sign_headers.return_value = {}
    leg = ConcreteOrderLeg(KALSHI, instrument, "buy_yes", F(11), F(".52"), False)
    history_available = False

    def reply(req):
        if req.method == "POST":
            payload = json.loads(req.content)
            sent.append(payload)
            assert payload["exchange_index"] == index and payload["count"] == "11.00"
            inspection = ExecutionLedger(db)
            try:
                iid, request, claimed = inspection.conn.execute(
                    "SELECT instruction_id,request_json,dispatch_started FROM orders WHERE client_key=?",
                    (payload["client_order_id"],),
                ).fetchone()
                assert json.loads(request) == payload and claimed == 1
                assert inspection.instruction_knowledge(iid).fill_interval == (0, 11)
            finally:
                inspection.close()
            if first_outcome == "lost_reply":
                raise httpx.ReadTimeout("lost response after first send")
            if first_outcome == "client_key_conflict":
                return httpx.Response(409, json={"code": "conflict"})
            return httpx.Response(201, json={
                "order_id": oid, "client_order_id": payload["client_order_id"],
                "fill_count": "10.37", "remaining_count": "0", "average_fill_price": "0.52",
                "average_fee_paid": "0.0000", "ts_ms": 1796456400000,
            })
        if req.url.path.endswith(f"/markets/{instrument}"):
            return httpx.Response(200, json={"market": {"ticker": instrument, "exchange_index": index}})
        if req.url.path.endswith("/portfolio/balance"):
            assert req.url.params["exchange_index"] == str(index) and req.url.params["subaccount"] == "0"
            return httpx.Response(200, json=balance)
        if req.url.path.endswith("/orders"):
            assert req.url.params["ticker"] == instrument
            raw = {**stored, "client_order_id": sent[0]["client_order_id"]}
            if not history_available or req.url.path.endswith("/portfolio/orders"):
                # A lookalike on the current account is not the original request.
                return httpx.Response(200, json={"orders": [stored], "cursor": ""})
            return httpx.Response(200, json={"orders": [raw], "cursor": ""})
        assert req.url.path.endswith("/portfolio/fills") and req.url.params["order_id"] == oid
        assert history_available
        if "cursor" not in req.url.params:
            return httpx.Response(200, json={"fills": [trades[0]], "cursor": "fill-page-2"})
        return httpx.Response(200, json={"fills": trades, "cursor": ""})

    def run(*, crash=False, competing=False):
        with httpx.Client(transport=httpx.MockTransport(reply)) as client:
            engine = UniversalExecutionEngine(creds=CredentialBundle(kalshi=signer), ledger_path=db, http_client=client,
                execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
            try:
                current = leg if not competing else ConcreteOrderLeg(KALSHI, instrument, "buy_yes", F(35), F(".52"), False)
                kwargs = dict(time_in_force="ioc", dry_run=False, policy_id="entry",
                              authorization_id="separate" if competing else "original")
                if crash:
                    def stop_before_decoding(*args, **kwargs):
                        raise RuntimeError("crash after raw capture")
                    monkeypatch.setattr(engine.execution_ledger, "record_submission_result", stop_before_decoding)
                    with pytest.raises(RuntimeError, match="crash after raw capture"):
                        engine._submit_kalshi_v2_order(current, **kwargs)
                    return None
                return engine._submit_kalshi_v2_order(current, **kwargs)[1]
            finally:
                engine.close()

    first = run(crash=first_outcome == "raw_ack")
    if first is not None:
        assert first.outcome is SubmissionOutcome.UNKNOWN and first.confirmed_filled_qty is None
        assert run(competing=True).outcome is SubmissionOutcome.NOT_SENT
    history_available = True
    with ThreadPoolExecutor(max_workers=2) as workers:
        recovered = list(workers.map(lambda _: run(), range(2)))
    assert len(sent) == 1
    assert all(sub.recovered and sub.order_id == oid and sub.is_final for sub in recovered)
    assert all(sub.has_complete_trade_detail and sub.confirmed_filled_qty == F("10.37")
               and sub.avg_fill_price == F(".52") and sub.fee_usd == 0 for sub in recovered)
    ledger = ExecutionLedger(db)
    try:
        assert ledger.unsettled_order_ids(KALSHI) == []
        assert ledger.cash(KALSHI).trade_cash_usd == -F("5.3924")
        assert len(ledger.fills(KALSHI)) == 2
    finally:
        ledger.close()


# --------------------------------------------------------------------------- #
# Order knowledge as an interval
# --------------------------------------------------------------------------- #


def _obs(state: OrderLifecycleState, cum: str | None, leaves: str | None, ts: int | None = None) -> OrderObservation:
    return OrderObservation(PMUS, "O1", state, F(10), None if cum is None else F(cum), None if leaves is None else F(leaves), None, None, ts, "t", "mkt")


def _acknowledge_order(ledger, order_id, side, price, tif, post_only):
    decision = ledger.record_decision(policy="test", commit_sha="", action={}, state={})
    intent = ledger.record_order_intent(venue=PMUS, path="/v2/orders", decision_id=decision, client_key="test-key", payload={},
                                      instrument_id="mkt", side=side, limit_price=F(price), requested_qty=F(10),
                                      time_in_force=tif, post_only=post_only)
    obs_id = ledger.record_observation(PMUS, "post_order", {"id": order_id})
    ledger.record_submission_result(intent, vs.decode_pmus_create_order_response(
        200, {"id": order_id}, requested_qty=F(10), instrument_id="mkt"), obs_id)


def test_order_interval_narrows_and_never_reads_absence_as_zero() -> None:
    ledger = ExecutionLedger(":memory:")
    _acknowledge_order(ledger, "O1", "buy_yes", "0.4", "gtc", True)
    assert ledger.order_knowledge(PMUS, "O1").fill_interval == (F(0), F(10))  # sent, nothing heard
    assert ledger.unsettled_order_ids(PMUS) == ["O1"]
    ledger.ingest_fill(Fill(PMUS, "O1", "T1", "mkt", F(3), F("0.4"), frozenset({FeeAssertion(F(0))}), False, 1))
    assert ledger.order_knowledge(PMUS, "O1").fill_interval == (F(3), F(10))
    ledger.record_order_observation(_obs(OrderLifecycleState.PARTIALLY_FILLED, "5", "5", ts=2))
    k = ledger.order_knowledge(PMUS, "O1")
    assert k.fill_interval == (F(5), F(10)) and k.unbacked_fill_qty == F(2)
    ledger.record_order_observation(_obs(OrderLifecycleState.CANCELED, "5", "0", ts=3))
    k = ledger.order_knowledge(PMUS, "O1")
    assert k.fill_interval == (F(5), F(5)) and k.is_settled_knowledge
    assert ledger.unsettled_order_ids(PMUS) == ["O1"]  # two contracts filled with no trade record yet
    ledger.ingest_fill(Fill(PMUS, "O1", "T2", "mkt", F(2), F("0.4"), frozenset({FeeAssertion(F(0))}), False, 3))
    assert ledger.unsettled_order_ids(PMUS) == []
    assert ledger.net_positions(PMUS) == {"mkt": F(5)}


def test_merge_of_order_statements_is_order_free() -> None:
    stmts = [
        _obs(OrderLifecycleState.PENDING, None, None, 1),
        _obs(OrderLifecycleState.WORKING, "0", "10", 2),
        _obs(OrderLifecycleState.PARTIALLY_FILLED, "4", "6", 3),
        _obs(OrderLifecycleState.CANCELED, "4", "0", 4),
        _obs(OrderLifecycleState.PARTIALLY_FILLED, "4", "6", 3),
    ]
    want = merge_observations(stmts)
    assert (want.state, want.cum_qty, want.leaves_qty) == (OrderLifecycleState.CANCELED, F(4), F(0))
    rng = random.Random(7)
    for _ in range(50):
        rng.shuffle(stmts)
        got = merge_observations(stmts)
        assert (got.state, got.cum_qty, got.leaves_qty, got.exchange_ts_ms) == (want.state, want.cum_qty, want.leaves_qty, want.exchange_ts_ms)


def test_risk_under_an_unknown_fill_covers_both_outcomes() -> None:
    """Long 10 with a sell of 10 whose outcome is unknown: nothing more can be sold safely."""
    ledger = ExecutionLedger(":memory:")
    _acknowledge_order(ledger, "S1", "sell_yes", "0.6", "ioc", False)
    exposure = UncertainOrderExposure(PMUS, "mkt", "sell_yes", F("0.6"), ledger.order_knowledge(PMUS, "S1"))
    env = compute_dual_outcome_risk(instrument_id="mkt", confirmed_net_qty=F(10), pending_orders=[exposure], yes_mark_price=F("0.6"))
    assert (env.min_possible_net_qty, env.max_possible_net_qty) == (F(0), F(10))
    assert env.has_uncertain_orders and env.safe_to_unwind_qty == 0


def test_a_venue_that_restates_a_fill_differently_is_an_error() -> None:
    ledger = ExecutionLedger(":memory:")
    ledger.ingest_fill(Fill(PMUS, "O1", "T1", "mkt", F(3), F("0.4"), frozenset({FeeAssertion(F(0))}), False, 1))
    with pytest.raises(ValueError):
        ledger.ingest_fill(Fill(PMUS, "O1", "T1", "mkt", F(4), F("0.4"), frozenset({FeeAssertion(F(0))}), False, 1))


@pytest.mark.parametrize("missing_last_page", [False, True])
def test_cancel_decision_recovery_keeps_partial_fill_and_never_retargets_new_orders(tmp_path, missing_last_page):
    from concurrent.futures import ThreadPoolExecutor
    from threading import Barrier
    from unittest.mock import Mock

    import httpx
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    recorded = _json("kalshi_order_canceled_partial.json")["order"]
    oid, instrument = recorded["order_id"], recorded["ticker"]
    trades = [f for f in _gz("kalshi_fills.json.gz") if f["order_id"] == oid]
    assert sum(abs(vs.decode_kalshi_fill(f).yes_qty) for f in trades) == F("10.37")
    working = {**recorded, "status": "resting", "fill_count_fp": "0.00", "remaining_count_fp": "11.00",
               "maker_fill_cost_dollars": "0.000000"}
    db = tmp_path / "execution.sqlite"
    ExecutionLedger(db).close()
    simultaneous = Barrier(2)
    writes = []
    listings = []
    terminal = False

    def reply(req):
        if req.method == "DELETE":
            assert req.url.path.endswith("/events/orders/" + oid) and req.url.params["market_ticker"] == instrument
            assert req.url.params["subaccount"] == "0"
            reader = ExecutionLedger(db)
            try:
                row = reader.conn.execute("SELECT dispatch_started,decision_id FROM instructions WHERE target_order_id=?", (oid,)).fetchone()
                lo, hi = reader.order_knowledge(KALSHI, oid).fill_interval
                assert row[0] == 1 and hi == 11 and lo in (0, F("10.37"))
            finally:
                reader.close()
            writes.append(oid)
            raise httpx.ReadTimeout("cancel reply lost")
        if req.url.path.endswith("/portfolio/orders"):
            assert not terminal, "replay attempted to select a new universe of orders"
            listings.append(req.url.params.get("cursor"))
            if "cursor" not in req.url.params:
                simultaneous.wait(timeout=10)
                return httpx.Response(200, json={"orders": [], "cursor": "second-page"})
            if req.url.params["cursor"] == "lost-page":
                return httpx.Response(503, json={"error": "unavailable"})
            return httpx.Response(200, json={"orders": [working], "cursor": "lost-page" if missing_last_page else ""})
        if req.url.path.endswith("/orders/" + oid):
            if not terminal:
                return httpx.Response(404, json={"error": "not found"})
            return httpx.Response(200, json={"order": recorded})
        assert req.url.path.endswith("/portfolio/fills") and req.url.params["order_id"] == oid
        return httpx.Response(200, json={"fills": trades + trades, "cursor": ""})

    signer = Mock()
    signer.sign_headers.return_value = {}
    def run():
        with httpx.Client(transport=httpx.MockTransport(reply)) as client:
            engine = UniversalExecutionEngine(creds=CredentialBundle(kalshi=signer), ledger_path=db, http_client=client,
                execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
            try:
                before = engine.free_bp_by_venue[KALSHI]
                result = engine.cancel_all_open_orders(dry_run=False, authorization_id="operator-1")["kalshi"]
                assert engine.free_bp_by_venue[KALSHI] == before
                return result
            finally:
                engine.close()
    with ThreadPoolExecutor(max_workers=2) as pool:
        left, right = [future.result() for future in [pool.submit(run), pool.submit(run)]]
    assert writes == [oid] and len(listings) == (6 if missing_last_page else 4)
    assert ("selection_error" in left) == missing_last_page
    assert left["decision_id"] == right["decision_id"]
    assert all(F(r["orders"][0]["filled_min"]) == F("10.37") and r["orders"][0]["filled_max"] == "11" for r in (left, right))
    terminal = True
    final = run()["orders"][0]
    assert final["state"] == "canceled" and F(final["filled_min"]) == F(final["filled_max"]) == F("10.37")
    assert final["unitemized_fill"] == "0" and writes == [oid]
    ledger = ExecutionLedger(db)
    try:
        assert ledger.net_positions(KALSHI) == {instrument: F("10.37")}
        assert ledger.cash(KALSHI).trade_cash_usd == -F("5.3924")
    finally:
        ledger.close()


def test_pmus_cancel_respects_other_workers_quote_and_holds_funding_until_execution_evidence(tmp_path, pmus_activities):
    from unittest.mock import Mock
    import httpx
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    order = _json("pmus_order_found.json")["order"]
    instrument, oid = order["marketSlug"], order["id"]
    working = {**order, "state": "ORDER_STATE_NEW", "cumQuantity": 0, "leavesQuantity": 3}
    records = [a for a in pmus_activities if a.get("type") == "ACTIVITY_TYPE_TRADE"
               and vs.decode_pmus_activity(a).fill.order_id == oid]
    assert records
    sent = []
    quote_terminal = False
    fill_arrived = False
    def reply(request):
        path = request.url.path
        if request.method == "POST":
            sent.append(path)
            return httpx.Response(200, json={"quoteId": "q"} if path == "/v1/rfqs/quotes" else {})
        if path == "/v1/rfqs/quotes":
            return httpx.Response(200, json={"quotes": [{"id": "q", "rfqId": "rfq", "status":
                "QUOTE_STATUS_DELETED" if quote_terminal else "QUOTE_STATUS_ACTIVE"}]})
        if path == "/v2/orders/open":
            return httpx.Response(200, json={"orders": [working]})
        if path == "/v2/order/" + oid:
            return httpx.Response(200, json={"order": order}) if fill_arrived else httpx.Response(404, json={})
        assert path == "/v1/portfolio/activities"
        return httpx.Response(200, json={"activities": records if fill_arrived else [], "eof": True})

    signer = Mock()
    signer.sign_headers.return_value = {}
    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        kwargs = dict(creds=CredentialBundle(pmus=signer), ledger_path=tmp_path / "cancel.sqlite", http_client=client,
                      execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
        maker = UniversalExecutionEngine(**kwargs)
        try:
            maker._submit_pmus_rfq_quote(rfq_id="rfq", constituents=[instrument], authorization_id="quote-1",
                our_ask_for_requester_buy=F("0.8"), our_bid_for_requester_sell=F("0.6"), dry_run=False)
        finally:
            maker.close()
        operator = UniversalExecutionEngine(**kwargs)
        try:
            def cancel():
                return operator.cancel_all_open_orders(dry_run=False, authorization_id="operator")["pmus"]["orders"][0]
            blocked = cancel()
            assert "outstanding quote" in blocked["reason"] and sent == ["/v1/rfqs/quotes"]
            quote_terminal = True
            pending = cancel()
            assert pending["filled_min"] == "0" and pending["filled_max"] == "3"
            assert sent == ["/v1/rfqs/quotes", f"/v1/order/{oid}/cancel"]
            # A new open-orders snapshot can omit the order before private execution and cash agree.
            assert operator._pmus_funding_requirement({}, []) >= 3 * (1 - F("0.84"))
            fill_arrived = True
            final = cancel()
            assert final["state"] == "filled" and final["unitemized_fill"] == "0"
            assert operator.execution_ledger.net_positions(PMUS) == {instrument: F(-3)}
            assert operator._pmus_funding_requirement({instrument: F(-3)}, []) == 0
            assert len(sent) == 2
        finally:
            operator.close()


def test_rfq_submission_keeps_cover_until_the_maker_order_reconciles(pmus_activities):
    from semarb.live.auth import ExecutionMode
    from semarb.live.universal_executor import ActiveRFQQuoteState, RFQQuoteLifecycleState, UniversalExecutionEngine

    maker_order = _json("pmus_order_found.json")["order"]
    oid, symbol = maker_order["id"], maker_order["marketSlug"]
    fills = [a for a in pmus_activities if a.get("type") == "ACTIVITY_TYPE_TRADE"
             and vs.decode_pmus_activity(a).fill.order_id == oid]
    assert fills
    engine = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY, ledger_path=":memory:")
    try:
        ledger = engine.execution_ledger
        decision = ledger.record_decision(policy="rfq_quote", commit_sha="", action={}, state={})
        instruction = ledger.record_instruction(
            venue=PMUS, decision_id=decision, slot="quote", method="POST", path="/v1/rfqs/quotes",
            payload={"rfqId": "r"}, dispatch_started=True,
        )
        quote = ActiveRFQQuoteState(
            "r", "q", symbol, frozenset({"constituent"}), frozenset({"cover"}), 0, 1, 0.84, 0.8, 3,
            wire_instruction_id=instruction, state=RFQQuoteLifecycleState.CONFIRMED_CROSSING_TIMER,
        )
        engine.compliance.register_quoted_rfq(quote)
        events = [{
            "event_type": "quoteExecuted", "received_at_ms": 2,
            "payload": {"quote": {
                "id": "q", "rfqId": "r", "symbol": symbol,
                "creatorOrderId": oid, "status": "QUOTE_STATUS_EXECUTED",
            }},
        }]
        assert engine.service_rfq_quote_events(events, now_ms=2) == {"q": "maker_order_observed"}
        assert quote.state is RFQQuoteLifecycleState.ORDER_SUBMITTED and quote.reserves_cover
        assert not quote.is_information_barrier_active
        assert ledger.fills(PMUS) == [] and ledger.unsettled_order_ids(PMUS) == [oid]
        engine._retire_reconciled_rfq_orders({})
        assert quote.reserves_cover

        _ingest_pmus(ledger, fills)
        engine._retire_reconciled_rfq_orders({})
        assert quote.reserves_cover
        engine._retire_reconciled_rfq_orders({symbol: F(-3)})
        assert quote.state is RFQQuoteLifecycleState.ORDER_RECONCILED and not quote.reserves_cover
        assert engine.scoreboard.completed_trades_count == 0
    finally:
        engine.close()


def test_dashboard_cancel_confirmation_replays_an_empty_selection(tmp_path, monkeypatch):
    from http.server import ThreadingHTTPServer
    from threading import Thread
    from unittest.mock import Mock

    import httpx
    from semarb.live import webapp
    from semarb.live.auth import CredentialBundle
    from semarb.live.universal_executor import UniversalExecutionEngine

    reads = []
    def exchange(request):
        assert request.method == "GET" and request.url.path == "/v2/orders/open"
        reads.append(request.url.path)
        return httpx.Response(200, json={"orders": []})
    signer = Mock()
    signer.sign_headers.return_value = {}
    monkeypatch.setattr(webapp, "load_credentials", lambda **kwargs: CredentialBundle(pmus=signer))
    with httpx.Client(transport=httpx.MockTransport(exchange)) as transport:
        monkeypatch.setattr(webapp, "UniversalExecutionEngine", lambda **kw: UniversalExecutionEngine(http_client=transport, **kw))
        handler = webapp.make_handler_class(data_dir=tmp_path, reports_dir=tmp_path)
        with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            worker = Thread(target=server.serve_forever, daemon=True)
            worker.start()
            try:
                with httpx.Client(base_url=f"http://127.0.0.1:{server.server_port}", trust_env=False) as browser:
                    path = "/api/cancel-all"
                    assert browser.post(path, json={"confirm": "CANCEL_ALL"}).status_code == 400 and not reads
                    def click(key):
                        response = browser.post(path, json={"confirm": "CANCEL_ALL", "authorization_id": key})
                        response.raise_for_status()
                        return response.json()["pmus"]["decision_id"]
                    first = click("one")
                    assert click("one") == first and len(reads) == 1
                    assert click("two") != first and len(reads) == 2
            finally:
                server.shutdown()
                worker.join()


def test_emergency_cancel_freezes_cross_venue_scope_before_first_write(tmp_path, monkeypatch):
    from unittest.mock import Mock
    import httpx
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    db = tmp_path / "scope.sqlite"
    reads, writes = [], []
    order = _v2_order("ORDER_STATE_NEW", "0", "10")
    def reply(req):
        if req.url.path == "/v2/orders/open":
            reads.append("pmus")
            return httpx.Response(200, json={"orders": [order]})
        if req.url.path == "/trade-api/v2/portfolio/orders":
            reads.append("kalshi")
            return httpx.Response(503, json={"error": "unavailable"})
        if req.method == "POST":
            ledger = ExecutionLedger(db)
            try:
                state, = ledger.conn.execute("SELECT state_json FROM decisions WHERE policy='cancel_orders'").fetchone()
                assert "kalshi" in json.loads(state)["selection_errors"]
                assert ledger.conn.execute("SELECT count(*) FROM instructions").fetchone()[0] == 1
            finally:
                ledger.close()
            writes.append(req.url.path)
            return httpx.Response(200, json={})
        assert req.url.path == "/v2/order/ORD1"
        return httpx.Response(200, json={"order": {**order, "state": "ORDER_STATE_CANCELED", "leavesQuantity": "0"}})
    signer = Mock()
    signer.sign_headers.return_value = {}
    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        kwargs = dict(creds=CredentialBundle(kalshi=signer, pmus=signer), ledger_path=db,
                      http_client=client, execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
        engine = UniversalExecutionEngine(**kwargs)
        try:
            def crash(*args):
                raise RuntimeError("interrupted before dispatch")
            monkeypatch.setattr(engine, "_dispatch_cancellations", crash)
            with pytest.raises(RuntimeError, match="interrupted before dispatch"):
                engine.cancel_all_open_orders(dry_run=False, authorization_id="cross-venue")
            assert not writes
        finally:
            engine.close()
        engine = UniversalExecutionEngine(**kwargs)
        try:
            engine.resume_authorized_cancellations()
            assert not writes
            engine.resume_authorized_cancellations(dry_run=False)
            for _ in range(2):
                result = engine.cancel_all_open_orders(dry_run=False, authorization_id="cross-venue")
                assert result["pmus"]["decision_id"] == result["kalshi"]["decision_id"]
                assert result["pmus"]["orders"][0]["order_reconciled"] and "503" in result["kalshi"]["selection_error"]
            assert reads == ["pmus", "kalshi"] and writes == ["/v1/order/ORD1/cancel"]
        finally:
            engine.close()


def test_shared_instruction_migration_preserves_consumed_and_reserved_order_rights(tmp_path):
    path = tmp_path / "v3.sqlite"
    ledger = ExecutionLedger(path)
    try:
        decision = ledger.record_decision(policy="basket", commit_sha="", action={}, state={}, authorization_key="original")
        ids = [ledger.record_order_intent(venue=PMUS, path="/v2/orders", decision_id=decision, client_key=slot, payload={"marketSlug": slot},
                    instrument_id=slot, side="buy_yes", limit_price=F("0.4"), requested_qty=F(3), time_in_force="gtc",
                    post_only=True, instruction_slot=slot, dispatch_started=dispatched, fee_reserve_usd=F(0))
               for slot, dispatched in [("first", True), ("second", False)]]
        # A populated pre-split ledger stored the wire and dispatch right on each order.
        with ledger.transaction():
            ledger.conn.execute("CREATE TABLE previous_orders AS SELECT * FROM orders")
            ledger.conn.execute("DROP VIEW orders")
            ledger.conn.execute("DROP TABLE order_terms")
            ledger.conn.execute("DROP TABLE instructions")
            ledger.conn.execute("ALTER TABLE previous_orders RENAME TO orders")
            ledger.conn.execute("UPDATE meta SET value='3' WHERE key='schema_version'")
    finally:
        ledger.close()
    ledger = ExecutionLedger(path)
    try:
        assert ledger.conn.execute("PRAGMA foreign_key_check").fetchall() == []
        assert ledger.decision_instruction("original", "first")["instruction_id"] == ids[0]
        assert ledger.decision_instruction("original", "second")["client_key"] == "second"
        assert not ledger.claim_dispatch(ids[0]) and ledger.claim_dispatch(ids[1]) and not ledger.claim_dispatch(ids[1])
        assert {e.instrument_id for e in ledger.outstanding_exposures(PMUS)} == {"first", "second"}
    finally:
        ledger.close()


def test_cash_revisions_replay_across_restart_and_preserve_submillisecond_order(tmp_path, pmus_activities):
    from copy import deepcopy
    from itertools import permutations
    deposit = _json("kalshi_deposits_in_window.json")["deposits"][0]
    states = [dict(deposit, status="pending", finalized_ts=None), deposit,
              dict(deposit, status="returned", finalized_ts=deposit["finalized_ts"] + 1)]
    assert vs.decode_kalshi_deposit(states[0]).posted == (0, 5)
    for i, order in enumerate(permutations(states)):
        path = tmp_path / f"cash-{i}.sqlite"
        for record in (*order, *reversed(order)):
            ledger = ExecutionLedger(path)
            try:
                ev = vs.decode_kalshi_deposit(record)
                ledger.ingest_cash_event(ev)
                assert not ledger.ingest_cash_event(ev)
                if record["status"] == "applied" and not ledger.conn.execute(
                        "SELECT 1 FROM cash_events WHERE status='returned'").fetchone():
                    assert ledger.cash(KALSHI).cash_events_usd == 5
            finally:
                ledger.close()
        ledger = ExecutionLedger(path)
        assert ledger.cash(KALSHI).cash_events_usd == 0
        ledger.close()

    activity = next(a for a in pmus_activities if a.get("accountBalanceChange", {}).get("status", "").endswith("_PENDING"))
    first = deepcopy(activity)
    first["accountBalanceChange"]["updateTime"] = "2026-12-03T19:16:58.483728316Z"
    first["accountBalanceChange"]["transactions"][0]["advancedAmount"]["value"] = "2.25"
    first["accountBalanceChange"]["transactions"] *= 2
    observed = vs.decode_pmus_activity(activity)
    earlier = vs.decode_pmus_activity(first)
    assert observed.revision_ns == earlier.revision_ns + 1
    assert earlier.amount_usd == 10 and earlier.posted == (F("2.25"), F("2.25"))
    ledger = ExecutionLedger(":memory:")
    try:
        ledger.ingest_cash_event(observed)
        ledger.ingest_cash_event(earlier)
        assert ledger.cash(PMUS).cash_events_usd == 10
        refund = deepcopy(activity)
        refund["accountBalanceChange"].update(status="ACCOUNT_BALANCE_CHANGE_STATUS_PARTIALLY_REFUNDED",
                                              updateTime="2026-12-04T19:00:00Z")
        ledger.ingest_cash_event(vs.decode_pmus_activity(refund))
        assert ledger.cash(PMUS).cash_event_ranges == ((0, 10),)
        assert ledger.cash(PMUS).cash_excl_collateral_usd is None
    finally:
        ledger.close()


def test_cash_migration_reconstructs_revisions_from_original_receipts(tmp_path, pmus_activities):
    from copy import deepcopy

    path = tmp_path / "v4-cash.sqlite"
    source = next(a for a in pmus_activities if a.get("accountBalanceChange", {}).get("status", "").endswith("_PENDING"))
    observed = vs.decode_pmus_activity(source)
    refund = deepcopy(source)
    refund["accountBalanceChange"].update(status="ACCOUNT_BALANCE_CHANGE_STATUS_PARTIALLY_REFUNDED",
                                          updateTime="2026-12-04T00:00:00Z")
    revised = vs.decode_pmus_activity(refund)
    ledger = ExecutionLedger(path)
    try:
        with ledger.transaction():
            first = ledger.record_observation(PMUS, "activities", source)
            second = ledger.record_observation(PMUS, "activities", {"activities": [refund]})
            ledger.conn.execute("DROP TABLE cash_events")
            ledger.conn.execute("""CREATE TABLE cash_events (
                venue TEXT, event_id TEXT, kind TEXT, amount_usd TEXT, status TEXT, credited INTEGER,
                exchange_ts_ms INTEGER, obs_id INTEGER, PRIMARY KEY(venue,event_id))""")
            ledger.conn.executemany("INSERT INTO cash_events VALUES(?,?,?,?,?,?,?,?)", [
                ("pmus", observed.event_id, observed.kind, "10", revised.status, 0, observed.exchange_ts_ms, first),
                ("pmus", "without-receipt", "withdrawal", "-3", revised.status, 0, None, None),
            ])
            ledger.conn.execute("UPDATE meta SET value='4' WHERE key='schema_version'")
    finally:
        ledger.close()
    for _ in range(2):
        ledger = ExecutionLedger(path)
        try:
            rows = ledger.conn.execute("SELECT revision_ns,obs_id FROM cash_events WHERE event_id=? ORDER BY revision_ns",
                                       (observed.event_id,)).fetchall()
            assert rows == [(observed.revision_ns, first), (revised.revision_ns, second)]
            assert ledger.cash_postings(PMUS) == {observed.event_id: ((0, 10),), "without-receipt": ((-3, 0),)}
            assert ledger.cash(PMUS).cash_events_usd is None
        finally:
            ledger.close()
    ledger = ExecutionLedger(path)
    try:
        completed = deepcopy(refund)
        completed["accountBalanceChange"].update(status="ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED",
                                                 updateTime="2026-12-05T00:00:00Z")
        ledger.ingest_cash_event(vs.decode_pmus_activity(completed))
        assert ledger.cash_postings(PMUS)[observed.event_id] == ((10, 10),)
    finally:
        ledger.close()


def test_conflicting_cash_evidence_controls_sizing_and_dispatch(tmp_path, pmus_activities):
    from copy import deepcopy
    from unittest.mock import Mock
    import httpx
    from semarb.growth.coverable_policy import ConcreteOrderLeg
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    body = _json("pmus_account_balances.json")
    observed = F("155.4499")
    lower = observed - 10
    source = next(a for a in pmus_activities if a.get("accountBalanceChange", {}).get("status", "").endswith("_PENDING"))
    conflict = deepcopy(source)
    conflict["accountBalanceChange"]["status"] = "ACCOUNT_BALANCE_CHANGE_STATUS_REJECTED"
    pulls, writes = [], []
    def reply(req):
        if req.method == "POST":
            writes.append(req.url.path)
            return httpx.Response(200, json={"id": "resting", "pending": True})
        if req.url.path == "/v1/portfolio/activities":
            pulls.append(req.url.path)
            return httpx.Response(200, json={"activities": [source], "eof": True})
        if req.url.path == "/v2/order/resting":
            return httpx.Response(404, json={})
        return httpx.Response(200, json={"/v1/account/balances": body,
            "/v1/portfolio/positions": _json("pmus_portfolio_positions.json"), "/v2/orders/open": {"orders": []}}[req.url.path])
    signer = Mock()
    signer.sign_headers.return_value = {}
    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        eng = UniversalExecutionEngine(creds=CredentialBundle(pmus=signer), http_client=client,
            ledger_path=tmp_path / "cash-funding.sqlite", execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
        try:
            l = eng.execution_ledger
            _ingest_pmus(l, pmus_activities)
            l.ingest_cash_event(vs.decode_pmus_activity(conflict))
            assert l.cash(PMUS).cash_excl_collateral_ranges == ((lower, lower), (observed, observed))
            assert eng.pmus_sizing_budget() == lower and pulls
            def submit(cost):
                leg = ConcreteOrderLeg(PMUS, "test", "buy_yes", F(2 * cost), F("0.5"), True)
                return eng._submit_pmus_v2_order(leg, dry_run=False, time_in_force="gtc", policy_id=f"cost-{cost}")[1]
            assert submit(150).outcome is SubmissionOutcome.NOT_SENT and not writes
            assert submit(145).outcome is SubmissionOutcome.ACCEPTED and len(writes) == 1
            body["balances"][0]["currentBalance"] = "150.4499"
            with pytest.raises(ValueError, match="do not reconcile"):
                eng.pmus_sizing_budget()
            body["balances"][0]["currentBalance"] = str(float(observed))
            later = deepcopy(source)
            later["accountBalanceChange"].update(status="ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED", updateTime="2026-12-05T09:00:00Z")
            l.ingest_cash_event(vs.decode_pmus_activity(later))
            assert eng.pmus_sizing_budget() == observed - 145
        finally:
            eng.close()


def test_rebate_reconciliation_tracks_the_balance_read_across_restart(tmp_path, pmus_activities, monkeypatch):
    from copy import deepcopy
    from unittest.mock import Mock
    import httpx
    import semarb.live.universal_executor as ue
    from semarb.live.auth import CredentialBundle, ExecutionMode

    original = next(a for a in pmus_activities if a["type"] == "ACTIVITY_TYPE_TAKER_FEE_REBATE")
    fact = vs.decode_pmus_activity(original)
    assert fact.posted == (F("21.50"), F("21.50"))
    start = vs._revision_ns("2026-12-05T12:00:00Z")
    clock = [start, start + 1000]
    monkeypatch.setattr(ue.time, "time_ns", lambda: clock.pop(0))
    state = {"balance": "155.4499", "extra": None, "failed": True}
    rejected = deepcopy(original)
    rejected["accountBalanceChange"].update(status="ACCOUNT_BALANCE_CHANGE_STATUS_REJECTED",
                                           updateTime="2026-12-05T12:00:01Z")
    def get(req):
        assert req.method == "GET"
        if req.url.path == "/v1/account/balances":
            return httpx.Response(200, json={"balances": [{"currency": "USD", "buyingPower": state["balance"], "marginRequirement": 0}]})
        if req.url.path == "/v1/portfolio/positions":
            return httpx.Response(200, json={"positions": {}})
        assert req.url.path == "/v1/portfolio/activities"
        assert req.url.params["types"] == "ACTIVITY_TYPE_TAKER_FEE_REBATE"
        if "cursor" not in req.url.params:
            return httpx.Response(200, json={"activities": [original], "nextCursor": "two"})
        if state["failed"]:
            return httpx.Response(429)
        return httpx.Response(200, json={"activities": [original, *([state["extra"]] if state["extra"] else [])], "eof": True})

    signer = Mock()
    signer.sign_headers.return_value = {}
    checkpoint = tmp_path / "checkpoint.json"
    with httpx.Client(transport=httpx.MockTransport(get)) as client:
        args = dict(creds=CredentialBundle(pmus=signer), execution_mode=ExecutionMode.READ_ONLY,
                    ledger_path=tmp_path / "account.sqlite", http_client=client)
        engine = ue.UniversalExecutionEngine(**args)
        try:
            incomplete = engine.reconcile_live_accounts_read_only()
            assert incomplete.rebates_credited_usd is None and incomplete.unattributed_cash_drift_usd is None
            assert engine.execution_ledger.cash_postings(PMUS, kind="taker_fee_rebate")[fact.event_id] == ((F("21.5"), F("21.5")),)
            engine.save_checkpoint(checkpoint)
        finally:
            engine.close()
        engine = ue.UniversalExecutionEngine(**args)
        try:
            assert engine.load_checkpoint(checkpoint)
            state.update(failed=False, extra=rejected)
            clock.extend([start + 2000, start + 3000])
            # The newer rejection postdates this balance, even though the activity lookup already sees it.
            rec = engine.reconcile_live_accounts_read_only()
            assert rec.rebates_credited_usd == 0 and rec.unattributed_cash_drift_usd == 0
            assert engine.scoreboard.historical_baseline_rebates_usd == 21.5
            state["balance"] = "133.9499"
            clock.extend([start + 2 * 10**9, start + 2 * 10**9 + 100])
            rec = engine.reconcile_live_accounts_read_only()
            assert rec.rebates_credited_usd == -21.5 and rec.unattributed_cash_drift_usd == 0
            engine.save_checkpoint(checkpoint)
        finally:
            engine.close()
        engine = ue.UniversalExecutionEngine(**args)
        try:
            assert engine.load_checkpoint(checkpoint)
            state["extra"] = deepcopy(rejected)
            state["extra"]["accountBalanceChange"]["status"] = "ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED"
            clock.extend([start + 3 * 10**9, start + 3 * 10**9 + 100])
            rec = engine.reconcile_live_accounts_read_only()
            assert rec.rebates_credited_usd is None and rec.unattributed_cash_drift_usd is None
            assert rec.unattributed_cash_drift_ranges_usd == ((-21.5, -21.5), (0.0, 0.0))
            assert engine.scoreboard.summary_dict()["rebate_credit_ranges_usd"] == [[-21.5, -21.5], [0, 0]]
            assert engine.scoreboard.historical_baseline_rebates_usd == 21.5
            assert engine.scoreboard.completed_trades_count == 0
        finally:
            engine.close()


def test_cash_change_uses_one_observation_time_for_all_postings():
    from semarb.live.execution_state import CashEvent

    ledger = ExecutionLedger(":memory:")
    try:
        for eid, earlier, later in (("a", 0, 3), ("b", 3, 0)):
            for ts, amount in ((1, earlier), (10, later)):
                ledger.ingest_cash_event(CashEvent(PMUS, eid, "rebate", F(3), "reported", (F(amount), F(amount)), 0, ts))
        # The source simultaneously moves the credit from b to a during the balance request.
        assert ledger.cash_change_since(PMUS, "rebate", (2, 3), (9, 11)) == (3, ((0, 0),), 2)
        assert ledger.cash_change_since(PMUS, "rebate", None, (9, 11)) == (0, ((3, 3),), 2)
    finally:
        ledger.close()


def test_recorded_fee_disagreement_survives_recovery_and_constrains_dispatch(tmp_path, pmus_activities):
    from copy import deepcopy
    from unittest.mock import Mock
    import httpx
    from semarb.growth.coverable_policy import ConcreteOrderLeg
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    order_id = "E3RJWNQ055P4"
    first, last = sorted((a for a in pmus_activities if a.get("trade", {}).get("id") in
                          {"E3RJWNQGH688", "E3RJWNQGH68B"}), key=lambda a: a["trade"]["id"])
    conflict = deepcopy(first)
    conflict["trade"]["aggressorExecution"]["commissionNotionalCollected"]["value"] = "0.03"
    revised = deepcopy(conflict)
    revised["trade"]["updateTime"] = "2026-12-03T19:08:56.000000001Z"
    instrument = vs.decode_pmus_activity(first).fill.instrument_id
    balance = _json("pmus_account_balances.json")
    opening = F("155.4499")
    # Leave the real six-contract order unsettled in this account window.
    net = opening - F("4.75")
    def set_balance(amount):
        for field in ("currentBalance", "buyingPower"):
            balance["balances"][0][field] = str(float(amount))
    activities = [first, conflict, last]
    writes = []
    def reply(req):
        if req.method == "POST":
            writes.append(req.url.path)
            if len(writes) == 1:
                return httpx.Response(200, json={"id": order_id, "executions": [a["trade"]["aggressorExecution"] for a in activities]})
            return httpx.Response(200, json={"id": "new-order", "pending": True})
        if req.url.path.startswith("/v2/order/"):
            return httpx.Response(404, json={})
        if req.url.path == "/v1/portfolio/activities":
            return httpx.Response(200, json={"activities": activities, "eof": True})
        return httpx.Response(200, json={"/v1/account/balances": balance, "/v2/orders/open": {"orders": []},
            "/v1/portfolio/positions": {"positions": ({instrument: {"netPositionDecimal": "6"}} if writes else {}), "eof": True}}[req.url.path])

    signer = Mock()
    signer.sign_headers.return_value = {}
    leg = ConcreteOrderLeg(PMUS, instrument, "buy_yes", F(6), F("0.78"), False)
    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        kwargs = dict(creds=CredentialBundle(pmus=signer), http_client=client,
            ledger_path=tmp_path / "fee-recovery.sqlite", execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
        engine = UniversalExecutionEngine(**kwargs)
        try:
            ledger = engine.execution_ledger
            ledger.ingest_cash_event(CashEvent(PMUS, "opening", "deposit", opening, "completed", (opening, opening), None))
            wire, sub = engine._submit_pmus_v2_order(leg, time_in_force="ioc", dry_run=False, policy_id="recorded-order")
            assert sub.confirmed_filled_qty == 6 and sub.has_complete_trade_detail and sub.avg_fill_price == F(".78")
            assert sub.fee_amounts == {F(".07"), F(".08")} and sub.fee_usd is None
            receipt = engine._order_receipt_if_deferred(sub, wire, policy_id="recorded-order", family="structural", floor=0)
            assert receipt.pending_instruction_id == sub.instruction_id and receipt.upfront_fees_usd is None
            assert receipt.disputed_fee_amounts_usd == (0.07, 0.08)
            set_balance(net)
        finally:
            engine.close()
        engine = UniversalExecutionEngine(**kwargs)
        try:
            ledger = engine.execution_ledger
            for page in ([last, first, conflict], [conflict, last, first, conflict]):
                activities[:] = page
                assert engine.recover_pmus_orders(full_account=True)
                assert ledger.unsettled_order_ids(PMUS) == [order_id]
                assert ledger.net_positions(PMUS) == {instrument: F(6)}
                assert ledger.cash(PMUS).fee_amounts == {F(".07"), F(".08")}
                tie = ledger.tie_out(PMUS, exchange_balance_usd=net, exchange_positions={instrument: F(6)}, balance_is_net_of_collateral=False)
                assert tie.cash_diff_ranges == ((F("-.01"), F("-.01")), (0, 0)) and tie.cash_diff_usd is None
            assert engine.pmus_sizing_budget() == net - F(".01")
            cost = F("150.695")
            costly = ConcreteOrderLeg(PMUS, "another", "buy_yes", 2 * cost, F(".50"), True)
            _, sub = engine._submit_pmus_v2_order(costly, time_in_force="gtc", dry_run=False, policy_id="above-lower")
            assert sub.outcome is SubmissionOutcome.NOT_SENT and len(writes) == 1
            activities[:] = [revised, first, conflict, last]
            assert engine.recover_pmus_orders(full_account=True)
            assert ledger.cash(PMUS).fees_usd == F(".08")
            assert ledger.unsettled_order_ids(PMUS) == []
            set_balance(net - F(".01"))
            allowable = ConcreteOrderLeg(PMUS, "another", "buy_yes", F(300), F(".50"), True)
            _, sub = engine._submit_pmus_v2_order(allowable, time_in_force="gtc", dry_run=False, policy_id="within-lower")
            assert sub.outcome is SubmissionOutcome.ACCEPTED and len(writes) == 2
        finally:
            engine.close()


def test_fee_migration_recovers_source_clocks_and_preserves_unattributed_values(tmp_path, pmus_activities):
    from copy import deepcopy
    source = next(a for a in pmus_activities if a.get("trade", {}).get("id") == "E3RJWNQGH688")
    conflict = deepcopy(source)
    conflict["trade"]["aggressorExecution"]["commissionNotionalCollected"]["value"] = "0.03"
    original = vs.decode_pmus_activity(source).fill
    path = tmp_path / "v5-fees.sqlite"
    ledger = ExecutionLedger(path)
    try:
        with ledger.transaction():
            obs = ledger.record_observation(PMUS, "activities", source)
            ledger.record_observation(PMUS, "activities", {"activities": [conflict], "eof": True})
            ledger.ingest_fill(original, obs_id=obs)
            ledger.ingest_fill(Fill(KALSHI, "old-order", "old-trade", "ticker", F(1), F(".55"),
                                    frozenset({FeeAssertion(F("-.01"))}), False, None))
            ledger.conn.execute("DROP TABLE fill_fees")
            ledger.conn.execute("ALTER TABLE fills ADD COLUMN fee_usd TEXT")
            ledger.conn.execute("UPDATE fills SET fee_usd=CASE venue WHEN 'pmus' THEN '1/50' ELSE '-1/100' END")
            ledger.conn.execute("UPDATE meta SET value='5' WHERE key='schema_version'")
    finally:
        ledger.close()
    for _ in range(2):
        ledger = ExecutionLedger(path)
        try:
            assert ledger.fills(PMUS)[0].fee_amounts == {F(".02"), F(".03")}
            assert len(ledger.fills(PMUS)[0].fee_assertions) == 2
            assert ledger.fills(KALSHI)[0].fee_assertions == {FeeAssertion(F("-.01"))}
            assert ledger.conn.execute("PRAGMA foreign_key_check").fetchall() == []
        finally:
            ledger.close()
    later = deepcopy(conflict)
    later["trade"]["updateTime"] = "2026-12-03T19:08:55.391283419Z"
    ledger = ExecutionLedger(path)
    try:
        ledger.ingest_fill(vs.decode_pmus_activity(later).fill)
        assert ledger.fills(PMUS)[0].fee_usd == F(".03")
    finally:
        ledger.close()


def test_partial_order_fee_reserve_uses_the_same_posting_as_spendable_cash(pmus_activities):
    from copy import deepcopy
    from unittest.mock import Mock
    import httpx
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine
    source = next(a for a in pmus_activities if a.get("trade", {}).get("id") == "E3RJWNQGH688")
    conflict = deepcopy(source)
    conflict["trade"]["aggressorExecution"]["commissionNotionalCollected"]["value"] = "0.03"
    fact = vs.decode_pmus_activity(source)
    fill = fact.fill
    balance = _json("pmus_account_balances.json")
    balance["balances"][0].update(buyingPower="98.42", currentBalance="98.42")
    def get(req):
        assert req.method == "GET"
        if req.url.path.startswith("/v2/order/"):
            return httpx.Response(404)
        bodies = {"/v1/portfolio/activities": {"activities": [source, conflict], "eof": True},
                  "/v1/portfolio/positions": {"positions": {fill.instrument_id: {"netPositionDecimal": "2"}}, "eof": True},
                  "/v2/orders/open": {"orders": [source["trade"]["aggressorExecution"]["order"]]},
                  "/v1/account/balances": balance}
        return httpx.Response(200, json=bodies[req.url.path])
    signer = Mock()
    signer.sign_headers.return_value = {}
    with httpx.Client(transport=httpx.MockTransport(get)) as client:
        eng = UniversalExecutionEngine(creds=CredentialBundle(pmus=signer), http_client=client,
            execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN, ledger_path=":memory:")
        try:
            db = eng.execution_ledger
            db.ingest_cash_event(CashEvent(PMUS, "opening", "deposit", F(100), "completed", (F(100), F(100)), None))
            decision = db.record_decision(policy="test", commit_sha="", action={}, state={})
            inst = db.record_order_intent(venue=PMUS, decision_id=decision, path="/v2/orders", client_key="partial", payload={},
                instrument_id=fill.instrument_id, side="buy_yes", limit_price=fact.order.limit_price, requested_qty=F(6),
                time_in_force="gtc", post_only=False, fee_reserve_usd=F(".10"))
            body = {"id": fill.order_id, "executions": [a["trade"]["aggressorExecution"] for a in (source, conflict)]}
            obs = db.record_observation(PMUS, "post_order", body)
            db.record_submission_result(inst, vs.decode_pmus_create_order_response(200, body, requested_qty=F(6),
                                                                                  instrument_id=fill.instrument_id), obs)
            assert eng.pmus_sizing_budget() == F("98.41") - (4 * fact.order.limit_price + F(".07"))
        finally:
            eng.close()


def test_unpriced_fee_preserves_trade_and_avoids_a_zero_cash_default():
    order = _v2_order("ORDER_STATE_FILLED", "10", "0")
    del order["commissionNotionalTotalCollected"]
    record = _v2_fill(order, "10", "T1", "EXECUTION_TYPE_FILL")
    record["commissionNotionalCollected"] = {"value": "0.10", "currency": "EUR"}
    sub = _post(200, {"id": "ORD1", "executions": [record]})
    assert sub.has_complete_trade_detail and sub.fee_usd is None
    ledger = ExecutionLedger(":memory:")
    try:
        ledger.ingest_submission(sub)
        assert ledger.net_positions(PMUS) == {"mkt": 10}
        assert ledger.cash(PMUS).cash_excl_collateral_ranges == ()
        assert ledger.cash(PMUS).cash_excl_collateral_usd is None
    finally:
        ledger.close()


def test_unrelated_trade_refresh_preserves_disputed_order_total(tmp_path, pmus_activities):
    from copy import deepcopy
    first, last = sorted((a for a in pmus_activities if a.get("trade", {}).get("id") in
                          {"E3RJWNQGH688", "E3RJWNQGH68B"}), key=lambda a: a["trade"]["id"])
    disputed = deepcopy(last)
    disputed["trade"]["aggressorExecution"]["order"]["commissionNotionalTotalCollected"]["value"] = "0.09"
    refresh = deepcopy(first)
    refresh["trade"]["updateTime"] = "2026-12-03T19:09:00Z"
    path = tmp_path / "order-fee.sqlite"
    for batch in ([disputed, first, last], [refresh, last, disputed, refresh]):
        ledger = ExecutionLedger(path)
        try:
            _ingest_pmus(ledger, batch)
            assert ledger.cash(PMUS).fee_amounts == {F(".07"), F(".09")}
            assert [abs(f.yes_qty) for f in sorted(ledger.fills(PMUS), key=lambda f: f.trade_id)] == [2, 4]
            if refresh in batch:
                assert ledger.unsettled_order_ids(PMUS) == ["E3RJWNQ055P4"]
        finally:
            ledger.close()


def test_imported_single_order_total_dispute_stays_in_recovery_and_reserves_cash(tmp_path, pmus_activities):
    from copy import deepcopy
    from unittest.mock import Mock

    import httpx

    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    oid = "E3RJWNQ055P4"
    first, last = sorted((a for a in pmus_activities if a.get("trade", {}).get("id") in
                          {"E3RJWNQGH688", "E3RJWNQGH68B"}), key=lambda a: a["trade"]["id"])
    conflict = deepcopy(last)
    conflict["trade"]["aggressorExecution"]["order"]["commissionNotionalTotalCollected"]["value"] = "0.09"
    correction = deepcopy(last["trade"]["aggressorExecution"]["order"])
    correction.pop("last_transact_time_ms", None)
    correction["lastTransactTime"] = "2026-12-03T19:09:00Z"
    position = vs.decode_pmus_activity(first).fill.instrument_id
    balance = _json("pmus_account_balances.json")
    balance["balances"][0].update(buyingPower="95.25", currentBalance="95.25")
    hits = []
    corrected = False

    def reply(req):
        assert req.method == "GET"
        if req.url.path == f"/v2/order/{oid}":
            hits.append(req.url.path)
            return httpx.Response(200, json={"order": correction}) if corrected else httpx.Response(404)
        return httpx.Response(200, json={
            "/v1/account/balances": balance,
            "/v1/portfolio/positions": {"positions": {position: {"netPositionDecimal": "6"}}, "eof": True},
            "/v2/orders/open": {"orders": []},
            "/v1/portfolio/activities": {"activities": [conflict, first, conflict], "eof": True},
        }[req.url.path])

    path = tmp_path / "imported-fee.sqlite"
    ledger = ExecutionLedger(path)
    try:
        ledger.ingest_cash_event(CashEvent(PMUS, "opening", "deposit", F(100), "completed", (F(100), F(100)), None))
        _ingest_pmus(ledger, [conflict, first, conflict])
        assert ledger.conn.execute("SELECT count(*) FROM instructions").fetchone()[0] == 0
        assert ledger.unsettled_order_ids(PMUS) == [oid]
    finally:
        ledger.close()

    signer = Mock()
    signer.sign_headers.return_value = {}
    with httpx.Client(transport=httpx.MockTransport(reply)) as client:
        engine = UniversalExecutionEngine(creds=CredentialBundle(pmus=signer), http_client=client,
            ledger_path=path, execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN)
        try:
            ledger = engine.execution_ledger
            assert engine.pmus_sizing_budget() == F("95.23")
            assert hits == [f"/v2/order/{oid}"]
            assert ledger.cash(PMUS).fee_amounts == {F(".07"), F(".09")}
            assert ledger.unsettled_order_ids(PMUS, order_id=oid) == [oid]
            assert ledger.order_knowledge(PMUS, oid).filled_by_trades == 6
            corrected = True
            assert engine.recover_pmus_orders(order_id=oid)
            assert ledger.unsettled_order_ids(PMUS) == []
            assert engine.pmus_sizing_budget() == F("95.25")
        finally:
            engine.close()


def test_quote_priors_require_authorized_loss_and_record_both_propensities(tmp_path):
    from dataclasses import replace
    from unittest.mock import Mock

    import httpx

    from semarb.growth.coverable_policy import (
        CalibrationKind, ConcreteOrderLeg, FundedPolicy, PartialFillContingency, QuoteExploration,
    )
    from semarb.live.auth import CredentialBundle, ExecutionMode
    from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine

    prior = QuoteExploration(F("0.50"), F("1/3"))
    leg = ConcreteOrderLeg(PMUS, "probe-asset", "buy_yes", F(1), F(".4"), True, buying_power_usd=F(".4"))
    policy = FundedPolicy.from_scenario_payoffs(
        policy_id="own-probe", strategy_family="shared_bp_orthogonal_maker", category="test",
        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR, existing_lots=(), order_legs=(leg,),
        partial_fill_plan=PartialFillContingency("single_leg_atomic", .4, ""),
        scenario_net_pnls_usd=(-.4, 0, .6), reference_law=None, initial_wealth_usd=100,
        quote_exploration=prior,
    )
    with httpx.Client(transport=httpx.MockTransport(lambda request: pytest.fail(f"unexpected transport {request.method}"))) as client:
        engine = UniversalExecutionEngine(creds=CredentialBundle(pmus=Mock()), http_client=client,
            execution_mode=ExecutionMode.LIVE_ARMED, arm_token=LIVE_ARM_TOKEN, quote_exploration=prior, ledger_path=":memory:")
        try:
            public_proxy = replace(policy, calibration_kind=CalibrationKind.EMPIRICAL_CALIBRATED, quote_exploration=None)
            receipt = engine.execute_passive_shared_bp_policy(public_proxy, dry_run=False)
            assert receipt.block_reason == "own_quote_calibration_required"
            oversized = replace(policy, order_legs=(replace(leg, quantity=F(2)),))
            assert engine.execute_passive_shared_bp_policy(oversized, dry_run=False).block_reason == "quote_exploration_loss_exceeds_budget"
        finally:
            engine.close()

    path = tmp_path / "probe.sqlite"
    engine = UniversalExecutionEngine(quote_exploration=prior, ledger_path=path)
    assignments = {}
    try:
        for j in range(16):
            receipt = engine.execute_passive_shared_bp_policy(policy, authorization_id=f"probe-{j}", dry_run=True, now_ms=j)
            assignments[j] = receipt.status
        assert set(assignments.values()) == {"passive_shared_bp_resting", "exploration_abstain"}
        assert dict(engine.execution_ledger.conn.execute("SELECT DISTINCT arm,assignment_prob FROM decisions")) == {
            "quote": "1/3", "abstain": "2/3",
        }
        assert not engine.execution_ledger.fills(PMUS) and engine.scoreboard.completed_trades_count == 0
    finally:
        engine.close()
    restarted = UniversalExecutionEngine(quote_exploration=prior, ledger_path=path)
    try:
        control = next(j for j, status in assignments.items() if status == "exploration_abstain")
        assert restarted.execute_passive_shared_bp_policy(
            policy, authorization_id=f"probe-{control}", dry_run=True, now_ms=100,
        ).status == "exploration_abstain"
        assert restarted.execution_ledger.conn.execute("SELECT count(*) FROM decisions").fetchone()[0] == len(assignments)
    finally:
        restarted.close()
