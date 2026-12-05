"""Tests for the polymorphic `s1-lab` seam adapter (`s1_seam.py`) and strictly
read-only live/tape Pillars 2–5 shadow benchmark (`shadow_benchmark.py`).
"""

from __future__ import annotations

from fractions import Fraction
import inspect
from pathlib import Path
from typing import Any, Mapping, Sequence

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel, solve_clash, verify_certificate
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth import (
    AnytimeFillTiltLearner,
    CredalAmbiguitySpec,
    S1BeliefPacket,
    S1SeamAdapter,
    SeamContract,
    ShadowGrowthStreamAnalyzer,
    WorldAtom,
    benchmark_from_tape,
    build_directional_ladder_packet,
    build_mutually_exclusive_packet,
    evaluate_s1_packet,
    kl_divergence,
    materialize_credal_laws,
)
import semarb.growth.shadow_benchmark as shadow_mod
from semarb.live.feeds import AssetPriceTerms, LiveBookSnapshot, LiveTradePrint


def _ladder(bid: str, ask: str, qty: str = "100") -> OrderBookLadder:
    return OrderBookLadder(
        asks=(PriceLevel(Fraction(ask), Fraction(qty)),),
        bids=(PriceLevel(Fraction(bid), Fraction(qty)),),
    )


def test_clash_projection_retains_shared_fractional_worlds_and_executable_books():
    from dataclasses import replace

    values = (Fraction(1, 4), Fraction(3, 4))
    low = SeamContract("buy", VenueKind.PMUS, values)
    high = SeamContract("sell", VenueKind.KALSHI, values)
    signal = SeamContract("source", VenueKind.PM_INTL_SIGNAL, values)
    packet = S1BeliefPacket(
        "shared-reading", (WorldAtom("first"), WorldAtom("revised")), (low, high, signal), (0.5, 0.5),
        ambiguity=CredalAmbiguitySpec(explicit_laws=((1, 0), (0, 1)), is_non_convex_family=True),
    )
    books = {low.key: _ladder(".35", ".40", "5"), high.key: _ladder(".50", ".55", "5"),
             signal.key: _ladder(".9", ".91", "5")}
    market = packet.clash_market(books)
    assert len(market.instruments) == 2
    certificate = solve_clash(market)
    verify_certificate(market, certificate)
    assert certificate.surplus == Fraction(1, 2)

    # The revised reading permits a higher seller obligation in a shared world.
    widened = replace(packet, contracts=(low, replace(high, payoff_hi_by_world=(Fraction(1, 2), values[1]))))
    assert solve_clash(widened.clash_market(books)).surplus == 0


def _book(
    venue: VenueKind,
    market_id: str,
    bid: str,
    ask: str,
    ts_ms: int,
    *,
    qty: str = "50",
    event_id: str = "ev1",
    expiry_iso: str = "2026-12-05T00:00:00Z",
    price_terms: AssetPriceTerms | None = None,
    executable: bool = True,
) -> LiveBookSnapshot:
    lad = _ladder(bid, ask, qty)
    return LiveBookSnapshot(
        venue=venue,
        market_id=market_id,
        event_id=event_id,
        title=market_id,
        raw_ladder=lad,
        fee_adjusted_ladder=lad,
        venue_ts_ms=ts_ms,
        recv_ts_ms=ts_ms,
        mono_ns=ts_ms * 1_000_000,
        executable=executable,
        price_terms=price_terms,
        metadata={"end_date": expiry_iso},
    )


# --------------------------------------------------------------------------- #
# 1. Polymorphic s1-lab Seam Tests
# --------------------------------------------------------------------------- #


def test_s1_seam_enforces_pm_intl_signal_non_executability() -> None:
    """`PM_INTL_SIGNAL` can NEVER enter executable levels even with a massive price dislocation."""
    worlds = (WorldAtom("no"), WorldAtom("yes"))
    c_kalshi = SeamContract(
        contract_id="KALSHI-A",
        venue=VenueKind.KALSHI,
        payoff_by_world=(Fraction(0), Fraction(1)),
        executable=True,
    )
    # Even if caller attempts executable=True on PM_INTL_SIGNAL, SeamContract hard-locks it False!
    c_intl = SeamContract(
        contract_id="PM-INTL-A",
        venue=VenueKind.PM_INTL_SIGNAL,
        payoff_by_world=(Fraction(0), Fraction(1)),
        executable=True,
    )
    assert c_intl.executable is False

    pkt = S1BeliefPacket(
        packet_id="cross_venue_guard",
        worlds=worlds,
        contracts=(c_kalshi, c_intl),
        p_s1=(0.5, 0.5),
        ambiguity=CredalAmbiguitySpec(kl_radius=0.02),
    )
    ev = evaluate_s1_packet(
        pkt,
        books_by_contract={
            "KALSHI-A": _ladder("0.49", "0.51", "50"),
            # Huge fake arbitrage on non-executable PM_INTL_SIGNAL (ask 0.10!)
            "PM-INTL-A": _ladder("0.09", "0.10", "500"),
        },
        venue_budgets={VenueKind.KALSHI: Fraction(100), VenueKind.PM_INTL_SIGNAL: Fraction(1000)},
        initial_wealth=Fraction(100),
    )
    assert ev.executable_contract_ids == ("KALSHI-A",)
    assert ev.ignored_non_executable_ids == ("PM-INTL-A",)
    assert ev.unified_linear_result.primal_value <= 1e-9
    assert ev.unified_linear_result.duality_gap < 1e-8
    assert ev.robust_log_growth_result.duality_gap < 1e-6


def test_s1_seam_kl_ball_laws_respect_exact_kl_radius() -> None:
    """Every exponential-tilt law generated by `materialize_credal_laws` sits on/inside the KL ball."""
    eps = 0.05
    pkt = build_mutually_exclusive_packet(
        packet_id="me_kl_test",
        venue=VenueKind.PMUS,
        contract_ids=[f"c{i}" for i in range(4)],
        market_mids=[Fraction(25, 100)] * 4,
        exhaustive=True,
        kl_radius=eps,
    )
    laws = materialize_credal_laws(pkt)
    assert len(laws) >= 5
    for q in laws:
        assert abs(sum(q) - 1.0) < 1e-9
        assert kl_divergence(q, pkt.p_s1) <= eps + 1e-7


def test_s1_seam_8way_mutually_exclusive_exhaustive_vs_non_exhaustive() -> None:
    """8-way mutually exclusive event (beyond old n<=6 cutoff!):
    - exhaustive=True with sum(bids) > 1 certifies exact short-all-YES overround & 8x clearing margin compression;
    - exhaustive=False adds `other_unlisted` world (still shortable safely because other pays 0 on every leg!).
    """
    cids = [f"PMUS-UFC-{i}" for i in range(8)]
    # Each outcome has bid 0.15, ask 0.16 -> sum of bids = 1.20 > 1.00 (20% guaranteed short-all-YES overround!)
    books = {cid: _ladder("0.15", "0.16", "20") for cid in cids}
    pkt_exh = build_mutually_exclusive_packet(
        packet_id="ufc_8way_exh",
        venue=VenueKind.PMUS,
        contract_ids=cids,
        market_mids=[Fraction(1, 8)] * 8,
        exhaustive=True,
        kl_radius=0.01,
    )
    ev = evaluate_s1_packet(
        pkt_exh,
        books_by_contract=books,
        venue_budgets={VenueKind.PMUS: Fraction(500)},
        initial_wealth=Fraction(500),
        max_levels_per_side=1,
    )
    assert len(ev.executable_contract_ids) == 8
    assert ev.unified_linear_result.primal_value > 0.0
    assert ev.unified_linear_result.duality_gap < 1e-7
    assert ev.robust_log_growth_result.primal_log_growth > 0.0
    assert ev.robust_log_growth_result.duality_gap < 1e-5
    # Partial-fill certificate must evaluate cleanly on >6 active legs without cutoff!
    assert ev.worst_partial_fill_pnl_usd is not None
    assert ev.partial_fill_certificate is not None

    # Non-exhaustive packet appends explicit `other_unlisted` world
    pkt_open = build_mutually_exclusive_packet(
        packet_id="ufc_8way_open",
        venue=VenueKind.PMUS,
        contract_ids=cids,
        market_mids=[Fraction(1, 10)] * 8,
        exhaustive=False,
    )
    assert len(pkt_open.worlds) == 9
    assert pkt_open.worlds[-1].world_id == "other_unlisted"
    assert all(c.payoff_by_world[-1] == Fraction(0) for c in pkt_open.contracts)


def test_s1_seam_directional_ladder_and_adapter_protocol() -> None:
    """Directional strike ladder compiles exact step payoffs and satisfies `S1SeamAdapter` protocol."""

    class _DummyAdapter:
        @property
        def adapter_name(self) -> str:
            return "dummy_rulebook_adapter"

        def emit_packets(self, context: Mapping[str, Any]) -> Sequence[S1BeliefPacket]:
            return (
                build_directional_ladder_packet(
                    packet_id="btc_ladder_test",
                    venue=VenueKind.PMUS,
                    strikes_ascending=[
                        ("BTC-90K", Fraction(90_000), Fraction(70, 100)),
                        ("BTC-95K", Fraction(95_000), Fraction(50, 100)),
                        ("BTC-100K", Fraction(100_000), Fraction(30, 100)),
                    ],
                    kl_radius=0.01,
                ),
            )

    adapter = _DummyAdapter()
    assert isinstance(adapter, S1SeamAdapter)
    pkt = adapter.emit_packets({})[0]
    assert len(pkt.worlds) == 4
    # Contract 0 (>=90k) pays 1 in worlds 1,2,3; Contract 2 (>=100k) pays 1 only in world 3
    assert pkt.contracts[0].payoff_by_world == (Fraction(0), Fraction(1), Fraction(1), Fraction(1))
    assert pkt.contracts[2].payoff_by_world == (Fraction(0), Fraction(0), Fraction(0), Fraction(1))

    # Strike inversion: ask(90k)=0.52 < bid(100k)=0.58 => strictly positive riskless spread arb!
    books = {
        "BTC-90K": _ladder("0.50", "0.52", "40"),
        "BTC-95K": _ladder("0.48", "0.54", "40"),
        "BTC-100K": _ladder("0.58", "0.60", "40"),
    }
    learner = AnytimeFillTiltLearner(num_scenarios=4, alpha=0.05)
    for w in (0, 1, 1, 2, 2, 3):
        learner.observe(w)

    ev = evaluate_s1_packet(
        pkt,
        books_by_contract=books,
        venue_budgets={VenueKind.PMUS: Fraction(200)},
        initial_wealth=Fraction(200),
        learner=learner,
    )
    assert ev.unified_linear_result.primal_value > 0.0
    assert ev.unified_linear_result.duality_gap < 1e-7
    assert ev.robust_log_growth_result.primal_log_growth > 0.0
    assert ev.robust_log_growth_result.duality_gap < 1e-5


# --------------------------------------------------------------------------- #
# 2. Strictly Read-Only Shadow Benchmark Tests (Synthetic + Live Tape Replay)
# --------------------------------------------------------------------------- #


def test_shadow_benchmark_is_strictly_read_only_no_order_imports() -> None:
    """Verify at source level that shadow_benchmark never imports order executors/routers."""
    src = inspect.getsource(shadow_mod)
    for forbidden in (
        "UnifiedExecutionRouter",
        "PolymarketUSExecutor",
        "KalshiExecutor",
        "place_order",
        "submit_order",
        "cancel_order",
    ):
        assert forbidden not in src


def test_shadow_benchmark_synthetic_two_venue_shocks_and_tranche_recycling() -> None:
    """End-to-end deterministic stream testing:
    - PMUS + Kalshi passive shadow fills (trade-through & book-crossed) + markout + exit,
    - Marshall-Olkin common-shock overstatement > 1.0 when markets A & B co-move vs orthogonal C,
    - Occupation compression > 1.0 (active exit << time-to-expiry),
    - Directional ladder clearing margin = 0 and multi-tranche self-financing recycling,
    - Zero-gap two-venue Semi-Markov log-growth + Davis-Norman transfer wedge.
    """
    az = ShadowGrowthStreamAnalyzer(
        markout_horizon_ms=2_000,
        shock_bucket_ms=1_000,
        default_expiry_s=7_200.0,
    )
    t0 = 1_796_300_000_000  # ms

    # Markets A & B on PMUS form a directional ladder with an inverted strike spread!
    pt_low = AssetPriceTerms(kind="above", lower=Fraction(90_000), asset="BTC", expiry_iso="2026-12-05T00:00:00Z")
    pt_high = AssetPriceTerms(kind="above", lower=Fraction(95_000), asset="BTC", expiry_iso="2026-12-05T00:00:00Z")

    # Initial snapshots at t0 (including a non-executable PM_INTL signal that MUST be ignored!)
    az.ingest_event(_book(VenueKind.PMUS, "PMUS-BTC-90K", "0.52", "0.55", t0, price_terms=pt_low))
    az.ingest_event(_book(VenueKind.PMUS, "PMUS-BTC-95K", "0.60", "0.64", t0, price_terms=pt_high))
    az.ingest_event(_book(VenueKind.KALSHI, "KALSHI-ETH-3000", "0.45", "0.49", t0))
    az.ingest_event(_book(VenueKind.PM_INTL_SIGNAL, "PM-INTL-NOISE", "0.10", "0.11", t0, executable=False))

    # Synchronized common shocks hitting PMUS-BTC-90K and PMUS-BTC-95K in the SAME 1s buckets
    for k in range(1, 6):
        ts = t0 + k * 10_000
        # Trade-through fills on both PMUS legs simultaneously at ts
        az.ingest_event(LiveTradePrint(VenueKind.PMUS, "PMUS-BTC-90K", Fraction("0.51"), Fraction(10), "sell", ts, ts, ts * 1_000_000))
        az.ingest_event(LiveTradePrint(VenueKind.PMUS, "PMUS-BTC-95K", Fraction("0.65"), Fraction(10), "buy", ts, ts + 200, (ts + 200) * 1_000_000))
        # Post-fill recovery 3s later -> favorable markout & completed active exit (tau ~ 3s << 7200s!)
        az.ingest_event(_book(VenueKind.PMUS, "PMUS-BTC-90K", "0.54", "0.55", ts + 3_000, price_terms=pt_low))
        az.ingest_event(_book(VenueKind.PMUS, "PMUS-BTC-95K", "0.60", "0.63", ts + 3_000, price_terms=pt_high))
        # Re-establish inverted ladder depth on final tick
        az.ingest_event(_book(VenueKind.PMUS, "PMUS-BTC-90K", "0.52", "0.55", ts + 5_000, qty="300", price_terms=pt_low))
        az.ingest_event(_book(VenueKind.PMUS, "PMUS-BTC-95K", "0.60", "0.64", ts + 5_000, qty="300", price_terms=pt_high))

        # Orthogonal idiosyncratic fill on Kalshi in a DIFFERENT 1s bucket (ts + 7_000)
        ts_k = ts + 7_000
        az.ingest_event(LiveTradePrint(VenueKind.KALSHI, "KALSHI-ETH-3000", Fraction("0.44"), Fraction(10), "sell", ts_k, ts_k, ts_k * 1_000_000))
        az.ingest_event(_book(VenueKind.KALSHI, "KALSHI-ETH-3000", "0.47", "0.50", ts_k + 2_500))
        az.ingest_event(_book(VenueKind.KALSHI, "KALSHI-ETH-3000", "0.45", "0.49", ts_k + 4_000))

    rep = az.build_report(source="synthetic_unit", balances_usd={"pmus": 50.0, "kalshi": 50.0})

    # PM_INTL_SIGNAL was strictly excluded
    assert rep.markets_tracked == 3
    assert set(rep.venues_observed) == {"kalshi", "pmus"}

    # Dinkelbach breadth & occupation compression
    assert rep.dinkelbach_active_exit_spread.optimal_growth_rate_per_s > 0.0
    assert rep.occupation_compression_multiplier > 10.0
    assert len(rep.dinkelbach_active_exit_spread.breadth_curve) >= 2

    # Marshall-Olkin common-shock detection
    mo = rep.common_shock_overlap
    assert mo.multi_market_shock_buckets >= 5
    assert mo.naive_overstatement_ratio > 1.0
    assert mo.effective_orthogonal_count < mo.raw_opportunity_count

    # Anytime-valid fill-tilt learner
    ft = rep.anytime_fill_tilt
    assert ft.total_fill_observations >= 10
    assert ft.kl_ball_radius > 0.0
    assert ft.robust_log_growth_duality_gap is not None
    assert ft.robust_log_growth_duality_gap < 1e-5

    # Directional ladder clearing margin + multi-tranche self-financing recycling!
    ladders = [c for c in rep.structural_clusters if c.structure == "directional_ladder"]
    assert len(ladders) == 1
    lad = ladders[0]
    assert lad.clearing_margin_unit_basket == 0.0
    assert lad.tranche_recycling_found is True
    assert lad.tranche_count >= 2
    assert lad.tranche_growth_multiple is not None and lad.tranche_growth_multiple > 1.0
    assert lad.s1_unified_duality_gap is not None and lad.s1_unified_duality_gap < 1e-7
    assert lad.s1_robust_duality_gap is not None and lad.s1_robust_duality_gap < 1e-5

    # Two-venue Semi-Markov log-growth strong LP duality
    sm = rep.semi_markov_two_venue
    assert sm is not None
    assert sm.duality_gap < 1e-9
    assert sm.optimal_growth_rate_per_s > 0.0


def test_shadow_benchmark_replays_recorded_sqlite_tape() -> None:
    """Replay a real recorded SQLite tape if present in `data/tapes/`."""
    tape = Path("data/tapes/stream_20261203T085546Z.sqlite")
    if not tape.exists():
        pytest.skip("recorded live tape not present in workspace")
    rep = benchmark_from_tape(tape)
    assert rep.total_events_processed > 100
    assert rep.markets_tracked >= 1
    assert rep.observation_seconds > 10.0
    assert rep.common_shock_overlap.total_active_buckets >= 0
    assert rep.dinkelbach_active_exit_spread.optimal_growth_rate_per_s >= 0.0
