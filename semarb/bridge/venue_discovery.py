"""3-Venue 7-Way Order-Symmetric Discovery Bridge into Wave 2C N4 Clash & Wave 3A Dated Arbitrage.

Bridges ``scenario-ledger``'s live 3-venue catalog / three-layer verbatim legal
assembly / order-symmetric 7-way entailment readings (``classify.py``) directly
into ``semarb``'s exact rational ``DatedClashMarket`` and credible-set phantom-trap
auditor:

1. Reproduces ``classify.py``'s exact ``ab``/``ba`` orientation, geometric
   pooling ``sqrt(p_ab * p_ba)``, 4 elementary truth-table marginals, and
   asymmetric ``KNEE`` commit bars.
2. Closes BOTH real-world arbitrage gaps left open by ``classify.py`` alone:
   - **Residual semantic tail traps (5–12% mass below ``KNEE``):** Screens every
     plausible rival relation in ``pool`` with ``p_pool[k] >= min_rival_prob``
     via exact cross-evaluation of the candidate dated fills, emitting a
     prioritized ``SourceInquiryTicket`` whenever a plausible rival turns a
     claimed arbitrage into a phantom loss.
   - **Venue dispute-clause asymmetries (``Kalshi 6.3(c)/(e)`` vs ``PMUS 10.5(a)``
     vs ``PM_INTL UMA 50-50``):** Models pre-collapse ``N4.kRule`` dispute boxes
     explicitly rather than conditioning out exchange administrative fallbacks.
3. Enforces real-world US trading constraints: ``PM_INTL_SIGNAL`` is strictly
   non-executable (``executable=False``), serving purely as a read-only pricing
   and disagreement signal while certified trades execute strictly across
   ``KALSHI``, ``PMUS``, ``PERP``, ``OPRA_SINGLE``, and ``OPRA_COB``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import sqlite3
from typing import Mapping, Sequence

from semarb.compiler.disagreement import SourceInquiryTicket
from semarb.core.clash_duality import Instrument, OrderBookLadder
from semarb.core.epistemic import B3, Number, PayoffInterval, Settlement, VenueDisputeMap, as_fraction
from semarb.core.factor_graph import SemanticFactorGraph, World
from semarb.dynamic.dated_filtration import (
    CollateralMode,
    DatedArbitrageCertificate,
    DatedClashMarket,
    DatedInstrument,
    VenueKind,
    solve_dated_clash,
)


SEVEN_KEYS: tuple[str, ...] = (
    "equivalent",
    "a_implies_b",
    "b_implies_a",
    "negation",
    "mutually_exclusive",
    "collectively_exhaustive",
    "logically_independent",
)
_SWAP = {"a_implies_b": "b_implies_a", "b_implies_a": "a_implies_b"}


@dataclass(frozen=True, slots=True)
class KneeBars:
    """Order-symmetric commit bars matching ``scenario-ledger/harness/derive/classify.py``."""

    implication_pooled: float = 0.88
    implication_each: float = 0.82
    exhaustion_pooled: float = 0.91
    exhaustion_each: float = 0.86


DEFAULT_KNEE_BARS = KneeBars()


@dataclass(frozen=True, slots=True)
class OrderSymmetricReading:
    """Exact geometrically pooled 7-way reading over both statement orders ``(ab, ba)``."""

    knee_relation: str
    ab: Mapping[str, float]
    ba_oriented: Mapping[str, float]
    pooled: Mapping[str, float]
    marginals_ab: Mapping[str, float]
    marginals_ba: Mapping[str, float]
    marginals_pool: Mapping[str, float]

    def credible_relations(self, *, min_prob: float = 0.05) -> tuple[tuple[str, float], ...]:
        """All 7-way relations carrying at least ``min_prob`` pooled mass, sorted descending."""
        ranked = sorted(self.pooled.items(), key=lambda kv: (-kv[1], kv[0]))
        kept = [(k, v) for k, v in ranked if v >= min_prob]
        return tuple(kept if kept else ranked[:1])


@dataclass(frozen=True, slots=True)
class VenueRuleProfile:
    """Exchange settlement, collateral, and dispute-fallback profile (from verbatim venue rulebooks)."""

    venue: VenueKind
    executable: bool
    collateral_mode: CollateralMode
    u_gap_target: B3
    dispute_band: PayoffInterval
    rulebook_ref: str


VENUE_PROFILES: dict[VenueKind, VenueRuleProfile] = {
    VenueKind.KALSHI: VenueRuleProfile(
        venue=VenueKind.KALSHI,
        executable=True,
        collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY,
        u_gap_target=B3.F,
        dispute_band=PayoffInterval(Fraction(2, 10), Fraction(8, 10)),
        rulebook_ref="KalshiEX Rulebook v1.31 Rules 6.3(c), 6.3(e), 7.2(b), 7.2(c)",
    ),
    VenueKind.PMUS: VenueRuleProfile(
        venue=VenueKind.PMUS,
        executable=True,
        collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY,
        u_gap_target=B3.F,
        dispute_band=PayoffInterval(Fraction(2, 10), Fraction(8, 10)),
        rulebook_ref="Polymarket US Rulebook Rules 1.5, 10.3(b), 10.4, 10.5(a)",
    ),
    VenueKind.PM_INTL_SIGNAL: VenueRuleProfile(
        venue=VenueKind.PM_INTL_SIGNAL,
        executable=False,  # US-restricted: strictly read-only signal / credal reference!
        collateral_mode=CollateralMode.FULLY_COLLATERALIZED_BINARY,
        u_gap_target=B3.disp,
        dispute_band=PayoffInterval(Fraction(1, 2), Fraction(1, 2)),
        rulebook_ref="Polymarket Intl UMA 50-50 split / clarifications (NON-EXECUTABLE SIGNAL)",
    ),
    VenueKind.PERP: VenueRuleProfile(
        venue=VenueKind.PERP,
        executable=True,
        collateral_mode=CollateralMode.MARGINED_SIGNED,
        u_gap_target=B3.F,
        dispute_band=PayoffInterval(Fraction(0), Fraction(1)),
        rulebook_ref="Perpetual swap funding & mark-price index spec",
    ),
    VenueKind.OPRA_SINGLE: VenueRuleProfile(
        venue=VenueKind.OPRA_SINGLE,
        executable=True,
        collateral_mode=CollateralMode.UNCOLLATERALIZED,
        u_gap_target=B3.F,
        dispute_band=PayoffInterval(Fraction(0), Fraction(1)),
        rulebook_ref="OCC / OPRA single-leg option contract rules",
    ),
    VenueKind.OPRA_COB: VenueRuleProfile(
        venue=VenueKind.OPRA_COB,
        executable=True,
        collateral_mode=CollateralMode.ATOMIC_COB,
        u_gap_target=B3.F,
        dispute_band=PayoffInterval(Fraction(0), Fraction(1)),
        rulebook_ref="OPRA atomic Complex Order Book (COB) multi-leg spread spec",
    ),
}


def _orient_ba(ba: Mapping[str, float]) -> dict[str, float]:
    return {_SWAP.get(k, k): float(ba[k]) for k in SEVEN_KEYS}


def _geometric_pool(ab: Mapping[str, float], ba_ord: Mapping[str, float]) -> dict[str, float]:
    raw = {k: math.sqrt(max(float(ab[k]), 1e-12) * max(float(ba_ord[k]), 1e-12)) for k in SEVEN_KEYS}
    total = sum(raw.values())
    return {k: raw[k] / total for k in SEVEN_KEYS}


def _marginals(p: Mapping[str, float]) -> dict[str, float]:
    return {
        "a_implies_b": float(p["equivalent"]) + float(p["a_implies_b"]),
        "b_implies_a": float(p["equivalent"]) + float(p["b_implies_a"]),
        "exclusive": float(p["negation"]) + float(p["mutually_exclusive"]),
        "exhaustive": float(p["negation"]) + float(p["collectively_exhaustive"]),
    }


def read_order_symmetric(
    ab: Mapping[str, float],
    ba: Mapping[str, float],
    *,
    bars: KneeBars = DEFAULT_KNEE_BARS,
) -> OrderSymmetricReading:
    """Compute the exact geometrically pooled 7-way reading and ``KNEE`` route."""
    for name, dist in (("ab", ab), ("ba", ba)):
        missing = set(SEVEN_KEYS) - set(dist.keys())
        if missing:
            raise ValueError(f"{name} missing 7-way keys: {sorted(missing)}")
    ab_clean = {k: float(ab[k]) for k in SEVEN_KEYS}
    ba_ord = _orient_ba(ba)
    pooled = _geometric_pool(ab_clean, ba_ord)
    m_ab = _marginals(ab_clean)
    m_ba = _marginals(ba_ord)
    m_pool = _marginals(pooled)

    def clears(prop: str, p_bar: float, o_bar: float) -> bool:
        return m_pool[prop] >= p_bar and min(m_ab[prop], m_ba[prop]) >= o_bar

    has_ab = clears("a_implies_b", bars.implication_pooled, bars.implication_each)
    has_ba = clears("b_implies_a", bars.implication_pooled, bars.implication_each)
    has_ex = clears("exclusive", bars.implication_pooled, bars.implication_each)
    has_exh = clears("exhaustive", bars.exhaustion_pooled, bars.exhaustion_each)

    if has_ab and has_ba:
        knee = "equivalent"
    elif has_ex and has_exh:
        knee = "negation"
    elif has_ab and not has_ex:
        knee = "a_implies_b"
    elif has_ba and not has_ex:
        knee = "b_implies_a"
    elif has_ex:
        knee = "mutually_exclusive"
    else:
        knee = "logically_independent"

    return OrderSymmetricReading(
        knee_relation=knee,
        ab=ab_clean,
        ba_oriented=ba_ord,
        pooled=pooled,
        marginals_ab=m_ab,
        marginals_ba=m_ba,
        marginals_pool=m_pool,
    )


# Exact binary truth-table rows (a, b) in {0, 1}^2 admissible under each 7-way relation!
_RELATION_ROWS: dict[str, tuple[tuple[int, int], ...]] = {
    "equivalent": ((0, 0), (1, 1)),
    "a_implies_b": ((0, 0), (0, 1), (1, 1)),
    "b_implies_a": ((0, 0), (1, 0), (1, 1)),
    "negation": ((0, 1), (1, 0)),
    "mutually_exclusive": ((0, 0), (0, 1), (1, 0)),
    "collectively_exhaustive": ((0, 1), (1, 0), (1, 1)),
    "logically_independent": ((0, 0), (0, 1), (1, 0), (1, 1)),
}


def compile_relation_pair_market(
    relation: str,
    *,
    market_id_a: str,
    market_id_b: str,
    venue_a: VenueKind,
    venue_b: VenueKind,
    book_a: OrderBookLadder,
    book_b: OrderBookLadder,
    settlement_a: int = 1,
    settlement_b: int = 1,
    discount_0H: Number = Fraction(1),
    state_reinvestment: Mapping[tuple[int, World], Number] = (),  # type: ignore[assignment]
    default_reinvestment: Mapping[int, Number] = (),  # type: ignore[assignment]
    dispute_asymmetry_on_b: bool = False,
    dispute_band_b: PayoffInterval | None = None,
) -> DatedClashMarket:
    """Compile one 7-way logical relation between two venue contracts into an exact ``DatedClashMarket``.

    When ``dispute_asymmetry_on_b=True``, adds a third binary ``dispute_clash``
    variable modeling exchange administrative fallback / Rule 6.3(e) / Rule 10.5(a)
    / UMA 50-50 divergence where venue B enters its dispute band while venue A
    resolves cleanly!
    """
    if relation not in _RELATION_ROWS:
        raise ValueError(f"unknown 7-way relation {relation!r}")
    base_rows = _RELATION_ROWS[relation]
    prof_a = VENUE_PROFILES[venue_a]
    prof_b = VENUE_PROFILES[venue_b]
    disp_b = dispute_band_b if dispute_band_b is not None else prof_b.dispute_band

    if not dispute_asymmetry_on_b:
        graph = SemanticFactorGraph((2, 2), ((0, 1),), (base_rows,))
        pay_a = tuple(PayoffInterval(r[0], r[0]) for r in graph.tables[0])
        pay_b = tuple(PayoffInterval(r[1], r[1]) for r in graph.tables[0])
    else:
        rows_3d = tuple(sorted((a, b, d) for a, b in base_rows for d in (0, 1)))
        graph = SemanticFactorGraph((2, 2, 2), ((0, 1, 2),), (rows_3d,))
        pay_a = tuple(PayoffInterval(r[0], r[0]) for r in graph.tables[0])
        pay_b = tuple(
            disp_b if r[2] == 1 else PayoffInterval(r[1], r[1])
            for r in graph.tables[0]
        )

    inst_a = Instrument(market_id_a, 0, pay_a, book_a)
    inst_b = Instrument(market_id_b, 0, pay_b, book_b)
    di_a = DatedInstrument(
        inst_a,
        venue=venue_a,
        settlement_time=settlement_a,
        collateral_mode=prof_a.collateral_mode,
        executable=prof_a.executable,
    )
    di_b = DatedInstrument(
        inst_b,
        venue=venue_b,
        settlement_time=settlement_b,
        collateral_mode=prof_b.collateral_mode,
        executable=prof_b.executable,
    )
    horizon = max(settlement_a, settlement_b)
    return DatedClashMarket(
        graph=graph,
        dated_instruments=(di_a, di_b),
        horizon=horizon,
        discount_0H=as_fraction(discount_0H),
        state_reinvestment={k: as_fraction(v) for k, v in dict(state_reinvestment).items()},
        default_reinvestment={k: as_fraction(v) for k, v in dict(default_reinvestment).items()},
    )


def _cross_eval_dated_fills(
    market: DatedClashMarket,
    fills: tuple[tuple[tuple[Fraction, ...], tuple[Fraction, ...]], ...],
    upfront_outlay: Fraction,
) -> tuple[Fraction, World]:
    """Compute exact worst-case funded NPV of ``fills`` if ``market`` is the true governing model."""
    worlds = market.enumerate_worlds()
    worst_w = worlds[0]
    worst_pay: Fraction | None = None
    for w in worlds:
        pay = Fraction(0)
        for i, (ask_f, bid_f) in enumerate(fills):
            p_long, p_short = market.horizon_payoff_long_short(i, w)
            pay += sum(ask_f, Fraction(0)) * p_long + sum(bid_f, Fraction(0)) * p_short
        if worst_pay is None or pay < worst_pay:
            worst_pay = pay
            worst_w = w
    assert worst_pay is not None
    return market.discount_0H * worst_pay - upfront_outlay, worst_w


@dataclass(frozen=True, slots=True)
class CrossVenueDiscoveryResult:
    """Audited cross-venue discovery outcome integrating 7-way pooling + Wave 2C guard + venue execution policy."""

    pair_id: str
    reading: OrderSymmetricReading
    primary_relation: str
    decision: str  # "certified_arb" | "inquire" | "signal_only" | "no_arb"
    primary_certificate: DatedArbitrageCertificate
    worst_rival_npv: Fraction
    worst_rival_relation: str | None
    phantom_loss_exposed: Fraction
    dispute_stress_npv: Fraction | None
    signal_only_discrepancy: Fraction | None
    ticket: SourceInquiryTicket | None


def audit_seven_way_pair(
    pair_id: str,
    ab_probs: Mapping[str, float],
    ba_probs: Mapping[str, float],
    *,
    market_id_a: str,
    market_id_b: str,
    venue_a: VenueKind,
    venue_b: VenueKind,
    book_a: OrderBookLadder,
    book_b: OrderBookLadder,
    settlement_a: int = 1,
    settlement_b: int = 1,
    discount_0H: Number = Fraction(1),
    state_reinvestment: Mapping[tuple[int, World], Number] = (),  # type: ignore[assignment]
    default_reinvestment: Mapping[int, Number] = (),  # type: ignore[assignment]
    min_rival_prob: float = 0.05,
    stress_dispute_asymmetry: bool = True,
    materiality_threshold: Number = Fraction(1, 1000),
) -> CrossVenueDiscoveryResult:
    """Audit one 7-way classified market pair across all plausible semantic parses and dispute asymmetries.

    - Strictly enforces ``executable=False`` on ``PM_INTL_SIGNAL`` (US restriction):
      if either leg is ``PM_INTL_SIGNAL``, computes the read-only theoretical cross-venue
      discrepancy for shadow quoting/signal awareness while emitting ZERO fills on PM Intl.
    - Across executable pairs (e.g., ``KALSHI`` × ``PMUS`` or ``KALSHI`` calendar ladders):
      solves exact ``DatedClashMarket`` under the ``KNEE`` relation, then cross-evaluates
      those exact fills under EVERY rival relation in ``pool`` with ``p_pool >= min_rival_prob``
      AND (when venues differ) under ``dispute_asymmetry_on_b=True``.
      Certifies ``certified_arb`` ONLY if worst-case funded NPV stays strictly positive
      across every plausible semantic rival and dispute band; otherwise emits a targeted
      ``SourceInquiryTicket`` when phantom loss or surplus erosion is material!
    """
    reading = read_order_symmetric(ab_probs, ba_probs)
    primary_rel = reading.knee_relation
    thresh = as_fraction(materiality_threshold)

    primary_mkt = compile_relation_pair_market(
        primary_rel,
        market_id_a=market_id_a,
        market_id_b=market_id_b,
        venue_a=venue_a,
        venue_b=venue_b,
        book_a=book_a,
        book_b=book_b,
        settlement_a=settlement_a,
        settlement_b=settlement_b,
        discount_0H=discount_0H,
        state_reinvestment=state_reinvestment,
        default_reinvestment=default_reinvestment,
    )
    primary_cert = solve_dated_clash(primary_mkt)

    # If one venue is read-only signal (e.g. PM_INTL_SIGNAL), compute shadow signal discrepancy
    # without ever certifying an executable trade on the non-executable leg!
    if not VENUE_PROFILES[venue_a].executable or not VENUE_PROFILES[venue_b].executable:
        # Compute theoretical shadow spread by temporarily evaluating as if both were executable.
        shadow_a = VenueKind.KALSHI if venue_a is VenueKind.PM_INTL_SIGNAL else venue_a
        shadow_b = VenueKind.PMUS if venue_b is VenueKind.PM_INTL_SIGNAL else venue_b
        shadow_mkt = compile_relation_pair_market(
            primary_rel,
            market_id_a=market_id_a,
            market_id_b=market_id_b,
            venue_a=shadow_a,
            venue_b=shadow_b,
            book_a=book_a,
            book_b=book_b,
            settlement_a=settlement_a,
            settlement_b=settlement_b,
            discount_0H=discount_0H,
            state_reinvestment=state_reinvestment,
            default_reinvestment=default_reinvestment,
        )
        shadow_cert = solve_dated_clash(shadow_mkt)
        return CrossVenueDiscoveryResult(
            pair_id=pair_id,
            reading=reading,
            primary_relation=primary_rel,
            decision="signal_only",
            primary_certificate=primary_cert,  # Verified 0 fills on PM_INTL_SIGNAL!
            worst_rival_npv=primary_cert.funded_npv,
            worst_rival_relation=None,
            phantom_loss_exposed=Fraction(0),
            dispute_stress_npv=None,
            signal_only_discrepancy=shadow_cert.funded_npv,
            ticket=None,
        )

    # No trade proposed under primary relation -> check if any plausible rival proposes an uncaptured arb.
    credible = reading.credible_relations(min_prob=min_rival_prob)
    worst_npv = primary_cert.funded_npv
    worst_rel: str | None = None
    worst_witness_world: World = primary_cert.worst_world
    max_impact = Fraction(0)

    for rel_k, prob_k in credible:
        if rel_k == primary_rel:
            continue
        rival_mkt = compile_relation_pair_market(
            rel_k,
            market_id_a=market_id_a,
            market_id_b=market_id_b,
            venue_a=venue_a,
            venue_b=venue_b,
            book_a=book_a,
            book_b=book_b,
            settlement_a=settlement_a,
            settlement_b=settlement_b,
            discount_0H=discount_0H,
            state_reinvestment=state_reinvestment,
            default_reinvestment=default_reinvestment,
        )
        cross_npv, cross_w = _cross_eval_dated_fills(rival_mkt, primary_cert.fills, primary_cert.upfront_cash_outlay)
        rival_cert = solve_dated_clash(rival_mkt)
        erosion = max(Fraction(0), primary_cert.funded_npv - cross_npv)
        impact = max(abs(primary_cert.funded_npv - rival_cert.funded_npv), erosion)
        if impact > max_impact:
            max_impact = impact
        if cross_npv < worst_npv:
            worst_npv = cross_npv
            worst_rel = rel_k
            worst_witness_world = cross_w

    # Cross-venue dispute-clause asymmetry stress test (e.g. Kalshi Rule 6.3(e) vs PMUS Rule 10.5(a)).
    disp_npv: Fraction | None = None
    if stress_dispute_asymmetry and venue_a is not venue_b and primary_cert.is_arbitrage:
        disp_mkt = compile_relation_pair_market(
            primary_rel,
            market_id_a=market_id_a,
            market_id_b=market_id_b,
            venue_a=venue_a,
            venue_b=venue_b,
            book_a=book_a,
            book_b=book_b,
            settlement_a=settlement_a,
            settlement_b=settlement_b,
            discount_0H=discount_0H,
            state_reinvestment=state_reinvestment,
            default_reinvestment=default_reinvestment,
            dispute_asymmetry_on_b=True,
        )
        disp_npv, disp_w = _cross_eval_dated_fills(disp_mkt, primary_cert.fills, primary_cert.upfront_cash_outlay)
        erosion_d = max(Fraction(0), primary_cert.funded_npv - disp_npv)
        if erosion_d > max_impact:
            max_impact = erosion_d
        if disp_npv < worst_npv:
            worst_npv = disp_npv
            worst_rel = f"{primary_rel}+dispute_asymmetry"
            worst_witness_world = disp_w

    phantom_loss = max(Fraction(0), -worst_npv)

    if primary_cert.is_arbitrage and worst_npv > thresh:
        return CrossVenueDiscoveryResult(
            pair_id=pair_id,
            reading=reading,
            primary_relation=primary_rel,
            decision="certified_arb",
            primary_certificate=primary_cert,
            worst_rival_npv=worst_npv,
            worst_rival_relation=worst_rel,
            phantom_loss_exposed=Fraction(0),
            dispute_stress_npv=disp_npv,
            signal_only_discrepancy=None,
            ticket=None,
        )

    if max_impact > thresh and (primary_cert.is_arbitrage or worst_rel is not None):
        reason = (
            "dispute_asymmetry_trap"
            if worst_rel and "dispute_asymmetry" in worst_rel
            else ("phantom_profit_trap" if phantom_loss > 0 else "seven_way_tail_ambiguity")
        )
        witness_dict = (
            {"leg_a": str(worst_witness_world[0]), "leg_b": str(worst_witness_world[1]), "dispute": str(worst_witness_world[2])}
            if len(worst_witness_world) == 3
            else {"leg_a": str(worst_witness_world[0]), "leg_b": str(worst_witness_world[1])}
        )
        sig = hashlib.sha256(f"{pair_id}|{primary_rel}|{worst_rel}|{reason}".encode()).hexdigest()[:12]
        ticket = SourceInquiryTicket(
            ticket_id=f"xven-{sig}",
            contract_ids=(market_id_a, market_id_b),
            differing_sections=(
                VENUE_PROFILES[venue_a].rulebook_ref,
                VENUE_PROFILES[venue_b].rulebook_ref,
            ),
            distinguishing_world=witness_dict,
            reason=reason,
            economic_impact=max_impact,
            phantom_loss_exposure=phantom_loss,
            priority=float(max_impact + phantom_loss),
        )
        return CrossVenueDiscoveryResult(
            pair_id=pair_id,
            reading=reading,
            primary_relation=primary_rel,
            decision="inquire",
            primary_certificate=primary_cert,
            worst_rival_npv=worst_npv,
            worst_rival_relation=worst_rel,
            phantom_loss_exposed=phantom_loss,
            dispute_stress_npv=disp_npv,
            signal_only_discrepancy=None,
            ticket=ticket,
        )

    return CrossVenueDiscoveryResult(
        pair_id=pair_id,
        reading=reading,
        primary_relation=primary_rel,
        decision="no_arb",
        primary_certificate=primary_cert,
        worst_rival_npv=worst_npv,
        worst_rival_relation=worst_rel,
        phantom_loss_exposed=Fraction(0),
        dispute_stress_npv=disp_npv,
        signal_only_discrepancy=None,
        ticket=None,
    )


@dataclass(frozen=True, slots=True)
class CatalogSnapshot:
    """Read-only summary of a ``scenario-ledger`` SQLite open-event catalog."""

    db_path: str
    total_events: int
    counts_by_venue: tuple[tuple[str, int], ...]
    executable_events: int
    signal_only_events: int


def inspect_scenario_ledger_catalog(db_path: str | Path) -> CatalogSnapshot:
    """Safely inspect ``scenario-ledger/observations/catalog.sqlite`` in read-only mode."""
    p = Path(db_path).resolve()
    if not p.exists():
        raise FileNotFoundError(f"catalog database not found at {p}")
    conn = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
    try:
        rows = conn.execute("SELECT venue, COUNT(*) FROM event GROUP BY venue ORDER BY venue").fetchall()
    finally:
        conn.close()
    counts = tuple((str(v), int(c)) for v, c in rows)
    total = sum(c for _, c in counts)
    # Only Kalshi and Polymarket US are US-executable; Polymarket Intl is read-only signal!
    exec_cnt = sum(c for v, c in counts if v in ("kalshi", "polymarket_us"))
    sig_cnt = sum(c for v, c in counts if v == "polymarket")
    return CatalogSnapshot(
        db_path=str(p),
        total_events=total,
        counts_by_venue=counts,
        executable_events=exec_cnt,
        signal_only_events=sig_cnt,
    )
