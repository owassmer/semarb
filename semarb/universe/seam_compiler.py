"""Universal zero-proxy compiler from `UniversalSnapshot` to `s1_seam.S1BeliefPacket` & Pillar 6 evaluators.

Implements `S1SeamAdapter` across ALL prediction-market categories, live native combo RFQs,
and model-free US OPRA digital probability surfaces:
1. **Zero category walls:** Politics, Finance, Technology, Culture, Economics, Climate,
   Geopolitics, Science, Health, Crypto, Sports enter the EXACT same canonical math pipeline.
2. **Zero fake EV on arb-free books:** Every compiled multi-outcome & directional packet
   uses exact FTAP Chebyshev-center calibration (`find_market_consistent_prior`) rather than
   naive midpoint renormalization.
3. **Exact empirical fee & clearing fidelity:** Honors PMUS empirical fee schedule
   (`0.0695` upfront / `0.02085` net post-rebate taker, `0` straight maker, `0.03` combo maker,
   `collateral_return_enabled=False` unless verified enabled!) and Kalshi `MECNET`/`DIRECNET`.
4. **Live RFQ & Cross-Category Combo Partition Analysis:** Computes exact Fréchet-Hoeffding
   no-arbitrage intervals, exact straight-leg hedging cost, exact Pillar 6 multilinear cube
   coverage (`verify_multilinear_cube_coverage`), and `combo_completion_price_floor`.
5. **Model-Free OPRA `LinearLawConstraint`s (`priceLaws`):** Translates US OPRA Breeden-
   Litzenberger convexity bounds directly into `S1BeliefPacket.ambiguity.linear_constraints`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any, Mapping, Sequence

from semarb.core.clash_duality import OrderBookLadder
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.capacity_combo_voi import (
    ComboChildSpec,
    MultilinearCoverageResult,
    combo_completion_price_floor,
    verify_multilinear_cube_coverage,
)
from semarb.growth.s1_seam import (
    CredalAmbiguitySpec,
    LinearLawConstraint,
    ProvenanceTag,
    S1BeliefPacket,
    S1SeamAdapter,
    build_directional_ladder_packet,
    build_mutually_exclusive_packet,
    find_market_consistent_prior,
)
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    LiveRFQObservation,
    OPRACrossAssetSnapshot,
    PMUS_EMPIRICAL_FEES,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    VenueFeeSchedule,
)


# --------------------------------------------------------------------------- #
# 1. Live RFQ & Cross-Category Native Combo Partition Valuation
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class LiveRFQAnalysis:
    """Exact Coverable-Liability & Fréchet-Hoeffding valuation of a live PMUS RFQ (ALL leg counts `2..50`).

    Replaces any self-constructed independence markup with Lean Theorem `subset_coverable_liability_bound`:
    for every leg `i`, owning `X_i` covers `C = ∏ X_j` through fractional settlement.
    Also reports `quote_visibility` honestly (Rule 5.3(n)(ii): competing quotes are private to the requester!).
    """

    rfq_id: str
    combo_symbol: str
    leg_count: int
    cash_order_qty_usd: float | None
    quoted_legs_count: int
    frechet_prob_lo: float
    frechet_prob_hi: float
    cheapest_single_leg_cover_usd: float | None  # min_i (ask_i + upfront_taker_fee_i)
    cheapest_single_leg_id: str | None
    min_covered_combo_ask_usd: float | None      # exact quadratic root solving p - 0.03 p(1-p) >= cover_cost
    combo_maker_fee_at_covered_ask: float | None
    quote_visibility: str
    quotes_queried: bool
    existing_quote_count: int
    best_existing_quote: float | None
    exact_partition_coverage: MultilinearCoverageResult | None = None
    completion_price_floor_if_2leg: float | None = None


def analyze_live_rfq(
    rfq: LiveRFQObservation,
    *,
    pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
) -> LiveRFQAnalysis | None:
    """Evaluate a live customer RFQ across ALL leg counts (`2..50`) using exact Coverable-Liability math."""
    n_legs = len(rfq.legs)
    if n_legs < 2:
        return None

    leg_probs_lo: list[float] = []
    leg_probs_hi: list[float] = []
    cheapest_cover_cost: float | None = None
    cheapest_cover_leg: str | None = None

    for leg in rfq.legs:
        if leg.best_bid is None and leg.best_ask is None:
            continue
        bb = float(leg.best_bid) if leg.best_bid is not None else 0.0
        ba = float(leg.best_ask) if leg.best_ask is not None else 1.0
        if leg.side == "SIDE_BUY":
            p_lo, p_hi = bb, ba
            cover_ask = ba if leg.best_ask is not None else None
        else:
            p_lo, p_hi = max(0.0, 1.0 - ba), min(1.0, 1.0 - bb)
            cover_ask = (1.0 - bb) if leg.best_bid is not None else None
        leg_probs_lo.append(p_lo)
        leg_probs_hi.append(p_hi)
        if cover_ask is not None and 0.0 < cover_ask < 1.0:
            fee_u = float(pmus_fees.taker_fee_upfront(Fraction(cover_ask).limit_denominator(10_000)))
            tot_c = cover_ask + fee_u
            if cheapest_cover_cost is None or tot_c < cheapest_cover_cost:
                cheapest_cover_cost = tot_c
                cheapest_cover_leg = f"{leg.market_id}:{leg.side}"

    if not leg_probs_hi:
        return LiveRFQAnalysis(
            rfq_id=rfq.rfq_id,
            combo_symbol=rfq.combo_symbol,
            leg_count=n_legs,
            cash_order_qty_usd=float(rfq.cash_order_qty_usd) if rfq.cash_order_qty_usd is not None else None,
            quoted_legs_count=0,
            frechet_prob_lo=0.0,
            frechet_prob_hi=1.0,
            cheapest_single_leg_cover_usd=None,
            cheapest_single_leg_id=None,
            min_covered_combo_ask_usd=None,
            combo_maker_fee_at_covered_ask=None,
            quote_visibility=rfq.quote_visibility,
            quotes_queried=rfq.quotes_queried,
            existing_quote_count=rfq.existing_quote_count,
            best_existing_quote=float(rfq.best_existing_quote) if rfq.best_existing_quote is not None else None,
        )

    frechet_lo = max(0.0, sum(leg_probs_lo) - (n_legs - 1)) if len(leg_probs_lo) == n_legs else 0.0
    frechet_hi = min(leg_probs_hi)

    # Exact minimum combo ask to break even against cheapest single-leg cover (accounting for 0.03 p(1-p) combo maker fee!)
    min_cov_ask: float | None = None
    combo_fee_cov: float | None = None
    if cheapest_cover_cost is not None and cheapest_cover_cost < 1.0:
        th = float(pmus_fees.combo_maker_coeff)
        if th > 0.0:
            b = 1.0 - th
            disc = b * b + 4.0 * th * cheapest_cover_cost
            p_root = (-b + math.sqrt(disc)) / (2.0 * th)
        else:
            p_root = cheapest_cover_cost
        if 0.0 < p_root < 1.0:
            min_cov_ask = round(p_root, 6)
            combo_fee_cov = round(th * p_root * (1.0 - p_root), 6)

    # Check Pillar 6 exact 2-leg partition identity (C_1 = A & B, C_0 = A & ~B -> C_1 + C_0 = A across ALL [0, 1]!)
    cov_res: MultilinearCoverageResult | None = None
    floor_2leg: float | None = None
    if n_legs == 2 and len(leg_probs_hi) == 2 and rfq.legs[0].market_id != rfq.legs[1].market_id:
        b_sign = rfq.legs[1].side == "SIDE_BUY"
        c1 = ComboChildSpec(child_id=rfq.combo_symbol, literals={0: b_sign}, quantity=Fraction(1))
        c0 = ComboChildSpec(child_id=f"{rfq.combo_symbol}:complement", literals={0: not b_sign}, quantity=Fraction(1))
        cov_res = verify_multilinear_cube_coverage(
            num_vars=1,
            parent_qty=Fraction(1),
            children=(c1, c0),
        )
        if min_cov_ask is not None:
            m_a = Fraction(leg_probs_hi[0]).limit_denominator(10_000)
            p_1 = Fraction(min(0.99, min_cov_ask)).limit_denominator(10_000)
            rem_basis = max(Fraction(0), m_a - p_1 + pmus_fees.maker_fee(p_1, is_combo=True))
            floor_2leg = float(
                combo_completion_price_floor(
                    remaining_cost_basis=rem_basis,
                    target_profit=Fraction(0),
                    qty=Fraction(1),
                    combo_maker_fee_coeff=pmus_fees.combo_maker_coeff,
                )
            )

    return LiveRFQAnalysis(
        rfq_id=rfq.rfq_id,
        combo_symbol=rfq.combo_symbol,
        leg_count=n_legs,
        cash_order_qty_usd=float(rfq.cash_order_qty_usd) if rfq.cash_order_qty_usd is not None else None,
        quoted_legs_count=len(leg_probs_hi),
        frechet_prob_lo=round(frechet_lo, 6),
        frechet_prob_hi=round(frechet_hi, 6),
        cheapest_single_leg_cover_usd=round(cheapest_cover_cost, 6) if cheapest_cover_cost is not None else None,
        cheapest_single_leg_id=cheapest_cover_leg,
        min_covered_combo_ask_usd=min_cov_ask,
        combo_maker_fee_at_covered_ask=combo_fee_cov,
        quote_visibility=rfq.quote_visibility,
        quotes_queried=rfq.quotes_queried,
        existing_quote_count=rfq.existing_quote_count,
        best_existing_quote=float(rfq.best_existing_quote) if rfq.best_existing_quote is not None else None,
        exact_partition_coverage=cov_res,
        completion_price_floor_if_2leg=round(floor_2leg, 6) if floor_2leg is not None else None,
    )


# --------------------------------------------------------------------------- #
# 2. Model-Free OPRA Linear Law Constraints (`S1.Arbitrage.priceLaws`)
# --------------------------------------------------------------------------- #


def build_opra_price_law_constraints(
    surface: OPRACrossAssetSnapshot,
    sorted_strikes: Sequence[Fraction],
) -> tuple[LinearLawConstraint, ...]:
    """Translate model-free Breeden-Litzenberger OPRA bounds into exact `LinearLawConstraint`s.

    Given ascending ladder thresholds `K_0 < K_1 < ... < K_{m-1}` creating `m + 1` atomic
    price intervals `Ω = {(-∞, K_0), [K_0, K_1), ..., [K_{m-1}, +∞)}`:
    Contract `i` ("S_T >= K_i") pays `1` on worlds `w >= i + 1` and `0` on `w <= i`.
    For any OPRA bound `[p_lo, p_hi]` matching strike `K_i`:
      E_Q[1_{S_T >= K_i}] <= p_hi   ->  row = (0,...,0, 1,...,1),  rhs = p_hi
      E_Q[-1_{S_T >= K_i}] <= -p_lo ->  row = (0,...,0,-1,...,-1), rhs = -p_lo
    """
    n_w = len(sorted_strikes) + 1
    if n_w < 2 or not surface.digital_bounds:
        return ()

    constraints: list[LinearLawConstraint] = []
    for idx, k in enumerate(sorted_strikes):
        # Find exact or tightest enclosing OPRA digital bound for strike k
        exact = next((b for b in surface.digital_bounds if b.strike == k), None)
        if exact is not None:
            p_lo, p_hi = float(exact.prob_above_lo), float(exact.prob_above_hi)
        else:
            # Monotonicity of survival function Q(S_T >= K):
            # lower bound comes from smallest OPRA strike >= k; upper bound from largest OPRA strike <= k
            below = [b for b in surface.digital_bounds if b.strike <= k]
            above = [b for b in surface.digital_bounds if b.strike >= k]
            if not below and not above:
                continue
            p_hi = float(below[-1].prob_above_hi) if below else 1.0
            p_lo = float(above[0].prob_above_lo) if above else 0.0
            if p_lo > p_hi:
                continue

        row_hi = tuple(1.0 if w >= idx + 1 else 0.0 for w in range(n_w))
        row_lo = tuple(-1.0 if w >= idx + 1 else 0.0 for w in range(n_w))
        constraints.append(
            LinearLawConstraint(
                row=row_hi,
                rhs=min(1.0, p_hi),
                label=f"opra:{surface.underlying}:S>={float(k):.2f}:hi",
            )
        )
        constraints.append(
            LinearLawConstraint(
                row=row_lo,
                rhs=-max(0.0, p_lo),
                label=f"opra:{surface.underlying}:S>={float(k):.2f}:lo",
            )
        )
    return tuple(constraints)


# --------------------------------------------------------------------------- #
# 3. Universal Zero-Proxy `S1SeamAdapter` (`UniversalSeamCompiler`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CompiledClusterBundle:
    """Single compiled `S1BeliefPacket` paired with its live L2 books and FTAP diagnostic."""

    packet: S1BeliefPacket
    venue: VenueKind
    event_id: str
    category: str
    books_by_contract: Mapping[str, OrderBookLadder]
    ftap_arbitrage_free: bool
    structural_bid_sum: float
    structural_ask_sum: float
    collateral_return_active: bool


class UniversalSeamCompiler:
    """Category-agnostic `S1SeamAdapter` compiling ANY `UniversalSnapshot` into exact `S1BeliefPacket`s.

    Zero category filters, zero regex proxies, zero binary collapse, zero `UNEXAMINED` states.
    """

    def __init__(
        self,
        *,
        kl_radius: float = 0.02,
        max_outcomes_per_me_event: int = 16,
        pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
        kalshi_fees: VenueFeeSchedule = KALSHI_EMPIRICAL_FEES,
    ) -> None:
        self.kl_radius = float(kl_radius)
        self.max_outcomes_per_me_event = int(max_outcomes_per_me_event)
        self.pmus_fees = pmus_fees
        self.kalshi_fees = kalshi_fees

    @property
    def adapter_name(self) -> str:
        return "semarb_universal_stage1_seam_compiler"

    def _compile_mutually_exclusive_event(
        self,
        ev: UniversalEvent,
        *,
        snapshot_obs_deps: frozenset[str],
        timestamp_ms: int,
    ) -> CompiledClusterBundle | None:
        quoted = [
            m
            for m in ev.markets
            if m.executable and m.orderbook is not None and (m.best_bid is not None or m.best_ask is not None)
        ]
        if len(quoted) < 2:
            return None
        # Cap huge 40-way events cleanly by keeping highest-probability legs + exact residual "other" world!
        quoted.sort(key=lambda m: float(m.best_bid or m.best_ask or Fraction(0)), reverse=True)
        truncated = len(quoted) > self.max_outcomes_per_me_event
        legs = quoted[: self.max_outcomes_per_me_event]

        ids = [m.market_id for m in legs]
        mids = [m.midpoint or m.best_bid or m.best_ask or Fraction(1, len(legs) + 1) for m in legs]
        books = {m.market_id: m.orderbook for m in legs if m.orderbook is not None}
        bid_sum = sum(float(m.best_bid) for m in legs if m.best_bid is not None)
        ask_sum = sum(float(m.best_ask) for m in legs if m.best_ask is not None)

        # Include explicit `other_unlisted` world whenever truncated or non-exhaustive (`ask_sum < 0.995`)
        exhaustive = (not truncated) and (ask_sum >= 0.995) and (len(legs) == len(ev.markets))

        fees = self.pmus_fees if ev.venue == VenueKind.PMUS else self.kalshi_fees
        collat_active = bool(fees.collateral_return_enabled and ev.mutually_exclusive)
        margin_struct = "mutually_exclusive" if collat_active else "standalone"

        pkt = build_mutually_exclusive_packet(
            packet_id=f"me:{ev.venue.value}:{ev.event_id}",
            venue=ev.venue,
            contract_ids=ids,
            market_mids=mids,
            books_by_contract=books,
            exhaustive=exhaustive,
            kl_radius=self.kl_radius,
            timestamp_ms=timestamp_ms,
            provenance={
                "category": ev.category,
                "event_title": ev.title,
                "collateral_return_type": ev.collateral_return_type,
                "collateral_return_active": collat_active,
            },
        )
        # Exact FTAP check directly via `s1_seam.find_market_consistent_prior`
        _, is_arb_free = find_market_consistent_prior(pkt.contracts, books, len(pkt.worlds))

        prov_tag = ProvenanceTag(
            obs_deps=snapshot_obs_deps,
            rule_deps=ev.rule_doc_deps,
            hyp_deps=frozenset({f"hyp:me_event:{ev.venue.value}:{ev.event_id}"}),
            strata_version="stage1_universal_v1",
        )
        pkt = S1BeliefPacket(
            packet_id=pkt.packet_id,
            worlds=pkt.worlds,
            contracts=pkt.contracts,
            p_s1=pkt.p_s1,
            ambiguity=pkt.ambiguity,
            margin_structure=margin_struct,
            timestamp_ms=pkt.timestamp_ms,
            provenance_tag=prov_tag,
            provenance={**dict(pkt.provenance), "ftap_arbitrage_free": is_arb_free},
        )

        return CompiledClusterBundle(
            packet=pkt,
            venue=ev.venue,
            event_id=ev.event_id,
            category=ev.category,
            books_by_contract=books,
            ftap_arbitrage_free=is_arb_free,
            structural_bid_sum=round(bid_sum, 6),
            structural_ask_sum=round(ask_sum, 6),
            collateral_return_active=collat_active,
        )

    def _compile_directional_ladder_event(
        self,
        ev: UniversalEvent,
        *,
        snapshot_obs_deps: frozenset[str],
        opra_surfaces: Mapping[str, OPRACrossAssetSnapshot],
        timestamp_ms: int,
    ) -> CompiledClusterBundle | None:
        # Collect contracts with strict monotone ordering:
        # 1) "above" thresholds: lower K is MORE likely (K_1 < K_2 => X >= K_2 implies X >= K_1) -> ascending K
        # 2) "below" thresholds: higher K is MORE likely (K_1 < K_2 => X <= K_1 implies X <= K_2) -> ascending -K
        # 3) time ladders ("by deadline T"): later T is MORE likely (T_1 < T_2 => by T_1 implies by T_2) -> ascending -T
        with_above = [
            m
            for m in ev.markets
            if m.executable and m.orderbook is not None and m.numeric_threshold is not None and m.threshold_direction == "above"
        ]
        with_below = [
            m
            for m in ev.markets
            if m.executable and m.orderbook is not None and m.numeric_threshold is not None and m.threshold_direction == "below"
        ]
        ordered: list[tuple[Fraction, UniversalMarket]] = []
        if len(with_above) >= 2 and len(with_above) >= len(with_below):
            by_k: dict[Fraction, UniversalMarket] = {}
            for m in with_above:
                assert m.numeric_threshold is not None
                if m.numeric_threshold not in by_k:
                    by_k[m.numeric_threshold] = m
            ordered = sorted(by_k.items(), key=lambda kv: kv[0])
        elif len(with_below) >= 2:
            # Negating strike puts the HIGHEST (most likely "below $50k") threshold FIRST in ascending order!
            by_k_neg: dict[Fraction, UniversalMarket] = {}
            for m in with_below:
                assert m.numeric_threshold is not None
                key = -m.numeric_threshold
                if key not in by_k_neg:
                    by_k_neg[key] = m
            ordered = sorted(by_k_neg.items(), key=lambda kv: kv[0])
        elif ev.collateral_return_type == "PMUS_TIME_LADDER":
            with_t = [
                m
                for m in ev.markets
                if m.executable and m.orderbook is not None and m.close_time_ms is not None
            ]
            # For "by deadline T", LATER deadline is MORE likely (T_1 < T_2 => event_by_T1 implies event_by_T2).
            # Negating timestamp makes ascending key `-T` place the LATER (more likely) deadline first!
            by_t: dict[int, UniversalMarket] = {}
            for m in with_t:
                assert m.close_time_ms is not None
                if m.close_time_ms not in by_t:
                    by_t[m.close_time_ms] = m
            ordered = [(Fraction(-t), m) for t, m in sorted(by_t.items(), reverse=True)]

        if len(ordered) < 2:
            return None
        ordered = ordered[:10]
        legs = [m for _, m in ordered]
        books = {m.market_id: m.orderbook for m in legs if m.orderbook is not None}
        strikes_asc = [
            (m.market_id, k, m.midpoint or m.best_bid or m.best_ask or Fraction(1, 2))
            for k, m in ordered
        ]

        # Attach OPRA linear law constraints if event explicitly matches an underlying symbol in metadata!
        opra_constraints: tuple[LinearLawConstraint, ...] = ()
        ev_sub = str(legs[0].subcategory or "").upper()
        if ev_sub in opra_surfaces and all(m.numeric_threshold is not None for m in legs):
            opra_constraints = build_opra_price_law_constraints(
                opra_surfaces[ev_sub],
                [m.numeric_threshold for m in legs if m.numeric_threshold is not None],
            )

        fees = self.pmus_fees if ev.venue == VenueKind.PMUS else self.kalshi_fees
        collat_active = bool(
            fees.collateral_return_enabled and ev.collateral_return_type in ("DIRECNET", "PMUS_DIR")
        )
        margin_struct = "directional_ladder" if collat_active else "standalone"

        pkt = build_directional_ladder_packet(
            packet_id=f"dir:{ev.venue.value}:{ev.event_id}",
            venue=ev.venue,
            strikes_ascending=strikes_asc,
            books_by_contract=books,
            kl_radius=self.kl_radius,
            timestamp_ms=timestamp_ms,
            provenance={
                "category": ev.category,
                "event_title": ev.title,
                "collateral_return_type": ev.collateral_return_type,
                "collateral_return_active": collat_active,
            },
        )
        _, is_arb_free = find_market_consistent_prior(pkt.contracts, books, len(pkt.worlds))

        prov_tag = ProvenanceTag(
            obs_deps=snapshot_obs_deps,
            rule_deps=ev.rule_doc_deps,
            hyp_deps=frozenset({f"hyp:dir_ladder:{ev.venue.value}:{ev.event_id}"}),
            strata_version="stage1_universal_v1",
        )
        amb = CredalAmbiguitySpec(
            kl_radius=pkt.ambiguity.kl_radius,
            explicit_laws=pkt.ambiguity.explicit_laws,
            explicit_law_ids=pkt.ambiguity.explicit_law_ids,
            linear_constraints=opra_constraints,
            is_non_convex_family=pkt.ambiguity.is_non_convex_family,
            include_p_s1=pkt.ambiguity.include_p_s1,
        )
        pkt = S1BeliefPacket(
            packet_id=pkt.packet_id,
            worlds=pkt.worlds,
            contracts=pkt.contracts,
            p_s1=pkt.p_s1,
            ambiguity=amb,
            margin_structure=margin_struct,
            timestamp_ms=pkt.timestamp_ms,
            provenance_tag=prov_tag,
            provenance={**dict(pkt.provenance), "ftap_arbitrage_free": is_arb_free},
        )

        bid_sum = sum(float(m.best_bid) for m in legs if m.best_bid is not None)
        ask_sum = sum(float(m.best_ask) for m in legs if m.best_ask is not None)
        return CompiledClusterBundle(
            packet=pkt,
            venue=ev.venue,
            event_id=ev.event_id,
            category=ev.category,
            books_by_contract=books,
            ftap_arbitrage_free=is_arb_free,
            structural_bid_sum=round(bid_sum, 6),
            structural_ask_sum=round(ask_sum, 6),
            collateral_return_active=collat_active,
        )

    def compile_snapshot(self, snapshot: UniversalSnapshot) -> list[CompiledClusterBundle]:
        """Compile all structural multi-outcome & directional clusters across ALL categories."""
        obs_deps = frozenset(
            [s.obs_dep_key for s in snapshot.external_signals[:30]]
            + [surf.obs_dep_key for surf in snapshot.opra_surfaces.values()]
        )
        bundles: list[CompiledClusterBundle] = []
        for ev in snapshot.events:
            if ev.mutually_exclusive:
                b = self._compile_mutually_exclusive_event(
                    ev,
                    snapshot_obs_deps=obs_deps,
                    timestamp_ms=snapshot.captured_at_ms,
                )
                if b is not None:
                    bundles.append(b)
            elif ev.collateral_return_type in ("DIRECNET", "PMUS_DIR", "PMUS_TIME_LADDER"):
                b = self._compile_directional_ladder_event(
                    ev,
                    snapshot_obs_deps=obs_deps,
                    opra_surfaces=snapshot.opra_surfaces,
                    timestamp_ms=snapshot.captured_at_ms,
                )
                if b is not None:
                    bundles.append(b)
        return bundles

    def emit_packets(self, context: Mapping[str, Any]) -> Sequence[S1BeliefPacket]:
        """`S1SeamAdapter` protocol entry point."""
        snapshot = context.get("snapshot")
        if not isinstance(snapshot, UniversalSnapshot):
            raise TypeError("context['snapshot'] must be a UniversalSnapshot")
        return tuple(b.packet for b in self.compile_snapshot(snapshot))


assert isinstance(UniversalSeamCompiler(), S1SeamAdapter)
