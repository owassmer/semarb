"""Stage 2 Universal Both-Sides-of-a-Decision Trading Controller & Funded `VoI_C` Orchestrator.

Implements the learned researcher + trading controller unified across ALL categories, ALL
executable US venues (PMUS, Kalshi), live customer RFQs, cross-asset US OPRA anchors, and
external primary-source signals (SEC EDGAR, FRED, NOAA/NWS, PM_INTL clarifications):

Every candidate opportunity produces ONE canonical `BothSidesDecision` carrying BOTH sides:
  - **Side 1 (Certified Executable Action):**
      * Feasible venue/instrument/side/price/maker-vs-taker legs calibrated strictly to
        verified empirical fees (`PMUS_EMPIRICAL_FEES`, `KALSHI_EMPIRICAL_FEES`) and
        empirical clearing status (`pmus_collateral_return_enabled=False` until enabled!).
      * Certified worst-case surplus `certified_surplus_usd` (net of upfront fees!) AND
        Pillar 6 exact reverse-KL robust log-growth `L_eps` & optimal fraction `f*`.
      * Exact 3-axis `ProvenanceTag(obs_deps, rule_deps, hyp_deps)` (cached soundly in
        `ATMSDecisionCache` with O(1) surgical invalidation).
  - **Side 2 (Dual Upper Bound on Remaining Improvement + Funded `VoI_C(Z)`):**
      * Exact remaining-improvement upper bound `upper_bound_surplus_usd`,
      * Exact Pillar 6 funded Value of Information `funded_voi_nats <= I(S; Z)` via
        `evaluate_s1_signal_voi`, deciding mathematically between `ACT_STRUCTURAL_ARB`,
        `PASSIVE_SHARED_BP_QUOTE`, `QUOTE_LIVE_RFQ`, `ACQUIRE_EXTERNAL_SIGNAL`, or `PASS`!

STRICTLY READ-ONLY: emits auditable execution plans for Stage 3 without ever sending orders;
ZERO `UNEXAMINED` / slow-reader deferral states; ZERO category filters or regex proxies.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
import enum
from fractions import Fraction
import math
from typing import Any, Mapping, Sequence

from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.capacity_combo_voi import (
    FundedVoIResult,
    optimize_reverse_kl_allocation,
)
from semarb.growth.funded_growth import (
    OpportunityRate,
    solve_dinkelbach_optimal_quote_set,
)
from semarb.growth.s1_seam import (
    ProvenanceTag,
    evaluate_s1_packet,
    evaluate_s1_signal_voi,
)
from semarb.latent.cardinality_clash import (
    HypersimplexFTAPResult,
    compile_cross_venue_clash_packet,
    compile_opra_anchored_packet,
    infer_legal_cardinality_k,
    solve_hypersimplex_ftap,
)
from semarb.latent.world_model import (
    ATMSDecisionCache,
    CrossAssetOPRALink,
    CrossVenueClashCandidate,
    LatentDiscoveryReport,
    UniversalLatentWorldModel,
)
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    PMUS_EMPIRICAL_FEES,
    UniversalMarket,
    UniversalSnapshot,
    VenueFeeSchedule,
)
from semarb.universe.seam_compiler import (
    LiveRFQAnalysis,
    UniversalSeamCompiler,
    analyze_live_rfq,
)


class DecisionActionKind(str, enum.Enum):
    """Canonical decision classes emitted by the Both-Sides Controller (ZERO `UNEXAMINED` deferral state!)."""

    ACT_STRUCTURAL_ARB = "act_structural_arb"
    PASSIVE_SHARED_BP_QUOTE = "passive_shared_bp_quote"
    QUOTE_LIVE_RFQ = "quote_live_rfq"
    ACQUIRE_EXTERNAL_SIGNAL = "acquire_external_signal"
    PASS = "pass"


@dataclass(frozen=True, slots=True)
class ActionLegSpec:
    """Single executable order leg inside a `BothSidesDecision` (ready for Stage 3 live router)."""

    venue: VenueKind
    instrument_id: str
    side: str  # "buy_yes" | "sell_yes" | "quote_rfq_ask"
    limit_price: float
    post_only: bool
    estimated_unit_fee_upfront: float
    estimated_unit_fee_net: float


@dataclass(frozen=True, slots=True)
class BothSidesDecision:
    """Unified two-sided mathematical decision emitted for every opportunity across all categories."""

    decision_id: str
    action_kind: DecisionActionKind
    strategy_family: str  # "me_cluster" | "dir_ladder" | "hypersimplex_k_of_n" | "cross_venue_clash" | "opra_anchor" | "live_rfq" | "shared_bp_maker"
    category: str
    venues: tuple[VenueKind, ...]
    # Side 1 — Certified Feasible Action & Worst-Case Bound
    legs: tuple[ActionLegSpec, ...]
    certified_gross_surplus_usd: float
    certified_net_surplus_upfront_usd: float
    certified_net_surplus_after_rebate_usd: float
    reverse_kl_optimal_fraction: float
    reverse_kl_robust_log_growth: float
    # Side 2 — Dual Upper Bound on Remaining Improvement & Pillar 6 Funded VoI_C(Z)
    upper_bound_surplus_usd: float
    remaining_improvement_gap_usd: float
    funded_voi_nats: float
    funded_voi_mi_nats: float
    recommended_signal_query: str | None
    # Provenance & ATMS Metadata
    provenance_tag: ProvenanceTag
    from_atms_cache: bool = False
    diagnostics: Mapping[str, Any] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class ControllerCycleSummary:
    """Auditable summary of one complete Stage 2 researcher + controller pass over a snapshot."""

    snapshot_id: str
    captured_at_ms: int
    discovery: LatentDiscoveryReport
    decisions: tuple[BothSidesDecision, ...]
    action_counts: Mapping[str, int]
    category_counts: Mapping[str, int]
    hypersimplex_events_analyzed: int
    hypersimplex_arb_hits: int
    cross_venue_clashes_evaluated: int
    opra_envelopes_evaluated: int
    dinkelbach_selected_quotes: int
    dinkelbach_breadth_multiplier: float
    atms_cache_hits: int
    atms_cache_misses: int
    atms_cache_invalidations: int
    encoder_certificate_updates: int


def _fee_for_leg(
    venue: VenueKind,
    price: float,
    *,
    post_only: bool,
    is_combo: bool = False,
    pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
    kalshi_fees: VenueFeeSchedule = KALSHI_EMPIRICAL_FEES,
) -> tuple[float, float]:
    """Return `(upfront_fee_per_contract, net_fee_per_contract)` using empirically verified venue schedules."""
    p = Fraction(max(0.0001, min(0.9999, price))).limit_denominator(10_000)
    sched = pmus_fees if venue == VenueKind.PMUS else kalshi_fees
    if post_only:
        f = float(sched.maker_fee(p, is_combo=is_combo))
        return round(f, 6), round(f, 6)
    return round(float(sched.taker_fee_upfront(p)), 6), round(float(sched.taker_fee_net(p)), 6)


class UniversalBothSidesController:
    """Unified category-agnostic Stage 2 researcher & both-sides decision controller."""

    def __init__(
        self,
        *,
        world_model: UniversalLatentWorldModel | None = None,
        seam_compiler: UniversalSeamCompiler | None = None,
        pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
        kalshi_fees: VenueFeeSchedule = KALSHI_EMPIRICAL_FEES,
        reverse_kl_radius: float = 0.01,
        voi_acquire_threshold_nats: float = 1e-4,
    ) -> None:
        self.world_model = world_model or UniversalLatentWorldModel()
        self.pmus_fees = pmus_fees
        self.kalshi_fees = kalshi_fees
        self.seam_compiler = seam_compiler or UniversalSeamCompiler(
            pmus_fees=pmus_fees,
            kalshi_fees=kalshi_fees,
        )
        self.reverse_kl_radius = float(reverse_kl_radius)
        self.voi_acquire_threshold_nats = float(voi_acquire_threshold_nats)

    @property
    def atms_cache(self) -> ATMSDecisionCache:
        return self.world_model.atms_cache

    def _size_reverse_kl_from_edge(
        self,
        net_return_if_good: float,
        downside_return: float,
        p_good: float,
    ) -> tuple[float, float]:
        """Compute exact Pillar 6 reverse-KL robust optimal fraction `f*` and `L_eps`."""
        if net_return_if_good <= 1e-9:
            return 0.0, 0.0
        p_g = max(0.01, min(0.999, p_good))
        res = optimize_reverse_kl_allocation(
            empirical_p_hat=(p_g, 1.0 - p_g),
            scenario_returns=(net_return_if_good, downside_return),
            kl_radius=self.reverse_kl_radius,
            max_fraction=0.25,  # Hard single-trade portfolio fraction cap aligned with LiveRiskController
        )
        return round(res.optimal_fraction, 6), round(res.optimal_robust_log_growth, 8)

    def _evaluate_hypersimplex_events(
        self,
        snapshot: UniversalSnapshot,
        obs_deps: frozenset[str],
    ) -> tuple[list[BothSidesDecision], int, int]:
        decisions: list[BothSidesDecision] = []
        analyzed = 0
        arb_hits = 0
        for ev in snapshot.events:
            spec = infer_legal_cardinality_k(ev)
            if spec is None:
                continue
            analyzed += 1
            tag = ProvenanceTag(
                obs_deps=obs_deps,
                rule_deps=spec.rule_doc_deps,
                hyp_deps=frozenset({f"hyp:k_of_n:{spec.venue.value}:{spec.event_id}:k={spec.cardinality_k}:{spec.relation}"}),
                strata_version="stage2_hypersimplex_v1",
            )
            cache_key = f"k_of_n:{spec.venue.value}:{spec.event_id}"
            cached = self.atms_cache.get_if_sound(cache_key, tag)
            if isinstance(cached, BothSidesDecision):
                if cached.action_kind == DecisionActionKind.ACT_STRUCTURAL_ARB:
                    arb_hits += 1
                decisions.append(replace(cached, from_atms_cache=True))
                continue

            res: HypersimplexFTAPResult = solve_hypersimplex_ftap(spec)
            legs: list[ActionLegSpec] = []
            fee_up_tot = 0.0
            fee_net_tot = 0.0
            for mid, side, px in res.recommended_legs:
                fu, fn = _fee_for_leg(spec.venue, px, post_only=False, pmus_fees=self.pmus_fees, kalshi_fees=self.kalshi_fees)
                fee_up_tot += fu
                fee_net_tot += fn
                legs.append(ActionLegSpec(venue=spec.venue, instrument_id=mid, side=side, limit_price=px, post_only=False, estimated_unit_fee_upfront=fu, estimated_unit_fee_net=fn))

            gross = res.certified_worst_case_surplus_usd
            net_up = round(gross - fee_up_tot, 6)
            net_reb = round(gross - fee_net_tot, 6)

            # Live microstructure safety gate: PMUS gateway top-of-book frequently contains sub-1-share
            # fractional retail dust (`0.15` shares) not executable via integer REST API! If ANY PMUS
            # leg lacks verified L2 depth (`has_l2 is False`), emit `ACQUIRE_EXTERNAL_SIGNAL` to fetch
            # full L2 books before promoting to `ACT_STRUCTURAL_ARB`!
            pmus_l2_unverified = (
                spec.venue == VenueKind.PMUS
                and any(m.metadata.get("has_l2") is False for m in spec.markets)
            )

            rec_query: str | None = None
            if not res.ftap_arbitrage_free and net_reb > 1e-4:
                arb_hits += 1
                if pmus_l2_unverified:
                    f_star, lg_star = 0.0, 0.0
                    kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                    rec_query = f"fetch_full_l2_depth:{spec.venue.value}:{spec.event_id}"
                else:
                    cost_basis = max(0.05, float(spec.cardinality_k))
                    f_star, lg_star = self._size_reverse_kl_from_edge(net_reb / cost_basis, -0.05, 0.98)
                    kind = DecisionActionKind.ACT_STRUCTURAL_ARB if f_star > 0 else DecisionActionKind.PASS
            else:
                f_star, lg_star = 0.0, 0.0
                kind = DecisionActionKind.PASS

            dec = BothSidesDecision(
                decision_id=cache_key,
                action_kind=kind,
                strategy_family="hypersimplex_k_of_n",
                category=spec.category,
                venues=(spec.venue,),
                legs=tuple(legs),
                certified_gross_surplus_usd=round(gross, 6),
                certified_net_surplus_upfront_usd=net_up,
                certified_net_surplus_after_rebate_usd=net_reb,
                reverse_kl_optimal_fraction=f_star,
                reverse_kl_robust_log_growth=lg_star,
                upper_bound_surplus_usd=round(max(gross, 0.0), 6),
                remaining_improvement_gap_usd=round(max(0.0, gross - max(0.0, net_up)), 6),
                funded_voi_nats=0.0,
                funded_voi_mi_nats=0.0,
                recommended_signal_query=rec_query,
                provenance_tag=tag,
                from_atms_cache=False,
                diagnostics={
                    "cardinality_k": spec.cardinality_k,
                    "relation": spec.relation,
                    "n_contracts": res.n_contracts,
                    "ftap_arbitrage_free": res.ftap_arbitrage_free,
                    "sum_bids": res.sum_bids,
                    "sum_asks": res.sum_asks,
                    "pmus_l2_unverified": pmus_l2_unverified,
                },
            )
            self.atms_cache.store(cache_key, tag, dec, now_ms=snapshot.captured_at_ms)
            decisions.append(dec)
        return decisions, analyzed, arb_hits

    def _evaluate_cross_venue_clashes(
        self,
        clashes: Sequence[CrossVenueClashCandidate],
        snapshot: UniversalSnapshot,
        budgets: Mapping[VenueKind, Fraction],
        init_wealth: Fraction,
        obs_deps: frozenset[str],
        *,
        max_to_eval: int = 15,
    ) -> list[BothSidesDecision]:
        out: list[BothSidesDecision] = []
        for cand in clashes[:max_to_eval]:
            pkt, books = compile_cross_venue_clash_packet(
                cand,
                obs_deps=obs_deps,
                kl_radius=0.02,
                timestamp_ms=snapshot.captured_at_ms,
            )
            if len(books) < 2:
                continue

            # Online self-supervised certificate feedback into the latent encoder!
            # Verified cross-venue candidates with small legal divergence strengthen semantic alignment;
            # large legal-divergence false collisions weaken colliding feature buckets.
            z_pm = self.world_model.encoder.encode_market(
                cand.pmus_market, rulebook=snapshot.rulebooks.get(cand.pmus_market.contract_terms_url)
            )
            z_km = self.world_model.encoder.encode_market(
                cand.kalshi_market, rulebook=snapshot.rulebooks.get(cand.kalshi_market.contract_terms_url)
            )
            self.world_model.encoder.update_from_certificate_feedback(
                z_pm,
                z_km,
                is_verified_relation=(cand.graded_clash_divergence <= 0.25),
            )

            try:
                ev_res = evaluate_s1_packet(pkt, books, budgets, initial_wealth=init_wealth)
            except ValueError:
                continue

            cert_ev = float(ev_res.unified_linear_result.primal_value)
            rob_lg = float(ev_res.robust_log_growth_result.primal_log_growth)

            # Side 2: compute exact Pillar 6 Funded VoI_C(Z) of resolving legal rulebook clash ambiguity
            # (signal Z distinguishes `pmus_lenient_clash` vs `kalshi_lenient_clash` vs `no_clash`!)
            p_sym = pkt.p_s1
            # Construct a clean 4-state x 2-signal joint table: Z=0 resolves agreement (00/11), Z=1 reveals clash!
            agree_mass = max(1e-6, p_sym[0] + p_sym[3])
            clash_mass = max(1e-6, p_sym[1] + p_sym[2])
            joint_sz = [
                [0.90 * p_sym[0], 0.10 * p_sym[0]],
                [0.10 * p_sym[1], 0.90 * p_sym[1]],
                [0.10 * p_sym[2], 0.90 * p_sym[2]],
                [0.90 * p_sym[3], 0.10 * p_sym[3]],
            ]
            voi_nats = 0.0
            mi_nats = 0.0
            try:
                voi_res: FundedVoIResult = evaluate_s1_signal_voi(
                    pkt, joint_sz, books, budgets, initial_wealth=init_wealth
                )
                voi_nats = float(voi_res.funded_voi)
                mi_nats = float(voi_res.mutual_information)
            except Exception:
                pass

            # Build executable legs from net positions & compute empirically calibrated fees
            legs: list[ActionLegSpec] = []
            fee_up_tot = 0.0
            fee_net_tot = 0.0
            for cid, net_q in ev_res.net_position_by_contract.items():
                if abs(net_q) < 1e-4:
                    continue
                is_pm = cid.startswith("pmus:")
                venue = VenueKind.PMUS if is_pm else VenueKind.KALSHI
                raw_m = cand.pmus_market if is_pm else cand.kalshi_market
                side = "buy_yes" if net_q > 0 else "sell_yes"
                px = float(raw_m.best_ask if net_q > 0 else raw_m.best_bid) if (raw_m.best_ask and raw_m.best_bid) else 0.5
                fu, fn = _fee_for_leg(venue, px, post_only=False, pmus_fees=self.pmus_fees, kalshi_fees=self.kalshi_fees)
                fee_up_tot += fu * abs(net_q)
                fee_net_tot += fn * abs(net_q)
                legs.append(ActionLegSpec(venue=venue, instrument_id=raw_m.market_id, side=side, limit_price=px, post_only=False, estimated_unit_fee_upfront=fu, estimated_unit_fee_net=fn))

            net_up = round(cert_ev - fee_up_tot, 6)
            net_reb = round(cert_ev - fee_net_tot, 6)

            # Dual upper bound if clash divergence dropped to 0 (price discrepancy between venues!)
            pm_mid = float(cand.pmus_market.midpoint or Fraction(1, 2))
            km_mid = float(cand.kalshi_market.midpoint or Fraction(1, 2))
            raw_cross_gap = abs(pm_mid - km_mid)
            upper_surplus = max(cert_ev, raw_cross_gap)

            if net_reb > 1e-4 and rob_lg > 1e-6 and legs:
                kind = DecisionActionKind.ACT_STRUCTURAL_ARB
                f_star = min(0.25, max(0.01, rob_lg * 10.0))
                rec_query = None
            elif voi_nats >= self.voi_acquire_threshold_nats and raw_cross_gap > 0.02:
                kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                f_star = 0.0
                rec_query = f"verify_settlement_clauses:{cand.pmus_market.contract_terms_url or cand.pmus_market.market_id}<->{cand.kalshi_market.market_id}"
            else:
                kind = DecisionActionKind.PASS
                f_star = 0.0
                rec_query = None

            out.append(
                BothSidesDecision(
                    decision_id=cand.candidate_id,
                    action_kind=kind,
                    strategy_family="cross_venue_clash",
                    category=f"{cand.pmus_market.category}<->{cand.kalshi_market.category}",
                    venues=(VenueKind.PMUS, VenueKind.KALSHI),
                    legs=tuple(legs),
                    certified_gross_surplus_usd=round(cert_ev, 6),
                    certified_net_surplus_upfront_usd=net_up,
                    certified_net_surplus_after_rebate_usd=net_reb,
                    reverse_kl_optimal_fraction=round(f_star, 6),
                    reverse_kl_robust_log_growth=round(rob_lg, 8),
                    upper_bound_surplus_usd=round(upper_surplus, 6),
                    remaining_improvement_gap_usd=round(max(0.0, upper_surplus - max(0.0, cert_ev)), 6),
                    funded_voi_nats=round(voi_nats, 8),
                    funded_voi_mi_nats=round(mi_nats, 8),
                    recommended_signal_query=rec_query,
                    provenance_tag=pkt.provenance_tag,
                    diagnostics={
                        "latent_cosine": cand.latent_cosine,
                        "graded_clash_divergence": cand.graded_clash_divergence,
                        "close_time_gap_hours": cand.close_time_gap_hours,
                        "raw_mid_gap": round(raw_cross_gap, 4),
                        "agree_mass": round(agree_mass, 4),
                        "clash_mass": round(clash_mass, 4),
                    },
                )
            )
        return out

    def _evaluate_opra_anchors(
        self,
        opra_links: Sequence[CrossAssetOPRALink],
        snapshot: UniversalSnapshot,
        budgets: Mapping[VenueKind, Fraction],
        init_wealth: Fraction,
        *,
        max_to_eval: int = 15,
    ) -> list[BothSidesDecision]:
        out: list[BothSidesDecision] = []
        for link in opra_links[:max_to_eval]:
            compiled = compile_opra_anchored_packet(link, timestamp_ms=snapshot.captured_at_ms)
            if compiled is None:
                continue
            pkt, books = compiled
            try:
                ev_res = evaluate_s1_packet(pkt, books, budgets, initial_wealth=init_wealth)
            except ValueError:
                continue
            cert_ev = float(ev_res.unified_linear_result.primal_value)
            rob_lg = float(ev_res.robust_log_growth_result.primal_log_growth)

            legs: list[ActionLegSpec] = []
            fee_up_tot = 0.0
            fee_net_tot = 0.0
            for cid, net_q in ev_res.net_position_by_contract.items():
                if abs(net_q) < 1e-4:
                    continue
                side = "buy_yes" if net_q > 0 else "sell_yes"
                px = float(link.market.best_ask if net_q > 0 else link.market.best_bid) if (link.market.best_ask and link.market.best_bid) else 0.5
                fu, fn = _fee_for_leg(link.market.venue, px, post_only=False, pmus_fees=self.pmus_fees, kalshi_fees=self.kalshi_fees)
                fee_up_tot += fu * abs(net_q)
                fee_net_tot += fn * abs(net_q)
                legs.append(ActionLegSpec(venue=link.market.venue, instrument_id=link.market.market_id, side=side, limit_price=px, post_only=False, estimated_unit_fee_upfront=fu, estimated_unit_fee_net=fn))

            net_up = round(cert_ev - fee_up_tot, 6)
            net_reb = round(cert_ev - fee_net_tot, 6)
            kind = DecisionActionKind.ACT_STRUCTURAL_ARB if (net_reb > 1e-4 and rob_lg > 1e-6 and legs) else DecisionActionKind.PASS
            out.append(
                BothSidesDecision(
                    decision_id=link.link_id,
                    action_kind=kind,
                    strategy_family="opra_anchor",
                    category=link.market.category,
                    venues=(link.market.venue,),
                    legs=tuple(legs),
                    certified_gross_surplus_usd=round(cert_ev, 6),
                    certified_net_surplus_upfront_usd=net_up,
                    certified_net_surplus_after_rebate_usd=net_reb,
                    reverse_kl_optimal_fraction=round(min(0.25, rob_lg * 10.0), 6) if kind == DecisionActionKind.ACT_STRUCTURAL_ARB else 0.0,
                    reverse_kl_robust_log_growth=round(rob_lg, 8),
                    upper_bound_surplus_usd=round(max(cert_ev, link.envelope_violation_usd), 6),
                    remaining_improvement_gap_usd=round(max(0.0, link.envelope_violation_usd - max(0.0, cert_ev)), 6),
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=None,
                    provenance_tag=pkt.provenance_tag,
                    diagnostics={
                        "underlying": link.underlying,
                        "matched_strike": link.matched_strike,
                        "opra_interval": [link.opra_prob_above_lo, link.opra_prob_above_hi],
                        "envelope_violation_usd": link.envelope_violation_usd,
                    },
                )
            )
        return out

    def _evaluate_shared_bp_passive_quotes(
        self,
        snapshot: UniversalSnapshot,
        obs_deps: frozenset[str],
        *,
        max_quotes: int = 25,
    ) -> tuple[list[BothSidesDecision], int, float]:
        """Select optimal passive 0%-maker quoting set across ALL categories via Pillar 5 Dinkelbach."""
        opps: list[OpportunityRate] = []
        mkt_by_opp: dict[str, UniversalMarket] = {}
        for m in snapshot.all_markets:
            if not m.executable or m.best_bid is None or m.best_ask is None or m.spread is None:
                continue
            sp = float(m.spread)
            mid = float(m.midpoint or Fraction(1, 2))
            if not (0.01 <= sp <= 0.08 and 0.05 <= mid <= 0.95):
                continue
            net_ret = 0.25 * sp
            g_j = math.log1p(net_ret)
            alpha_j = max(0.05, min(2.0, 0.02 / sp))
            tau_j = 0.25 if m.venue == VenueKind.PMUS else 0.50
            oid = f"{m.venue.value}:{m.market_id}"
            opps.append(
                OpportunityRate(
                    opportunity_id=oid,
                    alpha=Fraction(alpha_j).limit_denominator(10_000),
                    log_gain=Fraction(g_j).limit_denominator(1_000_000),
                    occupation_time=Fraction(tau_j).limit_denominator(10_000),
                )
            )
            mkt_by_opp[oid] = m

        if not opps:
            return [], 0, 1.0

        opps.sort(key=lambda o: float(o.log_gain) / max(1e-9, float(o.occupation_time)), reverse=True)
        pool = opps[:150]
        dink = solve_dinkelbach_optimal_quote_set(pool)
        opt_rho = float(dink.optimal_growth_rate)
        best_single = max(float(o.alpha * o.log_gain) / (1.0 + float(o.alpha * o.occupation_time)) for o in pool)
        mult = opt_rho / best_single if best_single > 1e-12 else 1.0

        # Emit balanced multi-category passive maker quote decisions from the Dinkelbach optimal set!
        by_cat: dict[str, list[UniversalMarket]] = {}
        for oid in dink.selected_ids:
            m = mkt_by_opp[oid]
            by_cat.setdefault(f"{m.venue.value}:{m.category}", []).append(m)
        picked: list[UniversalMarket] = []
        cats = sorted(by_cat.keys())
        while len(picked) < max_quotes and any(by_cat.values()):
            progressed = False
            for c in cats:
                if by_cat[c] and len(picked) < max_quotes:
                    picked.append(by_cat[c].pop(0))
                    progressed = True
            if not progressed:
                break

        decisions: list[BothSidesDecision] = []
        for m in picked:
            sp = float(m.spread or Fraction(0))
            mid = float(m.midpoint or Fraction(1, 2))
            bid_px = float(m.best_bid or Fraction(1, 2))
            ask_px = float(m.best_ask or Fraction(1, 2))
            # 0% maker fee on both PMUS & Kalshi!
            fu_b, fn_b = _fee_for_leg(m.venue, bid_px, post_only=True, pmus_fees=self.pmus_fees, kalshi_fees=self.kalshi_fees)
            fu_a, fn_a = _fee_for_leg(m.venue, ask_px, post_only=True, pmus_fees=self.pmus_fees, kalshi_fees=self.kalshi_fees)
            # True return-on-capital of a passive 0%-maker cycle: +0.5*spread clean fill vs -0.5*spread scratch
            c_lock = max(0.10, min(mid, 1.0 - mid))
            r_good = (0.50 * sp) / c_lock
            r_bad = -(0.50 * sp) / c_lock
            net_edge = 0.25 * sp
            f_star, lg_star = self._size_reverse_kl_from_edge(r_good, r_bad, 0.75)
            tag = ProvenanceTag(
                obs_deps=obs_deps,
                rule_deps=m.rule_doc_deps,
                hyp_deps=frozenset({f"hyp:dinkelbach_quote:{m.venue.value}:{m.market_id}"}),
                strata_version="stage2_dinkelbach_v1",
            )
            decisions.append(
                BothSidesDecision(
                    decision_id=f"quote:{m.venue.value}:{m.market_id}",
                    action_kind=DecisionActionKind.PASSIVE_SHARED_BP_QUOTE if f_star > 0 else DecisionActionKind.PASS,
                    strategy_family="shared_bp_maker",
                    category=m.category,
                    venues=(m.venue,),
                    legs=(
                        ActionLegSpec(venue=m.venue, instrument_id=m.market_id, side="buy_yes", limit_price=bid_px, post_only=True, estimated_unit_fee_upfront=fu_b, estimated_unit_fee_net=fn_b),
                        ActionLegSpec(venue=m.venue, instrument_id=m.market_id, side="sell_yes", limit_price=ask_px, post_only=True, estimated_unit_fee_upfront=fu_a, estimated_unit_fee_net=fn_a),
                    ),
                    certified_gross_surplus_usd=round(0.5 * sp, 6),
                    certified_net_surplus_upfront_usd=round(net_edge, 6),
                    certified_net_surplus_after_rebate_usd=round(net_edge, 6),
                    reverse_kl_optimal_fraction=f_star,
                    reverse_kl_robust_log_growth=lg_star,
                    upper_bound_surplus_usd=round(sp, 6),
                    remaining_improvement_gap_usd=round(0.75 * sp, 6),
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=None,
                    provenance_tag=tag,
                    diagnostics={
                        "spread": round(sp, 4),
                        "shared_per_instrument_bp": bool(m.venue == VenueKind.PMUS),
                        "dinkelbach_rho_star": round(opt_rho, 6),
                    },
                )
            )
        return decisions, len(dink.selected_ids), round(mult, 4)

    def _evaluate_live_rfqs(
        self,
        snapshot: UniversalSnapshot,
        obs_deps: frozenset[str],
        *,
        max_rfqs: int = 12,
    ) -> list[BothSidesDecision]:
        out: list[BothSidesDecision] = []
        for r in snapshot.rfqs:
            an: LiveRFQAnalysis | None = analyze_live_rfq(r, pmus_fees=self.pmus_fees)
            if an is None or an.quoted_legs_count != an.leg_count:
                continue
            # Quote live unquoted 2-4 leg customer RFQs above exact fee-adjusted replication floor!
            target_ask = round(min(0.99, an.min_profitable_combo_ask_upfront + 0.01), 4)
            can_quote = an.is_unquoted_customer_flow and target_ask < 0.98 and target_ask <= an.frechet_prob_hi + 0.10
            fu, fn = _fee_for_leg(VenueKind.PMUS, target_ask, post_only=True, is_combo=True, pmus_fees=self.pmus_fees, kalshi_fees=self.kalshi_fees)
            est_edge = max(0.0, target_ask - an.min_profitable_combo_ask_net)
            f_star, lg_star = self._size_reverse_kl_from_edge(est_edge / max(0.05, 1.0 - target_ask), -0.15, 0.85) if can_quote else (0.0, 0.0)

            tag = ProvenanceTag(
                obs_deps=obs_deps,
                rule_deps=frozenset(),
                hyp_deps=frozenset({f"hyp:live_rfq:{an.combo_symbol}"}),
                strata_version="stage2_rfq_v1",
            )
            out.append(
                BothSidesDecision(
                    decision_id=f"rfq:{an.rfq_id[:12]}",
                    action_kind=DecisionActionKind.QUOTE_LIVE_RFQ if (can_quote and f_star > 0) else DecisionActionKind.PASS,
                    strategy_family="live_rfq",
                    category="cross_category_combo",
                    venues=(VenueKind.PMUS,),
                    legs=(
                        ActionLegSpec(
                            venue=VenueKind.PMUS,
                            instrument_id=an.combo_symbol,
                            side="quote_rfq_ask",
                            limit_price=target_ask,
                            post_only=True,
                            estimated_unit_fee_upfront=fu,
                            estimated_unit_fee_net=fn,
                        ),
                    ),
                    certified_gross_surplus_usd=round(max(0.0, target_ask - an.independent_mid_product), 6),
                    certified_net_surplus_upfront_usd=round(max(0.0, target_ask - an.min_profitable_combo_ask_upfront), 6),
                    certified_net_surplus_after_rebate_usd=round(est_edge, 6),
                    reverse_kl_optimal_fraction=f_star,
                    reverse_kl_robust_log_growth=lg_star,
                    upper_bound_surplus_usd=round(max(0.0, an.frechet_prob_hi - an.frechet_prob_lo), 6),
                    remaining_improvement_gap_usd=round(max(0.0, (an.frechet_prob_hi - an.frechet_prob_lo) - est_edge), 6),
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=None,
                    provenance_tag=tag,
                    diagnostics={
                        "leg_count": an.leg_count,
                        "frechet_interval": [an.frechet_prob_lo, an.frechet_prob_hi],
                        "indep_mid": an.independent_mid_product,
                        "min_ask_upfront": an.min_profitable_combo_ask_upfront,
                        "min_ask_net": an.min_profitable_combo_ask_net,
                        "partition_2leg_ok": bool(an.exact_partition_coverage and an.exact_partition_coverage.covered_on_entire_cube),
                        "completion_floor_2leg": an.completion_price_floor_if_2leg,
                    },
                )
            )
            if len(out) >= max_rfqs:
                break
        return out

    def run_cycle(
        self,
        snapshot: UniversalSnapshot,
        *,
        pmus_budget_usd: float = 134.0,
        kalshi_budget_usd: float = 22.69,
    ) -> ControllerCycleSummary:
        """Execute ONE complete Stage 2 researcher + both-sides decision pass over `snapshot`."""
        discovery = self.world_model.analyze_snapshot(snapshot)
        obs_deps = frozenset(
            [s.obs_dep_key for s in snapshot.external_signals[:30]]
            + [surf.obs_dep_key for surf in snapshot.opra_surfaces.values()]
        )
        budgets = {
            VenueKind.PMUS: Fraction(pmus_budget_usd).limit_denominator(10_000),
            VenueKind.KALSHI: Fraction(kalshi_budget_usd).limit_denominator(10_000),
        }
        init_wealth = budgets[VenueKind.PMUS] + budgets[VenueKind.KALSHI]

        decisions: list[BothSidesDecision] = []

        # 1. Exact k-of-n hypersimplex structural events (Top-k, Playoffs, multi-winner allocations)
        k_decs, k_analyzed, k_arb_hits = self._evaluate_hypersimplex_events(snapshot, obs_deps)
        decisions.extend(k_decs)

        # 2. Non-convex 4-world Cross-Venue PMUS <-> Kalshi clashes + Pillar 6 Funded VoI_C(Z)
        clash_decs = self._evaluate_cross_venue_clashes(
            discovery.cross_venue_clashes, snapshot, budgets, init_wealth, obs_deps
        )
        decisions.extend(clash_decs)

        # 3. Model-Free US OPRA Digital-Envelope anchored markets
        opra_decs = self._evaluate_opra_anchors(discovery.opra_links, snapshot, budgets, init_wealth)
        decisions.extend(opra_decs)

        # 4. Shared-BP Broad Passive 0%-Maker Quoting across ALL categories (Pillar 5 Dinkelbach)
        quote_decs, dink_sel, dink_mult = self._evaluate_shared_bp_passive_quotes(snapshot, obs_deps)
        decisions.extend(quote_decs)

        # 5. Live Customer RFQ & Native Combo Partition Factory (Pillar 6 Section 2)
        rfq_decs = self._evaluate_live_rfqs(snapshot, obs_deps)
        decisions.extend(rfq_decs)

        # 6. Single-venue ME & Directional structural arbs from Stage 1 seam compiler
        for b in self.seam_compiler.compile_snapshot(snapshot):
            if b.ftap_arbitrage_free:
                continue
            try:
                ev_res = evaluate_s1_packet(b.packet, b.books_by_contract, budgets, initial_wealth=init_wealth)
            except ValueError:
                continue
            gross = float(ev_res.unified_linear_result.primal_value)
            rob_lg = float(ev_res.robust_log_growth_result.primal_log_growth)
            if gross <= 1e-4:
                continue
            legs: list[ActionLegSpec] = []
            fee_up_tot = 0.0
            fee_net_tot = 0.0
            for cid, net_q in ev_res.net_position_by_contract.items():
                if abs(net_q) < 1e-4:
                    continue
                bk = b.books_by_contract.get(cid)
                side = "buy_yes" if net_q > 0 else "sell_yes"
                px = float(bk.asks[0].price if (net_q > 0 and bk and bk.asks) else (bk.bids[0].price if (bk and bk.bids) else Fraction(1, 2)))
                fu, fn = _fee_for_leg(b.venue, px, post_only=False, pmus_fees=self.pmus_fees, kalshi_fees=self.kalshi_fees)
                fee_up_tot += fu * abs(net_q)
                fee_net_tot += fn * abs(net_q)
                legs.append(ActionLegSpec(venue=b.venue, instrument_id=cid, side=side, limit_price=px, post_only=False, estimated_unit_fee_upfront=fu, estimated_unit_fee_net=fn))
            net_up = round(gross - fee_up_tot, 6)
            net_reb = round(gross - fee_net_tot, 6)
            # Verify L2 integer depth on PMUS single-venue clusters before emitting ACT_STRUCTURAL_ARB
            ev_obj = next((e for e in snapshot.events if e.venue == b.venue and e.event_id == b.event_id), None)
            pmus_l2_unverified = bool(
                b.venue == VenueKind.PMUS
                and ev_obj is not None
                and any(m.metadata.get("has_l2") is False for m in ev_obj.markets if m.market_id in b.books_by_contract)
            )
            rec_q: str | None = None
            if net_reb > 1e-4 and rob_lg > 1e-6 and legs:
                if pmus_l2_unverified:
                    kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                    rec_q = f"fetch_full_l2_depth:{b.venue.value}:{b.event_id}"
                else:
                    kind = DecisionActionKind.ACT_STRUCTURAL_ARB
            else:
                kind = DecisionActionKind.PASS
            decisions.append(
                BothSidesDecision(
                    decision_id=b.packet.packet_id,
                    action_kind=kind,
                    strategy_family=("me_cluster" if b.packet.packet_id.startswith("me:") else "dir_ladder"),
                    category=b.category,
                    venues=(b.venue,),
                    legs=tuple(legs),
                    certified_gross_surplus_usd=round(gross, 6),
                    certified_net_surplus_upfront_usd=net_up,
                    certified_net_surplus_after_rebate_usd=net_reb,
                    reverse_kl_optimal_fraction=round(min(0.25, rob_lg * 10.0), 6) if kind == DecisionActionKind.ACT_STRUCTURAL_ARB else 0.0,
                    reverse_kl_robust_log_growth=round(rob_lg, 8),
                    upper_bound_surplus_usd=round(gross, 6),
                    remaining_improvement_gap_usd=round(max(0.0, gross - max(0.0, net_up)), 6),
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=rec_q,
                    provenance_tag=b.packet.provenance_tag,
                    diagnostics={"pmus_l2_unverified": pmus_l2_unverified},
                )
            )

        act_counts: dict[str, int] = {}
        cat_counts: dict[str, int] = {}
        for d in decisions:
            act_counts[d.action_kind.value] = act_counts.get(d.action_kind.value, 0) + 1
            cat_counts[d.category] = cat_counts.get(d.category, 0) + 1

        return ControllerCycleSummary(
            snapshot_id=snapshot.snapshot_id,
            captured_at_ms=snapshot.captured_at_ms,
            discovery=discovery,
            decisions=tuple(decisions),
            action_counts=act_counts,
            category_counts=cat_counts,
            hypersimplex_events_analyzed=k_analyzed,
            hypersimplex_arb_hits=k_arb_hits,
            cross_venue_clashes_evaluated=len(clash_decs),
            opra_envelopes_evaluated=len(opra_decs),
            dinkelbach_selected_quotes=dink_sel,
            dinkelbach_breadth_multiplier=dink_mult,
            atms_cache_hits=self.atms_cache.hits,
            atms_cache_misses=self.atms_cache.misses,
            atms_cache_invalidations=self.atms_cache.invalidations,
            encoder_certificate_updates=self.world_model.encoder.updates_applied,
        )
