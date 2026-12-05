"""Refactored Stage 2 Universal Both-Sides Controller grounded strictly in Pillar 7 Single-Policy Reconstruction.

Mechanically enforces all five structural invariants from `lean/SemArb/CoverableSubBasketPolicy.lean`:
1. **Single-Policy Reconstruction (`FundedPolicy`):** Every emitted decision owns ONE concrete
   `(existing_lots, order_legs_with_exact_qty)` portfolio. Settlement floor, expected dollar
   P&L, robust log-growth `L_eps`, upfront fees, and buying-power lockup are computed strictly
   on THAT identical policy — never mixing `unified_linear_result` with `robust_log_growth_result`.
2. **Exact Variable-Quantity Top-k L2 Sub-Basket LP (`solve_variable_qty_subbasket_lp`):**
   Walks real multi-tier L2 bid ladders at each market's true `min_trade_qty` (`0.01` via PMUS
   `/v2/orders`) to find capital-optimal sub-baskets maximizing return per scarce dollar, gated
   explicitly on governing-terms tie-clause verification.
3. **All-Leg-Count Coverable-Liability Two-Sided RFQ Pricing (`price_covered_rfq_two_sided`):**
   Evaluates 2..50 leg RFQs against pre-existing owned single-leg & sub-combo covers
   (`C = ∏_I X_i <= ∏_S X_i`), strictly honoring PMUS Rule 5.3(n)(ii)-(vii) (two-sided quotes,
   zero pre-hedging on private RFQ info, zero self-constructed `$0.01` markup!).
4. **Unified Lot-State Inventory Continuation (`evaluate_lot_continuation_actions`):**
   Values `hold`, `passive_exit`, `cross_exit`, and `cover_customer_rfq` jointly on every
   carried inventory lot.
5. **Zero Self-Grading & Zero Invented Priors:** Removes self-supervised heuristic feedback,
   hardcoded `90/10` VoI tables, ungrounded entity-token OPRA links, and hardcoded `0.25s`/`75%`
   passive execution triggers; inverts cross-venue discovery into the exact price-driven
   break-even disagreement question `E[(Y_s - Y_b)_+ | filled] < d`.

STRICTLY READ-ONLY: zero order submission endpoints, zero `UNEXAMINED` states.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
import enum
from fractions import Fraction
import math
from typing import Any, Mapping, Sequence

from semarb.core.clash_duality import OrderBookLadder
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import exact_proper_subset_min
from semarb.growth.coverable_policy import (
    CalibrationKind,
    CommittedComboObligation,
    ConcreteOrderLeg,
    CoveredRFQQuotePlan,
    FundedPolicy,
    InventoryLot,
    LotActionKind,
    LotContinuationOption,
    PartialFillContingency,
    PriceDrivenDisagreementQuery,
    SubBasketLPResult,
    SubBasketMarketInput,
    _floor_to_step,
    _walk_ask_ladder_exact,
    _walk_bid_ladder_exact,
    build_price_driven_disagreement_query,
    can_portfolio_support_joint_actions,
    compute_lot_encumbrance_and_proceeds,
    evaluate_lot_continuation_actions,
    price_covered_rfq_two_sided,
    solve_variable_qty_subbasket_lp,
)
from semarb.growth.endogenous_growth import AnytimeFillTiltLearner
from semarb.growth.s1_seam import ProvenanceTag, evaluate_s1_packet
from semarb.growth.s1_seam_consumer import (
    S1ResolutionBatchReport,
    S1SettlementInquiryConsumer,
)
from semarb.growth.sequence_financing import (
    CardinalityBound,
    CoupledAllocationResult,
    EndogenousCapitalRate,
    EntailmentCoverGraph,
    EntailmentEdge,
    SequenceCandidate,
    SequenceVoIItem,
    compute_entry_financing,
    compute_rfq_sale_financing,
    derive_endogenous_renewal_rate,
    rank_information_actions_by_sequence_voi,
    solve_coupled_sequence_allocation,
)
from semarb.latent.cardinality_clash import infer_legal_cardinality_k, is_event_cardinality_certified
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
    sha256_canonical,
)
from semarb.universe.seam_compiler import UniversalSeamCompiler


class DecisionActionKind(str, enum.Enum):
    """Canonical decision classes emitted by the Single-Policy Controller (ZERO `UNEXAMINED` state!)."""

    ACT_STRUCTURAL_ARB = "act_structural_arb"
    ACT_FUNDED_STATISTICAL = "act_funded_statistical"
    PASSIVE_SHARED_BP_QUOTE = "passive_shared_bp_quote"
    QUOTE_LIVE_RFQ = "quote_live_rfq"
    MANAGE_INVENTORY_LOT = "manage_inventory_lot"
    ACQUIRE_EXTERNAL_SIGNAL = "acquire_external_signal"
    PASS = "pass"


@dataclass(frozen=True, slots=True)
class ActionLegSpec:
    """Single concrete executable order leg carrying explicit positive `quantity`."""

    venue: VenueKind
    instrument_id: str
    side: str  # "buy_yes" | "sell_yes" | "rfq_two_sided_quote"
    quantity: float
    limit_price: float
    post_only: bool
    estimated_unit_fee_upfront: float
    estimated_unit_fee_net: float
    maker_bid_price: float | None = None  # LOW price: WE BUY (PMUS `"sellPrice"`)
    maker_ask_price: float | None = None  # HIGH price: WE SELL (PMUS `"buyPrice"`)

    def __post_init__(self) -> None:
        if self.quantity <= 0.0:
            raise ValueError(f"ActionLegSpec {self.instrument_id!r} requires quantity > 0, got {self.quantity}")
        if self.maker_bid_price is not None or self.maker_ask_price is not None:
            if self.maker_bid_price is None or self.maker_ask_price is None or not (0.0 < self.maker_bid_price < self.maker_ask_price < 1.0):
                raise ValueError(f"ActionLegSpec {self.instrument_id!r} invalid two-sided prices: bid={self.maker_bid_price}, ask={self.maker_ask_price}")


@dataclass(frozen=True, slots=True)
class BothSidesDecision:
    """Unified Single-Policy Reconstructed decision carrying both execution floor and research signal."""

    decision_id: str
    action_kind: DecisionActionKind
    strategy_family: str
    category: str
    venues: tuple[VenueKind, ...]
    calibration_kind: CalibrationKind
    # Single-Policy Reconstruction anchor — ALL metrics below match `funded_policy` identically!
    funded_policy: FundedPolicy | None
    legs: tuple[ActionLegSpec, ...]
    certified_gross_surplus_usd: float
    certified_net_surplus_upfront_usd: float
    certified_net_surplus_after_rebate_usd: float
    reverse_kl_optimal_fraction: float
    reverse_kl_robust_log_growth: float
    # Side 2 — Explicit upper bound / price-driven break-even query (ZERO fabricated 90/10 VoI!)
    upper_bound_surplus_usd: float
    remaining_improvement_gap_usd: float
    funded_voi_nats: float
    funded_voi_mi_nats: float
    recommended_signal_query: str | None
    provenance_tag: ProvenanceTag
    from_atms_cache: bool = False
    diagnostics: Mapping[str, Any] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class ControllerCycleSummary:
    """Auditable summary of one complete refactored Stage 2 pass over a snapshot + carried inventory."""

    snapshot_id: str
    captured_at_ms: int
    discovery: LatentDiscoveryReport
    decisions: tuple[BothSidesDecision, ...]
    covered_rfq_plans: tuple[CoveredRFQQuotePlan, ...]
    lot_continuations: Mapping[str, tuple[LotContinuationOption, ...]]
    disagreement_queries: tuple[PriceDrivenDisagreementQuery, ...]
    action_counts: Mapping[str, int]
    category_counts: Mapping[str, int]
    subbasket_events_analyzed: int
    subbasket_arb_hits: int
    cross_venue_clashes_evaluated: int
    opra_envelopes_evaluated: int
    atms_cache_hits: int
    atms_cache_misses: int
    atms_cache_invalidations: int
    encoder_certificate_updates: int
    # Pillar 8 — Dynamic Sequence Allocation, Endogenous Capital Rate, Ranked VoI & Entailment Graph
    sequence_allocation: CoupledAllocationResult | None = None
    endogenous_capital_rate: EndogenousCapitalRate | None = None
    ranked_information_actions: tuple[SequenceVoIItem, ...] = ()
    entailment_edges_count: int = 0
    cardinality_bounds_count: int = 0
    s1_resolution_report: S1ResolutionBatchReport | None = None


def _legs_from_policy(policy: FundedPolicy | None) -> tuple[ActionLegSpec, ...]:
    if policy is None:
        return ()
    out: list[ActionLegSpec] = []
    for l in policy.order_legs:
        q = float(l.quantity)
        out.append(
            ActionLegSpec(
                venue=l.venue,
                instrument_id=l.instrument_id,
                side=l.side,
                quantity=round(q, 4),
                limit_price=round(float(l.limit_price), 4),
                post_only=l.post_only,
                estimated_unit_fee_upfront=round(float(l.upfront_fee_usd) / max(1e-9, q), 6),
                estimated_unit_fee_net=round(float(l.net_fee_usd) / max(1e-9, q), 6),
                maker_bid_price=round(float(l.maker_bid_price), 4) if l.maker_bid_price is not None else None,
                maker_ask_price=round(float(l.maker_ask_price), 4) if l.maker_ask_price is not None else None,
            )
        )
    return tuple(out)


@dataclass(frozen=True, slots=True)
class PublicCoverDemandEvidence:
    """Empirical signed-leg public `/v1/rfqs/trades` & RFQ demand evidence for one straight leg.

    - Preserves EXACT sign (`side`: `"SIDE_BUY"` | `"SIDE_SELL"`) so NO-side cover demand is never
      conflated with YES-side demand!
    - Carries optional directly-hydrated live book (`best_bid`, `best_ask`, `bid_qty`, `ask_qty`)
      so high-frequency recurring RFQ legs missing from the first `/events` catalog pages are
      directly visible to Track 3 lawful passive cover acquisition!
    - Calibration status is strictly earned by repeated empirical prints (`observed_print_count`)
      + real `empirical_hit_rate` + Ville/Hoeffding KL-ball width (ZERO fabricated 0.5/0.5 priors!).
    """

    market_id: str
    vwap_combo_price: float
    observed_print_count: int
    observed_total_qty: float
    empirical_hit_rate: float | None = None
    side: str = "SIDE_BUY"  # "SIDE_BUY" (need long YES) | "SIDE_SELL" (need short YES / long NO)
    observed_rfq_count: int = 0
    best_bid: Fraction | None = None
    best_ask: Fraction | None = None
    bid_qty: Fraction = Fraction(0)
    ask_qty: Fraction = Fraction(0)
    min_trade_qty: Fraction = Fraction(1, 100)
    event_id: str = ""
    category: str = "direct_rfq_demand"
    # Pillar 9 Theorem 9.1 (`dealership_joint_acquisition_packaging_strong_duality`) multi-wave state-price valuation:
    # captures 2-way partitions `AB + A(1-B)`, Boolean 3-cycles, and overlapping `k >= 2` packs that single-combo
    # `cv > cov_cost` misses completely!
    multiwave_state_price_value_usd: float = 0.0
    multiwave_packed_claim_count: int = 0
    multiwave_aligned_pack_count: int = 0
    multiwave_calibrated_hit_rate: float | None = None


class UniversalBothSidesController:
    """Unified category-agnostic Stage 2 researcher & single-policy controller."""

    def __init__(
        self,
        *,
        world_model: UniversalLatentWorldModel | None = None,
        seam_compiler: UniversalSeamCompiler | None = None,
        pmus_fees: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
        kalshi_fees: VenueFeeSchedule = KALSHI_EMPIRICAL_FEES,
        reverse_kl_radius: float = 0.01,
    ) -> None:
        self.world_model = world_model or UniversalLatentWorldModel()
        self.pmus_fees = pmus_fees
        self.kalshi_fees = kalshi_fees
        self.seam_compiler = seam_compiler or UniversalSeamCompiler(
            pmus_fees=pmus_fees,
            kalshi_fees=kalshi_fees,
        )
        self.reverse_kl_radius = float(reverse_kl_radius)

    @property
    def atms_cache(self) -> ATMSDecisionCache:
        return self.world_model.atms_cache

    def _evaluate_variable_qty_subbaskets(
        self,
        snapshot: UniversalSnapshot,
        obs_deps: frozenset[str],
        *,
        budgets_by_venue: Mapping[VenueKind, float],
        initial_wealth_usd: float,
        verified_tie_rule_event_ids: frozenset[str] = frozenset(),
        capital_shadow_price_lambda: float = 0.0,
    ) -> tuple[list[BothSidesDecision], int, int]:
        """Run exact shadow-priced variable-quantity Top-k L2 Sub-Basket LP across ALL categories.

        Honors `s1-lab/CredalComposition.lean` (`losslessDisagreementCollapse`):
        - Sizes EVERY event strictly to its OWN venue budget (`budgets_by_venue[spec.venue]`)!
        - Retains the non-convex settlement interpretation family `spec.admissible_k_bounds`
          (e.g., `(k, k + 1)` when tie/co-winner clauses are open) instead of rigid mode-collapse:
          - If `lp_worst` (under `tie_buffer = max(admissible_k_bounds) - k`) STILL certifies a
            strictly positive settlement floor across ALL surviving interpretations, disagreement
            collapses identically (`TV = 0`) -> immediately `ACT_STRUCTURAL_ARB` (once L2 verified)!
          - Otherwise if `lp_base` is positive while `lp_worst` is non-positive, emits an exact
            disagreement inquiry (`verify_tie_settlement_terms`) with both floors in diagnostics!
        """
        decisions: list[BothSidesDecision] = []
        analyzed = 0
        arb_hits = 0

        for ev in snapshot.events:
            spec = infer_legal_cardinality_k(
                ev,
                rulebooks=snapshot.rulebooks,
                verified_event_ids=verified_tie_rule_event_ids,
            )
            if spec is None:
                continue
            analyzed += 1
            fees = self.pmus_fees if spec.venue == VenueKind.PMUS else self.kalshi_fees
            venue_bp = float(budgets_by_venue.get(spec.venue, 0.0))
            if venue_bp <= 0.0:
                continue

            # Exact O(n) lossless upper-bound screen (`bid_0 >= bid_1 >= ...` and `p - fee(p)` strictly increasing!):
            # If the sum of top-of-book fee-adjusted bids cannot beat `cardinality_k`, then NO multi-tier
            # variable-quantity short-YES sub-basket can possibly have positive surplus (`TV = 0` lossless!).
            eff_bid_upper_bound = sum(
                max(0.0, float(m.best_bid - fees.taker_fee_upfront(m.best_bid)))
                for m in spec.markets
                if m.executable and m.best_bid is not None
            )
            if eff_bid_upper_bound <= float(spec.cardinality_k) + 1e-9:
                continue

            # Canonical governing-certification gate (`s1-lab/WorldConservativity.lean` & `CredalComposition.lean`
            # + Lean `lower_bound_cannot_certify_short_basket` & `admissible_upper_bound_family_governed_by_max`):
            # - A lower bound (`relation == "at_least"`) NEVER certifies a short basket (`y ≡ 1` is admissible).
            # - Verifying an event's identity NEVER collapses surviving higher `admissible_k_bounds`:
            #   `worst_tie_buf = max(0, max(admissible_ks) - spec.cardinality_k)` holds UNCONDITIONALLY!
            is_certified, cert_source = is_event_cardinality_certified(
                ev,
                verified_event_ids=verified_tie_rule_event_ids,
            )
            has_upper_bound = spec.relation in ("exact", "at_most")
            admissible_ks = spec.admissible_k_bounds or (spec.cardinality_k,)
            worst_tie_buf = max(0, max(admissible_ks) - spec.cardinality_k)
            terms_ok = bool(is_certified and has_upper_bound and worst_tie_buf == 0)

            # P0 FIX (`atmsSoundCacheReuse`): live L2 orderbooks, `has_l2`, `min_trade_qty`, and
            # `capital_shadow_price_lambda` ARE observations! Hash exact book ladders into `obs_deps`
            # so ANY 1-tick price, depth, `has_l2`, or shadow-price change forces an exact cache miss
            # — NEVER emitting a stale executable order after orderbook liquidity shifts!
            event_book_sig = sha256_canonical(
                {
                    "venue": spec.venue.value,
                    "me": bool(ev.mutually_exclusive),
                    "crt": str(ev.collateral_return_type or ""),
                    "k": spec.cardinality_k,
                    "has_upper_bound": has_upper_bound,
                    "admissible_ks": list(admissible_ks),
                    "worst_tie_buf": worst_tie_buf,
                    "is_certified": is_certified,
                    "cert_source": cert_source,
                    "terms_ok": terms_ok,
                    "tie_flags": (
                        spec.relation,
                        spec.cardinality_source,
                        spec.has_explicit_tie_clause,
                    ),
                    "fees": (
                        str(fees.taker_coeff_upfront),
                        str(fees.taker_coeff_net),
                        bool(fees.collateral_return_enabled),
                    ),
                    "funding": (round(venue_bp, 6), round(initial_wealth_usd, 6), round(capital_shadow_price_lambda, 8)),
                    "markets": [
                        (
                            m.market_id,
                            bool(m.executable),
                            bool(m.metadata.get("has_l2", True)),
                            str(m.min_trade_qty),
                            str(m.best_bid) if m.best_bid is not None else "",
                            [
                                (str(lv.price), str(lv.quantity))
                                for lv in (m.orderbook.bids if m.orderbook is not None else ())
                            ],
                        )
                        for m in sorted(spec.markets, key=lambda x: x.market_id)
                    ],
                }
            )[:32]
            event_obs_deps = obs_deps | frozenset({f"obs:book:{spec.venue.value}:{spec.event_id}:{event_book_sig}"})

            tag = ProvenanceTag(
                obs_deps=event_obs_deps,
                rule_deps=spec.rule_doc_deps,
                hyp_deps=frozenset(
                    {
                        f"hyp:subbasket:{spec.venue.value}:{spec.event_id}:k={spec.cardinality_k}:rel={spec.relation}:ks={admissible_ks}:cert={is_certified}:terms={terms_ok}:bp={round(venue_bp,2)}:lam={round(capital_shadow_price_lambda,6)}"
                    }
                ),
                strata_version="stage2_pillar7_subbasket_v7_strict_upper_bound",
            )
            cache_key = f"subbasket:{spec.venue.value}:{spec.event_id}"
            cached = self.atms_cache.get_if_sound(cache_key, tag)
            if isinstance(cached, BothSidesDecision):
                if (
                    cached.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB
                    and cached.certified_net_surplus_upfront_usd > 0.0
                ):
                    arb_hits += 1
                decisions.append(replace(cached, from_atms_cache=True))
                continue

            mkt_by_id = {m.market_id: m for m in spec.markets}
            mkt_inputs = [
                SubBasketMarketInput(
                    venue=m.venue,
                    market_id=m.market_id,
                    bid_tiers=m.orderbook.bids if m.orderbook is not None else (),
                    min_trade_qty=m.min_trade_qty,
                    fee_schedule=fees,
                )
                for m in spec.markets
            ]

            lp_res: SubBasketLPResult
            disagreement_diag: dict[str, Any] = {
                "admissible_k_bounds": list(admissible_ks),
                "cardinality_relation": spec.relation,
                "has_payout_upper_bound": has_upper_bound,
                "worst_tie_buffer_k": worst_tie_buf,
                "venue_budget_usd": round(venue_bp, 4),
                "cardinality_certified": is_certified,
                "cardinality_certification_source": cert_source,
                "s1_tie_split_mode": ev.metadata.get("s1_tie_split_mode"),
                "s1_choquet_payout_cap_bounds": ev.metadata.get("s1_choquet_payout_cap_bounds"),
                "s1_derivation_id": ev.metadata.get("s1_derivation_id"),
            }
            if (
                is_certified
                and has_upper_bound
                and worst_tie_buf > 0
                and len(mkt_inputs) > spec.cardinality_k + worst_tie_buf
            ):
                lp_worst = solve_variable_qty_subbasket_lp(
                    event_id=spec.event_id,
                    category=spec.category,
                    markets=mkt_inputs,
                    cardinality_k=spec.cardinality_k,
                    max_buying_power_usd=venue_bp,
                    initial_wealth_usd=initial_wealth_usd,
                    tie_buffer_k=worst_tie_buf,
                    governing_terms_verified=True,
                    capital_shadow_price_lambda=capital_shadow_price_lambda,
                    optimize_roc_dinkelbach=(capital_shadow_price_lambda <= 0.0),
                )
                worst_floor = lp_worst.policy.settlement_floor_usd if lp_worst.policy is not None else 0.0
                disagreement_diag["worst_interpretation_floor_usd"] = round(worst_floor, 6)
                if lp_worst.policy is not None and worst_floor > 1e-6:
                    lp_res = lp_worst
                    terms_ok = True
                    disagreement_diag["lossless_disagreement_collapse"] = True
                else:
                    lp_res = solve_variable_qty_subbasket_lp(
                        event_id=spec.event_id,
                        category=spec.category,
                        markets=mkt_inputs,
                        cardinality_k=spec.cardinality_k,
                        max_buying_power_usd=venue_bp,
                        initial_wealth_usd=initial_wealth_usd,
                        tie_buffer_k=0,
                        governing_terms_verified=False,
                        capital_shadow_price_lambda=capital_shadow_price_lambda,
                        optimize_roc_dinkelbach=(capital_shadow_price_lambda <= 0.0),
                    )
                    disagreement_diag["lossless_disagreement_collapse"] = False
            else:
                lp_res = solve_variable_qty_subbasket_lp(
                    event_id=spec.event_id,
                    category=spec.category,
                    markets=mkt_inputs,
                    cardinality_k=spec.cardinality_k,
                    max_buying_power_usd=venue_bp,
                    initial_wealth_usd=initial_wealth_usd,
                    tie_buffer_k=0,
                    governing_terms_verified=terms_ok,
                    capital_shadow_price_lambda=capital_shadow_price_lambda,
                    optimize_roc_dinkelbach=(capital_shadow_price_lambda <= 0.0),
                )
                disagreement_diag["lossless_disagreement_collapse"] = bool(terms_ok)

            pol = lp_res.policy
            # Check `has_l2` STRICTLY on the traded legs in `pol.order_legs` (NEVER deadlocking on untraded tail legs 13..100!)
            missing_unhydrated_l2 = (
                spec.venue == VenueKind.PMUS
                and pol is None
                and any(
                    m.best_bid is not None and (m.orderbook is None or m.metadata.get("has_l2") is False)
                    for m in spec.markets
                )
            )
            pmus_l2_unverified = (
                spec.venue == VenueKind.PMUS
                and pol is not None
                and any(
                    mkt_by_id[leg.instrument_id].metadata.get("has_l2") is False
                    for leg in pol.order_legs
                    if leg.instrument_id in mkt_by_id
                )
            )
            if missing_unhydrated_l2:
                kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                rec_q = f"fetch_full_l2_depth:{spec.venue.value}:{spec.event_id}"
            elif pol is not None and pol.settlement_floor_usd > 1e-6:
                if pmus_l2_unverified:
                    kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                    rec_q = f"fetch_full_l2_depth:{spec.venue.value}:{spec.event_id}"
                elif not terms_ok:
                    kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                    rec_q = f"verify_governing_cardinality:{spec.venue.value}:{spec.event_id}"
                elif pol.executable_ready:
                    arb_hits += 1
                    kind = DecisionActionKind.ACT_STRUCTURAL_ARB
                    rec_q = None
                else:
                    kind = DecisionActionKind.PASS
                    rec_q = None
            else:
                kind = DecisionActionKind.PASS
                rec_q = None

            floor_up = pol.settlement_floor_usd if pol is not None else 0.0
            fee_up = pol.total_upfront_fee_usd if pol is not None else 0.0
            fee_net = pol.total_net_fee_usd if pol is not None else 0.0
            gross = round(floor_up + fee_up, 6) if pol is not None else 0.0
            net_reb = round(gross - fee_net, 6) if pol is not None else 0.0
            rob_lg = pol.robust_log_growth if pol is not None else 0.0
            bp_frac = round(pol.incremental_buying_power_usd / max(1e-9, initial_wealth_usd), 6) if pol is not None else 0.0

            dec = BothSidesDecision(
                decision_id=cache_key,
                action_kind=kind,
                strategy_family="variable_qty_subbasket_lp",
                category=spec.category,
                venues=(spec.venue,),
                calibration_kind=pol.calibration_kind if pol is not None else CalibrationKind.UNCALIBRATED_PRIOR,
                funded_policy=pol,
                legs=_legs_from_policy(pol),
                certified_gross_surplus_usd=gross,
                certified_net_surplus_upfront_usd=round(floor_up, 6),
                certified_net_surplus_after_rebate_usd=net_reb,
                reverse_kl_optimal_fraction=bp_frac,
                reverse_kl_robust_log_growth=rob_lg,
                upper_bound_surplus_usd=round(max(floor_up, lp_res.lp_continuous_surplus_usd), 6),
                remaining_improvement_gap_usd=round(max(0.0, lp_res.lp_continuous_surplus_usd - floor_up), 6),
                funded_voi_nats=0.0,
                funded_voi_mi_nats=0.0,
                recommended_signal_query=rec_q,
                provenance_tag=tag,
                from_atms_cache=False,
                diagnostics={
                    "cardinality_k": spec.cardinality_k,
                    "cardinality_source": spec.cardinality_source,
                    "active_legs": lp_res.active_legs_count,
                    "total_markets": lp_res.total_markets_count,
                    "quantized_roc": lp_res.quantized_return_on_capital,
                    "quantized_bp_usd": lp_res.quantized_buying_power_usd,
                    "pmus_l2_unverified": pmus_l2_unverified,
                    "governing_terms_verified": terms_ok,
                    **disagreement_diag,
                },
            )
            self.atms_cache.store(cache_key, tag, dec, now_ms=snapshot.captured_at_ms)
            decisions.append(dec)
        return decisions, analyzed, arb_hits

    def _evaluate_covered_rfqs(
        self,
        snapshot: UniversalSnapshot,
        owned_inventory: Sequence[InventoryLot],
        obs_deps: frozenset[str],
        *,
        initial_wealth_usd: float,
        committed_obligations: Sequence[CommittedComboObligation] = (),
        capital_shadow_price_lambda: float = 0.0,
        capital_rate: EndogenousCapitalRate | None = None,
        entailment_graph: EntailmentCoverGraph | None = None,
        max_entailment_shortfall_delta: float = 0.0,
        continuation_value_by_rfq: Mapping[str, float] | None = None,
        continuation_bounds_by_rfq: Mapping[str, tuple[float, float]] | None = None,
        successor_residual_bounds_by_rfq: Mapping[str, tuple[float, float]] | None = None,
        max_standalone_drawdown_usd: float | None = None,
    ) -> tuple[list[BothSidesDecision], list[CoveredRFQQuotePlan]]:
        """Evaluate ALL live RFQs (`2..50` legs) strictly via Exact Residual + Entailment Coverable-Liability & Rule 5.3(n)."""
        books_by_id: dict[str, OrderBookLadder] = {
            m.market_id: m.orderbook
            for m in snapshot.all_markets
            if m.venue == VenueKind.PMUS and m.orderbook is not None
        }
        pmus_close_by_id: dict[str, int] = {
            m.market_id: int(m.close_time_ms)
            for m in snapshot.all_markets
            if m.venue == VenueKind.PMUS and m.close_time_ms is not None
        }
        cont_map = continuation_value_by_rfq or {}
        bounds_map = continuation_bounds_by_rfq or {}
        succ_map = successor_residual_bounds_by_rfq or {}
        plans: list[CoveredRFQQuotePlan] = []
        decisions: list[BothSidesDecision] = []

        for r in snapshot.rfqs:
            cont_val = cont_map.get(r.rfq_id)
            if cont_val is None:
                cont_val = cont_map.get(r.combo_symbol)
            cont_bnds = bounds_map.get(r.rfq_id)
            if cont_bnds is None:
                cont_bnds = bounds_map.get(r.combo_symbol)
            succ_bnds = succ_map.get(r.rfq_id)
            if succ_bnds is None:
                succ_bnds = succ_map.get(r.combo_symbol)
            leg_closes = [pmus_close_by_id[l.market_id] for l in r.legs if l.market_id in pmus_close_by_id]
            rfq_hours = (
                max(0.25, (max(leg_closes) - snapshot.captured_at_ms) / 3_600_000.0)
                if leg_closes
                else 24.0
            )
            plan = price_covered_rfq_two_sided(
                r,
                owned_inventory=owned_inventory,
                committed_obligations=committed_obligations,
                leg_l2_books=books_by_id,
                pmus_fees=self.pmus_fees,
                initial_wealth_usd=initial_wealth_usd,
                capital_shadow_price_lambda=capital_shadow_price_lambda,
                capital_rate=capital_rate,
                hours_to_settlement=rfq_hours,
                entailment_graph=entailment_graph,
                max_entailment_shortfall_delta=max_entailment_shortfall_delta,
                continuation_value_unit=cont_val,
                continuation_value_bounds=cont_bnds,
                successor_residual_bounds=succ_bnds,
                max_standalone_drawdown_usd=max_standalone_drawdown_usd,
            )
            if plan is None:
                continue
            plans.append(plan)
            pol = plan.policy
            if pol is None:
                continue

            ask_floor_diag = float(pol.diagnostics.get("ask_side_floor_usd", 0.0))
            inc_surplus_diag = float(pol.diagnostics.get("incremental_sequence_surplus_usd", ask_floor_diag))
            ev_interval = pol.diagnostics.get("expected_pnl_interval_usd")
            ub_surplus = (
                float(max(ev_interval))
                if isinstance(ev_interval, (list, tuple)) and ev_interval
                else max(ask_floor_diag, inc_surplus_diag, float(pol.expected_pnl_usd))
            )
            cont_width = float(pol.diagnostics.get("continuation_range_width_unit", 0.0))
            is_interval_dom = bool(pol.diagnostics.get("interval_dominant_quote", False))
            q_req = float(plan.requested_qty_contracts or 0.0)
            if pol.executable_ready and max(ask_floor_diag, inc_surplus_diag) > 1e-6:
                kind = DecisionActionKind.QUOTE_LIVE_RFQ
                # Actionable uncertainty (`interval_dominant_residual_reservation`):
                # Quote immediately at the dominant upper-bound ask AND simultaneously expose the exact
                # evidence query that can tighten `[V_lo, V_hi]` and unlock price improvement!
                if is_interval_dom and cont_width > 1e-4:
                    rec_q = f"tighten_residual_continuation_range:{plan.combo_symbol}"
                    ub_surplus = max(ub_surplus, ask_floor_diag + q_req * cont_width)
                else:
                    rec_q = None
            elif (
                plan.best_preexisting_cover is not None
                and pol.block_reason == "uncalibrated_residual_continuation_value"
            ):
                kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                rec_q = f"calibrate_residual_continuation_value:{plan.combo_symbol}"
                ub_surplus = max(ub_surplus, q_req * float(plan.frechet_upper_bound))
            elif plan.best_independent_market_cover is not None and (plan.first_sale_floor_per_100_usd or 0.0) > 0.0:
                # Non-executable reference: Rule 5.3(n)(vii) forbids pre-hedging on RFQ info!
                kind = DecisionActionKind.PASS
                rec_q = None
            else:
                kind = DecisionActionKind.PASS
                rec_q = None

            tag = ProvenanceTag(
                obs_deps=obs_deps,
                rule_deps=frozenset(),
                hyp_deps=frozenset({f"hyp:covered_rfq:{plan.combo_symbol}"}),
                strata_version="stage2_pillar7_rfq_v2",
            )
            decisions.append(
                BothSidesDecision(
                    decision_id=pol.policy_id,
                    action_kind=kind,
                    strategy_family="covered_liability_rfq",
                    category="cross_category_combo",
                    venues=(VenueKind.PMUS,),
                    calibration_kind=pol.calibration_kind,
                    funded_policy=pol,
                    legs=_legs_from_policy(pol),
                    certified_gross_surplus_usd=round(pol.settlement_floor_usd + pol.total_upfront_fee_usd, 6),
                    certified_net_surplus_upfront_usd=pol.settlement_floor_usd,
                    certified_net_surplus_after_rebate_usd=pol.settlement_floor_usd,
                    reverse_kl_optimal_fraction=round(pol.incremental_buying_power_usd / max(1e-9, initial_wealth_usd), 6),
                    reverse_kl_robust_log_growth=pol.robust_log_growth,
                    upper_bound_surplus_usd=round(ub_surplus, 6),
                    remaining_improvement_gap_usd=round(max(0.0, ub_surplus - pol.settlement_floor_usd), 6),
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=rec_q,
                    provenance_tag=tag,
                    diagnostics={
                        "leg_count": plan.leg_count,
                        "cover_source": plan.best_preexisting_cover.cover_source if plan.best_preexisting_cover else (plan.best_independent_market_cover.cover_source if plan.best_independent_market_cover else "none"),
                        "first_sale_floor_per_100": plan.first_sale_floor_per_100_usd,
                        "bid_side_worst_case_pnl_usd": plan.bid_side_worst_case_pnl_usd,
                        "maker_bid_price": plan.maker_bid_price,
                        "maker_ask_price": plan.maker_ask_price,
                        "residual": plan.residual_payoff_formula,
                        "block_reason": pol.block_reason,
                    },
                )
            )
        return decisions, plans

    def _evaluate_cross_venue_breakeven_queries(
        self,
        clashes: Sequence[CrossVenueClashCandidate],
        obs_deps: frozenset[str],
    ) -> tuple[list[BothSidesDecision], list[PriceDrivenDisagreementQuery]]:
        """Invert cross-venue spreads into exact Price-Driven Break-Even Disagreement questions.

        ZERO heuristic clash probabilities, ZERO self-grading encoder feedback, ZERO fake 90/10 VoI!
        """
        decisions: list[BothSidesDecision] = []
        queries: list[PriceDrivenDisagreementQuery] = []

        for cand in clashes:
            pm = cand.pmus_market
            km = cand.kalshi_market
            # Check BOTH directions: (buy PMUS, sell Kalshi) and (buy Kalshi, sell PMUS)
            pair_dirs: list[tuple[VenueKind, UniversalMarket, VenueFeeSchedule, VenueKind, UniversalMarket, VenueFeeSchedule]] = [
                (VenueKind.PMUS, pm, self.pmus_fees, VenueKind.KALSHI, km, self.kalshi_fees),
                (VenueKind.KALSHI, km, self.kalshi_fees, VenueKind.PMUS, pm, self.pmus_fees),
            ]
            for bv, bm, bf, sv, sm, sf in pair_dirs:
                if bm.best_ask is None or sm.best_bid is None:
                    continue
                q = build_price_driven_disagreement_query(
                    buy_venue=bv,
                    buy_instrument_id=bm.market_id,
                    buy_ask=bm.best_ask,
                    sell_venue=sv,
                    sell_instrument_id=sm.market_id,
                    sell_bid=sm.best_bid,
                    buy_fee_sched=bf,
                    sell_fee_sched=sf,
                    rulebook_dominance_certified=False,  # Must be proven by S1 / formal verifier!
                )
                if q is None:
                    continue
                queries.append(q)
                tag = ProvenanceTag(
                    obs_deps=obs_deps,
                    rule_deps=pm.rule_doc_deps | km.rule_doc_deps,
                    hyp_deps=frozenset({f"hyp:breakeven:{q.query_id}"}),
                    strata_version="stage2_pillar7_breakeven_v1",
                )
                decisions.append(
                    BothSidesDecision(
                        decision_id=q.query_id,
                        action_kind=DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL,
                        strategy_family="price_driven_disagreement",
                        category=f"{pm.category}<->{km.category}",
                        venues=(bv, sv),
                        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
                        funded_policy=None,
                        legs=(),
                        certified_gross_surplus_usd=0.0,
                        certified_net_surplus_upfront_usd=0.0,
                        certified_net_surplus_after_rebate_usd=0.0,
                        reverse_kl_optimal_fraction=0.0,
                        reverse_kl_robust_log_growth=0.0,
                        upper_bound_surplus_usd=q.net_entry_credit_d_usd,
                        remaining_improvement_gap_usd=q.net_entry_credit_d_usd,
                        funded_voi_nats=0.0,
                        funded_voi_mi_nats=0.0,
                        recommended_signal_query=q.question_for_s1,
                        provenance_tag=tag,
                        diagnostics={
                            "net_entry_credit_d_usd": q.net_entry_credit_d_usd,
                            "gross_credit_usd": q.gross_credit_usd,
                            "upfront_fees_usd": q.upfront_fees_usd,
                            "close_time_gap_hours": cand.close_time_gap_hours,
                        },
                    )
                )
        return decisions, queries

    def _evaluate_single_venue_clusters_single_policy(
        self,
        snapshot: UniversalSnapshot,
        budgets: Mapping[VenueKind, Fraction],
        init_wealth: Fraction,
        *,
        verified_tie_rule_event_ids: frozenset[str] = frozenset(),
    ) -> list[BothSidesDecision]:
        """Reconstruct SINGLE-POLICY metrics strictly on `robust_log_growth_result.submissions`!

        Enforces the EXACT SAME canonical governing-certification gate (`is_event_cardinality_certified`)
        as `_evaluate_variable_qty_subbaskets` — permanently closing the `me_cluster` bypass so
        unverified `mutually_exclusive` events can NEVER emit `SETTLEMENT_FLOOR_CERTIFIED` / `ACT_STRUCTURAL_ARB`.
        """
        out: list[BothSidesDecision] = []
        w0 = float(init_wealth)
        events_by_key = {(e.venue, e.event_id): e for e in snapshot.events}
        mkt_step_by_venue_id = {(m.venue, m.market_id): m.min_trade_qty for m in snapshot.all_markets}
        max_stat_drawdown = 0.20 * w0

        for b in self.seam_compiler.compile_snapshot(snapshot, only_potential_arbitrage=True):
            belief_calibrated = bool(b.packet.provenance.get("belief_calibrated", False))
            law_kind = str(b.packet.provenance.get("law_kind") or ("physical_P" if belief_calibrated else "uncalibrated_market_mid"))
            if (
                b.ftap_arbitrage_free
                and not belief_calibrated
                and not b.packet.ambiguity.linear_constraints
                and b.unexplored_surplus_upper_bound_usd <= 1e-6
            ):
                continue

            ev_obj = events_by_key.get((b.venue, b.event_id))
            fees = self.pmus_fees if b.venue == VenueKind.PMUS else self.kalshi_fees
            is_me_pkt = b.packet.packet_id.startswith("me:")
            if is_me_pkt:
                if ev_obj is not None:
                    card_certified, card_cert_src = is_event_cardinality_certified(
                        ev_obj,
                        verified_event_ids=verified_tie_rule_event_ids,
                    )
                    # `me:` compiles a `k = 1` one-hot world model (`∑ y_i <= 1`): NEVER certify when
                    # surviving `admissible_k_bounds` / `cardinality_k` exceed 1 or ties remain open!
                    raw_adm = ev_obj.metadata.get("admissible_k_bounds")
                    if isinstance(raw_adm, (list, tuple)) and raw_adm:
                        max_adm_k = max(int(x) for x in raw_adm)
                    else:
                        raw_k = ev_obj.metadata.get("cardinality_k", ev_obj.metadata.get("max_winners"))
                        max_adm_k = int(raw_k) if raw_k is not None else 1
                    if card_certified and max_adm_k > 1:
                        card_certified = False
                        card_cert_src = f"admissible_k_exceeds_unit_me_model:max_k={max_adm_k}"
                    if card_certified and (
                        ev_obj.metadata.get("has_tie_clause") is True
                        or ev_obj.metadata.get("has_explicit_tie_clause") is True
                    ):
                        card_certified = False
                        card_cert_src = "open_tie_clause_unverified_unit_me_model"
                else:
                    card_certified = bool(b.packet.provenance.get("cardinality_certified", False))
                    card_cert_src = str(b.packet.provenance.get("cardinality_certification_source") or "packet_provenance")
            else:
                card_certified = True
                card_cert_src = "typed_directional_ladder"

            # Canonical Economic Quotient Digest (`quotient_cache_world_extension_unsound`):
            # Hash the COMPLETE mathematical input domain `(Ω, C, P_S1, Δ, Margin, CardCert, Cal, LawKind, Fees,
            # FullL2, Budgets, W0, ReverseKL, Unexplored)` so ANY change in governing worlds, certification,
            # payoffs, laws, or books forces an exact fresh solve — NEVER returning a stale certificate!
            quotient_payload = {
                "worlds": [w.world_id for w in b.packet.worlds],
                "cardinality_certified": bool(card_certified),
                "cardinality_cert_src": card_cert_src,
                "contracts": [
                    (
                        c.contract_id,
                        c.venue.value,
                        bool(c.executable),
                        tuple(str(x) for x in c.payoff_by_world),
                    )
                    for c in b.packet.contracts
                ],
                "p_s1": [round(float(x), 12) for x in b.packet.p_s1],
                "ambiguity": {
                    "kl_radius": round(float(b.packet.ambiguity.kl_radius), 12),
                    "include_p_s1": bool(b.packet.ambiguity.include_p_s1),
                    "is_non_convex": bool(b.packet.ambiguity.is_non_convex_family),
                    "explicit_laws": [
                        [round(float(x), 12) for x in lw]
                        for lw in b.packet.ambiguity.explicit_laws
                    ],
                    "linear_constraints": [
                        (tuple(round(float(x), 12) for x in lc.row), round(float(lc.rhs), 12))
                        for lc in b.packet.ambiguity.linear_constraints
                    ],
                },
                "margin": b.packet.margin_structure,
                "belief_cal": belief_calibrated,
                "law_kind": law_kind,
                "fees": (
                    str(fees.taker_coeff_upfront),
                    str(fees.taker_coeff_net),
                    str(fees.maker_coeff),
                    bool(fees.collateral_return_enabled),
                ),
                "l2": [
                    (
                        cid,
                        bool(
                            ev_obj is not None
                            and any(m.market_id == cid and m.metadata.get("has_l2") is True for m in ev_obj.markets)
                        ),
                        str(mkt_step_by_venue_id.get((b.venue, cid), Fraction(1, 100))),
                        tuple((str(lv.price), str(lv.quantity)) for lv in bk.bids),
                        tuple((str(lv.price), str(lv.quantity)) for lv in bk.asks),
                    )
                    for cid, bk in sorted(b.books_by_contract.items())
                ],
                "budgets": [(v.value, str(bv)) for v, bv in sorted(budgets.items(), key=lambda kv: kv[0].value)],
                "init_wealth": str(init_wealth),
                "reverse_kl": round(self.reverse_kl_radius, 12),
                "unexplored": (b.unexplored_outcomes_count, round(b.unexplored_surplus_upper_bound_usd, 6)),
            }
            cluster_obs_hash = sha256_canonical(quotient_payload)[:32]
            cluster_cache_key = f"cluster_sp:{b.packet.packet_id}"
            cluster_tag = ProvenanceTag(
                obs_deps=(
                    (b.packet.provenance_tag.obs_deps if b.packet.provenance_tag is not None else frozenset())
                    | frozenset({f"obs:cluster_quotient:{b.packet.packet_id}:{cluster_obs_hash}"})
                ),
                rule_deps=(
                    b.packet.provenance_tag.rule_deps
                    if b.packet.provenance_tag is not None
                    else (ev_obj.rule_doc_deps if ev_obj is not None else frozenset())
                ),
                hyp_deps=frozenset(
                    {
                        f"hyp:cluster_sp:{b.packet.packet_id}:{cluster_obs_hash}",
                    }
                ),
                strata_version="stage2_pillar7_cluster_sp_v3_complete_quotient",
            )
            cached_cluster_dec = self.atms_cache.get_if_sound(cluster_cache_key, cluster_tag)
            if cached_cluster_dec is not None:
                if isinstance(cached_cluster_dec, BothSidesDecision):
                    out.append(replace(cached_cluster_dec, from_atms_cache=True))
                continue

            try:
                ev_res = evaluate_s1_packet(b.packet, b.books_by_contract, budgets, initial_wealth=init_wealth)
            except ValueError:
                continue

            # Reconstruct ONE concrete policy STRICTLY from `robust_log_growth_result.submissions`!
            n_w = len(b.packet.worlds)
            contract_by_id = {c.contract_id: c for c in b.packet.contracts}

            order_legs: list[ConcreteOrderLeg] = []
            scenario_pnls = [0.0] * n_w
            leg_pnls_by_world: list[list[Fraction]] = [[] for _ in range(n_w)]

            for cid, net_q in ev_res.net_position_by_contract.items():
                if abs(net_q) < 1e-4:
                    continue
                bk = b.books_by_contract.get(cid)
                c_obj = contract_by_id.get(cid)
                if bk is None or c_obj is None:
                    continue
                is_buy = net_q > 0
                side = "buy_yes" if is_buy else "sell_yes"
                tiers = bk.asks if is_buy else bk.bids
                if not tiers:
                    continue
                # Walk FULL multi-tier L2 ladder (NEVER clamp to level 0!)
                step = mkt_step_by_venue_id.get((b.venue, cid), Fraction(1, 100))
                avail_depth = sum((lv.quantity for lv in tiers), Fraction(0))
                q_frac = _floor_to_step(min(abs(net_q), float(avail_depth)), step)
                if q_frac <= 0:
                    continue
                if is_buy:
                    gross_cash, up_f, net_f, bp, worst_px = _walk_ask_ladder_exact(tiers, q_frac, fees)
                else:
                    gross_cash, up_f, net_f, bp, worst_px = _walk_bid_ladder_exact(tiers, q_frac, fees)
                order_legs.append(
                    ConcreteOrderLeg(
                        venue=b.venue,
                        instrument_id=cid,
                        side=side,
                        quantity=q_frac,
                        limit_price=worst_px,
                        planned_average_price=gross_cash / q_frac,
                        post_only=False,
                        upfront_fee_usd=up_f,
                        net_fee_usd=net_f,
                        buying_power_usd=bp,
                        min_trade_qty=step,
                    )
                )
                # Exact world-by-world net PnL across ALL walked tiers (zero level-0 distortion!)
                for w in range(n_w):
                    pay_w = q_frac * c_obj.payoff_by_world[w]
                    leg_w = (pay_w - gross_cash - up_f) if is_buy else (gross_cash - pay_w - up_f)
                    scenario_pnls[w] += float(leg_w)
                    leg_pnls_by_world[w].append(leg_w)

            if not order_legs:
                if b.unexplored_surplus_upper_bound_usd > 1e-6:
                    unexp_dec = BothSidesDecision(
                        decision_id=b.packet.packet_id,
                        action_kind=DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL,
                        strategy_family=("me_cluster" if b.packet.packet_id.startswith("me:") else "dir_ladder"),
                        category=b.category,
                        venues=(b.venue,),
                        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
                        funded_policy=None,
                        legs=(),
                        certified_gross_surplus_usd=0.0,
                        certified_net_surplus_upfront_usd=0.0,
                        certified_net_surplus_after_rebate_usd=0.0,
                        reverse_kl_optimal_fraction=0.0,
                        reverse_kl_robust_log_growth=0.0,
                        upper_bound_surplus_usd=round(b.unexplored_surplus_upper_bound_usd, 6),
                        remaining_improvement_gap_usd=round(b.unexplored_surplus_upper_bound_usd, 6),
                        funded_voi_nats=0.0,
                        funded_voi_mi_nats=0.0,
                        recommended_signal_query=f"expand_truncated_me_outcomes:{b.venue.value}:{b.event_id}",
                        provenance_tag=cluster_tag,
                        diagnostics={
                            "unexplored_outcomes_count": b.unexplored_outcomes_count,
                            "unexplored_surplus_upper_bound_usd": round(b.unexplored_surplus_upper_bound_usd, 6),
                        },
                    )
                    self.atms_cache.store(cluster_cache_key, cluster_tag, unexp_dec, now_ms=snapshot.captured_at_ms)
                    out.append(unexp_dec)
                else:
                    self.atms_cache.store(cluster_cache_key, cluster_tag, "no_legs", now_ms=snapshot.captured_at_ms)
                continue

            # Exact Pillar 2 O(n) partial-fill worst-case risk across ALL worlds & 2^n - 2 proper subsets!
            if len(order_legs) >= 2:
                max_pf_loss = max(
                    max(0.0, float(-exact_proper_subset_min(leg_pnls_by_world[w]).min_net_pnl))
                    for w in range(n_w)
                )
            else:
                max_pf_loss = float(order_legs[0].buying_power_usd)

            pmus_l2_unverified = bool(
                b.venue == VenueKind.PMUS
                and ev_obj is not None
                and any(m.metadata.get("has_l2") is False for m in ev_obj.markets if m.market_id in b.books_by_contract)
            )
            min_pnl = min(scenario_pnls)
            phys_law_calibrated = bool(belief_calibrated and law_kind == "physical_P")
            if min_pnl > 1e-6 and card_certified:
                cal = CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED
            elif phys_law_calibrated:
                cal = CalibrationKind.EMPIRICAL_CALIBRATED
            else:
                cal = CalibrationKind.UNCALIBRATED_PRIOR

            block: str | None = None
            if is_me_pkt and not card_certified and min_pnl > 1e-6:
                block = "unverified_governing_cardinality"
            elif pmus_l2_unverified:
                block = "pmus_l2_depth_unverified"
            elif cal is CalibrationKind.EMPIRICAL_CALIBRATED and max(0.0, -min_pnl) > max_stat_drawdown:
                block = f"statistical_drawdown_exceeds_budget:{-min_pnl:.4f}>{max_stat_drawdown:.4f}"

            pol = FundedPolicy.from_scenario_payoffs(
                policy_id=b.packet.packet_id,
                strategy_family=("me_cluster" if is_me_pkt else "dir_ladder"),
                category=b.category,
                calibration_kind=cal,
                existing_lots=(),
                order_legs=order_legs,
                partial_fill_plan=PartialFillContingency(
                    mode="abort_and_flatten_unhedged",
                    max_unhedged_loss_usd=round(max_pf_loss, 4),
                    description="Pillar 2 exact O(n) partial-fill risk across full walked L2 tiers; execute in fragility order.",
                ),
                scenario_net_pnls_usd=scenario_pnls,
                reference_law=b.packet.p_s1,
                initial_wealth_usd=w0,
                kl_radius=self.reverse_kl_radius,
                block_reason=block,
                diagnostics={
                    "lp_reference_upper_bound_usd": round(float(ev_res.unified_linear_result.primal_value), 6),
                    "cardinality_certified": card_certified,
                    "cardinality_certification_source": card_cert_src,
                    "belief_calibrated": phys_law_calibrated,
                    "law_kind": law_kind,
                    "calibration_source": b.packet.provenance.get("calibration_source", ""),
                    "opra_fixing_gap_hours": b.packet.provenance.get("opra_fixing_gap_hours"),
                    "orientation": b.packet.provenance.get("orientation"),
                    "unexplored_outcomes_count": b.unexplored_outcomes_count,
                    "unexplored_surplus_upper_bound_usd": round(b.unexplored_surplus_upper_bound_usd, 6),
                },
            )

            lp_ub = max(float(ev_res.unified_linear_result.primal_value), b.unexplored_surplus_upper_bound_usd)
            if pol.settlement_floor_usd > 1e-6 and pol.executable_ready and card_certified:
                kind = DecisionActionKind.ACT_STRUCTURAL_ARB
                rec_q = None
            elif is_me_pkt and not card_certified and (pol.settlement_floor_usd > 1e-6 or lp_ub > 1e-6):
                kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                rec_q = f"verify_governing_cardinality:{b.venue.value}:{b.event_id}"
            elif (
                pol.calibration_kind is CalibrationKind.EMPIRICAL_CALIBRATED
                and phys_law_calibrated
                and pol.executable_ready
                and pol.robust_log_growth > 1e-9
            ):
                # Tier-2 funded statistical trade: verified physical P law (`Separate-(P, Q)`) & L_eps > 0!
                kind = DecisionActionKind.ACT_FUNDED_STATISTICAL
                rec_q = None
            elif pmus_l2_unverified and (pol.settlement_floor_usd > 1e-6 or lp_ub > 1e-6):
                kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                rec_q = f"fetch_full_l2_depth:{b.venue.value}:{b.event_id}"
            elif lp_ub > 1e-6 and law_kind == "risk_neutral_Q":
                # Risk-neutral Q law signal without physical P bridge (`separate_pq_es_bound`)!
                kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                rec_q = f"bridge_Q_to_P_or_hedge_opra:{b.venue.value}:{b.event_id}"
            elif lp_ub > 1e-6 and not phys_law_calibrated:
                # Retain upper bound & exact calibration/evidence query instead of silently collapsing to PASS!
                kind = DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                rec_q = f"calibrate_cluster_belief:{b.venue.value}:{b.event_id}"
            else:
                kind = DecisionActionKind.PASS
                rec_q = None

            gross = round(pol.settlement_floor_usd + pol.total_upfront_fee_usd, 6)
            net_reb = round(gross - pol.total_net_fee_usd, 6)
            dec_obj = BothSidesDecision(
                decision_id=pol.policy_id,
                action_kind=kind,
                strategy_family=pol.strategy_family,
                category=b.category,
                venues=(b.venue,),
                calibration_kind=pol.calibration_kind,
                funded_policy=pol,
                legs=_legs_from_policy(pol),
                certified_gross_surplus_usd=gross,
                certified_net_surplus_upfront_usd=pol.settlement_floor_usd,
                certified_net_surplus_after_rebate_usd=net_reb,
                reverse_kl_optimal_fraction=round(pol.incremental_buying_power_usd / max(1e-9, w0), 6),
                reverse_kl_robust_log_growth=pol.robust_log_growth,
                upper_bound_surplus_usd=round(max(pol.settlement_floor_usd, float(ev_res.unified_linear_result.primal_value)), 6),
                remaining_improvement_gap_usd=round(max(0.0, float(ev_res.unified_linear_result.primal_value) - pol.settlement_floor_usd), 6),
                funded_voi_nats=0.0,
                funded_voi_mi_nats=0.0,
                recommended_signal_query=rec_q,
                provenance_tag=cluster_tag,
                diagnostics=pol.diagnostics,
            )
            self.atms_cache.store(cluster_cache_key, cluster_tag, dec_obj, now_ms=snapshot.captured_at_ms)
            out.append(dec_obj)
        return out

    def _evaluate_opra_valuation_signals(
        self,
        opra_links: Sequence[CrossAssetOPRALink],
        snapshot: UniversalSnapshot,
    ) -> list[BothSidesDecision]:
        """Emit OPRA Breeden-Litzenberger envelope violations strictly as non-executable valuation signals."""
        out: list[BothSidesDecision] = []
        for link in opra_links:
            if link.envelope_violation_usd <= 1e-4 or link.opra_prob_above_lo is None or link.opra_prob_above_hi is None:
                continue
            tag = ProvenanceTag(
                obs_deps=frozenset({link.surface.obs_dep_key}),
                rule_deps=link.market.rule_doc_deps,
                hyp_deps=frozenset({f"hyp:opra_signal:{link.link_id}"}),
                strata_version="stage2_pillar7_opra_signal_v1",
            )
            out.append(
                BothSidesDecision(
                    decision_id=link.link_id,
                    action_kind=DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL,
                    strategy_family="opra_valuation_signal",
                    category=link.market.category,
                    venues=(link.market.venue,),
                    calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
                    funded_policy=None,
                    legs=(),
                    certified_gross_surplus_usd=0.0,
                    certified_net_surplus_upfront_usd=0.0,
                    certified_net_surplus_after_rebate_usd=0.0,
                    reverse_kl_optimal_fraction=0.0,
                    reverse_kl_robust_log_growth=0.0,
                    upper_bound_surplus_usd=link.envelope_violation_usd,
                    remaining_improvement_gap_usd=link.envelope_violation_usd,
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=f"opra_envelope_signal:{link.underlying}@{link.matched_strike}:[{link.opra_prob_above_lo},{link.opra_prob_above_hi}]_vs_{link.market.market_id}",
                    provenance_tag=tag,
                    diagnostics={
                        "executable_hedge": False,
                        "underlying": link.underlying,
                        "matched_strike": link.matched_strike,
                        "opra_interval": [link.opra_prob_above_lo, link.opra_prob_above_hi],
                        "envelope_violation_usd": link.envelope_violation_usd,
                    },
                )
            )
        return out

    def _evaluate_lawful_shared_bp_and_cover_acquisition(
        self,
        snapshot: UniversalSnapshot,
        obs_deps: frozenset[str],
        *,
        initial_wealth_usd: float,
        max_quote_notional_usd: float,
        capital_shadow_price_lambda: float = 0.0,
        empirical_fill_tilt_by_market: Mapping[str, AnytimeFillTiltLearner] | None = None,
        public_rfq_trade_cover_value_by_market: Mapping[str, float | PublicCoverDemandEvidence] | None = None,
        min_empirical_samples: int = 10,
        max_orthogonal_quotes: int = 25,
    ) -> list[BothSidesDecision]:
        """Close the flat-account 100x loop lawfully via Marshall-Olkin orthogonal 0%-maker quotes.

        Strictly ZERO invented constants (`0.25s`/`75%`) and ZERO Rule 5.3(n)(vii) reaction to any
        active RFQ! Quotes ONLY when backed by:
        (A) Pillar 5 `AnytimeFillTiltLearner` with `sample_count >= min_empirical_samples` AND
            Ville-certified Reverse-KL robust log-growth `L_{eps_t} > 0`, OR
        (B) Aggregate public `/v1/rfqs/trades` historical cover value strictly above our 0%-maker
            resting bid + combo maker fee (acquiring cheap, high-demand cover inventory lawfully
            in advance so future RFQs are immediately quotable!).
        Enforces Marshall-Olkin orthogonality: at most ONE resting quote per `event_id`!
        """
        out: list[BothSidesDecision] = []
        used_events: set[tuple[VenueKind, str]] = set()
        tilt_map = empirical_fill_tilt_by_market or {}
        pub_map = public_rfq_trade_cover_value_by_market or {}
        if not tilt_map and not pub_map:
            return out

        # Candidate universe = catalog markets UNION directly-hydrated recurring RFQ demand legs
        # (fixes catalog blindness where top recurring signed RFQ legs sit outside `/events` page 0..800!).
        catalog_ids = {m.market_id for m in snapshot.all_markets}
        candidates: list[UniversalMarket] = list(snapshot.all_markets)
        for key_id, ev_val in pub_map.items():
            if not isinstance(ev_val, PublicCoverDemandEvidence):
                continue
            mid = ev_val.market_id or key_id
            if mid in catalog_ids or ev_val.best_bid is None or ev_val.best_ask is None:
                continue
            candidates.append(
                UniversalMarket(
                    venue=VenueKind.PMUS,
                    market_id=mid,
                    event_id=ev_val.event_id or f"direct_demand:{mid}",
                    category=ev_val.category or "direct_rfq_demand",
                    title=mid,
                    best_bid=ev_val.best_bid,
                    best_ask=ev_val.best_ask,
                    bid_qty=ev_val.bid_qty,
                    ask_qty=ev_val.ask_qty,
                    min_trade_qty=ev_val.min_trade_qty,
                    fee_schedule=self.pmus_fees,
                )
            )
            catalog_ids.add(mid)

        # Index `pub_map` by both exact `market_id` AND `(market_id, side)`-style keys
        pub_by_market: dict[str, list[float | PublicCoverDemandEvidence]] = {}
        for k, v in pub_map.items():
            mid_k = v.market_id if isinstance(v, PublicCoverDemandEvidence) and v.market_id else k.split("::", 1)[0]
            pub_by_market.setdefault(mid_k, []).append(v)

        for m in candidates:
            if len(out) >= max_orthogonal_quotes:
                break
            if not m.executable or m.best_bid is None or m.best_ask is None or m.spread is None:
                continue
            if (m.venue, m.event_id) in used_events:
                continue  # Marshall-Olkin orthogonal cluster invariant (<= 1 per event!)

            bid_px = m.best_bid
            ask_px = m.best_ask
            sp = float(m.spread)
            if sp < 0.01 or not (Fraction(1, 100) <= bid_px < ask_px <= Fraction(99, 100)):
                continue

            learner = tilt_map.get(m.market_id)
            pub_cands = pub_by_market.get(m.market_id, ())

            scen_pnls: tuple[float, ...] | None = None
            ref_law: tuple[float, ...] | None = None
            kl_rad = 0.0
            trigger_source = ""
            cal_kind = CalibrationKind.UNCALIBRATED_PRIOR
            quote_side = "buy_yes"
            quote_limit_px = bid_px
            unit_bp_px = bid_px

            # Trigger A: Empirically calibrated positive Ville-certified fill-tilt (AnytimeFillTiltLearner!)
            if learner is not None and learner.sample_count >= min_empirical_samples:
                q_raw = max_quote_notional_usd / max(0.05, float(bid_px))
                q_frac = _floor_to_step(q_raw, m.min_trade_qty)
                if q_frac <= 0:
                    continue
                q_flt = float(q_frac)
                bp_req = q_frac * bid_px  # 0% maker fee!
                cert = learner.certificate()
                scen_pnls = (q_flt * (0.5 * sp), -q_flt * sp)
                ref_law = cert.empirical_dist
                kl_rad = cert.kl_ball_radius
                cal_kind = CalibrationKind.EMPIRICAL_CALIBRATED
                trigger_source = f"anytime_fill_tilt_n={cert.sample_count}"
            # Trigger B: Signed public `/v1/rfqs/trades` & Pillar 9 Theorem 9.1 multi-wave state-price
            # demand (`∑ μ*(ω) P(ω) > (1 + λ*) c_maker`) strictly above 0%-maker cost!
            elif pub_cands and m.venue is VenueKind.PMUS:
                lam_cap = max(0.0, float(capital_shadow_price_lambda))
                best_choice = None
                for pub_cover_val in pub_cands:
                    if isinstance(pub_cover_val, PublicCoverDemandEvidence):
                        cv = pub_cover_val.vwap_combo_price
                        n_prints = pub_cover_val.observed_print_count
                        emp_p = pub_cover_val.empirical_hit_rate
                        req_side = pub_cover_val.side
                        mw_val = float(pub_cover_val.multiwave_state_price_value_usd)
                        mw_claims = int(pub_cover_val.multiwave_packed_claim_count)
                        mw_aligned = int(pub_cover_val.multiwave_aligned_pack_count)
                        mw_hit = pub_cover_val.multiwave_calibrated_hit_rate
                    else:
                        cv = float(pub_cover_val)
                        n_prints = 1
                        emp_p = None
                        req_side = "SIDE_BUY"
                        mw_val = 0.0
                        mw_claims = 0
                        mw_aligned = 0
                        mw_hit = None

                    if req_side == "SIDE_SELL":
                        # To cover a SIDE_SELL (NO) leg, rest passive 0%-maker `sell_yes` at `best_ask` (cost = 1 - ask)!
                        q_side = "sell_yes"
                        lim_px = ask_px
                        cov_cost = Fraction(1) - ask_px
                    else:
                        q_side = "buy_yes"
                        lim_px = bid_px
                        cov_cost = bid_px

                    c_fee = float(self.pmus_fees.maker_fee(Fraction(min(0.99, max(0.01, cv))).limit_denominator(10_000), Fraction(1), is_combo=True))
                    single_edge = cv - float(cov_cost) - c_fee
                    # Theorem 9.1 multi-wave state-price reduced margin: `∑ μ* P - (1 + λ*) c_maker`
                    mw_edge = (mw_val - (1.0 + lam_cap) * float(cov_cost)) if mw_claims >= 2 else -1.0

                    # Candidate 1: single-sale cover clearing
                    if single_edge > 0.005:
                        is_cal = n_prints >= min_empirical_samples and emp_p is not None and 0.01 < emp_p < 0.99
                        rank_score = (1 if is_cal else 0, single_edge)
                        if best_choice is None or rank_score > best_choice[0]:
                            best_choice = (
                                rank_score,
                                cv,
                                n_prints,
                                emp_p,
                                q_side,
                                lim_px,
                                cov_cost,
                                single_edge,
                                req_side,
                                "single_cover",
                                mw_claims,
                            )
                    # Candidate 2: Pillar 9 multi-wave state-price packing (`AB + A(1-B)`, 3-cycles, k >= 2 overlaps!)
                    if mw_claims >= 2 and mw_edge > 0.005:
                        eff_n = mw_aligned if mw_aligned > 0 else n_prints
                        eff_p = mw_hit if mw_hit is not None else emp_p
                        is_cal_mw = eff_n >= min_empirical_samples and eff_p is not None and 0.01 < eff_p < 0.99
                        rank_score = (1 if is_cal_mw else 0, mw_edge)
                        if best_choice is None or rank_score > best_choice[0]:
                            best_choice = (
                                rank_score,
                                mw_val,
                                eff_n,
                                eff_p,
                                q_side,
                                lim_px,
                                cov_cost,
                                mw_edge,
                                req_side,
                                f"pillar9_multiwave_k={mw_claims}",
                                mw_claims,
                            )

                if best_choice is None:
                    continue
                _, cv, n_prints, emp_p, quote_side, quote_limit_px, unit_bp_px, net_cover_edge, req_side, mode_tag, mw_claims_sel = best_choice
                q_raw = max_quote_notional_usd / max(0.05, float(unit_bp_px))
                q_frac = _floor_to_step(q_raw, m.min_trade_qty)
                if q_frac <= 0:
                    continue
                q_flt = float(q_frac)
                bp_req = q_frac * unit_bp_px  # 0% maker fee!
                scen_pnls = (q_flt * net_cover_edge, -q_flt * (0.5 * sp))
                if n_prints >= min_empirical_samples and emp_p is not None and 0.01 < emp_p < 0.99:
                    ref_law = (emp_p, 1.0 - emp_p)
                    kl_rad = math.log(2.0 / 0.05) / (2.0 * float(n_prints))
                    cal_kind = CalibrationKind.EMPIRICAL_CALIBRATED
                    trigger_source = f"public_rfq_trade_calibrated_{mode_tag}_{req_side}_n={n_prints}_p={emp_p:.3f}_val={cv:.4f}"
                else:
                    ref_law = (0.5, 0.5)
                    kl_rad = 0.0
                    cal_kind = CalibrationKind.UNCALIBRATED_PRIOR
                    trigger_source = f"public_rfq_trade_uncalibrated_{mode_tag}_{req_side}_n={n_prints}_val={cv:.4f}"
            else:
                continue

            if scen_pnls is None or ref_law is None:
                continue

            leg = ConcreteOrderLeg(
                venue=m.venue,
                instrument_id=m.market_id,
                side=quote_side,
                quantity=q_frac,
                limit_price=quote_limit_px,
                post_only=True,
                is_combo=False,
                upfront_fee_usd=Fraction(0),
                net_fee_usd=Fraction(0),
                buying_power_usd=bp_req,
                min_trade_qty=m.min_trade_qty,
            )
            pol = FundedPolicy.from_scenario_payoffs(
                policy_id=f"shared_bp:{m.venue.value}:{m.market_id}",
                strategy_family="shared_bp_orthogonal_maker",
                category=m.category,
                calibration_kind=cal_kind,
                existing_lots=(),
                order_legs=(leg,),
                partial_fill_plan=PartialFillContingency(
                    mode="single_leg_atomic",
                    max_unhedged_loss_usd=round(float(bp_req), 4),
                    description="0%-maker post_only resting quote; if filled, immediately enters Lot-State Continuation & Covered-RFQ pool.",
                ),
                scenario_net_pnls_usd=scen_pnls,
                reference_law=ref_law,
                initial_wealth_usd=initial_wealth_usd,
                kl_radius=kl_rad,
                block_reason=("insufficient_empirical_prints_for_live_cover_acquisition" if cal_kind is CalibrationKind.UNCALIBRATED_PRIOR else None),
                diagnostics={"trigger_source": trigger_source, "orthogonal_event_id": m.event_id},
            )
            if cal_kind is CalibrationKind.EMPIRICAL_CALIBRATED and (not pol.executable_ready or pol.robust_log_growth <= 0.0):
                continue

            used_events.add((m.venue, m.event_id))
            tag = ProvenanceTag(
                obs_deps=obs_deps,
                rule_deps=m.rule_doc_deps,
                hyp_deps=frozenset({f"hyp:shared_bp:{m.market_id}:{trigger_source}"}),
                strata_version="stage2_pillar7_shared_bp_v2",
            )
            out.append(
                BothSidesDecision(
                    decision_id=pol.policy_id,
                    action_kind=(
                        DecisionActionKind.PASSIVE_SHARED_BP_QUOTE
                        if cal_kind is CalibrationKind.EMPIRICAL_CALIBRATED
                        else DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                    ),
                    strategy_family=pol.strategy_family,
                    category=m.category,
                    venues=(m.venue,),
                    calibration_kind=pol.calibration_kind,
                    funded_policy=pol,
                    legs=_legs_from_policy(pol),
                    certified_gross_surplus_usd=round(pol.expected_pnl_usd, 6),
                    certified_net_surplus_upfront_usd=round(pol.expected_pnl_usd, 6),
                    certified_net_surplus_after_rebate_usd=round(pol.expected_pnl_usd, 6),
                    reverse_kl_optimal_fraction=round(pol.incremental_buying_power_usd / max(1e-9, initial_wealth_usd), 6),
                    reverse_kl_robust_log_growth=pol.robust_log_growth,
                    upper_bound_surplus_usd=round(max(scen_pnls), 6),
                    remaining_improvement_gap_usd=round(max(0.0, max(scen_pnls) - pol.expected_pnl_usd), 6),
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=(
                        None
                        if cal_kind is CalibrationKind.EMPIRICAL_CALIBRATED
                        else f"calibrate_public_rfq_demand:{m.market_id}"
                    ),
                    provenance_tag=tag,
                    diagnostics=pol.diagnostics,
                )
            )
        return out

    def _unbound_payout_queries(
        self,
        snapshot: UniversalSnapshot,
        venue_cash: float,
    ) -> list[BothSidesDecision]:
        """Price settlement-scope information on multi-outcome events lacking a certified payout upper bound.

        Preserves every live opportunity economically while governing meaning is unresolved:
        computes the exact equal-size basket, displayed-depth executable quantity, break-even
        aggregate payout (`net_sum`), conditional P&L at unit total payout (`k = 1`), and
        worst-case P&L if all shortlisted listings pay `$1`.
        """
        out: list[BothSidesDecision] = []
        if venue_cash <= 0.0:
            return out
        for event in snapshot.events:
            if not event.metadata.get("unbound_payout_group"):
                continue
            fees = self.pmus_fees if event.venue == VenueKind.PMUS else self.kalshi_fees
            bids = sorted(
                (
                    (
                        float(m.best_bid - fees.taker_fee_upfront(m.best_bid)),
                        float(m.bid_qty),
                        m.market_id,
                    )
                    for m in event.markets
                    if m.executable and m.best_bid is not None and m.bid_qty > 0
                ),
                reverse=True,
            )
            net_sum = 0.0
            depth = float("inf")
            best = 0.0
            chosen: tuple[int, float, float] | None = None
            for count, (net_bid, size, _) in enumerate(bids, 1):
                net_sum += net_bid
                depth = min(depth, size)
                bp = count - net_sum
                if bp <= 0.0 or count < 2 or net_sum <= 1.0:
                    continue
                q = int(100 * min(depth, venue_cash / bp)) / 100.0
                if q <= 0.0:
                    continue
                conditional = q * (net_sum - 1.0)
                if conditional > best:
                    best = conditional
                    chosen = (count, q, net_sum)
            if chosen is None:
                continue
            count, q, threshold = chosen
            mids = [m for _, _, m in bids[:count]]
            out.append(
                BothSidesDecision(
                    decision_id=f"payout-scope:{event.event_id}",
                    action_kind=DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL,
                    strategy_family="settlement_scope",
                    category=event.category,
                    venues=(event.venue,),
                    calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
                    funded_policy=None,
                    legs=(),
                    certified_gross_surplus_usd=0.0,
                    certified_net_surplus_upfront_usd=0.0,
                    certified_net_surplus_after_rebate_usd=0.0,
                    reverse_kl_optimal_fraction=0.0,
                    reverse_kl_robust_log_growth=0.0,
                    upper_bound_surplus_usd=round(q * threshold, 6),
                    remaining_improvement_gap_usd=round(q * threshold, 6),
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=f"verify_joint_payout_bound:{event.event_id}",
                    provenance_tag=ProvenanceTag(
                        obs_deps=frozenset({snapshot.snapshot_id}),
                        rule_deps=event.rule_doc_deps,
                    ),
                    diagnostics={
                        "market_ids": mids,
                        "equal_quantity": round(q, 4),
                        "break_even_total_payout": round(threshold, 6),
                        "pnl_at_unit_total_payout": round(best, 6),
                        "pnl_if_all_pay": round(q * (threshold - count), 6),
                    },
                )
            )
        return out

    def run_cycle(
        self,
        snapshot: UniversalSnapshot,
        *,
        owned_inventory: Sequence[InventoryLot] = (),
        committed_obligations: Sequence[CommittedComboObligation] = (),
        pmus_budget_usd: float = 155.45,
        kalshi_budget_usd: float = 22.69,
        verified_tie_rule_event_ids: frozenset[str] = frozenset(),
        capital_shadow_price_lambda: float = 0.0,
        empirical_realized_rate_per_dollar_hour: float | None = None,
        empirical_fill_tilt_by_market: Mapping[str, AnytimeFillTiltLearner] | None = None,
        public_rfq_trade_cover_value_by_market: Mapping[str, float | PublicCoverDemandEvidence] | None = None,
        continuation_value_by_rfq: Mapping[str, float] | None = None,
        continuation_bounds_by_rfq: Mapping[str, tuple[float, float]] | None = None,
        successor_residual_bounds_by_rfq: Mapping[str, tuple[float, float]] | None = None,
        max_standalone_drawdown_usd: float | None = None,
        extra_licensed_edges: Sequence[EntailmentEdge] = (),
        extra_cardinality_bounds: Sequence[CardinalityBound] = (),
        max_entailment_shortfall_delta: float = 0.0,
        s1_inquiry_consumer: S1SettlementInquiryConsumer | None = None,
        _s1_resolution_pass: int = 0,
    ) -> ControllerCycleSummary:
        """Execute ONE complete Pillar 7+8 Single-Policy & Coupled Sequence Stage 2 cycle."""
        discovery = self.world_model.analyze_snapshot(
            snapshot,
            extra_licensed_edges=extra_licensed_edges,
            extra_cardinality_bounds=extra_cardinality_bounds,
        )
        ent_graph = discovery.entailment_graph
        obs_deps = frozenset(
            [s.obs_dep_key for s in snapshot.external_signals[:30]]
            + [surf.obs_dep_key for surf in snapshot.opra_surfaces.values()]
        )
        budgets = {
            VenueKind.PMUS: Fraction(pmus_budget_usd).limit_denominator(10_000),
            VenueKind.KALSHI: Fraction(kalshi_budget_usd).limit_denominator(10_000),
        }
        free_bp_map = {
            VenueKind.PMUS: max(0.0, float(pmus_budget_usd)),
            VenueKind.KALSHI: max(0.0, float(kalshi_budget_usd)),
        }
        init_wealth = budgets[VenueKind.PMUS] + budgets[VenueKind.KALSHI]
        w0 = float(init_wealth)

        mkt_by_key: dict[tuple[VenueKind, str], UniversalMarket] = {
            (m.venue, m.market_id): m for m in snapshot.all_markets
        }
        books_all: dict[tuple[VenueKind, str], OrderBookLadder] = {
            (m.venue, m.market_id): m.orderbook
            for m in snapshot.all_markets
            if m.orderbook is not None
        }

        def _horizon_hours_for_legs(venue: VenueKind, inst_ids: Sequence[str], default_hours: float = 24.0) -> float:
            closes = [
                int(m.close_time_ms)
                for mid in inst_ids
                if (m := mkt_by_key.get((venue, mid))) is not None and m.close_time_ms is not None
            ]
            if not closes:
                return default_hours
            return max(0.25, (max(closes) - snapshot.captured_at_ms) / 3_600_000.0)

        decisions: list[BothSidesDecision] = []

        # 1. Exact Shadow-Priced Variable-Quantity Top-k L2 Sub-Basket Superhedging LP (ALL categories, per-venue BP!)
        sub_decs, sub_analyzed, sub_hits = self._evaluate_variable_qty_subbaskets(
            snapshot,
            obs_deps,
            budgets_by_venue=free_bp_map,
            initial_wealth_usd=w0,
            verified_tie_rule_event_ids=verified_tie_rule_event_ids,
            capital_shadow_price_lambda=capital_shadow_price_lambda,
        )
        decisions.extend(sub_decs)
        decisions.extend(self._unbound_payout_queries(snapshot, pmus_budget_usd))

        # 2. All-Leg-Count Exact-Residual & Entailment-Covered Two-Sided RFQ Pricing (Rule 5.3(n) compliant!)
        rfq_decs, rfq_plans = self._evaluate_covered_rfqs(
            snapshot,
            owned_inventory,
            obs_deps,
            initial_wealth_usd=w0,
            committed_obligations=committed_obligations,
            capital_shadow_price_lambda=capital_shadow_price_lambda,
            entailment_graph=ent_graph,
            max_entailment_shortfall_delta=max_entailment_shortfall_delta,
            continuation_value_by_rfq=continuation_value_by_rfq,
            continuation_bounds_by_rfq=continuation_bounds_by_rfq,
            successor_residual_bounds_by_rfq=successor_residual_bounds_by_rfq,
            max_standalone_drawdown_usd=max_standalone_drawdown_usd,
        )
        decisions.extend(rfq_decs)

        # Map EVERY matching covered RFQ per cover leg (ZERO single-RFQ blindspot!)
        rfqs_by_cover_leg: dict[str, list[CoveredRFQQuotePlan]] = {}
        for pl in rfq_plans:
            if pl.best_preexisting_cover is not None:
                for mid, _ in pl.best_preexisting_cover.cover_legs:
                    rfqs_by_cover_leg.setdefault(mid, []).append(pl)

        # 3. Lawful Marshall-Olkin Orthogonal Shared-BP Passive Maker & Public-Demand Cover Acquisition
        shared_bp_decs = self._evaluate_lawful_shared_bp_and_cover_acquisition(
            snapshot,
            obs_deps,
            initial_wealth_usd=w0,
            max_quote_notional_usd=min(25.0, 0.20 * pmus_budget_usd),
            capital_shadow_price_lambda=capital_shadow_price_lambda,
            empirical_fill_tilt_by_market=empirical_fill_tilt_by_market,
            public_rfq_trade_cover_value_by_market=public_rfq_trade_cover_value_by_market,
        )
        decisions.extend(shared_bp_decs)

        # 4. Price-Driven Break-Even Disagreement Queries (Cross-Venue PMUS <-> Kalshi)
        be_decs, be_queries = self._evaluate_cross_venue_breakeven_queries(discovery.cross_venue_clashes, obs_deps)
        decisions.extend(be_decs)

        # 5. OPRA Breeden-Litzenberger Valuation Signals (strictly non-executable!)
        opra_decs = self._evaluate_opra_valuation_signals(discovery.opra_links, snapshot)
        decisions.extend(opra_decs)

        # 6. Single-Venue ME & Directional Structural Clusters (Full Multi-Tier L2 Walk + Single-Policy + Canonical Certification!)
        sv_decs = self._evaluate_single_venue_clusters_single_policy(
            snapshot,
            budgets,
            init_wealth,
            verified_tie_rule_event_ids=verified_tie_rule_event_ids,
        )
        decisions.extend(sv_decs)

        # 7. Unified Pillar 8 Sequence Competition: Build `SequenceCandidate`s across ALL executable entries,
        #    RFQs, and cash-releasing lot exits/short buybacks -> derive endogenous `ρ*` (ZERO `0.05*util`!) ->
        #    solve ONE coupled allocation across shared venue cash + shared inventory lots!
        seq_candidates: list[SequenceCandidate] = []
        inv_caps: dict[str, float] = {}
        lot_by_key: dict[str, InventoryLot] = {}
        lot_meta: dict[str, tuple[OrderBookLadder | None, UniversalMarket | None, float, float]] = {}

        # Compute exact free-exitable capacity per owned lot (honoring generalized entailment + cardinality!)
        for lot in owned_inventory:
            if lot.net_qty == 0:
                continue
            lot_key = lot.lot_id or f"{lot.venue.value}:{lot.instrument_id}"
            lot_by_key[lot_key] = lot
            key = (lot.venue, lot.instrument_id)
            bk = books_all.get(key)
            m_obj = mkt_by_key.get(key)
            fair_p = float(m_obj.midpoint) if (m_obj is not None and m_obj.midpoint is not None) else float(lot.avg_entry_price)
            hrs = max(0.25, (m_obj.close_time_ms - snapshot.captured_at_ms) / 3_600_000.0) if (m_obj and m_obj.close_time_ms) else 24.0
            lot_meta[lot_key] = (bk, m_obj, fair_p, hrs)
            sched = self.pmus_fees if lot.venue is VenueKind.PMUS else self.kalshi_fees
            enc = compute_lot_encumbrance_and_proceeds(
                lot,
                owned_inventory=owned_inventory,
                committed_obligations=committed_obligations,
                pmus_fees=sched,
                entailment_graph=ent_graph,
            )
            inv_caps[lot_key] = enc.free_exitable_qty

        # 7a. Add executable sub-baskets, clusters, statistical trades & shared-BP quotes
        for d in decisions:
            if d.funded_policy is None or not d.funded_policy.executable_ready:
                continue
            if d.action_kind in (
                DecisionActionKind.ACT_STRUCTURAL_ARB,
                DecisionActionKind.ACT_FUNDED_STATISTICAL,
                DecisionActionKind.PASSIVE_SHARED_BP_QUOTE,
            ):
                pol = d.funded_policy
                v = d.venues[0] if d.venues else VenueKind.PMUS
                sched = self.pmus_fees if v is VenueKind.PMUS else self.kalshi_fees
                hrs = _horizon_hours_for_legs(v, [leg.instrument_id for leg in pol.order_legs])
                # PMUS shared per-instrument resting BP consumes `$0.00` aggregate free BP at rest time
                # (`shared_bp_fill_auto_cancel_preserves_bankroll_solvency`, verified live in Probe 1A!),
                # while individual leg size stays bounded by `free_bp[PMUS]`!
                bp_immediate = (
                    0.0
                    if (d.action_kind is DecisionActionKind.PASSIVE_SHARED_BP_QUOTE and v is VenueKind.PMUS)
                    else pol.incremental_buying_power_usd
                )
                fin = compute_entry_financing(
                    venue=v,
                    buying_power_required_usd=bp_immediate,
                    hours_to_settlement=hrs,
                    collateral_return_active=sched.collateral_return_enabled,
                )
                surplus_lo = (
                    float(pol.settlement_floor_usd)
                    if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB
                    else float(pol.expected_pnl_usd)
                )
                seq_candidates.append(
                    SequenceCandidate(
                        candidate_id=d.decision_id,
                        decision_id=d.decision_id,
                        strategy_family=d.strategy_family,
                        venue=v,
                        executable_ready=True,
                        base_surplus_lo_usd=surplus_lo,
                        base_surplus_hi_usd=max(surplus_lo, float(d.upper_bound_surplus_usd)),
                        financing=fin,
                        atomic=True,
                        metadata={"action_kind": d.action_kind.value},
                    )
                )

        # 7b. Add ALL executable Covered-Liability RFQs with pairwise-compatible inventory conflict groups!
        #     Mutually complementary RFQs (`AB` vs `A(1-B)`) share a parent WITHOUT conflicting; incompatible
        #     RFQs (`AB` vs `AD`) compete cleanly inside `solve_coupled_sequence_allocation`!
        ready_rfq_plans: list[CoveredRFQQuotePlan] = [
            pl
            for pl in rfq_plans
            if pl.policy is not None
            and pl.policy.executable_ready
            and max(
                float(pl.policy.diagnostics.get("ask_side_floor_usd", 0.0)),
                float(pl.policy.diagnostics.get("incremental_sequence_surplus_usd", 0.0)),
            ) > 1e-6
            and pl.requested_qty_contracts is not None
            and pl.maker_ask_price is not None
        ]

        def _rfq_reservation_shorts(pl_x: CoveredRFQQuotePlan) -> list[tuple[Sequence[tuple[str, str]], float]]:
            assert pl_x.requested_qty_contracts is not None
            q_rem = float(pl_x.requested_qty_contracts)
            shorts: list[tuple[Sequence[tuple[str, str]], float]] = []
            strip = pl_x.policy.diagnostics.get("retained_payout_strip") if pl_x.policy else None
            if strip:
                parent_legs, retained_qty = strip
                ret_f = float(retained_qty)
                if ret_f > 1e-12:
                    shorts.append((parent_legs, ret_f))
                    q_rem -= ret_f
            if q_rem > 1e-12:
                shorts.append((pl_x.constituent_signed_legs, q_rem))
            return shorts

        # Build pairwise RFQ coexistence constraints directly from the actual successor portfolio
        # (including any reserved `retained_payout_strip` via Lean `retained_parent_payoff_iff_joint_delivery`)!
        rfq_inv_cons: dict[str, dict[str, float]] = {pl.rfq_id: {} for pl in ready_rfq_plans}
        for i, pl_a in enumerate(ready_rfq_plans):
            assert pl_a.policy is not None and pl_a.requested_qty_contracts is not None
            a_lots = {(l.lot_id or f"{l.venue.value}:{l.instrument_id}") for l in pl_a.policy.existing_lots}
            a_mkts = set(pl_a.constituent_leg_ids)
            for j in range(i + 1, len(ready_rfq_plans)):
                pl_b = ready_rfq_plans[j]
                assert pl_b.policy is not None and pl_b.requested_qty_contracts is not None
                b_lots = {(l.lot_id or f"{l.venue.value}:{l.instrument_id}") for l in pl_b.policy.existing_lots}
                b_mkts = set(pl_b.constituent_leg_ids)
                if not (a_lots & b_lots) and not (a_mkts & b_mkts):
                    continue
                if not can_portfolio_support_joint_actions(
                    venue=VenueKind.PMUS,
                    owned_inventory=owned_inventory,
                    committed_obligations=committed_obligations,
                    additional_short_combos=(_rfq_reservation_shorts(pl_a) + _rfq_reservation_shorts(pl_b)),
                    entailment_graph=ent_graph,
                ):
                    ckey = f"rfq_conflict:{pl_a.rfq_id[:10]}:{pl_b.rfq_id[:10]}"
                    inv_caps[ckey] = 1.0
                    rfq_inv_cons[pl_a.rfq_id][ckey] = 1.0
                    rfq_inv_cons[pl_b.rfq_id][ckey] = 1.0

        rfq_candidates_prelim: list[SequenceCandidate] = []
        for pl in ready_rfq_plans:
            assert pl.policy is not None and pl.maker_ask_price is not None and pl.requested_qty_contracts is not None
            pol = pl.policy
            ask_floor = float(pol.diagnostics.get("ask_side_floor_usd", 0.0))
            inc_surp = float(pol.diagnostics.get("incremental_sequence_surplus_usd", ask_floor))
            surp_lo = inc_surp if pol.diagnostics.get("successor_incremental_pricing_active") else ask_floor
            hrs = float(pol.diagnostics.get("hours_to_settlement", 24.0))
            fee_u = float(self.pmus_fees.maker_fee(Fraction(pl.maker_ask_price).limit_denominator(10_000), Fraction(1), is_combo=True))
            rfq_fin = compute_rfq_sale_financing(
                quantity=float(pl.requested_qty_contracts),
                maker_ask_price=pl.maker_ask_price,
                combo_maker_fee_usd=float(pl.requested_qty_contracts) * fee_u,
                hours_to_settlement=hrs,
                pmus_fees=self.pmus_fees,
            )
            cont_w = float(pol.diagnostics.get("continuation_range_width_unit", 0.0))
            rfq_candidates_prelim.append(
                SequenceCandidate(
                    candidate_id=pol.policy_id,
                    decision_id=pol.policy_id,
                    strategy_family="covered_liability_rfq",
                    venue=VenueKind.PMUS,
                    executable_ready=True,
                    base_surplus_lo_usd=surp_lo,
                    base_surplus_hi_usd=surp_lo + float(pl.requested_qty_contracts) * cont_w,
                    financing=rfq_fin,
                    inventory_consumption=rfq_inv_cons.get(pl.rfq_id, {}),
                    atomic=True,
                    metadata={"rfq_id": pl.rfq_id, "action_kind": DecisionActionKind.QUOTE_LIVE_RFQ.value},
                )
            )

        # 7c. Derive endogenous renewal capital rate `ρ* ∈ [ρ_lo, ρ_hi]` directly from live competing candidates
        #     + venue carry floor + optional empirical scoreboard turnover (ZERO `0.05 * util_ratio`!)
        endogenous_rate = derive_endogenous_renewal_rate(
            seq_candidates + rfq_candidates_prelim,
            free_bp_by_venue=free_bp_map,
            pmus_fees=self.pmus_fees,
            kalshi_fees=self.kalshi_fees,
            empirical_realized_rate_per_dollar_hour=empirical_realized_rate_per_dollar_hour,
        )

        # 7d. Evaluate Unified Lot-State Continuation with `endogenous_rate` & ALL matching RFQs,
        #     and enter EVERY unencumbered cash-releasing `CROSS_EXIT` / short buyback into the SAME
        #     coupled allocator (`cash_releasing_exit_unlocks_coupled_gain` + `early_exit_dominates_hold_iff_reinvestment`!)
        lot_conts: dict[str, tuple[LotContinuationOption, ...]] = {}
        lot_cross_exit_opts: dict[str, tuple[InventoryLot, LotContinuationOption, LotContinuationOption | None]] = {}
        exit_inv_cons_by_lot: dict[str, dict[str, float]] = {}
        for lot_key, lot in lot_by_key.items():
            bk, m_obj, fair_p, hrs = lot_meta[lot_key]
            opts = evaluate_lot_continuation_actions(
                lot,
                bk,
                fair_prob_estimate=fair_p,
                hours_to_settlement=hrs,
                matching_covered_rfqs=rfqs_by_cover_leg.get(lot.instrument_id, ()),
                owned_inventory=owned_inventory,
                committed_obligations=committed_obligations,
                entailment_graph=ent_graph,
                capital_rate=endogenous_rate,
                min_trade_qty=(m_obj.min_trade_qty if m_obj is not None else Fraction(1, 100)),
            )
            lot_conts[lot_key] = opts
            cross_opt = next((o for o in opts if o.action is LotActionKind.CROSS_EXIT and o.exit_qty > 0.0 and o.limit_price is not None and o.financing is not None), None)
            hold_opt = next((o for o in opts if o.action is LotActionKind.HOLD_TO_SETTLEMENT), None)
            if cross_opt is not None and cross_opt.financing is not None:
                lot_cross_exit_opts[lot_key] = (lot, cross_opt, hold_opt)
                exit_inv_cons_by_lot[lot_key] = {}
                if lot.venue is VenueKind.PMUS:
                    for pl in ready_rfq_plans:
                        assert pl.policy is not None and pl.requested_qty_contracts is not None
                        p_lot_keys = {(l.lot_id or f"{l.venue.value}:{l.instrument_id}") for l in pl.policy.existing_lots}
                        if lot_key not in p_lot_keys and lot.instrument_id not in pl.constituent_leg_ids:
                            continue
                        if not can_portfolio_support_joint_actions(
                            venue=VenueKind.PMUS,
                            owned_inventory=owned_inventory,
                            committed_obligations=committed_obligations,
                            exit_lot_slices=((lot_key, float(cross_opt.exit_qty)),),
                            additional_short_combos=_rfq_reservation_shorts(pl),
                            entailment_graph=ent_graph,
                        ):
                            gkey = f"lot_exit_conflict:{lot_key}:{pl.rfq_id[:10]}"
                            inv_caps[gkey] = 1.0
                            exit_inv_cons_by_lot[lot_key][gkey] = 1.0
                            rfq_inv_cons[pl.rfq_id][gkey] = 1.0

        for c_rfq in rfq_candidates_prelim:
            rid = str(c_rfq.metadata.get("rfq_id", ""))
            seq_candidates.append(replace(c_rfq, inventory_consumption=dict(rfq_inv_cons.get(rid, {}))))

        for lot_key, (lot, cross_opt, hold_opt) in lot_cross_exit_opts.items():
            assert cross_opt.financing is not None
            hold_ref = (
                max(hold_opt.expected_incremental_pnl_vs_entry_usd, hold_opt.guaranteed_floor_vs_entry_usd)
                if hold_opt is not None
                else 0.0
            )
            slice_ratio = min(1.0, cross_opt.exit_qty / max(1e-9, float(abs(lot.net_qty))))
            incr_vs_hold = cross_opt.guaranteed_floor_vs_entry_usd - hold_ref * slice_ratio
            seq_candidates.append(
                SequenceCandidate(
                    candidate_id=f"lot_manage:{lot_key}",
                    decision_id=f"lot_manage:{lot_key}",
                    strategy_family="lot_continuation",
                    venue=lot.venue,
                    executable_ready=True,
                    base_surplus_lo_usd=round(incr_vs_hold, 6),
                    base_surplus_hi_usd=round(incr_vs_hold, 6),
                    financing=cross_opt.financing,
                    inventory_consumption=exit_inv_cons_by_lot.get(lot_key, {}),
                    atomic=True,
                    exclusive_group=f"lot_action:{lot_key}",
                    metadata={"lot_key": lot_key, "action_kind": DecisionActionKind.MANAGE_INVENTORY_LOT.value},
                )
            )

        # 7e. Solve ONE unified coupled sequence allocation across ALL competing candidates,
        #     enforcing exact k-way post-action successor portfolio feasibility via lazy-constraint
        #     cutting planes (`post_action_global_residual_iff_safe_tranche` — catches 3-way+ joint
        #     conflicts like `4 AB + 4 AC + 4 AD` on `10 A` or `4 AB + 4 AC + exit 4 A` that pass
        #     every pairwise test!)
        rfq_plan_by_cid = {
            pl.policy.policy_id: pl
            for pl in ready_rfq_plans
            if pl.policy is not None and pl.requested_qty_contracts is not None
        }
        pmus_exit_by_cid = {
            f"lot_manage:{lk}": (lk, float(cross_opt.exit_qty))
            for lk, (lot, cross_opt, _) in lot_cross_exit_opts.items()
            if lot.venue is VenueKind.PMUS and cross_opt.exit_qty > 0.0
        }

        def _joint_action_subset_supported(cids: Sequence[str]) -> bool:
            add_shorts: list[tuple[Sequence[tuple[str, str]], float]] = []
            ex_slices: list[tuple[str, float]] = []
            for cid in cids:
                if cid in rfq_plan_by_cid:
                    pl_x = rfq_plan_by_cid[cid]
                    add_shorts.extend(_rfq_reservation_shorts(pl_x))
                elif cid in pmus_exit_by_cid:
                    ex_slices.append(pmus_exit_by_cid[cid])
            if not add_shorts and not ex_slices:
                return True
            return can_portfolio_support_joint_actions(
                venue=VenueKind.PMUS,
                owned_inventory=owned_inventory,
                committed_obligations=committed_obligations,
                additional_short_combos=add_shorts,
                exit_lot_slices=ex_slices,
                entailment_graph=ent_graph,
            )

        seq_alloc = solve_coupled_sequence_allocation(
            seq_candidates,
            free_bp_by_venue=free_bp_map,
            inventory_capacities=inv_caps,
            capital_rate=endogenous_rate,
        )
        for cut_round in range(16):
            sel_portfolio_cids = [
                cid
                for cid in seq_alloc.selected_candidate_ids
                if cid in rfq_plan_by_cid or cid in pmus_exit_by_cid
            ]
            if len(sel_portfolio_cids) < 2 or _joint_action_subset_supported(sel_portfolio_cids):
                break
            # Greedily shrink to a minimal infeasible conflict core `S_min` (`∑_{c in S_min} u_c <= |S_min| - 1`)!
            core = list(sel_portfolio_cids)
            i_drop = 0
            while i_drop < len(core) and len(core) > 2:
                trial = core[:i_drop] + core[i_drop + 1 :]
                if not _joint_action_subset_supported(trial):
                    core = trial
                else:
                    i_drop += 1
            cut_key = f"joint_successor_cut:{cut_round}"
            inv_caps[cut_key] = float(max(1, len(core) - 1))
            core_set = set(core)
            seq_candidates = [
                (
                    replace(c, inventory_consumption={**c.inventory_consumption, cut_key: 1.0})
                    if c.candidate_id in core_set
                    else c
                )
                for c in seq_candidates
            ]
            seq_alloc = solve_coupled_sequence_allocation(
                seq_candidates,
                free_bp_by_venue=free_bp_map,
                inventory_capacities=inv_caps,
                capital_rate=endogenous_rate,
            )
        selected_id_set = set(seq_alloc.selected_candidate_ids)

        # Emit `MANAGE_INVENTORY_LOT` decisions for every lot whose `CROSS_EXIT` either dominates HOLD directly
        # OR was selected by the coupled sequence allocator to release cash for a higher-return coupled entry!
        for lot_key, (lot, cross_opt, hold_opt) in lot_cross_exit_opts.items():
            cand_id = f"lot_manage:{lot_key}"
            opts = lot_conts.get(lot_key, ())
            best_is_cross = bool(opts and opts[0].action is LotActionKind.CROSS_EXIT)
            dominates_hold_directly = bool(
                best_is_cross
                and hold_opt is not None
                and (
                    cross_opt.guaranteed_floor_vs_entry_usd > max(0.0, hold_opt.guaranteed_floor_vs_entry_usd) + 1e-4
                    or cross_opt.guaranteed_floor_vs_entry_usd > hold_opt.expected_incremental_pnl_vs_entry_usd + 1e-4
                    or cross_opt.sequence_value_usd > hold_opt.sequence_value_usd + 1e-4
                )
            )
            selected_by_coupled = cand_id in selected_id_set
            if not (dominates_hold_directly or selected_by_coupled):
                continue
            assert cross_opt.limit_price is not None
            _, m_obj, _, _ = lot_meta[lot_key]
            close_side = "sell_yes" if lot.net_qty > 0 else "buy_yes"
            sched = self.pmus_fees if lot.venue is VenueKind.PMUS else self.kalshi_fees
            px_f = Fraction(cross_opt.limit_price).limit_denominator(10_000)
            q_exit_f = min(abs(lot.net_qty), Fraction(cross_opt.exit_qty).limit_denominator(10_000))
            if q_exit_f <= 0:
                continue
            f_up = sched.taker_fee_upfront(px_f, q_exit_f)
            exit_leg = ConcreteOrderLeg(
                venue=lot.venue,
                instrument_id=lot.instrument_id,
                side=close_side,
                quantity=q_exit_f,
                limit_price=px_f,
                post_only=False,
                is_combo=lot.is_combo,
                upfront_fee_usd=f_up,
                net_fee_usd=f_up,
                buying_power_usd=Fraction(0),
            )
            lot_pol = FundedPolicy.from_scenario_payoffs(
                policy_id=cand_id,
                strategy_family="lot_continuation",
                category=(m_obj.category if m_obj is not None else "inventory"),
                calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
                existing_lots=(lot,),
                order_legs=(exit_leg,),
                partial_fill_plan=PartialFillContingency("single_leg_atomic", 0.0, "Risk-reducing / cash-releasing immediate close."),
                scenario_net_pnls_usd=(cross_opt.guaranteed_floor_vs_entry_usd,),
                reference_law=(1.0,),
                initial_wealth_usd=w0,
                kl_radius=0.0,
                diagnostics={
                    "lot_key": lot_key,
                    "immediate_free_bp_delta_usd": (cross_opt.financing.immediate_free_bp_delta_usd if cross_opt.financing else cross_opt.net_cash_release_usd),
                    "sequence_value_usd": cross_opt.sequence_value_usd,
                    "selected_by_coupled_allocator": selected_by_coupled,
                },
            )
            decisions.append(
                BothSidesDecision(
                    decision_id=lot_pol.policy_id,
                    action_kind=DecisionActionKind.MANAGE_INVENTORY_LOT,
                    strategy_family="lot_continuation",
                    category=lot_pol.category,
                    venues=(lot.venue,),
                    calibration_kind=lot_pol.calibration_kind,
                    funded_policy=lot_pol,
                    legs=_legs_from_policy(lot_pol),
                    certified_gross_surplus_usd=round(cross_opt.guaranteed_floor_vs_entry_usd + float(f_up), 6),
                    certified_net_surplus_upfront_usd=cross_opt.guaranteed_floor_vs_entry_usd,
                    certified_net_surplus_after_rebate_usd=cross_opt.guaranteed_floor_vs_entry_usd,
                    reverse_kl_optimal_fraction=0.0,
                    reverse_kl_robust_log_growth=lot_pol.robust_log_growth,
                    upper_bound_surplus_usd=cross_opt.guaranteed_floor_vs_entry_usd,
                    remaining_improvement_gap_usd=0.0,
                    funded_voi_nats=0.0,
                    funded_voi_mi_nats=0.0,
                    recommended_signal_query=None,
                    provenance_tag=ProvenanceTag(obs_deps=obs_deps, rule_deps=frozenset(), hyp_deps=frozenset({f"hyp:lot:{lot_key}"})),
                    diagnostics=lot_pol.diagnostics,
                )
            )

        # 8. Unified Sequence VoI Ranking (`rank_information_actions_by_sequence_voi`):
        #    Place ALL information/research inquiries on the EXACT same dollar-hour scale as trades!
        best_exec_rate_usd_hr = 0.0
        for c in seq_candidates:
            if c.executable_ready and c.base_surplus_lo_usd > 0.0:
                hr = max(0.25, c.financing.horizon_hours)
                best_exec_rate_usd_hr = max(best_exec_rate_usd_hr, c.base_surplus_lo_usd / hr)

        voi_inputs: list[tuple[str, str, str, float, float]] = []
        for d in decisions:
            if d.recommended_signal_query and (
                d.action_kind is DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
                or d.remaining_improvement_gap_usd > 1e-6
            ):
                q_str = d.recommended_signal_query
                gap_val = max(d.remaining_improvement_gap_usd, d.upper_bound_surplus_usd - max(0.0, d.certified_net_surplus_upfront_usd))
                if gap_val <= 1e-9:
                    continue
                if q_str.startswith("fetch_full_l2_depth:"):
                    est_h = 0.05
                elif q_str.startswith(("tighten_residual_continuation_range:", "calibrate_public_rfq_demand:")):
                    est_h = 0.5
                else:
                    est_h = 1.0
                voi_inputs.append((d.decision_id, q_str, d.strategy_family, gap_val, est_h))

        # Include unlicensed semantic entailment proposals with material market spread as ranked S1 queries
        if ent_graph is not None and ent_graph.proposed_unlicensed_edges:
            seen_prop_pairs: set[tuple[str, str]] = set()
            for idx_e, edge in enumerate(ent_graph.proposed_unlicensed_edges[:50]):
                pair_k = (edge.covering_lit[0], edge.covered_lit[0])
                if pair_k in seen_prop_pairs:
                    continue
                seen_prop_pairs.add(pair_k)
                # Estimate potential unit credit between the two contracts if priced
                m_cov = mkt_by_key.get((VenueKind.PMUS, edge.covering_lit[0])) or mkt_by_key.get((VenueKind.KALSHI, edge.covering_lit[0]))
                m_tar = mkt_by_key.get((VenueKind.PMUS, edge.covered_lit[0])) or mkt_by_key.get((VenueKind.KALSHI, edge.covered_lit[0]))
                if m_cov is not None and m_tar is not None and m_cov.best_ask is not None and m_tar.best_bid is not None:
                    spread_gap = float(m_tar.best_bid - m_cov.best_ask)
                    if spread_gap > 0.005:
                        voi_inputs.append(
                            (
                                f"entailment_proposal:{idx_e}:{edge.covering_lit[0][:16]}->{edge.covered_lit[0][:16]}",
                                f"verify_semantic_entailment:{edge.covering_lit[0]}_covers_{edge.covered_lit[0]}:delta={edge.shortfall_bound_delta:.3f}",
                                "semantic_entailment_proposal",
                                round(spread_gap * 10.0, 6),
                                1.0,
                            )
                        )

        ranked_voi = rank_information_actions_by_sequence_voi(
            voi_inputs,
            initial_wealth_usd=w0,
            best_executable_rate_usd_per_hour=best_exec_rate_usd_hr,
        )
        voi_by_dec_id = {item.decision_id: item for item in ranked_voi}
        updated_decisions: list[BothSidesDecision] = []
        for d in decisions:
            v_item = voi_by_dec_id.get(d.decision_id)
            if v_item is not None and v_item.funded_voi_nats > 0.0:
                # Pillar 6 `funded_voi_mi_upper_bound`: `0 <= VoI_C(Z) <= I(S; Z) <= H(Z)`
                mi_bound = round(max(d.funded_voi_mi_nats, v_item.funded_voi_nats, math.log(2.0)), 8)
                updated_decisions.append(
                    replace(d, funded_voi_nats=v_item.funded_voi_nats, funded_voi_mi_nats=mi_bound)
                )
            else:
                updated_decisions.append(d)
        decisions = updated_decisions

        act_counts: dict[str, int] = {}
        cat_counts: dict[str, int] = {}
        for d in decisions:
            act_counts[d.action_kind.value] = act_counts.get(d.action_kind.value, 0) + 1
            cat_counts[d.category] = cat_counts.get(d.category, 0) + 1

        summary = ControllerCycleSummary(
            snapshot_id=snapshot.snapshot_id,
            captured_at_ms=snapshot.captured_at_ms,
            discovery=discovery,
            decisions=tuple(decisions),
            covered_rfq_plans=tuple(rfq_plans),
            lot_continuations=lot_conts,
            disagreement_queries=tuple(be_queries),
            action_counts=act_counts,
            category_counts=cat_counts,
            subbasket_events_analyzed=sub_analyzed,
            subbasket_arb_hits=sub_hits,
            cross_venue_clashes_evaluated=len(be_queries),
            opra_envelopes_evaluated=len(opra_decs),
            atms_cache_hits=self.atms_cache.hits,
            atms_cache_misses=self.atms_cache.misses,
            atms_cache_invalidations=self.atms_cache.invalidations,
            encoder_certificate_updates=self.world_model.encoder.updates_applied,
            sequence_allocation=seq_alloc,
            endogenous_capital_rate=endogenous_rate,
            ranked_information_actions=ranked_voi,
            entailment_edges_count=discovery.entailment_edges_count,
            cardinality_bounds_count=discovery.cardinality_bounds_count,
        )

        # Canonical automated `s1-lab` seam feedback loop (Theorems S1.1–S1.3):
        # Consumes priced `settlement_scope` inquiries, cryptographically validates returned
        # `S1SettlementCertificate`s (stratum != query_hyp, listing fingerprints, PDF SHA-256s,
        # and full ReadTrace incl. empty governance lookups), and re-runs ON THE SAME portfolio
        # & bankroll when >= 1 certificate validates (zero recursion beyond pass 1!).
        if s1_inquiry_consumer is not None and _s1_resolution_pass == 0:
            updated_snap, s1_report = s1_inquiry_consumer.consume_and_apply(
                snapshot=snapshot,
                decisions=summary.decisions,
                ranked_information_actions=summary.ranked_information_actions,
            )
            if s1_report.certificates_validated > 0:
                resolved_summary = self.run_cycle(
                    updated_snap,
                    owned_inventory=owned_inventory,
                    committed_obligations=committed_obligations,
                    pmus_budget_usd=pmus_budget_usd,
                    kalshi_budget_usd=kalshi_budget_usd,
                    verified_tie_rule_event_ids=verified_tie_rule_event_ids,
                    capital_shadow_price_lambda=capital_shadow_price_lambda,
                    empirical_realized_rate_per_dollar_hour=empirical_realized_rate_per_dollar_hour,
                    empirical_fill_tilt_by_market=empirical_fill_tilt_by_market,
                    public_rfq_trade_cover_value_by_market=public_rfq_trade_cover_value_by_market,
                    continuation_value_by_rfq=continuation_value_by_rfq,
                    continuation_bounds_by_rfq=continuation_bounds_by_rfq,
                    successor_residual_bounds_by_rfq=successor_residual_bounds_by_rfq,
                    max_standalone_drawdown_usd=max_standalone_drawdown_usd,
                    extra_licensed_edges=extra_licensed_edges,
                    extra_cardinality_bounds=extra_cardinality_bounds,
                    max_entailment_shortfall_delta=max_entailment_shortfall_delta,
                    s1_inquiry_consumer=None,
                    _s1_resolution_pass=1,
                )
                return replace(resolved_summary, s1_resolution_report=s1_report)
            return replace(summary, s1_resolution_report=s1_report)

        return summary
