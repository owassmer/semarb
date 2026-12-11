//! `proposer`: Canonical 9.2-pillar untrusted economic search and exact witness construction
//! over Lean-proved `exact::num::Q` and `exact::amount::ScalarExpr` (`docs/mathematics.md`,
//! `docs/PROPOSER_ARCHITECTURE.md`).
//!
//! Realizes every proved mathematical pillar in exact rational arithmetic — zero floats, zero
//! tolerances, zero fallbacks, zero regex, zero closed venue/instrument taxonomies, zero unsafe:
//! - `qmath`: total `exact::num::Q` helpers, wide integer `isqrt_ceil`, zero-float outward Pinsker
//!   (`2 d^2 >= rho`), exact integer powers, and provably sound rational `q_ln_bracket(u)`.
//! - `simplex`: exact rational Phase-I/II Bland simplex, `RA = 0` structural reduction (0-pivot
//!   Farkas rays), persistent `B^{-1}` 0-pivot basis reuse, and independent solution verifier.
//! - `bracket`: finite-depth L2 books with `exact::amount::ScalarExpr` fees & non-convex ticket
//!   fees, Tier-1 `[L, U]` brackets with dual shadow-price verification, CEGIS loop, Wave 3A dated
//!   calendar-arbitrage reinvestment, and Wave 3B model-free separate-`(P, Q)` put-strip ES bounds.
//! - `replication`: Factor-Graph Min-Sum VE, monotone coordinate-ascent separator optimizer,
//!   world-preserving `merge_cliques`, ONE universal closed `PiecewiseAffinePayoff` algebra over
//!   `Q_{>= 0}`, Pillar 7 Top-k/CVaR L2 sub-basket superhedging LP, Pillar 9 Joint Dealership
//!   Acquisition-Packaging-Collateral LP, Order-Polytope Bernstein-Handelman Positivstellensatz
//!   (`r^r s^s / (r+s)^{r+s}`), Online Dual Mirror Descent, and Pillar 9.2 `RandomSet`/`PBox`
//!   Choquet short-basket valuation.
//! - `execution`: Pillar 2 Galois-monotone `FillInterval` joint cash+inventory `O(|I|)` P&L,
//!   `O(n)` `exact_proper_subset_min`, global `n!`-optimal fragility ordering, adaptive recourse,
//!   Pillar 4/6 clearing margin & self-financing tranche-chunked recycling & originating-event
//!   capacity fixed point (`$10 -> $1,000`), Pillar 3 4-account `TreasuryState` conservation,
//!   Pillar 8/9.2 prefix release gate & CFTC-safe disjoint RFQ/exit partition, and all 12
//!   `Query.lean` Section 6 segregated-pool `Funded` invariants.
//! - `credal`: `Statement.lean` Section 6 `DiscreteLaw`, floored GROW e-values, shrunk LR e-values,
//!   Markov/Ville alarm, right-censoring Brier bracket, KR credal trajectory transport, opening-time
//!   escrowed `FundedTicketLedger` (`ESREscrowState`), exact Brown-Smith-Sun Information-Relaxation
//!   dual upper bound, Pillar 5 Universal Causal Mixture telescoping, and Whittle inventory quoting.
//! - `growth`: Pillar 4 exact Dinkelbach optimal quote-set fixed point, Pillar 5 Marshall-Olkin
//!   common-shock shared-BP renewal & simultaneous-sweep offset maker, Pillar 5 Endogenous
//!   Multi-Venue Semi-Markov log-growth LP (`(rho*, h*(s))`) + Davis-Norman transfer wedge,
//!   Pillar 2+3+8 Unified Non-Atomic Fill-Coupled + Signed Collateral Strong Minimax LP (static +
//!   `Cov(phi, Y)` - signed shadow carry, cash-releasing exits), Pillar 4 Exact Rational Concave-Log
//!   Credal Kelly Hypograph LP, counterfactual shadow prices, anti-Martingale transfers, and funded
//!   Value-of-Information (`VoI_C(Z)`).

pub mod bracket;
pub mod credal;
pub mod execution;
pub mod growth;
pub mod invariant;
pub mod portfolio;
pub mod policy_growth;
pub mod policy_map;
mod policy_search;
pub mod qmath;
pub mod replication;
pub mod scan;
pub mod semantic;
pub mod simplex;
pub mod sparse_portfolio;

pub use bracket::{
    certify_dated_calendar_arb, check_tier1_bracket_verdict, evaluate_fee_expr,
    model_free_put_strip_es_bound, run_cegis_bracket, solve_tier1_bracket,
    verify_fills_fee_schedules, verify_fills_grid, verify_tier1_bracket, BookLevel, Budget,
    CanonicalLegFill, CegisOutcome, DatedCalendarWitness, DualWorldMixture, FeeInput,
    InstrumentBook, ModelFreeEsBound, OrderFeeEnv, PrimalFillPlan, PutStripQuote, Tier1Bracket,
};
pub use credal::{
    censoring_brier_bracket, evaluate_inventory_next_actions, evalue_alarm_bound,
    exact_bss_stopping_upper_bound, grow_floored_step, propose_credal_transport, shrunk_lr_evalue,
    universal_causal_mixture_wealth, CredalTransportRequest, DiscreteLaw, FundedTicketLedger,
    InventoryNextAction, OwnedLotContext, RankedInventoryAction, Tier2CredalCertificate,
};
pub use execution::{
    adaptive_recourse_value, build_and_verify_funding_witness, directional_ladder_margin,
    joint_cash_inventory_min_pnl, mutually_exclusive_short_margin, optimal_fragility_order,
    plan_originating_event_capacity, plan_self_financing_tranches, verify_clearing_margin,
    verify_disjoint_rfq_exit_partition, verify_funding_witness, verify_partial_fill_exposure,
    verify_phase2_prefix_release, verify_sequential_prefix_exposure, AsyncLegFundingSpec,
    EscrowStatus, EscrowTransfer, FundingSpec, FundingWitness, OriginatingEventCapacityPlan,
    OriginatingEventSpec, PendingOrderInterval, PoolBalance, PoolKey, SequentialLegSpec,
    TreasuryState,
};
pub use growth::{
    allocate_across_pools, clears_davis_norman_transfer_wedge, counterfactual_pool_shadow_price,
    marshall_olkin_renewal_rate, propose_desk_work_voi, propose_treasury_transfer,
    rank_candidates_by_growth_rate, solve_credal_kelly_log_growth_lp,
    solve_dinkelbach_optimal_quote_set, solve_semi_markov_log_growth,
    solve_unified_fill_collateral_lp, CandidateMove, CollateralFillLevel, CommonShockSpec,
    CredalKellyAllocation, DeskWorkVoiRequest, DinkelbachQuoteSet, MultiPoolAllocation,
    ProposalTier, RenewalOpportunity, SemiMarkovAction, SemiMarkovGrowthSolution,
    TreasuryTransferRequest, UnifiedFillCollateralSolution,
};
pub use qmath::{
    mag_isqrt_ceil, mag_isqrt_floor, pos_mag_ten, pos_mag_two, q_floor_on_grid, q_from_i64,
    q_from_u64, q_ln_bracket, q_outward_pinsker_tv, q_pow_u64, q_ratio_i64, q_ratio_u64,
    q_to_ratio_string, ProposerError,
};
pub use replication::{
    call_vertical_payoff, compile_knot_worlds, evaluate_pbox_short_basket,
    evaluate_separator_lower_bound, min_sum_ve, online_dual_mirror_descent_step,
    optimize_separator_messages, order_polytope_handelman_bound,
    propose_piecewise_replication_bracket, put_vertical_payoff, solve_joint_dealership_packing_lp,
    solve_topk_cvar_subbasket, AffinePiece, DealershipClaimSpec, DealershipPackingSolution,
    DealershipParentSpec, FactorClique, FactorGraph, FocalCapElement, KnotSide,
    PBoxShortBasketValuation, PiecewiseAffinePayoff, PiecewiseQuotient, SeparatorMessage,
    TopKCvarSubBasketSolution,
};
pub use scan::{propose, stated_worlds, Proposal, Stated};
pub use semantic::{
    compile_semantic_factor_graph, compile_semantic_scope, enumerate_admissible_worlds,
    evaluate_semantic_scope, linear_payoff_clique_costs, propose_semantic_reading_voi,
    world_satisfies_constraint, CompiledSemanticScope, ConstraintAuthority, SemanticClause,
    SemanticConstraint, SemanticReadingVoiRequest, SemanticScopeValuation, ThreeWayReading,
};
pub use simplex::{
    invert_matrix, solve_standard_form, try_reuse_basis, verify_lp_solution, CertifiedBasis,
    LpSolution, StandardFormLp,
};
