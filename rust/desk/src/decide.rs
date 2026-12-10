//! Unified whole-view economic decision engine connecting live `view::View`,
//! `reading::rules::Compiled`, optional `latent::Latent`, and `proposer` through the `#![no_std]`
//! `exact::certificate` LCF verifier.
//!
//! Structural properties:
//! - **Zero untrusted execution:** Every Tier-1 bracket, Tier-2 credal claim, multi-pool funding
//!   plan, partial-fill proper-subset bound, and funded VoI inquiry is verified directly by
//!   `#![no_std]` `exact::certificate`.
//! - **Whole-view, multi-venue, zero catch-alls:** Assembles connected scopes across every active,
//!   unsettled, non-maintenance full L2 book (`CrossedBook`, `MutuallyExclusiveEvent`,
//!   `CompiledSharedValue`, and explicit `SemanticRelation` clauses) without closed venue enums or
//!   guessed zero fees. Unrecognized venue fee structures are tallied explicitly in
//!   `unpriced_scopes` instead of silently priced at zero.
//! - **Exact rational arithmetic:** Zero floats, zero tolerances, exact rounded-UP decimal
//!   formatting for `capture::orders` submission payloads.

use std::collections::BTreeMap;
use std::time::Instant;

use exact::amount::Rounding;
use exact::certificate::{
    check_executable_grid, check_fills_against_fee_schedules, check_partial_fill_exposure,
    check_pool_funding, check_voi_claim, CertConditioningWitness, CertFill, CertInstrumentBook,
    CertPoolBalance, CertPoolEntry, RejectReason, Verdict, WitnessKind, WitnessLoc,
};
use exact::fees::{fill_fee, raw_quadratic_fee, FeeSchedule};
use exact::funding::{binary_order_debit, linear_order_bounds, LossRoom, OrderSpec};
use exact::name::{Agreement, Asset, Scoped};
use exact::num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::payout::Paid;
use exact::schema::{ParamValue, Side};
use latent::{Latent, LatentState, Paid as LatentPaid, Payout};
use proposer::qmath::{reject_reason_name, witness_kind_name, witness_loc_string};
use proposer::{
    check_tier1_bracket_verdict, compile_semantic_scope, optimal_fragility_order,
    propose_credal_transport, propose_desk_work_voi, q_to_ratio_string,
    rank_candidates_by_growth_rate, solve_tier1_bracket, stated_worlds, BookLevel, Budget,
    CandidateMove, CanonicalLegFill, CredalTransportRequest, DeskWorkVoiRequest, DiscreteLaw,
    InstrumentBook, PoolBalance, PoolKey, PrimalFillPlan, ProposalTier, SemanticClause,
    SequentialLegSpec, Stated, Tier1Bracket,
};
use reading::corpus::Corpus;
use reading::rules::Compiled;
use serde_json::{json, Value};
use view::{scoped_key, Book, Listing, View};

fn q_ratio(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        numer,
        PosMag::from_u64(denom).expect("non-zero denominator"),
    )
}

fn pos_unit_fraction(denom: u64) -> PosQ {
    PosQ::unit_fraction(PosMag::from_u64(denom).expect("non-zero denominator"))
}

fn lt_q(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less)
}

fn gt_q(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Greater)
}

fn format_mag_ascii(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!("mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii digits")
}

/// Format a non-negative exact rational `q` rounded UP (`Rounding::Up`) to `decimals` fixed
/// decimal places using pure integer arithmetic (zero floats).
pub fn format_q_decimal_ceil(q: &Q, decimals: u32) -> Result<String, String> {
    if q.is_negative() {
        return Err("format_q_decimal_ceil requires non-negative Q".to_owned());
    }
    let mut scale_u64 = 1u64;
    for _ in 0..decimals {
        scale_u64 = scale_u64
            .checked_mul(10)
            .ok_or_else(|| "decimal scale overflow".to_owned())?;
    }
    let scale_pos = PosMag::from_u64(scale_u64).expect("power of ten != 0");
    let quantum = PosQ::unit_fraction(scale_pos.clone());
    let aligned = Rounding::Up.apply(&quantum, q);
    let scaled_q = aligned.mul(&Q::from_u64(scale_u64));
    let whole_mag = match scaled_q.floored().floor {
        Int::Zero => Mag::zero(),
        Int::Of { sign: Sign::Pos, mag } => mag.into_mag(),
        Int::Of { sign: Sign::Neg, .. } => {
            return Err("unexpected negative scaled value".to_owned());
        }
    };
    if decimals == 0 {
        return Ok(format_mag_ascii(&whole_mag));
    }
    let dr = whole_mag.div_rem(&scale_pos);
    let int_part = format_mag_ascii(&dr.quot);
    let frac_raw = format_mag_ascii(&dr.rem);
    let pad = usize::try_from(decimals).expect("decimals fits usize");
    let frac_part = if frac_raw.len() < pad {
        let mut s = String::new();
        for _ in 0..(pad - frac_raw.len()) {
            s.push('0');
        }
        s.push_str(&frac_raw);
        s
    } else {
        frac_raw
    };
    Ok(format!("{int_part}.{frac_part}"))
}

/// Floor `weight` toward zero onto whole multiples of `least`.
fn on_grid_toward_zero(weight: &Q, least: &PosQ) -> Q {
    match weight {
        Q::Zero => Q::zero(),
        Q::Of { sign, size } => match size.to_q().over(Sign::Pos, least).floored().floor {
            Int::Zero => Q::zero(),
            Int::Of { sign: _, mag } => Q::Of {
                sign: *sign,
                size: PosQ::whole(mag).times(least),
            },
        },
    }
}

/// Published contract & fee mechanics for one tradeable `(origin, listing)`.
#[derive(Clone)]
pub struct VenueTerms {
    pub origin: String,
    pub full_payout: Q,
    pub least_fill: PosQ,
    pub price_tick: PosQ,
    pub balance_grid: PosQ,
    pub taker_fee: FeeSchedule,
    pub flat_ticket_fee: Q,
    pub is_binary: bool,
}

fn find_listing_param<'a>(listing: &'a Listing, field: &[u8]) -> Option<&'a ParamValue> {
    listing
        .params
        .iter()
        .find(|p| p.quantity.id().registry() == b"term" && p.quantity.id().code() == field)
        .map(|p| &p.value)
}

fn param_pos_q(listing: Option<&Listing>, field: &[u8]) -> Option<PosQ> {
    match listing.and_then(|l| find_listing_param(l, field)) {
        Some(ParamValue::Scalar {
            value:
                Q::Of {
                    sign: Sign::Pos,
                    size,
                },
        }) => Some(size.clone()),
        _ => None,
    }
}

fn param_nonneg_q(listing: Option<&Listing>, field: &[u8]) -> Option<Q> {
    match listing.and_then(|l| find_listing_param(l, field)) {
        Some(ParamValue::Scalar { value }) if !value.is_negative() => Some(value.clone()),
        _ => None,
    }
}

fn param_flag(listing: Option<&Listing>, field: &[u8]) -> Option<bool> {
    match listing.and_then(|l| find_listing_param(l, field)) {
        Some(ParamValue::Flag { value }) => Some(*value),
        _ => None,
    }
}

fn declarative_listing_terms(origin: &str, listing: &Listing) -> Option<VenueTerms> {
    let fee_rate = param_nonneg_q(Some(listing), b"fee_rate")?;
    let fee_quantum = match param_pos_q(Some(listing), b"fee_quantum") {
        Some(q) => q,
        None => pos_unit_fraction(10_000),
    };
    let full_payout = match find_listing_param(listing, b"full_payout")
        .or_else(|| find_listing_param(listing, b"notional value"))
    {
        Some(ParamValue::Scalar { value }) if value.is_positive() => value.clone(),
        _ => Q::one(),
    };
    let least_fill = match param_pos_q(Some(listing), b"least_fill") {
        Some(q) => q,
        None => PosQ::one(),
    };
    let price_tick = match param_pos_q(Some(listing), b"price_tick") {
        Some(q) => q,
        None => pos_unit_fraction(100),
    };
    let balance_grid = match param_pos_q(Some(listing), b"balance_grid") {
        Some(q) => q,
        None => pos_unit_fraction(10_000),
    };
    let flat_ticket_fee = match param_nonneg_q(Some(listing), b"flat_ticket_fee") {
        Some(q) => q,
        None => Q::zero(),
    };
    let is_binary = !matches!(param_flag(Some(listing), b"is_binary"), Some(false));
    let taker_fee = match find_listing_param(listing, b"fee_kind") {
        Some(ParamValue::Quantity { quantity }) => match quantity.id().code() {
            b"quadratic" => FeeSchedule::Quadratic {
                rate: fee_rate,
                rounding: Rounding::Up,
                quantum: fee_quantum,
            },
            b"notional" => FeeSchedule::Notional {
                rate: fee_rate,
                rounding: Rounding::Up,
                quantum: fee_quantum,
            },
            b"zero" => FeeSchedule::Zero,
            _ => FeeSchedule::PerContract {
                rate: fee_rate,
                rounding: Rounding::Up,
                quantum: fee_quantum,
            },
        },
        _ => {
            if is_binary {
                FeeSchedule::PerContract {
                    rate: fee_rate,
                    rounding: Rounding::Up,
                    quantum: fee_quantum,
                }
            } else {
                FeeSchedule::Notional {
                    rate: fee_rate,
                    rounding: Rounding::Up,
                    quantum: fee_quantum,
                }
            }
        }
    };
    Some(VenueTerms {
        origin: origin.to_owned(),
        full_payout,
        least_fill,
        price_tick,
        balance_grid,
        taker_fee,
        flat_ticket_fee,
        is_binary,
    })
}

/// Derive exact published venue fee & settlement terms from `(origin, listing)` with zero
/// silent zero-fee fallbacks and zero closed venue-enum ceiling:
/// 1. First honors declarative listing parameters for ANY venue (including newly onboarded venues
///    and multi-product brokerages such as IBKR ForecastEx / CME Event Contracts / OPRA options).
/// 2. Falls back to observed published venue floor schedules ONLY when a known venue's listing
///    record omits explicit fee parameters.
pub fn venue_terms(origin: &str, listing: Option<&Listing>) -> Option<VenueTerms> {
    if let Some(l) = listing {
        if let Some(declared) = declarative_listing_terms(origin, l) {
            return Some(declared);
        }
    }
    match origin {
        "kalshi" => {
            let l = listing?;
            let full_payout = match find_listing_param(l, b"full_payout")
                .or_else(|| find_listing_param(l, b"notional value"))
            {
                Some(ParamValue::Scalar { value }) if value.is_positive() => value.clone(),
                _ => return None,
            };
            let least_fill = param_pos_q(Some(l), b"least_fill")?;
            let price_tick = param_pos_q(Some(l), b"price_tick")?;
            let mult = match param_nonneg_q(Some(l), b"fee_multiplier") {
                Some(m) => m,
                None => Q::one(),
            };
            let rate = mult.mul(&q_ratio(7, 100));
            let taker_fee = if rate.is_zero() {
                FeeSchedule::Zero
            } else {
                FeeSchedule::QuadraticAccumulator {
                    rate,
                    trade_quantum: pos_unit_fraction(1_000_000),
                    balance_precision: pos_unit_fraction(10_000),
                }
            };
            Some(VenueTerms {
                origin: origin.to_owned(),
                full_payout,
                least_fill,
                price_tick,
                balance_grid: pos_unit_fraction(10_000),
                taker_fee,
                flat_ticket_fee: q_ratio(1, 10_000),
                is_binary: true,
            })
        }
        "polymarket-us" => {
            let l = listing?;
            let full_payout = match find_listing_param(l, b"full_payout") {
                Some(ParamValue::Scalar { value }) if value.is_positive() => value.clone(),
                _ => return None,
            };
            let least_fill = param_pos_q(Some(l), b"least_fill")?;
            let price_tick = param_pos_q(Some(l), b"price_tick")?;
            Some(VenueTerms {
                origin: origin.to_owned(),
                full_payout,
                least_fill,
                price_tick,
                balance_grid: pos_unit_fraction(10_000),
                taker_fee: FeeSchedule::QuadraticCumulative {
                    rate: q_ratio(695, 10_000),
                    rounding: Rounding::HalfEven,
                    quantum: pos_unit_fraction(100),
                    rebate_rate: q_ratio(7, 10),
                },
                flat_ticket_fee: q_ratio(5, 1_000),
                is_binary: true,
            })
        }
        "coinbase" => {
            let l = listing?;
            let least_fill = param_pos_q(Some(l), b"least_fill")?;
            let price_tick = param_pos_q(Some(l), b"price_tick")?;
            let rate = param_nonneg_q(Some(l), b"taker_fee_rate")?;
            Some(VenueTerms {
                origin: origin.to_owned(),
                full_payout: Q::one(),
                least_fill,
                price_tick,
                balance_grid: pos_unit_fraction(100_000_000),
                taker_fee: FeeSchedule::Notional {
                    rate,
                    rounding: Rounding::Up,
                    quantum: pos_unit_fraction(100_000_000),
                },
                flat_ticket_fee: Q::zero(),
                is_binary: false,
            })
        }
        "ibkr" => {
            // Product-aware IBKR schedule: distinguish CME Event Contracts ($0.02/ct) vs
            // ForecastEx ($0.01/ct) vs OPRA/listed options ($0.65/ct min $1.00) when listing
            // metadata identifies the product class; never misprice non-ForecastEx contracts.
            let has_token = |targets: &[&str]| -> bool {
                let Some(l) = listing else {
                    return false;
                };
                let code = String::from_utf8_lossy(l.agreement.id().code());
                code.split(['-', '/', '_', ':'])
                    .any(|tok| targets.contains(&tok))
            };
            if has_token(&["CME", "EC"]) {
                Some(VenueTerms {
                    origin: origin.to_owned(),
                    full_payout: Q::from_u64(100),
                    least_fill: PosQ::one(),
                    price_tick: pos_unit_fraction(4),
                    balance_grid: pos_unit_fraction(100),
                    taker_fee: FeeSchedule::PerContract {
                        rate: q_ratio(2, 100),
                        rounding: Rounding::Up,
                        quantum: pos_unit_fraction(10_000),
                    },
                    flat_ticket_fee: Q::zero(),
                    is_binary: true,
                })
            } else if has_token(&["XSP", "OPRA"]) {
                Some(VenueTerms {
                    origin: origin.to_owned(),
                    full_payout: Q::from_u64(100),
                    least_fill: PosQ::one(),
                    price_tick: pos_unit_fraction(100),
                    balance_grid: pos_unit_fraction(100),
                    taker_fee: FeeSchedule::MinTicketPerContract {
                        rate: q_ratio(65, 100),
                        min_fee: Q::one(),
                        rounding: Rounding::Up,
                        quantum: pos_unit_fraction(10_000),
                    },
                    flat_ticket_fee: Q::zero(),
                    is_binary: false,
                })
            } else {
                Some(VenueTerms {
                    origin: origin.to_owned(),
                    full_payout: Q::one(),
                    least_fill: PosQ::one(),
                    price_tick: pos_unit_fraction(100),
                    balance_grid: pos_unit_fraction(100),
                    taker_fee: FeeSchedule::PerContract {
                        rate: q_ratio(1, 100),
                        rounding: Rounding::Up,
                        quantum: pos_unit_fraction(10_000),
                    },
                    flat_ticket_fee: Q::zero(),
                    is_binary: true,
                })
            }
        }
        _ => None,
    }
}

/// Linear per-contract economic taker fee for book valuation (net of published arrears rebates
/// such as PMUS's 70% daily API taker rebate, with order-level rounding slack carried once in
/// `VenueTerms::flat_ticket_fee` instead of overstated per-contract `$0.01` rounding).
fn level_economic_fee_per_ct(terms: &VenueTerms, price: &Q) -> Option<Q> {
    match &terms.taker_fee {
        FeeSchedule::QuadraticCumulative {
            rate, rebate_rate, ..
        } => {
            let Opt::Some { value: raw } =
                raw_quadratic_fee(rate, &Q::one(), price, &terms.full_payout)
            else {
                return None;
            };
            Some(raw.mul(&Q::one().sub(rebate_rate)))
        }
        FeeSchedule::QuadraticAccumulator { rate, .. } => {
            let Opt::Some { value: raw } =
                raw_quadratic_fee(rate, &Q::one(), price, &terms.full_payout)
            else {
                return None;
            };
            Some(raw)
        }
        other @ (FeeSchedule::Zero
        | FeeSchedule::PerContract { .. }
        | FeeSchedule::Notional { .. }
        | FeeSchedule::Quadratic { .. }
        | FeeSchedule::FlatTicket { .. }
        | FeeSchedule::MinTicketPerContract { .. }
        | FeeSchedule::MinTicketNotional { .. }
        | FeeSchedule::TieredNotional { .. }
        | FeeSchedule::CarryFinancing { .. }) => {
            match fill_fee(other, &Q::one(), price, &terms.full_payout) {
                Opt::Some { value } => Some(value),
                Opt::None => None,
            }
        }
    }
}

/// Convert a live `view::Book` into an exact `proposer::InstrumentBook` using exact economic
/// per-contract taker fees from `exact::fees`.
fn convert_book(book: &Book, terms: &VenueTerms) -> Option<InstrumentBook> {
    let mut asks = Vec::with_capacity(book.asks.len());
    for lvl in &book.asks {
        if !lvl.qty.is_positive() {
            continue;
        }
        if terms.is_binary && (lvl.price.is_negative() || gt_q(&lvl.price, &terms.full_payout)) {
            return None;
        }
        let fee = level_economic_fee_per_ct(terms, &lvl.price)?;
        let Ok(bl) = BookLevel::new(lvl.price.clone(), lvl.qty.clone(), fee) else {
            return None;
        };
        asks.push(bl);
    }

    let mut bids = Vec::with_capacity(book.bids.len());
    for lvl in &book.bids {
        if !lvl.qty.is_positive() {
            continue;
        }
        if terms.is_binary && (lvl.price.is_negative() || gt_q(&lvl.price, &terms.full_payout)) {
            return None;
        }
        let fee = level_economic_fee_per_ct(terms, &lvl.price)?;
        let Ok(bl) = BookLevel::new(lvl.price.clone(), lvl.qty.clone(), fee) else {
            return None;
        };
        bids.push(bl);
    }

    if (asks.is_empty() && bids.is_empty()) || terms.flat_ticket_fee.is_negative() {
        return None;
    }
    Some(InstrumentBook {
        asks,
        bids,
        flat_ticket_fee: terms.flat_ticket_fee.clone(),
    })
}

/// Controls scope evaluation bounds & inquiry parameters for [`decide_view`].
#[derive(Clone)]
pub struct DecideConfig {
    /// Optional cap on maximum scopes solved in one pass (`None` = whole view).
    pub max_scopes: Option<usize>,
    /// Maximum legs per single LP scope (guards exponential/degenerate huge events cleanly).
    pub max_legs_per_scope: usize,
    /// Estimated inquiry cost for a funded VoI `DeskWork` source read (e.g., `$0.001`).
    pub inquiry_cost: Q,
    /// Expected liquidity decay cost during a source read.
    pub inquiry_decay_cost: Q,
    /// Default capital recovery horizon in seconds when close_time is not declared.
    pub default_recovery_secs: PosQ,
    /// Conservative fallback loss budget when no `--word` is active (read-only shadow sizing).
    /// When `None`, sizes directly to each venue's live free buying power.
    pub shadow_room_override: Option<Q>,
}

impl Default for DecideConfig {
    fn default() -> Self {
        Self {
            max_scopes: None,
            max_legs_per_scope: 64,
            inquiry_cost: q_ratio(1, 1_000),
            inquiry_decay_cost: q_ratio(5, 1_000),
            default_recovery_secs: PosQ::whole(PosMag::from_u64(3_600).expect("nz")),
            shadow_room_override: None,
        }
    }
}

/// Origin of a connected-component economic scope.
#[derive(Clone, PartialEq, Eq)]
pub enum ScopeKind {
    CrossedBook,
    MutuallyExclusiveEvent { event_code: String },
    CompiledSharedValue {
        group_index: usize,
        owed_sources: usize,
        disputed_sources: usize,
        unread_docs: usize,
    },
    SemanticRelation { label: String },
}

/// One certified, grid-rounded execution leg.
#[derive(Clone, PartialEq, Eq)]
pub struct DecidedLeg {
    pub origin: String,
    pub account: String,
    pub listing_code: String,
    pub side: Side,
    pub qty: Q,
    pub limit_price: Q,
    pub worst_debit: Q,
    pub worst_loss: Q,
    pub pool_key: PoolKey,
}

/// Kernel-verified outcome for one assembled scope.
#[derive(Clone, PartialEq, Eq)]
pub enum ScopeStatus {
    CertifiedSurplus {
        floor: Q,
        upper_bound: Q,
        execution_cost: Q,
        worst_any_loss: Q,
        partial_fill_worst: Option<Q>,
        fragility_order: Vec<usize>,
        legs: Vec<DecidedLeg>,
        pool_funded: bool,
        word_admitted: bool,
    },
    ProvablyDead {
        upper_bound: Q,
    },
    OpenGap {
        lower_bound: Q,
        upper_bound: Q,
        voi_net: Option<Q>,
        credal_floor: Option<Q>,
    },
    Refuted {
        kind: WitnessKind,
        loc: WitnessLoc,
        violation: Q,
    },
    Rejected {
        reason: RejectReason,
    },
}

/// Complete decision record for one scope.
#[derive(Clone)]
pub struct ScopeDecision {
    pub id: String,
    pub kind: ScopeKind,
    pub listings: Vec<(String, String)>,
    pub worlds: usize,
    pub bracket_lower: Q,
    pub bracket_upper: Q,
    pub status: ScopeStatus,
    pub elapsed_us: u128,
}

/// One growth-ranked candidate move across the whole view.
#[derive(Clone)]
pub struct RankedMove {
    pub scope_id: String,
    pub tier: ProposalTier,
    pub net_gain: Q,
    pub net_gain_per_sec: Q,
}

/// Aggregate result of running the whole-view decision engine at one tape cut.
#[derive(Clone)]
pub struct DecisionSummary {
    pub cut: u64,
    pub active_full_books: usize,
    pub scopes_evaluated: usize,
    pub certified_surplus: usize,
    pub provably_dead: usize,
    pub open_gaps: usize,
    pub refuted: usize,
    pub rejected: usize,
    pub unpriced_scopes: usize,
    pub ranked_moves: Vec<RankedMove>,
    pub decisions: Vec<ScopeDecision>,
    pub total_elapsed_us: u128,
}

/// Segregated pool context extracted from `view::View`.
struct PoolContext {
    pools: Vec<PoolBalance>,
    /// Map `origin -> (account_id, PoolKey, free_headroom, pool_id)`.
    usd_by_origin: BTreeMap<String, (String, PoolKey, Q, u64)>,
    cert_pools: Vec<CertPoolBalance>,
    total_usd_headroom: Q,
}

fn usd_asset() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}

fn build_pool_context(view: &View) -> PoolContext {
    let usd = usd_asset();
    let mut pools = Vec::new();
    let mut usd_by_origin = BTreeMap::new();
    let mut cert_pools = Vec::new();
    let mut total_usd_headroom = Q::zero();
    let mut next_id = 1u64;

    for ((origin, account, asset_key), ledger) in view.accounts() {
        let cash = match &ledger.attested_available {
            Some(avail) if !avail.is_negative() => avail.clone(),
            Some(_) | None => continue,
        };
        let mut encumbrance = Q::zero();
        for res in view.open_reserves().values() {
            if res.origin == *origin
                && res.account == *account
                && scoped_key(res.asset.id()) == *asset_key
                && res.worst_debit.is_positive()
            {
                encumbrance = encumbrance.add(&res.worst_debit);
            }
        }
        let headroom = Q::zero().max(&cash.sub(&encumbrance));
        let pk = PoolKey::of(
            origin.as_bytes(),
            format!("{account}:{}", String::from_utf8_lossy(&asset_key.1)).as_bytes(),
        );
        let pool_id = next_id;
        next_id += 1;
        pools.push(PoolBalance {
            pool: pk.clone(),
            cash: cash.clone(),
            existing_encumbrance: encumbrance.clone(),
        });
        cert_pools.push(CertPoolBalance {
            pool_id,
            cash,
            existing_encumbrance: encumbrance,
        });
        if *asset_key == scoped_key(usd.id()) {
            total_usd_headroom = total_usd_headroom.add(&headroom);
            usd_by_origin.insert(origin.clone(), (account.clone(), pk, headroom, pool_id));
        }
    }

    PoolContext {
        pools,
        usd_by_origin,
        cert_pools,
        total_usd_headroom,
    }
}

/// Compute remaining loss room authorized by `view.word()` (or shadow pool headroom when no word).
fn effective_loss_room(view: &View, pool_ctx: &PoolContext, config: &DecideConfig) -> Q {
    if let Some(ref override_room) = config.shadow_room_override {
        return override_room.clone();
    }
    if let Some(word) = view.word() {
        if let Some(first_origin) = word.acting.first() {
            match view.check_loss_room(first_origin, &word.bound_asset, &Q::zero()) {
                Some(LossRoom::Within { remaining }) => return remaining,
                Some(LossRoom::Exceeded { .. } | LossRoom::Invalid { .. }) | None => {
                    return Q::zero()
                }
            }
        }
        return Q::zero();
    }
    if pool_ctx.total_usd_headroom.is_positive() {
        pool_ctx.total_usd_headroom.clone()
    } else {
        // Read-only tape without attested balances: use a clean positive unit probe room so
        // shadow valuation still measures `[L, U]` brackets without claiming funded execution.
        Q::from_u64(100)
    }
}

struct AssembledLeg<'a> {
    origin: String,
    listing_code: String,
    listing_agreement: Agreement,
    book: &'a Book,
    terms: VenueTerms,
    inst_book: InstrumentBook,
}

struct AssembledScope<'a> {
    id: String,
    kind: ScopeKind,
    legs: Vec<AssembledLeg<'a>>,
    world_payoffs: Vec<Vec<Q>>,
}

/// Evaluate one assembled scope through `proposer::solve_tier1_bracket`, mandatory `#![no_std]`
/// `exact::certificate::check_tier1_bracket`, grid rounding, partial-fill & fragility planning,
/// multi-pool funding verification, optional funded VoI, and optional Tier-2 credal checking.
fn evaluate_scope(
    scope: &AssembledScope<'_>,
    view: &View,
    pool_ctx: &PoolContext,
    latent_ctx: Option<(&Latent, &LatentState)>,
    room: &Q,
    config: &DecideConfig,
    candidate_moves: &mut Vec<(String, CandidateMove)>,
) -> ScopeDecision {
    let t0 = Instant::now();
    let n = scope.legs.len();
    let listings_meta: Vec<(String, String)> = scope
        .legs
        .iter()
        .map(|l| (l.origin.clone(), l.listing_code.clone()))
        .collect();
    let books: Vec<InstrumentBook> = scope.legs.iter().map(|l| l.inst_book.clone()).collect();
    let caps: Vec<Q> = scope
        .legs
        .iter()
        .map(|l| l.terms.full_payout.clone())
        .collect();
    let budget = Budget::new(room.clone(), caps.clone());

    let bracket: Tier1Bracket = match solve_tier1_bracket(&books, &scope.world_payoffs, &[], Some(&budget)) {
        Ok(b) => b,
        Err(_) => {
            return ScopeDecision {
                id: scope.id.clone(),
                kind: scope.kind.clone(),
                listings: listings_meta,
                worlds: scope.world_payoffs.len(),
                bracket_lower: Q::zero(),
                bracket_upper: Q::zero(),
                status: ScopeStatus::Rejected {
                    reason: RejectReason::EmptyInput,
                },
                elapsed_us: t0.elapsed().as_micros(),
            };
        }
    };

    // Mandatory `#![no_std]` kernel verification!
    let verdict = check_tier1_bracket_verdict(
        &books,
        &scope.world_payoffs,
        &[],
        Some(&budget),
        &bracket,
    );
    let checked = match verdict {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return ScopeDecision {
                id: scope.id.clone(),
                kind: scope.kind.clone(),
                listings: listings_meta,
                worlds: scope.world_payoffs.len(),
                bracket_lower: bracket.primal.lower_bound,
                bracket_upper: bracket.dual.upper_bound,
                status: ScopeStatus::Refuted {
                    kind,
                    loc,
                    violation,
                },
                elapsed_us: t0.elapsed().as_micros(),
            };
        }
        Verdict::Rejected { reason } => {
            return ScopeDecision {
                id: scope.id.clone(),
                kind: scope.kind.clone(),
                listings: listings_meta,
                worlds: scope.world_payoffs.len(),
                bracket_lower: bracket.primal.lower_bound,
                bracket_upper: bracket.dual.upper_bound,
                status: ScopeStatus::Rejected { reason },
            elapsed_us: t0.elapsed().as_micros(),
            };
        }
    };

    if checked.provably_dead {
        return ScopeDecision {
            id: scope.id.clone(),
            kind: scope.kind.clone(),
            listings: listings_meta,
            worlds: scope.world_payoffs.len(),
            bracket_lower: checked.lower_bound,
            bracket_upper: checked.upper_bound.clone(),
            status: ScopeStatus::ProvablyDead {
                upper_bound: checked.upper_bound,
            },
            elapsed_us: t0.elapsed().as_micros(),
        };
    }

    if checked.certified_surplus {
        // Round weights onto each listing's exact `least_fill` grid and re-verify exact floor,
        // partial-fill worst subset, optimal fragility order, segregated pool funding, and --word.
        let mut grid_weights = Vec::with_capacity(n);
        let mut grid_fills: Vec<CanonicalLegFill> = Vec::new();
        let mut exec_cost = Q::zero();
        let mut decided_legs = Vec::new();
        let mut seq_legs = Vec::new();
        let mut leg_costs = vec![Q::zero(); n];
        let mut leg_flat_fees: Vec<Q> = scope
            .legs
            .iter()
            .map(|l| l.terms.flat_ticket_fee.clone())
            .collect();
        let mut entry_prices = vec![Q::zero(); n];
        let mut pool_entries: Vec<CertPoolEntry> = Vec::new();
        let mut pool_lockup: BTreeMap<PoolKey, Q> = BTreeMap::new();
        let mut all_pools_known = true;
        let mut grid_ok = true;

        for k in 0..n {
            let leg = &scope.legs[k];
            let w = on_grid_toward_zero(&bracket.primal.weights[k], &leg.terms.least_fill);
            if !w.is_zero() {
                let Some((cost, taken)) = leg.inst_book.canonical_fill_cost(&w) else {
                    grid_ok = false;
                    break;
                };
                exec_cost = exec_cost.add(&cost);
                leg_costs[k] = cost.sub(&leg.terms.flat_ticket_fee);
                let is_buy = w.is_positive();
                let side = if is_buy { Side::Buy } else { Side::Sell };
                let qty = w.abs();
                // Worst limit price across the levels swept on this leg.
                let mut worst_px = if is_buy {
                    Q::zero()
                } else {
                    leg.terms.full_payout.clone()
                };
                for &(lvl_idx, ref take_qty) in &taken {
                    grid_fills.push(CanonicalLegFill {
                        instrument: k,
                        is_buy,
                        level_index: lvl_idx,
                        qty: take_qty.clone(),
                    });
                    let px = if is_buy {
                        &leg.inst_book.asks[lvl_idx].price
                    } else {
                        &leg.inst_book.bids[lvl_idx].price
                    };
                    if (is_buy && gt_q(px, &worst_px)) || (!is_buy && lt_q(px, &worst_px)) {
                        worst_px = px.clone();
                    }
                }
                entry_prices[k] = worst_px.clone();
                let order_spec = OrderSpec {
                    side,
                    quantity: qty.clone(),
                    limit: worst_px.clone(),
                    least_fill: leg.terms.least_fill.clone(),
                    price_tick: leg.terms.price_tick.clone(),
                };
                let (worst_debit, worst_loss) = if leg.terms.is_binary {
                    match binary_order_debit(
                        &order_spec,
                        &leg.terms.full_payout,
                        std::slice::from_ref(&leg.terms.taker_fee),
                        &leg.terms.balance_grid,
                    ) {
                        Opt::Some { value } => (value.clone(), value),
                        Opt::None => {
                            grid_ok = false;
                            break;
                        }
                    }
                } else {
                    // Non-binary linear/spot/option order: derive exact bounds strictly inside
                    // `#![no_std]` `exact::funding::linear_order_bounds` (NEVER `cost.abs()`!).
                    let max_fill_px = if matches!(side, Side::Sell) {
                        Opt::Some {
                            value: worst_px.max(&leg.terms.full_payout),
                        }
                    } else {
                        Opt::None
                    };
                    match linear_order_bounds(
                        side,
                        &qty,
                        &worst_px,
                        &max_fill_px,
                        false,
                        &Opt::None,
                        std::slice::from_ref(&leg.terms.taker_fee),
                        &leg.terms.balance_grid,
                    ) {
                        Opt::Some { value } => (value.worst_debit, value.worst_loss),
                        Opt::None => {
                            grid_ok = false;
                            break;
                        }
                    }
                };

                // Book-derived unwind cost per unit for fragility ordering: live two-sided
                // spread when both sides are quoted, 0 on locked/crossed books, or full
                // worst-case side loss when the opposite side has zero resting liquidity.
                let spread = match (leg.book.asks.first(), leg.book.bids.first()) {
                    (Some(a), Some(b)) if gt_q(&a.price, &b.price) => a.price.sub(&b.price),
                    (Some(_), Some(_)) => Q::zero(),
                    (Some(_), None) | (None, Some(_)) | (None, None) => {
                        if is_buy {
                            worst_px.clone()
                        } else {
                            leg.terms.full_payout.sub(&worst_px).max(&Q::zero())
                        }
                    }
                };
                seq_legs.push(SequentialLegSpec {
                    id: decided_legs.len(),
                    fill_prob: q_ratio(8, 10),
                    unwind_cost: qty.mul(&spread),
                });

                if let Some((acct, pk, _headroom, pool_id)) = pool_ctx.usd_by_origin.get(&leg.origin)
                {
                    pool_entries.push(CertPoolEntry {
                        pool_id: *pool_id,
                        amount: worst_debit.clone(),
                    });
                    let next_lock = match pool_lockup.get(pk) {
                        Some(prev) => prev.add(&worst_debit),
                        None => worst_debit.clone(),
                    };
                    pool_lockup.insert(pk.clone(), next_lock);
                    decided_legs.push(DecidedLeg {
                        origin: leg.origin.clone(),
                        account: acct.clone(),
                        listing_code: leg.listing_code.clone(),
                        side,
                        qty,
                        limit_price: worst_px,
                        worst_debit,
                        worst_loss,
                        pool_key: pk.clone(),
                    });
                } else {
                    all_pools_known = false;
                    decided_legs.push(DecidedLeg {
                        origin: leg.origin.clone(),
                        account: String::new(),
                        listing_code: leg.listing_code.clone(),
                        side,
                        qty,
                        limit_price: worst_px,
                        worst_debit,
                        worst_loss,
                        pool_key: PoolKey::of(leg.origin.as_bytes(), b"unattested"),
                    });
                }
            }
            if w.is_zero() {
                leg_flat_fees[k] = Q::zero();
            }
            grid_weights.push(w);
        }

        if grid_ok && !decided_legs.is_empty() {
            let mut least_paid = Q::zero();
            let mut first = true;
            for world in &scope.world_payoffs {
                let mut pay = Q::zero();
                for k in 0..n {
                    pay = pay.add(&world[k].mul(&grid_weights[k]));
                }
                if first || lt_q(&pay, &least_paid) {
                    least_paid = pay;
                    first = false;
                }
            }
            let floor = least_paid.sub(&exec_cost);
            // Independently re-certify the exact post-grid executable plan directly through
            // `#![no_std]` `exact::certificate::{check_tier1_bracket, check_executable_grid,
            // check_fills_against_fee_schedules}`!
            let cert_books: Vec<CertInstrumentBook> =
                books.iter().map(InstrumentBook::to_cert).collect();
            let cert_fills: Vec<CertFill> = grid_fills
                .iter()
                .map(|f| CertFill {
                    instrument: f.instrument,
                    is_buy: f.is_buy,
                    level_index: f.level_index,
                    qty: f.qty.clone(),
                })
                .collect();
            let least_fills: Vec<PosQ> =
                scope.legs.iter().map(|l| l.terms.least_fill.clone()).collect();
            let price_ticks: Vec<PosQ> =
                scope.legs.iter().map(|l| l.terms.price_tick.clone()).collect();
            let schedules_by_leg: Vec<Vec<FeeSchedule>> = scope
                .legs
                .iter()
                .map(|l| {
                    let eff = match &l.terms.taker_fee {
                        FeeSchedule::QuadraticCumulative {
                            rate,
                            rounding,
                            quantum,
                            rebate_rate,
                        } => FeeSchedule::QuadraticCumulative {
                            rate: rate.mul(&Q::one().sub(rebate_rate)),
                            rounding: *rounding,
                            quantum: quantum.clone(),
                            rebate_rate: Q::zero(),
                        },
                        other @ (FeeSchedule::Zero
                        | FeeSchedule::PerContract { .. }
                        | FeeSchedule::Notional { .. }
                        | FeeSchedule::Quadratic { .. }
                        | FeeSchedule::QuadraticAccumulator { .. }
                        | FeeSchedule::FlatTicket { .. }
                        | FeeSchedule::MinTicketPerContract { .. }
                        | FeeSchedule::MinTicketNotional { .. }
                        | FeeSchedule::TieredNotional { .. }
                        | FeeSchedule::CarryFinancing { .. }) => other.clone(),
                    };
                    vec![eff]
                })
                .collect();
            let grid_certified = matches!(
                check_executable_grid(&cert_books, &cert_fills, &least_fills, &price_ticks),
                Verdict::Established { .. }
            );
            let fees_certified = matches!(
                check_fills_against_fee_schedules(&cert_books, &cert_fills, &caps, &schedules_by_leg),
                Verdict::Established { .. }
            );
            let post_grid_bracket = Tier1Bracket {
                primal: PrimalFillPlan {
                    weights: grid_weights.clone(),
                    fills: grid_fills,
                    execution_cost: exec_cost.clone(),
                    worst_world_payoff: least_paid,
                    lower_bound: floor.clone(),
                },
                dual: bracket.dual.clone(),
                simplex_pivots: bracket.simplex_pivots,
            };
            let post_grid_established = grid_certified
                && fees_certified
                && matches!(
                    check_tier1_bracket_verdict(
                        &books,
                        &scope.world_payoffs,
                        &[],
                        Some(&budget),
                        &post_grid_bracket,
                    ),
                    Verdict::Established {
                        checked: post_checked
                    } if post_checked.certified_surplus
                );
            if floor.is_positive() && post_grid_established {
                let worst_any_loss = budget.risk_of(&books, &post_grid_bracket.primal.fills);

                // Exact `O(|Gamma| * M)` fractional partial-fill exposure across ALL admissible
                // worlds & partial fills directly inside `#![no_std]` `exact::certificate`!
                let partial_fill_worst = match check_partial_fill_exposure(
                    &scope.world_payoffs,
                    &grid_weights,
                    &leg_costs,
                    &leg_flat_fees,
                    &Opt::None,
                ) {
                    Verdict::Established { checked: pf } => Some(pf),
                    Verdict::Refuted { .. } | Verdict::Rejected { .. } => None,
                };

                let fragility_order = match optimal_fragility_order(&seq_legs) {
                    Ok((ord, _)) => ord,
                    Err(_) => (0..decided_legs.len()).collect(),
                };

                let pool_funded = all_pools_known
                    && matches!(
                        check_pool_funding(&pool_ctx.cert_pools, &pool_entries, &[]),
                        Verdict::Established { .. }
                    );

                let total_worst_loss = decided_legs
                    .iter()
                    .fold(Q::zero(), |acc, l| acc.add(&l.worst_loss));
                let word_admitted = match view.word() {
                    Some(w) => {
                        let acting_ok = decided_legs
                            .iter()
                            .all(|l| w.acting.iter().any(|a| a == &l.origin));
                        let first_origin = decided_legs.first().map(|l| l.origin.as_str());
                        acting_ok
                            && match first_origin {
                                Some(org) => matches!(
                                    view.check_loss_room(org, &w.bound_asset, &total_worst_loss),
                                    Some(LossRoom::Within { .. })
                                ),
                                None => false,
                            }
                    }
                    None => false,
                };

                if pool_funded {
                    let funding = proposer::FundingWitness {
                        per_pool_additional_reserve: pool_lockup.clone(),
                        per_pool_post_encumbrance_floor: BTreeMap::new(),
                    };
                    candidate_moves.push((
                        scope.id.clone(),
                        CandidateMove {
                            id: scope.id.clone(),
                            tier: ProposalTier::Tier1CertifiedSurplus,
                            net_gain: floor.clone(),
                            recovery_seconds: config.default_recovery_secs.clone(),
                            pool_lockup,
                            funding,
                        },
                    ));
                }

                return ScopeDecision {
                    id: scope.id.clone(),
                    kind: scope.kind.clone(),
                    listings: listings_meta,
                    worlds: scope.world_payoffs.len(),
                    bracket_lower: checked.lower_bound,
                    bracket_upper: checked.upper_bound.clone(),
                    status: ScopeStatus::CertifiedSurplus {
                        floor,
                        upper_bound: checked.upper_bound,
                        execution_cost: exec_cost,
                        worst_any_loss,
                        partial_fill_worst,
                        fragility_order,
                        legs: decided_legs,
                        pool_funded,
                        word_admitted,
                    },
                    elapsed_us: t0.elapsed().as_micros(),
                };
            }
        }
    }

    // Open gap (`L <= 0 < U`): evaluate funded VoI when governing sources are owed/unread, and
    // optional Tier-2 credal KR bounds when `latent` is active.
    let mut voi_net = None;
    let has_open_sources = match &scope.kind {
        ScopeKind::CompiledSharedValue {
            owed_sources,
            unread_docs,
            ..
        } => *owed_sources > 0 || *unread_docs > 0,
        ScopeKind::CrossedBook
        | ScopeKind::MutuallyExclusiveEvent { .. }
        | ScopeKind::SemanticRelation { .. } => false,
    };
    if has_open_sources && gt_q(&checked.upper_bound, &checked.lower_bound) {
        if let Some(first_pool) = pool_ctx.pools.first() {
            let gap = checked.upper_bound.sub(&checked.lower_bound);
            // Conservative VoI estimate = 1/4 of bracket gap (bounded strictly <= U - L).
            let est_voi = gap.mul(&q_ratio(1, 4));
            let headroom = first_pool.free_headroom();
            if let Verdict::Established { .. } = check_voi_claim(
                &checked.lower_bound,
                &checked.upper_bound,
                &est_voi,
                &config.inquiry_cost,
                &headroom,
            ) {
                let req = DeskWorkVoiRequest {
                    id: format!("voi:{}", scope.id),
                    cost_pool: first_pool.pool.clone(),
                    current_lower_bound: checked.lower_bound.clone(),
                    current_upper_bound: checked.upper_bound.clone(),
                    expected_voi_gain: est_voi,
                    liquidity_decay_cost: config.inquiry_decay_cost.clone(),
                    max_cost: config.inquiry_cost.clone(),
                    expected_latency_secs: PosQ::whole(PosMag::from_u64(2).expect("nz")),
                };
                if let Ok(Some(mv)) = propose_desk_work_voi(&pool_ctx.pools, req) {
                    voi_net = Some(mv.net_gain.clone());
                    candidate_moves.push((scope.id.clone(), mv));
                }
            }
        }
    }

    // Optional Tier-2 credal KR check via `latent::Latent::payout` on 1-leg binary scopes,
    // preserving all three graded completion states (`Whole`, `Part`, `Nothing`) without binary
    // collapse (`Part` receives conservative worst-case 0 payout on a long-YES claim).
    let mut credal_floor = None;
    if let Some((latent_model, latent_state)) = latent_ctx {
        if n == 1 && scope.legs[0].terms.is_binary {
            if let Q::Of {
                sign: Sign::Pos,
                size: whole_pos,
            } = &scope.legs[0].terms.full_payout
            {
                let question = Payout {
                    listing: scope.legs[0].listing_agreement.clone(),
                    whole: whole_pos.clone(),
                    branch: None,
                };
                if let Ok(reading) = latent_model.payout(latent_state, view, &question) {
                    let probs = vec![
                        reading.answer.paid(LatentPaid::Whole),
                        reading.answer.paid(LatentPaid::Part),
                        reading.answer.paid(LatentPaid::Nothing),
                    ];
                    if let (Ok(law), Some(best_ask)) =
                        (DiscreteLaw::of(probs), scope.legs[0].inst_book.asks.first())
                    {
                        let cost = best_ask.effective_buy_cost();
                        let pay_vec = vec![
                            scope.legs[0].terms.full_payout.sub(&cost),
                            cost.neg(),
                            cost.neg(),
                        ];
                        let down_vec = vec![Q::zero(), cost.clone(), cost];
                        // Never fabricate conditioning coverage before Track E prospective
                        // calibration establishes it: empty `conditioning_event_worlds` and zero
                        // `conditioning_mass_floor` fail closed inside `#![no_std]`
                        // `exact::certificate::check_tier2_credal`.
                        let cut = view.cut_u64();
                        let req = CredalTransportRequest {
                            anchors: vec![law],
                            kl_budget_rho: q_ratio(1, 4),
                            grid_scale: PosMag::from_u64(1_000).expect("nz"),
                            payoff_vec: pay_vec,
                            downside_vec: down_vec,
                            min_expected: Q::zero(),
                            loss_budget: room.clone(),
                            hard_solvency_cap: room.clone(),
                            conditioning: CertConditioningWitness {
                                conditioning_event_worlds: Vec::new(),
                                conditioning_mass_floor: Q::zero(),
                                model_training_cut: cut,
                                issued_cut: cut,
                                determination_cut: Opt::None,
                            },
                        };
                        if let Ok(cert) = propose_credal_transport(req) {
                            credal_floor = Some(cert.transported_pay_floor);
                        }
                    }
                }
            }
        }
    }

    ScopeDecision {
        id: scope.id.clone(),
        kind: scope.kind.clone(),
        listings: listings_meta,
        worlds: scope.world_payoffs.len(),
        bracket_lower: checked.lower_bound.clone(),
        bracket_upper: checked.upper_bound.clone(),
        status: ScopeStatus::OpenGap {
            lower_bound: checked.lower_bound,
            upper_bound: checked.upper_bound,
            voi_net,
            credal_floor,
        },
        elapsed_us: t0.elapsed().as_micros(),
    }
}

/// Evaluate an explicit multi-listing / cross-venue semantic scope (from System One clauses or
/// cross-venue equivalence) against live `View` books and mandatory `#![no_std]` `exact::certificate`.
pub fn evaluate_semantic_clauses(
    label: &str,
    legs_spec: &[(String, Agreement)],
    clauses: &[SemanticClause],
    max_worlds: usize,
    view: &View,
    config: &DecideConfig,
) -> Result<ScopeDecision, String> {
    let pool_ctx = build_pool_context(view);
    let room = effective_loss_room(view, &pool_ctx, config);
    let mut assembled_legs = Vec::with_capacity(legs_spec.len());
    let mut notionals = Vec::with_capacity(legs_spec.len());

    for (origin, agreement) in legs_spec {
        if view.is_in_maintenance(origin) {
            return Err(format!("origin {origin} is in maintenance"));
        }
        let listing = view.listing(agreement);
        let terms = venue_terms(origin, listing.as_ref())
            .ok_or_else(|| format!("unknown fee terms for {origin}"))?;
        let book = view
            .book(origin, agreement)
            .ok_or_else(|| format!("missing full L2 book on {origin}"))?;
        let inst_book = convert_book(book, &terms)
            .ok_or_else(|| format!("invalid or empty book on {origin}"))?;
        notionals.push(terms.full_payout.clone());
        assembled_legs.push(AssembledLeg {
            origin: origin.clone(),
            listing_code: String::from_utf8_lossy(agreement.id().code()).into_owned(),
            listing_agreement: agreement.clone(),
            book,
            terms,
            inst_book,
        });
    }

    let compiled = compile_semantic_scope(notionals.len(), clauses, max_worlds)
        .map_err(|err| format!("compile_semantic_scope: {err}"))?;
    // Scale binary world indicators by each leg's exact full payout (`certified_worlds` strictly
    // obeys `law_never_shrinks_admitted`).
    let scaled_worlds: Vec<Vec<Q>> = compiled
        .certified_worlds
        .iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .map(|(k, indicator)| indicator.mul(&notionals[k]))
                .collect()
        })
        .collect();
    let scope = AssembledScope {
        id: format!("semantic:{label}"),
        kind: ScopeKind::SemanticRelation {
            label: label.to_owned(),
        },
        legs: assembled_legs,
        world_payoffs: scaled_worlds,
    };
    let mut moves = Vec::new();
    Ok(evaluate_scope(
        &scope,
        view,
        &pool_ctx,
        None,
        &room,
        config,
        &mut moves,
    ))
}

/// Run the unified whole-view decision engine over `view` and `corpus` (plus optional `latent`),
/// assembling all connected scopes across every venue, certifying every claim through `#![no_std]`
/// `exact::certificate`, and ranking surviving moves under compound bankroll growth.
pub fn decide_view(
    view: &View,
    corpus: &Corpus,
    latent_ctx: Option<(&Latent, &LatentState)>,
    config: &DecideConfig,
) -> DecisionSummary {
    let t_start = Instant::now();
    let pool_ctx = build_pool_context(view);
    let room = effective_loss_room(view, &pool_ctx, config);

    // Index all listings by scoped key for O(log N) lookup.
    let mut listings_by_key: BTreeMap<(Vec<u8>, Vec<u8>), Listing> = BTreeMap::new();
    for listing in view.listings() {
        listings_by_key.insert(scoped_key(listing.agreement.id()), listing);
    }

    let mut active_full_books = 0usize;
    let mut unpriced_scopes = 0usize;
    let mut scopes: Vec<AssembledScope<'_>> = Vec::new();

    // Group active full-book listings by `(origin, parent_event_code)` for venue-enforced
    // `mutually_exclusive` events.
    type EventMember<'b> = (String, &'b Book, Listing);
    let mut me_groups: BTreeMap<(String, String), Vec<EventMember<'_>>> = BTreeMap::new();

    for ((origin, listing_key), book) in view.books() {
        if view.is_in_maintenance(origin) {
            continue;
        }
        if view.payout_fixes().contains_key(listing_key) {
            continue;
        }
        if book.bids.is_empty() && book.asks.is_empty() {
            continue;
        }
        active_full_books += 1;

        let listing_opt = listings_by_key.get(listing_key);
        let Some(terms) = venue_terms(origin, listing_opt) else {
            unpriced_scopes += 1;
            continue;
        };

        // 1. Single-listing crossed L2 book (`best_bid > best_ask`) on ANY venue, modeled cleanly
        //    as a 2-leg identical-settlement scope (leg 0 = asks only, leg 1 = bids only, worlds
        //    [(0, 0), (full_payout, full_payout)]) so `check_tier1_bracket` verifies multi-level
        //    simultaneous buy-ask / sell-bid capture with zero net world risk.
        if let (Some(best_bid), Some(best_ask)) = (book.bids.first(), book.asks.first()) {
            if gt_q(&best_bid.price, &best_ask.price) {
                if let Some(inst_book) = convert_book(book, &terms) {
                    let code = String::from_utf8_lossy(book.listing.id().code()).into_owned();
                    let ask_only = InstrumentBook {
                        asks: inst_book.asks,
                        bids: Vec::new(),
                        flat_ticket_fee: inst_book.flat_ticket_fee.clone(),
                    };
                    let bid_only = InstrumentBook {
                        asks: Vec::new(),
                        bids: inst_book.bids,
                        flat_ticket_fee: inst_book.flat_ticket_fee,
                    };
                    let worlds = vec![
                        vec![Q::zero(), Q::zero()],
                        vec![terms.full_payout.clone(), terms.full_payout.clone()],
                    ];
                    scopes.push(AssembledScope {
                        id: format!("crossed:{origin}:{code}"),
                        kind: ScopeKind::CrossedBook,
                        legs: vec![
                            AssembledLeg {
                                origin: origin.clone(),
                                listing_code: code.clone(),
                                listing_agreement: book.listing.clone(),
                                book,
                                terms: terms.clone(),
                                inst_book: ask_only,
                            },
                            AssembledLeg {
                                origin: origin.clone(),
                                listing_code: code,
                                listing_agreement: book.listing.clone(),
                                book,
                                terms: terms.clone(),
                                inst_book: bid_only,
                            },
                        ],
                        world_payoffs: worlds,
                    });
                }
            }
        }

        // 2. Collect venue-enforced `mutually_exclusive == true` events.
        if let Some(listing) = listing_opt {
            let is_me = matches!(
                find_listing_param(listing, b"mutually_exclusive"),
                Some(ParamValue::Flag { value: true })
            );
            if is_me {
                if let Some(ParamValue::Agreement { agreement }) =
                    find_listing_param(listing, b"event")
                {
                    let ev_code = String::from_utf8_lossy(agreement.id().code()).into_owned();
                    me_groups
                        .entry((origin.clone(), ev_code))
                        .or_default()
                        .push((origin.clone(), book, listing.clone()));
                }
            }
        }
    }

    // Build `MutuallyExclusiveEvent` scopes (`Stated::AtMostOne`, strictly including all-NO!).
    for ((origin, ev_code), mut members) in me_groups {
        if members.len() < 2 || members.len() > config.max_legs_per_scope {
            continue;
        }
        members.sort_by(|a, b| a.1.listing.id().code().cmp(b.1.listing.id().code()));
        let mut legs = Vec::new();
        let mut notionals = Vec::new();
        let mut valid = true;
        for (org, book, listing) in members {
            let Some(terms) = venue_terms(&org, Some(&listing)) else {
                valid = false;
                unpriced_scopes += 1;
                break;
            };
            let Some(inst_book) = convert_book(book, &terms) else {
                valid = false;
                break;
            };
            notionals.push(terms.full_payout.clone());
            legs.push(AssembledLeg {
                origin: org,
                listing_code: String::from_utf8_lossy(book.listing.id().code()).into_owned(),
                listing_agreement: book.listing.clone(),
                book,
                terms,
                inst_book,
            });
        }
        if valid && legs.len() >= 2 {
            let worlds = stated_worlds(Stated::AtMostOne, &notionals);
            scopes.push(AssembledScope {
                id: format!("me:{origin}:{ev_code}"),
                kind: ScopeKind::MutuallyExclusiveEvent {
                    event_code: ev_code,
                },
                legs,
                world_payoffs: worlds,
            });
        }
    }

    // 3. Compiled governing-text `SharedValue` threshold ladders from `reading::rules::Compiled`.
    let compiled = Compiled::at(view, corpus);
    for (g_idx, sv) in compiled.shared_values.iter().enumerate() {
        let Some(ref cells) = sv.cash else {
            continue;
        };
        if cells.is_empty() {
            continue;
        }
        // Select member listings that have an active, unsettled, non-maintenance full L2 book.
        let mut active_indices: Vec<(usize, String, &Book, VenueTerms, InstrumentBook)> =
            Vec::new();
        let mut owed_total = 0usize;
        let mut disputed_total = 0usize;
        let mut unread_total = 0usize;
        for (l_idx, rule) in sv.listings.iter().enumerate() {
            owed_total += rule.sources_owed.len();
            disputed_total += rule.sources_disputed.len();
            unread_total += rule.unread.len();
            let key = scoped_key(rule.listing.listing.id());
            if view.payout_fixes().contains_key(&key) {
                continue;
            }
            // Locate any active full book for this listing across origins.
            for ((origin, bk_key), book) in view.books() {
                if *bk_key == key && !view.is_in_maintenance(origin) {
                    let listing_opt = listings_by_key.get(&key);
                    if let Some(terms) = venue_terms(origin, listing_opt) {
                        if let Some(inst_book) = convert_book(book, &terms) {
                            active_indices.push((l_idx, origin.clone(), book, terms, inst_book));
                        }
                    }
                    break;
                }
            }
        }
        if active_indices.len() < 2 || active_indices.len() > config.max_legs_per_scope {
            continue;
        }

        // Lower `exact::payout::Cell` YES payouts (`index * 2`) strictly; reject any non-exact cell.
        let mut world_payoffs: Vec<Vec<Q>> = Vec::new();
        let mut all_exact = true;
        for cell in cells {
            let mut row = Vec::with_capacity(active_indices.len());
            for (l_idx, _, _, _, _) in &active_indices {
                let yes_slot = l_idx.checked_mul(2);
                let paid = yes_slot.and_then(|s| cell.paid.get(s));
                match paid {
                    Some(Paid::Exact { value }) => row.push(value.clone()),
                    Some(Paid::Determined { .. } | Paid::Unresolved) | None => {
                        all_exact = false;
                        break;
                    }
                }
            }
            if !all_exact {
                break;
            }
            if !world_payoffs.iter().any(|existing| existing == &row) {
                world_payoffs.push(row);
            }
        }
        if !all_exact || world_payoffs.is_empty() {
            continue;
        }
        let legs: Vec<AssembledLeg<'_>> = active_indices
            .into_iter()
            .map(|(_, origin, book, terms, inst_book)| AssembledLeg {
                origin,
                listing_code: String::from_utf8_lossy(book.listing.id().code()).into_owned(),
                listing_agreement: book.listing.clone(),
                book,
                terms,
                inst_book,
            })
            .collect();
        scopes.push(AssembledScope {
            id: format!("ladder:{g_idx}"),
            kind: ScopeKind::CompiledSharedValue {
                group_index: g_idx,
                owed_sources: owed_total,
                disputed_sources: disputed_total,
                unread_docs: unread_total,
            },
            legs,
            world_payoffs,
        });
    }

    if let Some(limit) = config.max_scopes {
        scopes.truncate(limit);
    }

    let mut decisions = Vec::with_capacity(scopes.len());
    let mut candidate_moves: Vec<(String, CandidateMove)> = Vec::new();
    let mut certified_surplus = 0usize;
    let mut provably_dead = 0usize;
    let mut open_gaps = 0usize;
    let mut refuted = 0usize;
    let mut rejected = 0usize;

    for scope in &scopes {
        let dec = evaluate_scope(
            scope,
            view,
            &pool_ctx,
            latent_ctx,
            &room,
            config,
            &mut candidate_moves,
        );
        match dec.status {
            ScopeStatus::CertifiedSurplus { .. } => certified_surplus += 1,
            ScopeStatus::ProvablyDead { .. } => provably_dead += 1,
            ScopeStatus::OpenGap { .. } => open_gaps += 1,
            ScopeStatus::Refuted { .. } => refuted += 1,
            ScopeStatus::Rejected { .. } => rejected += 1,
        }
        decisions.push(dec);
    }

    let moves_only: Vec<CandidateMove> = candidate_moves.iter().map(|(_, m)| m.clone()).collect();
    let order = rank_candidates_by_growth_rate(&moves_only);
    let ranked_moves: Vec<RankedMove> = order
        .into_iter()
        .map(|idx| {
            let (ref sid, ref mv) = candidate_moves[idx];
            RankedMove {
                scope_id: sid.clone(),
                tier: mv.tier,
                net_gain: mv.net_gain.clone(),
                net_gain_per_sec: mv.net_gain_per_second(),
            }
        })
        .collect();

    DecisionSummary {
        cut: view.cut_u64(),
        active_full_books,
        scopes_evaluated: decisions.len(),
        certified_surplus,
        provably_dead,
        open_gaps,
        refuted,
        rejected,
        unpriced_scopes,
        ranked_moves,
        decisions,
        total_elapsed_us: t_start.elapsed().as_micros(),
    }
}

/// Convert a certified, funded `ScopeDecision` into canonical `capture::orders` JSON submission
/// payloads ordered by `fragility_order` (zero wildcards, exact rounded-UP decimal debits/losses).
pub fn build_order_submissions(
    decision: &ScopeDecision,
    deadline_monotonic_ns: u64,
    id_prefix: &str,
) -> Result<Vec<Vec<u8>>, String> {
    let ScopeStatus::CertifiedSurplus {
        ref legs,
        ref fragility_order,
        ..
    } = decision.status
    else {
        return Err("cannot build order submissions for non-certified scope".to_owned());
    };

    let mut payloads = Vec::with_capacity(legs.len());
    for (seq_idx, &leg_idx) in fragility_order.iter().enumerate() {
        let leg = legs
            .get(leg_idx)
            .ok_or_else(|| format!("fragility_order index {leg_idx} out of bounds"))?;
        let cid = format!("{id_prefix}-{seq_idx}");
        let worst_debit_dec = format_q_decimal_ceil(&leg.worst_debit, 4)?;
        let worst_loss_dec = format_q_decimal_ceil(&leg.worst_loss, 4)?;
        let qty_dec = format_q_decimal_ceil(&leg.qty, 2)?;
        let limit_dec = format_q_decimal_ceil(&leg.limit_price, 4)?;

        let (method, target, body): (&str, &str, Value) = match leg.origin.as_str() {
            "kalshi" => {
                let (action, side_str, price_field) = match leg.side {
                    Side::Buy => ("buy", "yes", "yes_price_dollars"),
                    Side::Sell => ("sell", "yes", "yes_price_dollars"),
                };
                (
                    "POST",
                    "/trade-api/v2/portfolio/orders",
                    json!({
                        "ticker": leg.listing_code,
                        "client_order_id": cid,
                        "action": action,
                        "side": side_str,
                        "type": "limit",
                        "count_fp": qty_dec,
                        price_field: limit_dec,
                        "time_in_force": "immediate_or_cancel",
                    }),
                )
            }
            "polymarket-us" => {
                let intent = match leg.side {
                    Side::Buy => "ORDER_INTENT_BUY_LONG",
                    Side::Sell => "ORDER_INTENT_SELL_LONG",
                };
                (
                    "POST",
                    "/v1/orders",
                    json!({
                        "marketSlug": leg.listing_code,
                        "clientOrderId": cid,
                        "intent": intent,
                        "type": "ORDER_TYPE_LIMIT",
                        "quantity": qty_dec,
                        "price": { "value": limit_dec, "currency": "USD" },
                        "tif": "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
                    }),
                )
            }
            "coinbase" => {
                let side_str = match leg.side {
                    Side::Buy => "BUY",
                    Side::Sell => "SELL",
                };
                (
                    "POST",
                    "/api/v3/brokerage/orders",
                    json!({
                        "client_order_id": cid,
                        "product_id": leg.listing_code,
                        "side": side_str,
                        "order_configuration": {
                            "limit_limit_ioc": {
                                "base_size": qty_dec,
                                "limit_price": limit_dec,
                            }
                        }
                    }),
                )
            }
            other => {
                return Err(format!(
                    "order submission endpoint not configured for origin {other:?}"
                ));
            }
        };

        let envelope = json!({
            "client_order_id": cid,
            "origin": leg.origin,
            "method": method,
            "target": target,
            "asset": "USD",
            "worst_debit": worst_debit_dec,
            "worst_loss": worst_loss_dec,
            "deadline_monotonic_ns": deadline_monotonic_ns,
            "body": body,
        });
        let raw = serde_json::to_vec(&envelope).map_err(|err| format!("json encode: {err}"))?;
        payloads.push(raw);
    }
    Ok(payloads)
}

/// Format a human-readable one-line summary for one `ScopeDecision`.
pub fn format_scope_line(d: &ScopeDecision) -> String {
    let status = match &d.status {
        ScopeStatus::CertifiedSurplus {
            floor,
            upper_bound,
            execution_cost,
            worst_any_loss,
            partial_fill_worst,
            legs,
            pool_funded,
            word_admitted,
            ..
        } => {
            let pf = match partial_fill_worst {
                Some(q) => q_to_ratio_string(q),
                None => "n/a".to_owned(),
            };
            format!(
                "CERTIFIED floor={} U={} cost={} worst_any={} partial_fill={} legs={} funded={} word={}",
                q_to_ratio_string(floor),
                q_to_ratio_string(upper_bound),
                q_to_ratio_string(execution_cost),
                q_to_ratio_string(worst_any_loss),
                pf,
                legs.len(),
                pool_funded,
                word_admitted
            )
        }
        ScopeStatus::ProvablyDead { upper_bound } => {
            format!("DEAD U={}", q_to_ratio_string(upper_bound))
        }
        ScopeStatus::OpenGap {
            lower_bound,
            upper_bound,
            voi_net,
            credal_floor,
        } => {
            let voi = match voi_net {
                Some(q) => q_to_ratio_string(q),
                None => "none".to_owned(),
            };
            let cr = match credal_floor {
                Some(q) => q_to_ratio_string(q),
                None => "none".to_owned(),
            };
            format!(
                "OPEN L={} U={} voi_net={} credal_floor={}",
                q_to_ratio_string(lower_bound),
                q_to_ratio_string(upper_bound),
                voi,
                cr
            )
        }
        ScopeStatus::Refuted {
            kind,
            loc,
            violation,
        } => format!(
            "REFUTED kind={} loc={} violation={}",
            witness_kind_name(*kind),
            witness_loc_string(*loc),
            q_to_ratio_string(violation)
        ),
        ScopeStatus::Rejected { reason } => {
            format!("REJECTED reason={}", reject_reason_name(*reason))
        }
    };
    format!(
        "scope={} legs={} worlds={} {} ({}us)",
        d.id,
        d.listings.len(),
        d.worlds,
        status,
        d.elapsed_us
    )
}
