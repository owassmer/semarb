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
//!   guessed zero fees. An active book whose terms the view cannot resolve is tallied in
//!   `unpriced_by_reason` under the view's own refusal, never priced at zero.
//! - **Exact rational arithmetic:** Zero floats, zero tolerances, exact rounded-UP decimal
//!   formatting for `capture::orders` submission payloads.

use std::collections::BTreeMap;
use std::time::Instant;

use exact::amount::Rounding;
use exact::certificate::{
    check_executable_grid, check_fills_against_fee_schedules, check_partial_fill_exposure,
    check_pool_funding, CertConditioningWitness, CertFill, CertInstrumentBook, CertPoolBalance,
    CertPoolEntry, RejectReason, Verdict, WitnessKind, WitnessLoc,
};
use exact::fees::{fill_fee, raw_quadratic_fee, FeeSchedule};
use exact::funding::{binary_order_debit, linear_order_bounds, LossRoom, OrderSpec};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Scoped};
use exact::num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::payout::Paid;
use exact::schema::{ParamValue, Side};
use intake::order_wire::{encode_order_submission, OutboundOrderIntent, TimeInForce};
use latent::{Latent, LatentState, Paid as LatentPaid, Payout};
use proposer::qmath::{reject_reason_name, witness_kind_name, witness_loc_string};
use proposer::{
    check_tier1_bracket_verdict, compile_semantic_scope, propose_credal_transport,
    q_to_ratio_string, solve_tier1_bracket, stated_worlds, BookLevel, Budget, CanonicalLegFill,
    CredalTransportRequest, DiscreteLaw, InstrumentBook, PoolKey, PrimalFillPlan, ProposalTier,
    SemanticClause, Stated, Tier1Bracket,
};
use reading::corpus::Corpus;
use reading::rules::Compiled;
use view::{scoped_key, Book, Listing, ResolvedVenueTerms, View};

fn q_ratio(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        numer,
        PosMag::from_u64(denom).expect("non-zero denominator"),
    )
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
        Int::Of {
            sign: Sign::Pos,
            mag,
        } => mag.into_mag(),
        Int::Of {
            sign: Sign::Neg, ..
        } => {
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

/// Published contract & fee mechanics for one tradeable `(origin, listing)` resolved purely from
/// [`view::View`] (zero hardcoded venue schedules, rates, precisions, or fallbacks).
pub type VenueTerms = ResolvedVenueTerms;

fn find_listing_param<'a>(listing: &'a Listing, field: &[u8]) -> Option<&'a ParamValue> {
    listing
        .params
        .iter()
        .find(|p| p.quantity.id().registry() == b"term" && p.quantity.id().code() == field)
        .map(|p| &p.value)
}

/// Resolve all active venue, listing, and account terms for `(origin, account, listing)` at `at`
/// strictly through [`view::View::resolve_venue_terms`].
pub fn venue_terms_at(
    view: &View,
    origin: &str,
    account: &str,
    listing: &Listing,
    at: &UtcInstant,
) -> Result<VenueTerms, &'static str> {
    let code = String::from_utf8_lossy(listing.agreement.id().code());
    let tags = [("order_entry".to_owned(), "api".to_owned())];
    view.resolve_venue_terms(origin, account, &code, Some(listing), &tags, at)
}

/// The listing's terms, or why the view refuses them: `missing_listing` where the book's listing
/// is not in the view, otherwise the refusal `View::resolve_venue_terms` states.
fn resolve_listing_terms(
    view: &View,
    pool_ctx: &PoolContext,
    origin: &str,
    listing: Option<&Listing>,
    at: &UtcInstant,
) -> Result<VenueTerms, &'static str> {
    let Some(l) = listing else {
        return Err("missing_listing");
    };
    let acct: String = match pool_ctx.usd_by_origin.get(origin) {
        Some((a, _, _, _)) => a.clone(),
        None => {
            let terms_scope = view::scoped_key(
                exact::name::Agreement::of(exact::name::Scoped::of(b"account", b"terms")).id(),
            );
            let mut accts = view
                .account_term_keys()
                .filter(|(o, _, sk)| o == origin && *sk == terms_scope)
                .map(|(_, a, _)| a.as_str());
            match (accts.next(), accts.next()) {
                (Some(only), None) => only.to_owned(),
                _ => String::new(),
            }
        }
    };
    venue_terms_at(view, origin, &acct, l, at)
}

/// Count one active book that could not be priced, under its reason.
fn tally_unpriced(unpriced: &mut BTreeMap<&'static str, usize>, reason: &'static str) {
    *unpriced.entry(reason).or_insert(0) += 1;
}

/// Linear per-contract economic taker fee for book valuation (net of any active rebate at `at`,
/// with order-level rounding/accumulator slack carried once in `VenueTerms::flat_ticket_fee`).
pub fn level_economic_fee_per_ct(terms: &VenueTerms, price: &Q) -> Option<Q> {
    let gross_or_net = match &terms.taker_fee {
        FeeSchedule::QuadraticCumulative {
            rate, rebate_rate, ..
        } => {
            let Opt::Some { value: raw } =
                raw_quadratic_fee(rate, &Q::one(), price, &terms.full_payout)
            else {
                return None;
            };
            return Some(raw.mul(&Q::one().sub(rebate_rate)));
        }
        FeeSchedule::QuadraticAccumulator { rate, .. } => {
            let Opt::Some { value: raw } =
                raw_quadratic_fee(rate, &Q::one(), price, &terms.full_payout)
            else {
                return None;
            };
            raw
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
            let unit_qty = if terms.is_binary {
                Q::one()
            } else {
                terms.contract_size.clone()
            };
            match fill_fee(other, &unit_qty, price, &terms.full_payout) {
                Opt::Some { value } => value,
                Opt::None => return None,
            }
        }
    };
    match &terms.taker_rebate {
        Some(reb) => Some(gross_or_net.mul(&Q::one().sub(&reb.rate))),
        None => Some(gross_or_net),
    }
}

/// Linear per-contract maker fee for passive quote valuation, strictly from `terms.maker_fee`
/// resolved in [`view::View`] (`None` when no active maker fee term is declared).
pub fn level_maker_fee_per_ct(terms: &VenueTerms, price: &Q) -> Option<Q> {
    let sched = terms.maker_fee.as_ref()?;
    match sched {
        FeeSchedule::QuadraticCumulative { rate, .. }
        | FeeSchedule::QuadraticAccumulator { rate, .. } => {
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
            let unit_qty = if terms.is_binary {
                Q::one()
            } else {
                terms.contract_size.clone()
            };
            match fill_fee(other, &unit_qty, price, &terms.full_payout) {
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
    if terms.admits_sell {
        for lvl in &book.bids {
            if !lvl.qty.is_positive() {
                continue;
            }
            if terms.is_binary && (lvl.price.is_negative() || gt_q(&lvl.price, &terms.full_payout))
            {
                return None;
            }
            let fee = level_economic_fee_per_ct(terms, &lvl.price)?;
            let Ok(bl) = BookLevel::new(lvl.price.clone(), lvl.qty.clone(), fee) else {
                return None;
            };
            bids.push(bl);
        }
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
    /// Conservative fallback loss budget when no `--word` is active (read-only shadow sizing).
    /// When `None`, sizes directly to each venue's live free buying power.
    pub shadow_room_override: Option<Q>,
    /// Explicit UTC timestamp for evaluating dated venue terms (`None` = deterministic
    /// `view.current_utc()` from the latest tape receipt stamp).
    pub evaluation_time: Option<UtcInstant>,
}

impl Default for DecideConfig {
    fn default() -> Self {
        Self {
            max_scopes: None,
            max_legs_per_scope: usize::MAX,
            shadow_room_override: None,
            evaluation_time: None,
        }
    }
}

/// Origin of a connected-component economic scope.
#[derive(Clone, PartialEq, Eq)]
pub enum ScopeKind {
    CrossedBook,
    MutuallyExclusiveEvent {
        event_code: String,
    },
    CompiledSharedValue {
        group_index: usize,
        owed_sources: usize,
        disputed_sources: usize,
        unread_docs: usize,
    },
    SemanticRelation {
        label: String,
    },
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

/// An actual issued law and its calibration history, replayed by the settlement
/// journal. Construction retains the journal's checked economic View privately;
/// a caller cannot substitute a fabricated history, mutable View or chosen K.
/// The protocol's population premise remains conditional, as in the journal.
pub struct ShadowAssessment {
    checked: crate::settlement::journal::CheckedAssessment,
}

impl ShadowAssessment {
    pub fn from_journal(
        journal: &crate::settlement::journal::Journal,
        tape: [u8; 32],
        evidence_cut: u64,
        issue_seq: u64,
        proposal: &intake::forecast::NativeDomain,
        reading: Option<&intake::forecast::Reading>,
    ) -> Result<Self, String> {
        let checked = journal.at_economic_cut_with_reading(
            tape,
            evidence_cut,
            issue_seq,
            proposal,
            reading,
        )?;
        let assessment = Self { checked };
        assessment.checked_corpus()?;
        Ok(assessment)
    }

    fn checked_corpus(&self) -> Result<Corpus, String> {
        let blobs = self.desk().blob_store();
        let corpus =
            Corpus::from_view_with_loader(self.view(), |digest| blobs.get_verified(digest))?;
        let domain = &self.issue().manifest.domain;
        let compiled = crate::economic::shadow::native_domain(self.view(), &corpus, domain)?;
        if compiled != *domain {
            return Err("issued law differs from the independently compiled native domain".into());
        }
        Ok(corpus)
    }

    /// Lend the verified desk only for this assessment, then return it unchanged
    /// to the forward cursor. A refusal must not discard the consumed prefix.
    pub(crate) fn visit_checked<T>(
        checked: crate::settlement::journal::CheckedAssessment,
        consume: impl FnOnce(Result<(&Self, &Corpus), String>) -> T,
    ) -> (crate::Desk, T) {
        let assessment = Self { checked };
        let corpus = assessment.checked_corpus();
        let result = consume(
            corpus
                .as_ref()
                .map(|c| (&assessment, c))
                .map_err(Clone::clone),
        );
        (assessment.checked.desk, result)
    }

    pub fn desk(&self) -> &crate::Desk {
        &self.checked.desk
    }

    pub fn view(&self) -> &View {
        self.checked.desk.view()
    }

    pub fn issue(&self) -> &crate::settlement::calibration::IssuedLaw {
        &self.checked.issue
    }

    pub fn survivors(&self) -> &[crate::settlement::calibration::Survivor] {
        &self.checked.survivors
    }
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
    /// Active books the view could not price, counted by the reason it states.
    pub unpriced_by_reason: BTreeMap<&'static str, usize>,
    /// Retained for older report readers; selection is the checked joint economic decision.
    pub ranked_moves: Vec<RankedMove>,
    pub economic: Option<crate::economic::EconomicDecision>,
    /// Evidence-conditioned valuation. Its success or failure never changes
    /// `economic`, which remains the independently checked exact-only decision.
    pub shadow: Option<Result<crate::economic::EconomicDecision, String>>,
    pub decisions: Vec<ScopeDecision>,
    pub total_elapsed_us: u128,
}

/// Segregated pool context extracted from `view::View`.
struct PoolContext {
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
                    return Q::zero();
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

struct AssembledLeg {
    origin: String,
    listing_code: String,
    listing_agreement: Agreement,
    terms: VenueTerms,
    inst_book: InstrumentBook,
}

struct AssembledScope {
    id: String,
    kind: ScopeKind,
    legs: Vec<AssembledLeg>,
    world_payoffs: Vec<Vec<Q>>,
}

/// Evaluate one assembled scope through `proposer::solve_tier1_bracket`, mandatory `#![no_std]`
/// `exact::certificate::check_tier1_bracket`, grid rounding, partial-fill & fragility planning,
/// multi-pool funding verification, optional funded VoI, and optional Tier-2 credal checking.
fn evaluate_scope(
    scope: &AssembledScope,
    view: &View,
    pool_ctx: &PoolContext,
    latent_ctx: Option<(&Latent, &LatentState)>,
    room: &Q,
    _config: &DecideConfig,
) -> ScopeDecision {
    let t0 = Instant::now();
    if matches!(
        scope.kind,
        ScopeKind::CrossedBook | ScopeKind::CompiledSharedValue { .. }
    ) {
        return ScopeDecision {
            id: scope.id.clone(),
            kind: scope.kind.clone(),
            listings: scope
                .legs
                .iter()
                .map(|l| (l.origin.clone(), l.listing_code.clone()))
                .collect(),
            worlds: scope.world_payoffs.len(),
            bracket_lower: Q::zero(),
            bracket_upper: Q::zero(),
            status: ScopeStatus::Rejected {
                reason: RejectReason::PolicyLawUncovered,
            },
            elapsed_us: t0.elapsed().as_micros(),
        };
    }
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

    let bracket: Tier1Bracket =
        match solve_tier1_bracket(&books, &scope.world_payoffs, &[], Some(&budget)) {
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
    let verdict =
        check_tier1_bracket_verdict(&books, &scope.world_payoffs, &[], Some(&budget), &bracket);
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
                    let cs_pos = match &leg.terms.contract_size {
                        Q::Of {
                            sign: Sign::Pos,
                            size,
                        } => size,
                        Q::Zero
                        | Q::Of {
                            sign: Sign::Neg, ..
                        } => {
                            grid_ok = false;
                            break;
                        }
                    };
                    let effective_qty = qty.mul(&leg.terms.contract_size);
                    let effective_least_fill = leg.terms.least_fill.times(cs_pos);
                    match linear_order_bounds(
                        side,
                        &effective_qty,
                        &effective_least_fill,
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

                if let Some((acct, pk, _headroom, pool_id)) =
                    pool_ctx.usd_by_origin.get(&leg.origin)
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
            let least_fills: Vec<PosQ> = scope
                .legs
                .iter()
                .map(|l| l.terms.least_fill.clone())
                .collect();
            let price_ticks: Vec<PosQ> = scope
                .legs
                .iter()
                .map(|l| l.terms.price_tick.clone())
                .collect();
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
                check_fills_against_fee_schedules(
                    &cert_books,
                    &cert_fills,
                    &caps,
                    &schedules_by_leg
                ),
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

                // Native order sequence only; no fill law has been supplied for a fragility claim.
                let fragility_order = (0..decided_legs.len()).collect();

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
    // The source gap is an acquisition obligation. Its value and duration require evidence.
    let voi_net = None;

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
    let eval_at = config
        .evaluation_time
        .clone()
        .or_else(|| view.current_utc())
        .ok_or_else(|| "view lacks UTC timestamp for dated venue term evaluation".to_owned())?;
    let mut assembled_legs = Vec::with_capacity(legs_spec.len());
    let mut notionals = Vec::with_capacity(legs_spec.len());

    for (origin, agreement) in legs_spec {
        if view.is_in_maintenance(origin) {
            return Err(format!("origin {origin} is in maintenance"));
        }
        let listing = view.listing(agreement);
        let terms = resolve_listing_terms(view, &pool_ctx, origin, listing.as_ref(), &eval_at)
            .map_err(|reason| format!("terms for {origin} unresolved: {reason}"))?;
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
    Ok(evaluate_scope(&scope, view, &pool_ctx, None, &room, config))
}

/// The production decision path: current native inventory, one joint sparse portfolio, and exact
/// static/funding/capacity certificates. Conditional scope reports never select production acts.
///
/// An optional assessment is an authenticated replay capability. Supply its
/// borrowed `view()` as `view`; a separately constructed View, even at the same
/// numbered cut, does not carry that authentication. The shadow uses the cut's
/// recorded time. Neither an invalid capability nor a shadow valuation failure
/// prevents the independent exact-only result from being returned.
pub fn decide_view(
    view: &View,
    corpus: &Corpus,
    assessment: Option<&ShadowAssessment>,
    config: &DecideConfig,
) -> DecisionSummary {
    let start = Instant::now();
    let at = config
        .evaluation_time
        .clone()
        .or_else(|| view.current_utc());
    let (economic, shadow) = match at.as_ref() {
        Some(at) => {
            let input = crate::economic::compile_view(view, corpus, at);
            let shadow = assessment.map(|assessment| {
                if !std::ptr::eq(view, assessment.view()) {
                    return Err("shadow requires the assessment's authenticated View".into());
                }
                if view.current_utc().as_ref() != Some(at) {
                    return Err("shadow evaluation time differs from its evidence cut".into());
                }
                crate::economic::shadow::decide(view, corpus, &input, assessment)
            });
            (Some(crate::economic::decide_input_owned(input)), shadow)
        }
        None => (
            None,
            assessment.map(|_| Err("shadow evidence cut has no recorded UTC time".into())),
        ),
    };
    let active_full_books = view
        .books()
        .iter()
        .filter(|((origin, key), _)| {
            !view.is_in_maintenance(origin) && !view.payout_fixes().contains_key(key)
        })
        .count();
    let mut unpriced_by_reason = BTreeMap::new();
    if at.is_none() {
        unpriced_by_reason.insert("no_evaluation_time", active_full_books);
    }
    DecisionSummary {
        cut: view.cut_u64(),
        active_full_books,
        scopes_evaluated: 0,
        certified_surplus: 0,
        provably_dead: 0,
        open_gaps: 0,
        refuted: 0,
        rejected: 0,
        unpriced_by_reason,
        ranked_moves: Vec::new(),
        economic,
        shadow,
        decisions: Vec::new(),
        total_elapsed_us: start.elapsed().as_micros(),
    }
}

/// Explicit compatibility inspection of historical local models. This is outside production
/// selection; callers needing a funded joint decision use `decide_view`.
pub fn inspect_scopes(
    view: &View,
    corpus: &Corpus,
    latent_ctx: Option<(&Latent, &LatentState)>,
    config: &DecideConfig,
) -> DecisionSummary {
    let t_start = Instant::now();
    let pool_ctx = build_pool_context(view);
    let room = effective_loss_room(view, &pool_ctx, config);
    let eval_at_opt = config
        .evaluation_time
        .clone()
        .or_else(|| view.current_utc());

    // Index all listings by scoped key for O(log N) lookup.
    let mut listings_by_key: BTreeMap<(Vec<u8>, Vec<u8>), Listing> = BTreeMap::new();
    for listing in view.listings() {
        listings_by_key.insert(scoped_key(listing.agreement.id()), listing);
    }

    let mut active_full_books = 0usize;
    let mut unpriced_by_reason: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut scopes: Vec<AssembledScope> = Vec::new();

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
        let Some(ref eval_at) = eval_at_opt else {
            tally_unpriced(&mut unpriced_by_reason, "no_evaluation_time");
            continue;
        };
        let terms = match resolve_listing_terms(view, &pool_ctx, origin, listing_opt, eval_at) {
            Ok(terms) => terms,
            Err(reason) => {
                tally_unpriced(&mut unpriced_by_reason, reason);
                continue;
            }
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
                                terms: terms.clone(),
                                inst_book: ask_only,
                            },
                            AssembledLeg {
                                origin: origin.clone(),
                                listing_code: code,
                                listing_agreement: book.listing.clone(),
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
            let Some(ref eval_at) = eval_at_opt else {
                valid = false;
                tally_unpriced(&mut unpriced_by_reason, "no_evaluation_time");
                break;
            };
            let terms = match resolve_listing_terms(view, &pool_ctx, &org, Some(&listing), eval_at)
            {
                Ok(terms) => terms,
                Err(reason) => {
                    valid = false;
                    tally_unpriced(&mut unpriced_by_reason, reason);
                    break;
                }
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
                    if let Some(ref eval_at) = eval_at_opt {
                        // A book whose terms are refused here was already counted, under its
                        // reason, when the active books were walked.
                        if let Ok(terms) =
                            resolve_listing_terms(view, &pool_ctx, origin, listing_opt, eval_at)
                        {
                            if let Some(inst_book) = convert_book(book, &terms) {
                                active_indices.push((
                                    l_idx,
                                    origin.clone(),
                                    book,
                                    terms,
                                    inst_book,
                                ));
                            }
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
        let legs: Vec<AssembledLeg> = active_indices
            .into_iter()
            .map(|(_, origin, book, terms, inst_book)| AssembledLeg {
                origin,
                listing_code: String::from_utf8_lossy(book.listing.id().code()).into_owned(),
                listing_agreement: book.listing.clone(),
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
    let mut certified_surplus = 0usize;
    let mut provably_dead = 0usize;
    let mut open_gaps = 0usize;
    let mut refuted = 0usize;
    let mut rejected = 0usize;

    for scope in &scopes {
        let dec = evaluate_scope(scope, view, &pool_ctx, latent_ctx, &room, config);
        match dec.status {
            ScopeStatus::CertifiedSurplus { .. } => certified_surplus += 1,
            ScopeStatus::ProvablyDead { .. } => provably_dead += 1,
            ScopeStatus::OpenGap { .. } => open_gaps += 1,
            ScopeStatus::Refuted { .. } => refuted += 1,
            ScopeStatus::Rejected { .. } => rejected += 1,
        }
        decisions.push(dec);
    }

    let economic = eval_at_opt.as_ref().map(|at| {
        let input = crate::economic::compile_view(view, corpus, at);
        crate::economic::decide_input(&input)
    });
    let ranked_moves = Vec::new();

    DecisionSummary {
        cut: view.cut_u64(),
        active_full_books,
        scopes_evaluated: decisions.len(),
        certified_surplus,
        provably_dead,
        open_gaps,
        refuted,
        rejected,
        unpriced_by_reason,
        ranked_moves,
        economic,
        shadow: None,
        decisions,
        total_elapsed_us: t_start.elapsed().as_micros(),
    }
}

/// Convert a certified, funded `ScopeDecision` into canonical `capture::orders` JSON submission
/// payloads ordered by `fragility_order`, delegating venue wire syntax strictly to
/// [`intake::order_wire::encode_order_submission`] (zero hardcoded venue endpoints or decimals).
pub fn build_order_submissions(
    decision: &ScopeDecision,
    view: &View,
    at: &UtcInstant,
    deadline_monotonic_ns: u64,
    id_prefix: &str,
) -> Result<Vec<Vec<u8>>, String> {
    if matches!(
        decision.kind,
        ScopeKind::CrossedBook | ScopeKind::CompiledSharedValue { .. }
    ) {
        return Err("scope does not establish executable native payoff support".to_owned());
    }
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
        let intent = OutboundOrderIntent {
            origin: leg.origin.clone(),
            account: leg.account.clone(),
            client_order_id: format!("{id_prefix}-{seq_idx}"),
            listing_code: leg.listing_code.clone(),
            intent: view::OrderIntent::from_two_way_side(leg.side),
            qty: leg.qty.clone(),
            limit_price: leg.limit_price.clone(),
            worst_debit: leg.worst_debit.clone(),
            worst_loss: leg.worst_loss.clone(),
            time_in_force: TimeInForce::ImmediateOrCancel,
            post_only: false,
            deadline_monotonic_ns,
        };
        payloads.push(encode_order_submission(view, &intent, at)?);
    }
    Ok(payloads)
}

/// Emit the jointly checked native selection through the existing source-declared wire encoder.
/// A static completed-portfolio valuation alone cannot authorize a growth act. Custody still
/// recomputes native funding, source conservation, shared capacity and the current loss word.
pub fn build_economic_order_submissions(
    decision: &crate::economic::EconomicDecision,
    view: &View,
    at: &UtcInstant,
    deadline_monotonic_ns: u64,
    id_prefix: &str,
) -> Result<Vec<Vec<u8>>, String> {
    if decision.cut != view.cut_u64() {
        return Err(
            "economic decision requires recompilation at the current evidence cut".to_owned(),
        );
    }
    if !decision.admitted || decision.portfolio.is_none() || decision.policy.is_none() {
        return Err("joint growth admission requires conserved cash, all-fill-path funding and a source-bound release/transition policy".to_owned());
    }
    decision
        .selected
        .iter()
        .enumerate()
        .map(|(index, order)| {
            let intent = OutboundOrderIntent {
                origin: order.origin.clone(),
                account: order.account.clone(),
                client_order_id: format!("{id_prefix}-{index}"),
                listing_code: String::from_utf8_lossy(order.listing.id().code()).into_owned(),
                intent: view::OrderIntent::from_two_way_side(order.side),
                qty: order.quantity.clone(),
                limit_price: order.limit_price.clone(),
                worst_debit: order.worst_debit.clone(),
                worst_loss: order.worst_debit.clone(),
                time_in_force: TimeInForce::ImmediateOrCancel,
                post_only: false,
                deadline_monotonic_ns,
            };
            encode_order_submission(view, &intent, at)
        })
        .collect()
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
