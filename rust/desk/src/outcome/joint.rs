//! The decision at one cut: one portfolio over every alternative of every scope's menu and every
//! working order, of greatest worst-case expected log growth over the credal set, against
//! holding (ACCEPTANCE C2).
//!
//! Every scope is a factor of the joint worlds: its own worlds, the wealth its held claims carry
//! at each, and one leg per order of every column on it, with a fill bit the adversary chooses
//! within the credal set. A column is an act at one unit (one least fill of a single order, the
//! greatest common unit of a basket's orders); its quantity in units is the decision. Pool
//! budgets, shared displayed depth (each route and each resource counted once across every
//! column), and each column's units are the portfolio rows. A working order is a column held at
//! one unit: cancelling it is choosing less.
//!
//! Capital has a time value. Every flow is valued now at its release: execution flows at once,
//! a claim's award at its declared close, settlement timer and payment business days (and, in a
//! world where the claim's fallback delays it, the fallback's days), discounted at the rate of
//! the pool it lands in. That rate is the pool's measured shadow price of capital per second:
//! the budget-row duals the desk's own decisions recorded, summed over the time they span. While
//! capital never binds it is zero, because freed cash would sit idle; once it binds, holding a
//! claim to a distant settlement costs what its capital would have earned (λ_v τ), and an
//! unwind that frees it competes on that. A claim with no declared close has no release time:
//! where its pool's rate is positive, its capital is worth nothing now.
//!
//! The comparison with holding is at one precision, the value of the smallest price increment
//! on the smallest order any column can send: a difference in growth below what a tick on a
//! least fill is worth has no executable meaning. Both brackets are held to it, and the joint
//! search stops within it. Evidence-based action requires a certified gain
//! over the incumbent under the same joint law.

mod adverse;
mod incidence;
pub(super) use adverse::Screening;
mod laws;
pub use laws::LawBook;
pub(super) use laws::{ColdTemplate, FillBlock};
mod depth;
pub(super) mod tranche;
mod exposure;
use exposure::ExposureIndex;
pub use exposure::ExposureKey;
mod fast;

use super::{
    credal::{CredalSet, Law, Part},
    menu::{least_role_course, ActKind, Alternative, Menu, Scoped},
    opposite,
    sleeve::{Sleeve, SleeveLedger},
    world::{AssetMark, BankrollState, ClaimEntry, RuleBasisTag, WorldDomain, WorldPoint},
    Due, Leg, Resolution,
};
use exact::factored::joint::{JointAtom, WorldTest};
use exact::{
    factored::{FactoredDomain, FactoredLeg, FactoredScope, FactoredTerm},
    funding::least_fills,
    instant::UtcInstant,
    logarithm::log_interval,
    num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q},
    opt::Opt,
    sparse::{SparseCoefficient, SparseMatrix},
};
use proposer::{
    factored::{envelope::Goal, FactoredProblem, WorstCase},
    qmath::q_floor_on_grid,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, OnceLock,
};
use std::time::{Duration, Instant};
use view::Key;

/// Where a column comes from.
#[derive(Clone, PartialEq, Eq)]
pub enum Source {
    /// An alternative of a scope's menu.
    Menu { scope: usize, alternative: usize },
    /// A working order of the bankroll, in the scope its listing is in.
    Working { scope: usize, order: usize },
}

/// One column: an act at one unit, how many units it can take, and how many holding keeps.
#[derive(Clone)]
pub struct Column {
    pub source: Source,
    native: Arc<NativeColumn>,
}

/// A cut can move a column without copying the order, its quantity or
/// its pool postings. All three are bound under the same funding identity.
pub struct NativeColumn {
    spot: OnceLock<Box<SpotProfile>>,
    pub debits: Debits,
    pub kind: ActKind,
    /// When true, `unit[0]` probes first and `unit[1..]` fire strictly contingent on parent fill.
    pub sequential: bool,
    /// The act's orders at one unit.
    pub unit: Vec<Leg>,
    pub units: Q,
    pub hold: Q,
}

impl std::ops::Deref for Column {
    type Target = NativeColumn;

    fn deref(&self) -> &NativeColumn {
        &self.native
    }
}

/// Per-scope `#![no_std]` tail-solvency check context retained only for scopes that hold at
/// least one unbounded `MeasuredAward` (`upper == None`). Empty for all bounded scopes.
#[derive(Clone)]
struct TailScopeCheck {
    domain: Arc<WorldDomain>,
    held_signed: Vec<Q>,
    /// `(column_idx, claim_idx, signed_unit_contracts)` for every leg touching this scope.
    col_legs: Vec<(usize, usize, Q)>,
}

/// Per-column leg payoff tables for one mark-endpoint set of a compact-void scope's `WorldMdd`.
#[derive(Clone)]
struct MddColLegs {
    column: usize,
    /// `(claim_idx, payoff_by_mdd_symbol)` for each leg bound to a scope claim.
    claim_legs: Vec<(usize, Vec<Q>)>,
    /// World-independent legs (e.g. delivery/transfer legs).
    unscoped: Vec<Q>,
}

/// Per-mark-endpoint exact payoff tables for one compact-void-basis scope's symbolic `WorldMdd`.
#[derive(Clone)]
struct MddMarkTable {
    /// Per-held-claim exact payoff table (indexed by `mdd.outcomes()` symbol) in `wealth_scale` units.
    held_payoffs: BTreeMap<usize, Vec<Q>>,
    col_legs: Vec<MddColLegs>,
}

/// Per-scope exact ROMDD solvency monitor retained strictly for scopes whose `WorldDomain`
/// carries a compact `O(|seeds| + |distinct_outcomes|*N)` void basis (`compact_void_basis == true`)
/// so `domain.mdd` holds symbolic `2^N` partial-void worlds beyond `domain.worlds`.
#[derive(Clone)]
struct MddScopeCheck {
    domain: Arc<WorldDomain>,
    factored_scope_idx: usize,
    per_mark: Vec<MddMarkTable>,
}

/// A decision problem assembled from a cut's scopes, ready for the factored search.
#[derive(Clone)]
pub struct Joint {
    version: Arc<()>,
    classifications: Arc<[Sleeve]>,
    exposure: Arc<ExposureIndex>,
    depth: Arc<depth::Depth>,
    projected: Arc<adverse::Projection>,
    pub problem: FactoredProblem,
    pub columns: Arc<Vec<Column>>,
    /// Holding: every column's units when nothing new is done.
    pub hold: Arc<Vec<Q>>,
    /// The bankroll, in the numeraire, that wealth is counted in units of.
    pub bankroll: PosQ,
    /// Exact power-of-two numeraire unit dividing every cash flow inside `problem.domain`.
    /// Preserves log(W(x)/W(hold)) and solvency identically while eliminating multi-limb
    /// dust denominators from bankroll sums across crypto/fiat pools.
    pub wealth_scale: PosQ,
    /// The precision of the comparison with holding, in wealth-scale units.
    pub precision: Q,
    /// Alternatives, orders and laws not in the problem, by reason.
    pub refusals: BTreeMap<String, u64>,
    /// Each pool's budget row among the portfolio rows; `None` where no column draws on it.
    pub pool_rows: Vec<Option<usize>>,
    /// Latest stated release across all filled outcomes of each column.
    /// Unknown if a reachable release has no stated date.
    pub release: Vec<Option<Q>>,
    /// Scopes containing unbounded `MeasuredAward` claims checked via `#![no_std]`
    /// `WorldDomain::check_tail_solvency` before certifying any non-empty portfolio change.
    tail_checks: Arc<[TailScopeCheck]>,
    /// Scopes carrying a compact `O(|seeds| + |distinct_outcomes|*N)` void basis whose full `2^N`
    /// partial-void closure lives symbolically in `WorldGrid::mdd` and is enforced live via
    /// `Joint::verify_mdd_solvency` (`WorldMdd::minimize_linear_sparse`).
    mdd_checks: Arc<[MddScopeCheck]>,
    /// Closing `SellLong` columns on unbounded claims under unresolved finite truncation, locked
    /// at `hold` so finite truncation can never falsely justify prematurely selling an open tail.
    blocked_unbounded_close: Arc<BTreeSet<usize>>,
}

impl Joint {
    /// Verify `#![no_std]` tail-ray solvency (`exact::certificate::check_multi_basis_payoff_infimum`)
    /// across every scope containing an unbounded `MeasuredAward` (`upper == None`).
    pub fn verify_tail_solvency(&self, units: &[Q]) -> Result<(), String> {
        if self.tail_checks.is_empty() {
            return Ok(());
        }
        if units.len() != self.columns.len() {
            return Err("wrong portfolio dimension for tail solvency check".into());
        }
        for scope in self.tail_checks.iter() {
            let mut signed = scope.held_signed.clone();
            for (col, claim_idx, unit_signed) in &scope.col_legs {
                let qty = &units[*col];
                if !qty.is_zero() {
                    signed[*claim_idx] = signed[*claim_idx].add(&qty.mul(unit_signed));
                }
            }
            scope.domain.check_tail_solvency(&signed)?;
        }
        Ok(())
    }

    /// Verify exact `2^N` partial-void solvency and `CertifiedSurplus` dominance over `WorldGrid::mdd`
    /// (`WorldMdd::minimize_linear_sparse`) for every scope carrying a compact void basis.
    pub fn verify_mdd_solvency(&self, units: &[Q], tier: Option<Tier>) -> Result<(), String> {
        if self.mdd_checks.is_empty() {
            return Ok(());
        }
        if units.len() != self.columns.len() {
            return Err("wrong portfolio dimension for ROMDD solvency check".into());
        }
        let check_surplus = tier == Some(Tier::CertifiedSurplus);
        let mut total_shortfall = Q::zero();
        let mut changed_shortfall = Q::zero();
        for scope in self.mdd_checks.iter() {
            let has_change = scope
                .per_mark
                .iter()
                .any(|mt| mt.col_legs.iter().any(|cl| units[cl.column] != self.hold[cl.column]));
            let has_exposure = has_change
                || scope.per_mark.iter().any(|mt| {
                    !mt.held_payoffs.is_empty()
                        || mt.col_legs.iter().any(|cl| !units[cl.column].is_zero())
                });
            if !has_exposure {
                continue;
            }
            let n_outcomes = scope.domain.mdd.outcomes().len();
            let fscope = &self.problem.domain.scopes[scope.factored_scope_idx];
            // Exact finite-world worst-case scope wealth at `units` (matching `exact::factored::wealth_range`).
            let mut min_worlds: Option<Q> = None;
            for w in 0..fscope.worlds {
                let mut val = fscope.base[w].add(&fscope.continuation[w]);
                for leg in &fscope.legs {
                    let qty = &units[leg.column];
                    if !qty.is_zero() {
                        let flow = qty.mul(&leg.cash[w]);
                        if flow.is_negative() {
                            val = val.add(&flow);
                        }
                    }
                }
                min_worlds = match min_worlds {
                    None => Some(val),
                    Some(prev) => Some(prev.min(&val)),
                };
            }
            let min_worlds = min_worlds.ok_or("mdd solvency: scope has no finite worlds")?;
            // Exact `2^N`-void ROMDD worst-case scope wealth across all mark-endpoint combos.
            let mut min_mdd: Option<Q> = None;
            for mt in &scope.per_mark {
                let mut active = mt.held_payoffs.clone();
                let mut const_loss = Q::zero();
                for cl in &mt.col_legs {
                    let qty = &units[cl.column];
                    if qty.is_zero() {
                        continue;
                    }
                    for (claim_idx, unit_table) in &cl.claim_legs {
                        let entry = active
                            .entry(*claim_idx)
                            .or_insert_with(|| vec![Q::zero(); n_outcomes]);
                        for (slot, unit_cash) in entry.iter_mut().zip(unit_table) {
                            let flow = qty.mul(unit_cash);
                            if flow.is_negative() {
                                *slot = slot.add(&flow);
                            }
                        }
                    }
                    for unit_cash in &cl.unscoped {
                        let flow = qty.mul(unit_cash);
                        if flow.is_negative() {
                            const_loss = const_loss.add(&flow);
                        }
                    }
                }
                let (mdd_val, _) = scope
                    .domain
                    .mdd
                    .minimize_linear_sparse(&active)
                    .ok_or("mdd solvency: scope ROMDD is empty")?;
                let val = mdd_val.add(&const_loss);
                min_mdd = match min_mdd {
                    None => Some(val),
                    Some(prev) => Some(prev.min(&val)),
                };
            }
            let min_mdd = min_mdd.ok_or("mdd solvency: scope has no mark endpoints")?;
            if min_mdd.compare(&min_worlds) == Cmp::Less {
                let gap = min_worlds.sub(&min_mdd);
                total_shortfall = total_shortfall.add(&gap);
                if has_change {
                    changed_shortfall = changed_shortfall.add(&gap);
                }
            }
            if check_surplus && has_change {
                    let mut min_worlds_diff: Option<Q> = None;
                    for w in 0..fscope.worlds {
                        let mut diff = Q::zero();
                        for leg in &fscope.legs {
                            let delta = units[leg.column].sub(&self.hold[leg.column]);
                            if !delta.is_zero() {
                                let flow = delta.mul(&leg.cash[w]);
                                if flow.is_negative() {
                                    diff = diff.add(&flow);
                                }
                            }
                        }
                        min_worlds_diff = match min_worlds_diff {
                            None => Some(diff),
                            Some(prev) => Some(prev.min(&diff)),
                        };
                    }
                    let min_worlds_diff =
                        min_worlds_diff.ok_or("mdd certified surplus: scope has no finite worlds")?;
                    let mut min_mdd_diff: Option<Q> = None;
                    for mt in &scope.per_mark {
                        let mut diff_active: BTreeMap<usize, Vec<Q>> = BTreeMap::new();
                        let mut const_diff = Q::zero();
                        for cl in &mt.col_legs {
                            let delta = units[cl.column].sub(&self.hold[cl.column]);
                            if delta.is_zero() {
                                continue;
                            }
                            for (claim_idx, unit_table) in &cl.claim_legs {
                                let entry = diff_active
                                    .entry(*claim_idx)
                                    .or_insert_with(|| vec![Q::zero(); n_outcomes]);
                                for (slot, unit_cash) in entry.iter_mut().zip(unit_table) {
                                    let flow = delta.mul(unit_cash);
                                    if flow.is_negative() {
                                        *slot = slot.add(&flow);
                                    }
                                }
                            }
                            for unit_cash in &cl.unscoped {
                                let flow = delta.mul(unit_cash);
                                if flow.is_negative() {
                                    const_diff = const_diff.add(&flow);
                                }
                            }
                        }
                        let (mdd_val, _) = scope
                            .domain
                            .mdd
                            .minimize_linear_sparse(&diff_active)
                            .ok_or("mdd certified surplus: scope ROMDD is empty")?;
                        let val = mdd_val.add(&const_diff);
                        min_mdd_diff = match min_mdd_diff {
                            None => Some(val),
                            Some(prev) => Some(prev.min(&val)),
                        };
                    }
                    let min_mdd_diff = min_mdd_diff
                        .ok_or("mdd certified surplus: scope has no mark endpoints")?;
                    if min_mdd_diff.compare(&min_worlds_diff) == Cmp::Less {
                        return Err(
                            "mdd certified surplus: partial-void world degrades surplus below compact world grid"
                                .into(),
                        );
                    }
            }
        }
        if total_shortfall.is_positive() {
            let (low_finite, _) = exact::factored::wealth_range(&self.problem.domain, units);
            if !low_finite.sub(&total_shortfall).is_positive() {
                return Err("mdd solvency: partial-void world breaches positive wealth".into());
            }
        }
        if changed_shortfall.is_positive() {
            return Err(
                "mdd solvency: partial-void world lies strictly below compact world grid".into(),
            );
        }
        Ok(())
    }

    /// Same retained coordinates for all prices and residual resizes of this cut.
    pub fn classifications(&self) -> Arc<[Sleeve]> {
        self.classifications.clone()
    }

    pub fn projected_columns(&self) -> usize {
        self.projected.columns()
    }

    pub fn adverse_world(&self, listing: &Key) -> Option<usize> {
        self.projected.world(listing)
    }

    /// Exact native-depth conflict check against the assembled cut's inventory.
    pub fn shared_depth_available(&self, units: &[Q]) -> Result<bool, String> {
        if units.len() != self.columns.len() {
            return Err("wrong portfolio dimension".into());
        }
        self.depth
            .conflict(units)
            .map(|c| c.is_empty())
            .map_err(|e| e.to_string())
    }
}

/// Largest power of two at most `total` (or `2^-k <= total` when `total < 1`), so
/// `total / scale` lies in `[1, 2)` while keeping a 1-limb denominator across all cash flows.
fn power_of_two_scale(total: &PosQ) -> Result<PosQ, String> {
    let target = total.to_q();
    if target.compare(&Q::one()) != Cmp::Less {
        let mut k = 0u32;
        loop {
            let next_k = k.checked_add(1).ok_or("wealth scale overflow")?;
            let next = PosQ::whole(two_to(next_k)).to_q();
            if next.compare(&target) == Cmp::Greater {
                return Ok(PosQ::whole(two_to(k)));
            }
            k = next_k;
        }
    } else {
        let mut k = 1u32;
        loop {
            let unit = PosQ::of(PosMag::one(), two_to(k));
            if unit.to_q().compare(&target) != Cmp::Greater {
                return Ok(unit);
            }
            k = k.checked_add(1).ok_or("wealth scale underflow")?;
        }
    }
}

/// Which certificate a decision to act rests on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tier {
    /// Better than holding over every law of the joint worlds: no evidence used.
    CertifiedSurplus,
    /// Better than holding over the credal set's laws.
    CredalGrowth,
}

/// The decision at one cut.
#[derive(Clone)]
pub struct Decision {
    /// `None` where holding is kept.
    pub tier: Option<Tier>,
    /// Units of every column the decision takes (holding's where it holds).
    pub units: Arc<Vec<Q>>,
    /// Native coordinates differing from holding, in replay order.
    pub changed: Vec<usize>,
    /// The worst cases of what is taken and of holding; `None` where the cut offers no act at
    /// all, so holding is all there is and nothing is compared.
    pub chosen: Option<Arc<WorstCase>>,
    pub holding: Option<Arc<WorstCase>>,
    /// Exact certified same-law log-growth lower bound `inf_{P in K} E_P[log(W_chosen / W_hold)]`
    /// when `hold` varies across `Γ` and same-law dominance certified the act.
    pub same_law_lower: Option<Q>,
    /// Upper bound across executable allocations, distinct from a single law's value.
    pub portfolio_upper: Option<Q>,
    /// Joint worlds generated for the search, and its rounds.
    pub generated: usize,
    pub rounds: usize,
    pub refusals: BTreeMap<String, u64>,
    /// The shadow price of every portfolio row at the searched portfolio: the growth one more
    /// unit of the row's bound would add. Empty where nothing was searched.
    pub prices: Arc<Vec<Q>>,
    /// True when a hard wall-clock search budget expired and the decision held cleanly so the
    /// decider could re-decide on fresh evidence instead of one solve owning the process.
    pub timed_out: bool,
    /// A prior funded comparison survived interruption of a later rate solve.
    /// Replay stops after this many fully certified rate iterations.
    pub interrupted_after: Option<usize>,
    /// Exact `cash_difference_floor` scaled to numeraire units when a decision was solved on a
    /// strict connected component and lifted onto a full-cut reference `Joint` whose domain holds
    /// the full cut's (or active cut's) credal rows rather than the component's branch rows.
    pub chosen_cash_floor: Option<Q>,
}

fn positive(q: &Q) -> Result<PosQ, String> {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Ok(size.clone()),
        Q::Zero | Q::Of { .. } => Err("a positive quantity was expected".into()),
    }
}

fn positive_or_none(q: &Q) -> Option<PosQ> {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Some(size.clone()),
        Q::Zero | Q::Of { .. } => None,
    }
}

fn whole(q: &Q) -> Result<PosMag, String> {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } if size.denom().is_one() => Ok(size.numer().clone()),
        Q::Zero | Q::Of { .. } => Err("a positive whole count was expected".into()),
    }
}

/// Greatest common divisor by Euclid on `Mag::div_rem`.
fn gcd(a: &PosMag, b: &PosMag) -> PosMag {
    let mut x = a.clone();
    let mut y = b.clone();
    loop {
        let rem = x.as_mag().div_rem(&y).rem;
        match PosMag::from_mag(rem) {
            Some(r) => {
                x = y;
                y = r;
            }
            None => return y,
        }
    }
}

/// An alternative's legs at one unit — each order's quantity divided by the greatest common
/// count of least fills across its orders — and how many units the alternative is.
fn unit_of(legs: &[Leg], lots: &[PosQ]) -> Result<(Vec<Leg>, Q), String> {
    if let Some(plan) = legs.iter().find_map(|leg| leg.quote.as_ref()) {
        if legs.iter().any(|leg| !leg.quote.as_ref().is_some_and(|other| std::sync::Arc::ptr_eq(plan, other))) {
            return Err("inconsistent quotation exercise rights".into());
        }
        return Ok((legs.to_vec(), Q::one()));
    }
    let mut counts = Vec::with_capacity(legs.len());
    for (leg, lot) in legs.iter().zip(lots) {
        let Opt::Some { value } = least_fills(&leg.quantity, lot) else {
            return Err("an order off its least-fill grid".into());
        };
        counts.push(whole(&value)?);
    }
    let mut common = counts.first().ok_or("an act with no orders")?.clone();
    for c in &counts[1..] {
        common = gcd(&common, c);
    }
    let units = PosQ::whole(common);
    let mut unit = Vec::with_capacity(legs.len());
    for leg in legs {
        unit.push(leg.with_quantity(leg.quantity.over(Sign::Pos, &units))?);
    }
    Ok((unit, units.to_q()))
}

/// The value in the numeraire of `amount` of `asset` at `origin` at `world`: the world's mark
/// for a marked asset, the pool's rate otherwise.
fn in_numeraire_marks(
    bankroll: &BankrollState,
    marks: &[AssetMark],
    origin: &str,
    account: Option<&str>,
    asset: &Key,
    amount: &Q,
) -> Result<Q, String> {
    if *asset == bankroll.numeraire {
        return Ok(amount.clone());
    }
    if let Some(mark) = marks.iter().find(|m| &m.asset == asset) {
        return Ok(amount.mul(&mark.rate_in_numeraire));
    }
    let k = bankroll.pool_index(origin, account, asset)?;
    Ok(amount.mul(&bankroll.pools[k].numeraire_rate))
}

fn in_numeraire(
    bankroll: &BankrollState,
    world: &WorldPoint,
    origin: &str,
    account: Option<&str>,
    asset: &Key,
    amount: &Q,
) -> Result<Q, String> {
    in_numeraire_marks(bankroll, &world.asset_marks, origin, account, asset, amount)
}

fn resolution_of(
    domain: &WorldDomain,
    world: &WorldPoint,
    leg: &Leg,
) -> Result<Resolution, String> {
    match leg.law() {
        None | Some(reading::outcome::Law::Exchange(_)) => Ok(Resolution::Pending),
        Some(_) => {
            let i = domain
                .claim_index(&leg.origin, &leg.listing)
                .ok_or("an order's claim is not in its scope's worlds")?;
            Ok(world.resolutions[i].clone())
        }
    }
}

/// The time context of a scope's flows: now, each pool's rate, and the enclosure precision.
struct Clock<'a> {
    now: &'a UtcInstant,
    rates: &'a BTreeMap<view::state::AccountKey, Q>,
    precision: Q,
    zero: Q,
}

/// Seconds until a leg's settlement-due postings are paid at `world`: its claim's release, or
/// a transfer rail's timer and payment days from now.
fn leg_release_at(
    clock: &Clock<'_>,
    claim: Option<&ClaimEntry>,
    tag: Option<&RuleBasisTag>,
    leg: &Leg,
) -> Result<Option<Q>, String> {
    match (claim, tag) {
        (Some(entry), Some(basis)) => release_seconds(clock.now, entry, basis),
        (None, _) | (_, None) => {
            let Some(schedule) = leg.schedule() else {
                return Ok(Some(Q::zero()));
            };
            let mut at = ticks_q(clock.now);
            if let Some(timer) = &schedule.settlement_timer_seconds {
                at = at.add(&timer.mul(&Q::from_u64(NS_PER_SECOND)));
            }
            if let Some(days) = schedule.payment_business_days {
                at = after_business_days(&at, days)?;
            }
            Ok(Some(
                at.sub(&ticks_q(clock.now))
                    .over(Sign::Pos, &positive(&Q::from_u64(NS_PER_SECOND))?),
            ))
        }
    }
}

fn leg_release(
    clock: &Clock<'_>,
    domain: &WorldDomain,
    w: usize,
    leg: &Leg,
) -> Result<Option<Q>, String> {
    match domain.claim_index(&leg.origin, &leg.listing) {
        Some(i) => leg_release_at(
            clock,
            Some(&domain.claims[i]),
            Some(&domain.worlds[w].basis_tags[i]),
            leg,
        ),
        None => leg_release_at(clock, None, None, leg),
    }
}

/// What one unit of `leg` brings at one claim `(resolution, tag)` and mark-endpoint set when it
/// fills whole, valued now, in bankroll units (shared single source of truth for `leg_cash` and
/// `MddScopeCheck`).
fn leg_cash_at(
    bankroll: &BankrollState,
    clock: &Clock<'_>,
    marks: &[AssetMark],
    claim: Option<&ClaimEntry>,
    resolution: &Resolution,
    tag: Option<&RuleBasisTag>,
    leg: &Leg,
) -> Result<(Q, Option<Q>), String> {
    let (postings, _) = least_role_course(leg, &leg.quantity, resolution)?;
    let release = leg_release_at(clock, claim, tag, leg)?;
    let mut cash = Q::zero();
    for p in &postings {
        let value =
            in_numeraire_marks(bankroll, marks, &p.origin, leg.account.as_deref(), &p.asset, &p.amount)?;
        let rate = rate_of(clock.rates, &p.origin, leg.account.as_deref(), &p.asset, &clock.zero);
        let now = match p.due {
            Due::Execution | Due::Epoch => value,
            Due::Settlement(_) => discounted(&value, release.as_ref(), rate, &clock.precision)?,
        };
        cash = cash.add(&now);
    }
    if leg.closing {
        let held = opposite(leg.side);
        let forgone = match resolution {
            Resolution::Determined(unit) => Some(leg.award(held, &leg.quantity, unit)?),
            Resolution::Pending | Resolution::VoidRefund => None,
        };
        if let Some(award) = forgone {
            let asset = leg.asset()?;
            let value =
                in_numeraire_marks(bankroll, marks, &leg.origin, leg.account.as_deref(), &asset, &award)?;
            let rate = rate_of(clock.rates, &leg.origin, leg.account.as_deref(), &asset, &clock.zero);
            cash = cash.add(&discounted(&value.neg(), release.as_ref(), rate, &clock.precision)?);
        }
    }
    Ok((cash, release))
}

/// What one unit of `leg` brings at world `w` when it fills whole, valued now, in bankroll
/// units: every posting of its least-favourable role at its limit, each at its release
/// discounted at its pool's rate, less, for an order that closes a held claim, the award that
/// claim would have paid at its release.
fn leg_cash(
    bankroll: &BankrollState,
    clock: &Clock<'_>,
    domain: &WorldDomain,
    w: usize,
    leg: &Leg,
) -> Result<(Q, Option<Q>), String> {
    let world = &domain.worlds[w];
    let resolution = resolution_of(domain, world, leg)?;
    let (claim, tag) = match domain.claim_index(&leg.origin, &leg.listing) {
        Some(i) => (Some(&domain.claims[i]), Some(&world.basis_tags[i])),
        None => (None, None),
    };
    leg_cash_at(bankroll, clock, &world.asset_marks, claim, &resolution, tag, leg)
}

/// With zero scarcity rates, cash depends on the native order, settlement
/// coordinate, conversion marks and normalization. Native columns are only
/// transported under same_funding_structure. A grid can be reused with new
/// claim metadata, so verify every leg's coordinate and rebind its release.
struct SpotProfile {
    grid: std::sync::Weak<super::world::WorldGrid>,
    scale: PosQ,
    claims: Vec<Option<usize>>,
    cash: Vec<Vec<Q>>,
    credit: std::sync::Mutex<Option<LotCredit>>,
}

// The normalized payment for one lot is independent of settlement, the
// quote's contact probability, the current clock and capital scarcity.
// Those inputs are reapplied even when the payment itself is unchanged.
struct LotCredit {
    scale: PosQ,
    lot: Q,
    quoted: PosQ,
    amount: Q,
    normalized: Q,
}

fn lot_credit(
    profile: Option<&SpotProfile>,
    amount: &Q,
    lot: &Q,
    quoted: &PosQ,
    scale: &PosQ,
) -> Result<(Q, bool), String> {
    let mut saved = profile.map(|p| p.credit.lock().map_err(|_| "credit memo poisoned")).transpose()?;
    if let Some(row) = saved.as_ref().and_then(|slot| slot.as_ref()) {
        if row.quoted == *quoted && row.lot == *lot && row.scale == *scale && row.amount == *amount {
            return Ok((row.normalized.clone(), true));
        }
    }
    let normalized = amount.mul(&lot.over(Sign::Pos, &quoted.times(scale)));
    if let Some(slot) = saved.as_mut() {
        **slot = Some(LotCredit {
            scale: scale.clone(), lot: lot.clone(), quoted: quoted.clone(),
            amount: amount.clone(), normalized: normalized.clone(),
        });
    }
    Ok((normalized, false))
}

impl SpotProfile {
    fn current(&self, domain: &WorldDomain, scale: &PosQ, legs: &[Leg]) -> bool {
        self.scale == *scale
            && self.grid.ptr_eq(&domain.grid_identity())
            && self.claims.iter().copied().eq(legs.iter().map(|leg| {
                domain.claim_index(&leg.origin, &leg.listing)
            }))
    }
}

/// A delivery settles at execution in exactly two assets. Other marks
/// cannot change its postings. Reuse the exact value for the same two
/// rates while retaining the full joint world order in the certificate.
fn leg_profile(
    bankroll: &BankrollState,
    total: &PosQ,
    clock: &Clock<'_>,
    domain: &WorldDomain,
    leg: &Leg,
    compiled: Option<&CompiledOrder>,
) -> Result<(Vec<Q>, Option<Q>), String> {
    // Only a claim paying the numeraire with zero scarcity price has
    // time- and mark-independent cash. Recompute release even on a hit.
    let memo = if let Some(order) = compiled {
        let asset = leg.asset()?;
        let rate = rate_of(clock.rates, &leg.origin, leg.account.as_deref(), &asset, &clock.zero);
        (asset == bankroll.numeraire && rate.is_zero()).then_some(&order.cash)
    } else {
        None
    };
    let mut fresh = BTreeMap::new();
    let mut cash: Vec<Q> = Vec::with_capacity(domain.worlds.len());
    let mut latest = Some(Q::zero());
    let pair = match leg.venue().map(|v| &**v) {
        Some(crate::markout::cash::Venue::Delivery(_, exchange)) if domain.claims.is_empty() => {
            Some((view::scoped_key(exchange.base.id()), view::scoped_key(exchange.quote.id())))
        }
        _ => None,
    };
    let mut seen: Vec<(_, usize)> = Vec::new();
    for (w, world) in domain.worlds.iter().enumerate() {
        if let Some((base, quote)) = &pair {
            let mark = |key: &view::Key| world.asset_marks.iter().find(|m| &m.asset == key);
            let rates = (mark(base), mark(quote));
            if let Some((_, prior)) = seen.iter().find(|(key, _)| *key == rates) {
                cash.push(cash[*prior].clone());
                continue;
            }
            seen.push((rates, w));
        }
        let (value, release) = if let Some(cache) = memo {
            let resolution = resolution_of(domain, world, leg)?;
            let known = cache.get().and_then(|rows| {
                let i = rows.partition_point(|(key, _)| key < &resolution);
                rows.get(i).filter(|(key, _)| key == &resolution).map(|(_, cash)| cash)
            });
            if let Some(value) = known.or_else(|| fresh.get(&resolution)) {
                (value.clone(), leg_release(clock, domain, w, leg)?)
            } else {
                let result = leg_cash(bankroll, clock, domain, w, leg)?;
                fresh.insert(resolution, result.0.clone());
                result
            }
        } else {
            leg_cash(bankroll, clock, domain, w, leg)?
        };
        cash.push(value.over(Sign::Pos, total));
        latest = latest.zip(release).map(|(a, b)| a.max(&b));
    }
    if let Some(cache) = memo {
        cache.get_or_init(|| fresh.into_iter().collect());
    }
    Ok((cash, latest))
}

/// The wealth the scope's held claims carry at world `w`, valued now at their release, in
/// bankroll units.
fn held_wealth(
    bankroll: &BankrollState,
    total: &PosQ,
    clock: &Clock<'_>,
    menu: &Menu,
    domain: &WorldDomain,
    w: usize,
) -> Result<Q, String> {
    let world = &domain.worlds[w];
    let mut wealth = Q::zero();
    for &h in &menu.holdings {
        let held = &bankroll.holdings[h];
        let i = domain
            .claim_index(&held.origin, &held.holding.listing)
            .ok_or("a held claim is not in its scope's worlds")?;
        let paid = match &world.resolutions[i] {
            Resolution::Determined(unit) => {
                held.settlement
                    .pay(held.holding.side, &held.holding.quantity, unit)?
            }
            Resolution::VoidRefund => held.principal_basis.clone(),
            Resolution::Pending => {
                return Err("a held claim is unresolved at the decision's horizon".into())
            }
        };
        let asset = view::scoped_key(held.settlement.asset.id());
        let value = in_numeraire(bankroll, world, &held.origin, Some(&held.account), &asset, &paid)?;
        let release = release_seconds(clock.now, &domain.claims[i], &world.basis_tags[i])?;
        let rate = rate_of(clock.rates, &held.origin, Some(&held.account), &asset, &clock.zero);
        wealth = wealth.add(&discounted(&value, release.as_ref(), rate, &clock.precision)?);
    }
    Ok(wealth.over(Sign::Pos, total))
}

// classified(wire_fact): nanoseconds in a second and in a day of the UTC clock
const NS_PER_SECOND: u64 = 1_000_000_000;
// classified(wire_fact): seconds in a UTC day
const SECONDS_PER_DAY: u64 = 86_400;
// classified(wire_fact): 1970-01-01, day 0 of the UTC clock, was a Thursday (Monday = 0)
const EPOCH_WEEKDAY: u64 = 3;
// classified(wire_fact): Saturday and Sunday are weekdays 5 and 6 counting Monday as 0
const FIRST_WEEKEND_DAY: u64 = 5;
// classified(wire_fact): seven days in a week
const DAYS_PER_WEEK: u64 = 7;

fn ticks_q(at: &UtcInstant) -> Q {
    at.ticks_ns().to_q()
}

fn day_of(ticks: &Q) -> Result<u64, String> {
    let per_day = Q::from_u64(NS_PER_SECOND).mul(&Q::from_u64(SECONDS_PER_DAY));
    let days = ticks.over(Sign::Pos, &positive(&per_day)?).floored().floor;
    match days {
        Int::Zero => Ok(0),
        Int::Of {
            sign: Sign::Pos,
            mag,
        } if mag.as_mag().limb_len() <= 1 => Ok(mag.as_mag().limb_at(0)),
        Int::Of { .. } => Err("an instant outside the UTC days counted".into()),
    }
}

/// The end of the `days`-th weekday after the day `ticks` falls on, in nanoseconds; `ticks`
/// where `days` is zero. No venue declares a holiday calendar, so only weekends are skipped.
pub(crate) fn after_business_days(ticks: &Q, days: u32) -> Result<Q, String> {
    if days == 0 {
        return Ok(ticks.clone());
    }
    let mut day = day_of(ticks)?;
    let mut counted = 0u32;
    while counted < days {
        day = day.checked_add(1).ok_or("day overflow")?;
        if (day + EPOCH_WEEKDAY) % DAYS_PER_WEEK < FIRST_WEEKEND_DAY {
            counted += 1;
        }
    }
    let end = day.checked_add(1).ok_or("day overflow")?;
    Ok(Q::from_u64(end)
        .mul(&Q::from_u64(SECONDS_PER_DAY))
        .mul(&Q::from_u64(NS_PER_SECOND)))
}

/// Seconds from `now` until a claim's award is paid at a world with rule basis `tag`: its
/// declared close, delayed by a fallback's business days where the world is a fallback's, then
/// its settlement timer, then its payment business days. `None` where it declares no close.
fn release_seconds(
    now: &UtcInstant,
    claim: &ClaimEntry,
    tag: &RuleBasisTag,
) -> Result<Option<Q>, String> {
    let Some(close) = &claim.close else {
        return Ok(None);
    };
    let mut at = ticks_q(close);
    if let RuleBasisTag::FallbackDelayed { business_days } = tag {
        at = after_business_days(&at, *business_days)?;
    }
    let schedule = &claim.settlement.schedule;
    if let Some(timer) = &schedule.settlement_timer_seconds {
        at = at.add(&timer.mul(&Q::from_u64(NS_PER_SECOND)));
    }
    if let Some(days) = schedule.payment_business_days {
        at = after_business_days(&at, days)?;
    }
    let ns = at.sub(&ticks_q(now)).max(&Q::zero());
    Ok(Some(
        ns.over(Sign::Pos, &positive(&Q::from_u64(NS_PER_SECOND))?),
    ))
}

fn two_to(power: u32) -> PosMag {
    let two = PosMag::one().plus(&Mag::one());
    let mut value = PosMag::one();
    for _ in 0..power {
        value = value.mul(&two);
    }
    value
}

/// An enclosure `[lower, upper]` of `exp(-x)` for `x >= 0`, each end within `precision`: the
/// alternating Taylor sums of `exp(-y)` at `y = x / 2^k <= 1` bracket it (odd sums below, even
/// above), and `k` squarings carry the bracket to `x`, rounded outward on a dyadic grid.
pub fn exp_neg(x: &Q, precision: &Q) -> Result<(Q, Q), String> {
    if x.is_negative() || !precision.is_positive() {
        return Err("exp(-x) is enclosed for x >= 0 at a positive precision".into());
    }
    if x.is_zero() {
        return Ok((Q::one(), Q::one()));
    }
    let mut k = 0u32;
    while x
        .over(Sign::Pos, &PosQ::whole(two_to(k)))
        .compare(&Q::one())
        == Cmp::Greater
    {
        k = k.checked_add(1).ok_or("exponent overflow")?;
    }
    let y = x.over(Sign::Pos, &PosQ::whole(two_to(k)));
    // Squaring k times multiplies an error by at most 2^k; hold the series' tail below that.
    let tail = precision.over(
        Sign::Pos,
        &PosQ::whole(two_to(k.checked_add(2).ok_or("overflow")?)),
    );
    let mut lower = Q::one();
    let mut upper = Q::one();
    let mut term = Q::one();
    let mut n = 0u64;
    loop {
        n += 1;
        term = term
            .mul(&y)
            .over(Sign::Pos, &positive(&Q::from_u64(n))?)
            .neg();
        if n % 2 == 1 {
            lower = upper.add(&term);
        } else {
            upper = lower.add(&term);
        }
        if term.abs().compare(&tail) != Cmp::Greater && n % 2 == 0 {
            break;
        }
    }
    // The grid is far finer than the precision after k doublings of its error.
    let mut grid_power = k.checked_add(64).ok_or("grid overflow")?;
    let mut unit = Q::one().over(Sign::Pos, &PosQ::whole(two_to(grid_power)));
    while unit.compare(&tail) == Cmp::Greater {
        grid_power = grid_power.checked_add(8).ok_or("grid overflow")?;
        unit = Q::one().over(Sign::Pos, &PosQ::whole(two_to(grid_power)));
    }
    let grid = two_to(grid_power);
    let ceil = |q: &Q| q_floor_on_grid(&q.neg(), &grid).neg();
    let mut lo = q_floor_on_grid(&lower.max(&Q::zero()), &grid);
    let mut hi = ceil(&upper);
    for _ in 0..k {
        lo = q_floor_on_grid(&lo.mul(&lo), &grid);
        hi = ceil(&hi.mul(&hi));
    }
    Ok((lo, hi.min(&Q::one())))
}

/// A flow's value now: `amount` paid `seconds` from now into a pool with rate `rate` per
/// second, at the end of its enclosure that makes it least (a receipt at the lower, a payment at
/// the upper). A flow with no release time is worth nothing now at a positive rate.
fn discounted(amount: &Q, seconds: Option<&Q>, rate: &Q, precision: &Q) -> Result<Q, String> {
    if rate.is_zero() || amount.is_zero() {
        return Ok(amount.clone());
    }
    let Some(seconds) = seconds else {
        return Ok(if amount.is_negative() {
            amount.clone()
        } else {
            Q::zero()
        });
    };
    let (lower, upper) = exp_neg(&rate.mul(seconds), precision)?;
    Ok(amount.mul(if amount.is_negative() { &upper } else { &lower }))
}

/// The pool rate a flow into `origin`'s `asset` is discounted at: its measured rate, or zero
/// where none has been measured.
fn rate_of<'a>(rates: &'a BTreeMap<view::state::AccountKey, Q>, origin: &str, account: Option<&str>, asset: &Key, zero: &'a Q) -> &'a Q {
    let Some(account) = account else { return zero };
    match rates.get(&(origin.to_owned(), account.to_owned(), asset.clone())) {
        Some(rate) => rate,
        None => zero,
    }
}

fn bind_account(bankroll: &BankrollState, leg: &mut Leg) -> Result<(), String> {
    if leg.account.is_none() {
        let k = bankroll.pool_index(&leg.origin, None, &leg.funding_asset()?)?;
        leg.account = Some(bankroll.pools[k].account.clone());
    }
    Ok(())
}

/// A validated single claim order, independent of pool numbering and
/// funding availability. Unit debit is in the native settlement asset.
/// Cash coefficients are indexed by actual resolutions, never by the
/// ordinal of a world, which can change when factors join or split.
#[derive(Default)]
pub(super) struct CompiledOrder {
    unit: OnceLock<(Q, Option<Q>)>,
    // Store just the attained resolutions. A tree node per order reserves
    // space for many exact amounts even on a binary claim.
    cash: OnceLock<Box<[(Resolution, Q)]>>,
}

fn funded_alternative(
    bankroll: &BankrollState,
    domain: &WorldDomain,
    alternative: &Alternative,
) -> Result<(Vec<Leg>, Q, Debits), String> {
    let Some(order) = alternative.compiled() else {
        return funded_unit(bankroll, domain, &alternative.legs, &alternative.lots);
    };
    let leg = &alternative.legs[0];
    if let Some((units, debit)) = order.unit.get() {
        let mut debits = Vec::new();
        if let Some(amount) = debit {
            let pool = bankroll.pool_index(&leg.origin, leg.account.as_deref(), &leg.asset()?)?;
            debits.push((pool, amount.clone()));
        }
        return Ok((vec![leg.with_quantity(alternative.lots[0].to_q())?], units.clone(), debits));
    }
    let (unit, units, debits) = funded_unit(bankroll, domain, &alternative.legs, &alternative.lots)?;
    let asset = leg.asset()?;
    if debits.len() <= 1 && debits.iter().all(|(pool, _)| bankroll.pools[*pool].asset == asset) {
        order.unit.get_or_init(|| (units.clone(), debits.first().map(|(_, amount)| amount.clone())));
    }
    Ok((unit, units, debits))
}

/// Bind funding before adding a column. An unavailable debit or an
/// unmarked receipt rejects the complete new alternative, including
/// every leg in a conversion circuit. Existing obligations stay binding.
fn funded_unit(
    bankroll: &BankrollState,
    domain: &WorldDomain,
    legs: &[Leg],
    lots: &[PosQ],
) -> Result<(Vec<Leg>, Q, Debits), String> {
    let (mut unit, units) = unit_of(legs, lots)?;
    for leg in &mut unit {
        bind_account(bankroll, leg)?;
        if let Some(crate::markout::cash::Venue::Delivery(_, exchange)) =
            leg.venue().map(|venue| &**venue)
        {
            for asset in [exchange.base.id(), exchange.quote.id()] {
                let key = view::scoped_key(asset);
                if key != bankroll.numeraire && !domain.assets.contains(&key) {
                    bankroll.pool_index(&leg.origin, leg.account.as_deref(), &key)
                        .map_err(|_| "delivery lacks a numeraire mark")?;
                }
            }
        }
    }
    let debits = reservation(bankroll, &unit)?;
    Ok((unit, units, debits))
}

/// Sorted, nonzero debits by native pool. Absence means no posting draws on that pool.
pub type Debits = Vec<(usize, Q)>;

pub(super) fn reservation(bankroll: &BankrollState, unit: &[Leg]) -> Result<Debits, String> {
    let mut reserved = BTreeMap::<usize, Q>::new();
    for leg in unit {
        // All debits of one exercise occur together. Opposite exercises
        // exclude one another only after summing each one's pool postings.
        let mut exercise = BTreeMap::<usize, Q>::new();
        for p in leg.reserve()? {
            if p.amount.is_negative() {
                let k = bankroll.pool_index(&p.origin, leg.account.as_deref(), &p.asset)?;
                if leg.quote.is_some() {
                    let total = exercise.entry(k).or_insert_with(Q::zero);
                    *total = total.sub(&p.amount);
                } else {
                    let debit = reserved.entry(k).or_insert_with(Q::zero);
                    *debit = debit.sub(&p.amount);
                }
            }
        }
        for (k, total) in exercise {
            let debit = reserved.entry(k).or_insert_with(Q::zero);
            *debit = debit.max(&total);
        }
    }
    Ok(reserved.into_iter().collect())
}

/// What a tick on a least fill of `leg` is worth in bankroll units, where its venue states both.
fn tick_value(bankroll: &BankrollState, leg: &Leg) -> Option<Q> {
    let terms = leg.venue()?.terms();
    let tick = terms.price_tick.to_q();
    let lot = terms.least_fill.to_q();
    let Ok(asset) = leg.asset() else {
        return None;
    };
    let rate = if asset == bankroll.numeraire {
        Q::one()
    } else {
        let Ok(k) = bankroll.pool_index(&leg.origin, leg.account.as_deref(), &asset) else {
            return None;
        };
        bankroll.pools[k].numeraire_rate.clone()
    };
    let value = tick.mul(&lot).mul(&rate);
    value.is_positive().then_some(value)
}

/// Whether `leg`'s own claim pays its side at `world`.
fn pays(domain: &WorldDomain, world: &WorldPoint, leg: &Leg) -> Result<bool, String> {
    if leg.law().is_none() {
        return Ok(false);
    }
    match resolution_of(domain, world, leg)? {
        Resolution::Determined(unit) => Ok(leg.award(leg.side, &Q::one(), &unit)?.is_positive()),
        Resolution::Pending | Resolution::VoidRefund => Ok(false),
    }
}

/// One leg of `legs` for each part, each covering its part, all distinct; `None` if there is
/// no such assignment.
fn assign(
    parts: &[Part],
    legs: &[usize],
    covers: &dyn Fn(&Part, usize) -> bool,
) -> Option<Vec<usize>> {
    fn go(
        parts: &[Part],
        legs: &[usize],
        covers: &dyn Fn(&Part, usize) -> bool,
        taken: &mut Vec<usize>,
    ) -> bool {
        let Some(part) = parts.get(taken.len()) else {
            return true;
        };
        for &l in legs {
            if taken.contains(&l) || !covers(part, l) {
                continue;
            }
            taken.push(l);
            if go(parts, legs, covers, taken) {
                return true;
            }
            taken.pop();
        }
        false
    }
    let mut taken = Vec::with_capacity(parts.len());
    go(parts, legs, covers, &mut taken).then_some(taken)
}

/// The terms of one event at one world where its payment parts hold: the product over parts
/// of `bit` (filled), `1 - bit` (unfilled) or `1`, expanded over the unfilled parts by
/// inclusion-exclusion into products of set bits, times `sign`.
fn event_terms(
    row: usize,
    world: usize,
    parts: &[Part],
    matched: &[usize],
    sign: &Q,
) -> Vec<FactoredTerm> {
    let ones: Vec<usize> = parts
        .iter()
        .zip(matched)
        .filter(|(p, _)| p.filled == Some(true))
        .map(|(_, &l)| l)
        .collect();
    let zeros: Vec<usize> = parts
        .iter()
        .zip(matched)
        .filter(|(p, _)| p.filled == Some(false))
        .map(|(_, &l)| l)
        .collect();
    let mut terms = Vec::new();
    let mut subset = vec![false; zeros.len()];
    loop {
        let mut legs = ones.clone();
        let mut negative = false;
        for (k, &l) in zeros.iter().enumerate() {
            if subset[k] {
                legs.push(l);
                negative = !negative;
            }
        }
        legs.sort_unstable();
        legs.dedup();
        terms.push(FactoredTerm {
            row,
            world,
            legs,
            coefficient: if negative { sign.neg() } else { sign.clone() },
        });
        // Next subset of the unfilled parts.
        let mut k = 0;
        loop {
            if k == subset.len() {
                return terms;
            }
            if subset[k] {
                subset[k] = false;
                k += 1;
            } else {
                subset[k] = true;
                break;
            }
        }
    }
}

struct Rows {
    // Row, then column, then value: coalesced once at matrix build time (O(1) push, zero BTree overhead).
    entries: Vec<SparseCoefficient>,
    bounds: Vec<Q>,
}

impl Rows {
    fn row(&mut self, bound: Q) -> usize {
        self.bounds.push(bound.max(&Q::zero()));
        self.bounds.len() - 1
    }
    fn add(&mut self, row: usize, column: usize, value: Q) {
        if value.is_zero() {
            return;
        }
        self.entries.push(SparseCoefficient { row, column, value });
    }
}

/// Every executable price, order type and basket competes for the same
/// owned units. A requested cancellation can still lose a race to a fill.
fn constrain_exits(
    rows: &mut Rows,
    bankroll: &BankrollState,
    columns: &[Column],
) -> Result<(), String> {
    let mut inventory = BTreeMap::new();
    for held in &bankroll.holdings {
        let position = &held.holding;
        let key = (
            &held.origin,
            held.account.as_str(),
            &position.listing,
            position.side == super::Side::Buy,
        );
        let available = inventory.entry(key).or_insert_with(Q::zero);
        *available = available.add(&position.quantity);
    }
    let mut capacity = BTreeMap::new();
    for (c, column) in columns.iter().enumerate() {
        for leg in column.unit.iter().filter(|leg| leg.closing) {
            let account = leg.account.as_deref().ok_or("unbound closing order")?;
            let key = (&leg.origin, account, &leg.listing, leg.side == super::Side::Sell);
            let row = *capacity.entry(key).or_insert_with(|| {
                rows.row(match inventory.get(&key) {
                    Some(owned) => owned.clone(),
                    None => Q::zero(),
                })
            });
            if column.hold.is_positive() {
                rows.bounds[row] = rows.bounds[row].sub(&leg.quantity.mul(&column.hold)).max(&Q::zero());
            } else {
                rows.add(row, c, leg.quantity.clone());
            }
        }
    }
    Ok(())
}

/// An unused leg with both definite truth values can realize any hit
/// probability. A possible void is different: it enters every upper row.
fn free_binary_leg(menu: &Menu, claim: usize) -> bool {
    if !menu.holdings.is_empty() || !menu.working.is_empty() || menu.alternatives.len() != 1 {
        return false;
    }
    let mut yes = false;
    let mut no = false;
    for world in &menu.domain.worlds {
        let Resolution::Determined(award) = &world.resolutions[claim] else {
            return false;
        };
        yes |= award.is_positive();
        no |= !award.is_positive();
    }
    yes && no
}

/// The credal terms one scope carries, in world-then-row order, and their right-hand sides.
struct Credal {
    bounds: Vec<Q>,
    terms: BTreeMap<usize, Vec<FactoredTerm>>,
}

impl Credal {
    fn row(&mut self, bound: Q) -> usize {
        self.bounds.push(bound);
        self.bounds.len() - 1
    }
}

type RefinedMeasuredDomains = (BTreeMap<usize, Arc<WorldDomain>>, BTreeSet<(usize, usize)>);

/// Refine scopes containing sloped [`view::terms::MeasuredAward`] claims by admitting exact
/// `MeasuredAward::contains`-verified milestone outcomes cited in `laws`, returning both the
/// refined domains and the set of `(scope, claim)` unbounded claims whose laws are unresolved
/// finite truncations (rather than a single resolved exact point mass).
fn refine_measured_domains<'law>(
    scoped: &Scoped,
    laws: impl Iterator<Item = &'law Law>,
    funding: &Funding,
) -> Result<RefinedMeasuredDomains, BuildError> {
    let by_listing = &funding.claims.positions;
    let mut extra: BTreeMap<usize, BTreeMap<usize, Vec<Q>>> = BTreeMap::new();
    let mut unbounded_positive_worlds: BTreeMap<(usize, usize), BTreeSet<Resolution>> =
        BTreeMap::new();
    let mut unbounded_has_truncated: BTreeSet<(usize, usize)> = BTreeSet::new();
    for law in laws {
        match law {
            Law::World { at, .. } => {
                for (origin, listing, resolution) in at.iter() {
                    let Resolution::Determined(val) = resolution else {
                        continue;
                    };
                    if let Some(locs) = by_listing.get(listing) {
                        for &(s, i) in locs {
                            let claim = &scoped.menus[s].domain.claims[i];
                            if claim.origin != *origin {
                                continue;
                            }
                            let Some(measured) = claim.settlement.measurement() else {
                                continue;
                            };
                            let has_slope = measured
                                .legs()
                                .any(|l| !l.left_slope.is_zero() || !l.piece.slope.is_zero());
                            if !has_slope {
                                continue;
                            }
                            if measured.upper.is_none() && !val.is_zero() {
                                let set = unbounded_positive_worlds.entry((s, i)).or_default();
                                set.insert(resolution.clone());
                                if set.len() > 1 {
                                    unbounded_has_truncated.insert((s, i));
                                }
                            }
                            extra.entry(s).or_default().entry(i).or_default().push(val.clone());
                        }
                    }
                }
            }
            Law::Rows {
                claims,
                rows: allowed_rows,
                ..
            } => {
                for (k, listing) in claims.iter().enumerate() {
                    let Some(locs) = by_listing.get(listing) else {
                        continue;
                    };
                    for &(s, i) in locs {
                        let claim = &scoped.menus[s].domain.claims[i];
                        let Some(measured) = claim.settlement.measurement() else {
                            continue;
                        };
                        let has_slope = measured
                            .legs()
                            .any(|l| !l.left_slope.is_zero() || !l.piece.slope.is_zero());
                        if !has_slope {
                            continue;
                        }
                        if measured.upper.is_none() {
                            unbounded_has_truncated.insert((s, i));
                        }
                        let slot = extra.entry(s).or_default().entry(i).or_default();
                        for row in allowed_rows {
                            if let Some(Some(Resolution::Determined(val))) = row.get(k) {
                                slot.push(val.clone());
                            }
                        }
                    }
                }
            }
            Law::Combination { .. }
            | Law::Event { .. }
            | Law::Contact { .. }
            | Law::ConditionalFill { .. }
            | Law::SequentialFill { .. }
            | Law::SequentialConditionalFill { .. }
            | Law::Accrual(_) => {}
        }
    }
    let mut refined = BTreeMap::new();
    for (s, per_claim) in extra {
        let updated = scoped.menus[s]
            .domain
            .with_measured_outcomes(&per_claim)?;
        if updated.worlds.len() != scoped.menus[s].domain.worlds.len() {
            refined.insert(s, Arc::new(updated));
        }
    }
    // Never clear `unbounded_has_truncated`: any truncated `Law::Rows` or multi-milestone
    // `Law::World` keeps closing `SellLong` blocked even if another source (e.g. Z*) also
    // emits a partial `Law::World(v > 0, lower > 0)` on the same unbounded claim.
    Ok((refined, unbounded_has_truncated))
}

fn scope_domain<'a>(
    scoped: &'a Scoped,
    refined: &'a BTreeMap<usize, Arc<WorldDomain>>,
    scope: usize,
) -> &'a WorldDomain {
    match refined.get(&scope) {
        Some(domain) => domain.as_ref(),
        None => scoped.menus[scope].domain.as_ref(),
    }
}

/// Bind `Law::World`, `Law::Rows` (single- or multi-scope), and certified `Law::Combination`
/// Fréchet constraints once across scopes without materializing Cartesian world tables.
fn world_events<'a, 'law>(
    scoped: &Scoped,
    refined: &BTreeMap<usize, Arc<WorldDomain>>,
    laws: impl Iterator<Item = &'law Law>,
    funding: &'a Funding,
    rows: &mut Credal,
    budget: &Budget<'_>,
) -> Result<(Vec<JointAtom>, incidence::Scopes<'a>), BuildError> {
    let by_listing = &funding.claims.positions;
    let mut needed = incidence::Scopes::new(&funding.native, &funding.held);
    let mut atoms = Vec::new();
    let mut relations = Vec::new();
    // Tighten identical `Law::World` predicates across all credal sources (`ForecastDelta`,
    // `SystemOne`, `Z*`, `Projection`) BEFORE allocating `FactoredTerm`s so K*(K-1) redundant
    // bounds on the same `(scope, matches)` event collapse into 1 exact `[max(lo), min(hi)]` row
    // instead of duplicating `O(|worlds|)` LP terms per redundant law.
    type PredicateKey<'p> = Vec<(usize, Vec<(usize, &'p Resolution)>)>;
    let mut world_bounds: BTreeMap<PredicateKey<'law>, (Q, Q)> = BTreeMap::new();
    for law in laws {
        budget.check()?;
        match law {
            Law::World { at, lower, upper } => {
                if lower.is_negative()
                    || upper.compare(&Q::one()) == Cmp::Greater
                    || lower.compare(upper) == Cmp::Greater
                    || at.is_empty()
                {
                    return Err("invalid probability interval or empty settlement event".into());
                }
                if lower.is_zero() && *upper == Q::one() {
                    continue;
                }
                let mut predicates = BTreeMap::new();
                for (origin, listing, resolution) in at.iter() {
                    let mut claims = by_listing.get(listing).into_iter().flatten()
                        .filter(|&&(s, i)| scope_domain(scoped, refined, s).claims[i].origin == *origin)
                        .peekable();
                    if claims.peek().is_none() {
                        return Err(format!("unbound settlement event at {origin} {listing:?}").into());
                    }
                    for &(s, i) in claims {
                        needed.insert(s);
                        predicates
                            .entry(s)
                            .or_insert_with(Vec::new)
                            .push((i, resolution));
                    }
                }
                let key: PredicateKey<'law> = predicates
                    .into_iter()
                    .map(|(scope, mut matches)| {
                        matches.sort();
                        matches.dedup();
                        (scope, matches)
                    })
                    .collect();
                match world_bounds.entry(key) {
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        entry.insert((lower.clone(), upper.clone()));
                    }
                    std::collections::btree_map::Entry::Occupied(mut entry) => {
                        let (best_lo, best_hi) = entry.get_mut();
                        if lower.compare(best_lo) == Cmp::Greater {
                            *best_lo = lower.clone();
                        }
                        if upper.compare(best_hi) == Cmp::Less {
                            *best_hi = upper.clone();
                        }
                    }
                }
            }
            Law::Rows {
                claims,
                rows: allowed_rows,
                lower,
            } => {
                if !lower.is_positive() || allowed_rows.is_empty() {
                    continue;
                }
                let mut by_scope: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
                for (k, key) in claims.iter().enumerate() {
                    if let Some(locs) = by_listing.get(key) {
                        for &(s, i) in locs {
                            by_scope.entry(s).or_default().push((k, i));
                        }
                    }
                }
                if by_scope.is_empty() {
                    continue;
                }
                if by_scope.len() == 1 {
                    let (&s, held) = by_scope.iter().next().expect("single scope");
                    let domain = scope_domain(scoped, refined, s);
                    let inside: Vec<usize> = (0..domain.worlds.len())
                        .filter(|&w| {
                            let at = &domain.worlds[w].resolutions;
                            allowed_rows.iter().any(|row| {
                                held.iter().all(|&(k, i)| match (&row[k], &at[i]) {
                                    (Some(r), held_r) => r == held_r,
                                    (None, Resolution::Determined(_)) => true,
                                    (None, Resolution::VoidRefund | Resolution::Pending) => false,
                                })
                            })
                        })
                        .collect();
                    needed.insert(s);
                    let row = rows.row(lower.clone());
                    for &w in &inside {
                        rows.terms.entry(s).or_default().push(FactoredTerm {
                            row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: Q::one(),
                        });
                    }
                } else {
                    let scopes_list: Vec<(usize, Vec<(usize, usize)>)> =
                        by_scope.into_iter().collect();
                    let mut projected: Vec<Vec<WorldTest>> = Vec::new();
                    for allowed in allowed_rows {
                        budget.check()?;
                        let mut tests = Vec::with_capacity(scopes_list.len());
                        let mut empty = false;
                        for (s, held) in &scopes_list {
                            let domain = scope_domain(scoped, refined, *s);
                            let worlds: Vec<usize> = (0..domain.worlds.len())
                                .filter(|&w| {
                                    let at = &domain.worlds[w].resolutions;
                                    held.iter().all(|&(k, i)| match (&allowed[k], &at[i]) {
                                        (Some(r), held_r) => r == held_r,
                                        (None, Resolution::Determined(_)) => true,
                                        (None, Resolution::VoidRefund | Resolution::Pending) => {
                                            false
                                        }
                                    })
                                })
                                .collect();
                            if worlds.is_empty() {
                                empty = true;
                                break;
                            }
                            tests.push(WorldTest { scope: *s, worlds });
                        }
                        if !empty && !projected.contains(&tests) {
                            projected.push(tests);
                        }
                    }
                    // Disjoint cross-scope rectangles sum without double-counting probability mass.
                    let disjoint = (0..projected.len()).all(|a| {
                        (a + 1..projected.len()).all(|b| {
                            projected[a].iter().zip(&projected[b]).any(|(ta, tb)| {
                                ta.worlds
                                    .iter()
                                    .all(|w| tb.worlds.binary_search(w).is_err())
                            })
                        })
                    });
                    if disjoint && !projected.is_empty() {
                        for (s, _) in &scopes_list {
                            needed.insert(*s);
                        }
                        let row = rows.row(lower.clone());
                        for tests in projected {
                            atoms.push(JointAtom {
                                row,
                                tests,
                                coefficient: Q::one(),
                            });
                        }
                    }
                }
            }
            Law::Combination { output, legs, allowed_misses } => {
                relations.push((output, legs, allowed_misses));
            }
            Law::Event {
                parts,
                lower,
                upper,
            } if parts.len() > 1
                && parts.iter().all(|p| p.filled.is_none() && p.paid.is_some()) =>
            {
                // Multi-leg settlement marginal emitted by a `K >= 2` `$Z^*$` `JointRead`: lower
                // directly into world-level `rows.terms` / multi-scope `JointAtom`s so cross-venue
                // pairs in separate single-claim scopes share exact joint correlation without
                // requiring a Cartesian scope merge.
                let mut by_scope: BTreeMap<usize, Vec<(usize, bool, bool)>> = BTreeMap::new();
                let mut all_present = true;
                for part in parts {
                    let Some(paid) = part.paid else {
                        all_present = false;
                        break;
                    };
                    let mut matched_part = false;
                    if let Some(locs) = by_listing.get(&part.order.listing) {
                        for &(s, i) in locs {
                            let claim = &scope_domain(scoped, refined, s).claims[i];
                            if claim.origin == part.order.origin {
                                by_scope.entry(s).or_default().push((i, part.order.buy, paid));
                                matched_part = true;
                            }
                        }
                    }
                    if !matched_part {
                        all_present = false;
                        break;
                    }
                }
                if !all_present || by_scope.is_empty() {
                    continue;
                }
                let mut tests = Vec::with_capacity(by_scope.len());
                for (s, checks) in &by_scope {
                    budget.check()?;
                    let domain = scope_domain(scoped, refined, *s);
                    let mut worlds = Vec::new();
                    for (w, pt) in domain.worlds.iter().enumerate() {
                        let mut holds = true;
                        for &(i, buy, want_paid) in checks {
                            let is_paid = match &pt.resolutions[i] {
                                Resolution::Determined(unit) => {
                                    let side = if buy {
                                        exact::schema::Side::Buy
                                    } else {
                                        exact::schema::Side::Sell
                                    };
                                    domain.claims[i]
                                        .settlement
                                        .pay(side, &Q::one(), unit)
                                        .map_err(BuildError::Invalid)?
                                        .is_positive()
                                }
                                Resolution::Pending | Resolution::VoidRefund => false,
                            };
                            if is_paid != want_paid {
                                holds = false;
                                break;
                            }
                        }
                        if holds {
                            worlds.push(w);
                        }
                    }
                    tests.push(WorldTest { scope: *s, worlds });
                }
                for &s in by_scope.keys() {
                    needed.insert(s);
                }
                let mut bind = |bound: Q, coefficient: Q| {
                    let row = rows.row(bound);
                    if let [test] = tests.as_slice() {
                        for &world in &test.worlds {
                            rows.terms.entry(test.scope).or_default().push(FactoredTerm {
                                row,
                                world,
                                legs: Vec::new(),
                                coefficient: coefficient.clone(),
                            });
                        }
                    } else {
                        atoms.push(JointAtom {
                            row,
                            coefficient,
                            tests: tests.clone(),
                        });
                    }
                };
                if lower.is_positive() {
                    bind(lower.clone(), Q::one());
                }
                if upper.compare(&Q::one()) == Cmp::Less {
                    bind(upper.neg(), Q::one().neg());
                }
            }
            Law::Event { .. }
            | Law::Accrual(_)
            | Law::ConditionalFill { .. }
            | Law::SequentialFill { .. }
            | Law::SequentialConditionalFill { .. }
            | Law::Contact { .. } => {}
        }
    }
    for (predicates, (lower, upper)) in world_bounds {
        budget.check()?;
        let tests: Vec<_> = predicates
            .into_iter()
            .map(|(scope, matches)| {
                let domain = scope_domain(scoped, refined, scope);
                let worlds = domain
                    .worlds
                    .iter()
                    .enumerate()
                    .filter(|(_, w)| matches.iter().all(|&(i, r)| w.resolutions[i] == *r))
                    .map(|(i, _)| i)
                    .collect();
                WorldTest { scope, worlds }
            })
            .collect();
        let mut bind = |bound, coefficient: Q| {
            let row = rows.row(bound);
            if let [test] = tests.as_slice() {
                for &world in &test.worlds {
                    rows.terms.entry(test.scope).or_default().push(FactoredTerm {
                        row,
                        world,
                        legs: Vec::new(),
                        coefficient: coefficient.clone(),
                    });
                }
            } else {
                atoms.push(JointAtom {
                    row,
                    coefficient,
                    tests: tests.clone(),
                });
            }
        };
        if lower.is_positive() {
            bind(lower, Q::one());
        }
        if upper != Q::one() {
            bind(upper.neg(), Q::one().neg());
        }
    }
    // A combination can itself be a leg. Resolve reachability before
    // emitting rows so the declaration order cannot hide a nested dependency.
    let mut combinations = Vec::new();
    let mut readers = BTreeMap::<usize, Vec<usize>>::new();
    let mut uses = BTreeMap::<usize, usize>::new();
    for (output, legs, allowed_misses) in relations {
        budget.check()?;
        let n = u64::try_from(legs.len()).map_err(|_| "combination leg count")?;
        if n == 0 || *allowed_misses >= n {
            continue;
        }
        let Some(out_locs) = by_listing.get(output) else {
            continue;
        };
        let mut leg_locs = Vec::with_capacity(legs.len());
        let mut all_present = true;
        for (leg_key, target_yes) in legs {
            let Some(locs) = by_listing.get(leg_key) else {
                all_present = false;
                break;
            };
            leg_locs.push((locs[0], *target_yes));
        }
        if !all_present {
            continue;
        }
        for &(scope, _) in out_locs {
            readers.entry(scope).or_default().push(combinations.len());
        }
        for &((scope, _), _) in &leg_locs {
            *uses.entry(scope).or_default() += 1;
        }
        combinations.push((out_locs, n, allowed_misses, leg_locs));
    }
    // Project only private leaves. An output, a repeated leg or a scope
    // with any other law, action or exposure must preserve its joint incidence.
    for (outputs, _, _, legs) in &mut combinations {
        budget.check()?;
        if outputs.len() == 1 {
            legs.retain(|&((s, i), _)| {
                needed.contains(&s) || readers.contains_key(&s) || uses[&s] != 1
                    || !free_binary_leg(&scoped.menus[s], i)
            });
        }
    }
    let mut pending: Vec<_> = readers.keys().copied().filter(|s| needed.contains(s)).collect();
    while let Some(scope) = pending.pop() {
        budget.check()?;
        for &index in &readers[&scope] {
            for &((leg, _), _) in &combinations[index].3 {
                if needed.insert(leg) && readers.contains_key(&leg) {
                    pending.push(leg);
                }
            }
        }
    }
    for (out_locs, n, allowed_misses, leg_locs) in combinations {
        for &(s_out, i_out) in out_locs {
            budget.check()?;
            if !needed.contains(&s_out) {
                continue;
            }
            let out_worlds = &scope_domain(scoped, refined, s_out).worlds;
            let mut out_yes = Vec::new();
            let mut out_void = Vec::new();
            for (w, pt) in out_worlds.iter().enumerate() {
                match &pt.resolutions[i_out] {
                    Resolution::Determined(v) if v.is_positive() => out_yes.push(w),
                    Resolution::Determined(_) => {}
                    Resolution::VoidRefund | Resolution::Pending => out_void.push(w),
                }
            }
            let mut leg_sets = Vec::with_capacity(leg_locs.len());
            for &((s_leg, i_leg), target_yes) in &leg_locs {
                let mut hit = Vec::new();
                let mut miss = Vec::new();
                let mut undet = Vec::new();
                for (w, pt) in scope_domain(scoped, refined, s_leg).worlds.iter().enumerate() {
                    match &pt.resolutions[i_leg] {
                        Resolution::Determined(v) => {
                            if v.is_positive() == target_yes {
                                hit.push(w);
                            } else {
                                miss.push(w);
                            }
                        }
                        Resolution::VoidRefund | Resolution::Pending => undet.push(w),
                    }
                }
                leg_sets.push((s_leg, hit, miss, undet));
            }
            // Eliminate the sum z of the f private miss probabilities.
            // Write y,v for output yes and void, H,M,U for retained hit,
            // miss and undetermined sums (H+M+U=n-f), k for allowed misses.
            // For k>0 the original rows give 0 <= z <= f and
            //   L=(k+1)(1-y-v-U)-M <= z <= H+f-(n-k)(y-U)=R.
            // R-L=(n-k-1)(1-y)+k*y+(k+1)v+nU >= 0, so L<=f and R>=0
            // suffice. Any such z extends the law by independent mixtures
            // of the two definite leaf worlds, without changing wealth.
            // For k=0 let every private leg hit exactly on output yes.
            // This satisfies its own upper row and, for f>0, the lower
            // row. The retained individual upper rows are unchanged.
            let free = n - u64::try_from(leg_locs.len()).map_err(|_| "combination incidence")?;
            if free <= *allowed_misses {
                let miss_weight = Q::one().over(
                    Sign::Pos,
                    &PosQ::whole(PosMag::from_u64(*allowed_misses + 1).ok_or("positive")?),
                );
                let lower_row = rows.row(Q::one().sub(&miss_weight.mul(&Q::from_u64(free))));
                for &w in out_yes.iter().chain(&out_void) {
                    rows.terms.entry(s_out).or_default().push(FactoredTerm {
                        row: lower_row,
                        world: w,
                        legs: Vec::new(),
                        coefficient: Q::one(),
                    });
                }
                for (s_leg, _, miss, undet) in &leg_sets {
                    for &w in miss {
                        rows.terms.entry(*s_leg).or_default().push(FactoredTerm {
                            row: lower_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: miss_weight.clone(),
                        });
                    }
                    for &w in undet {
                        rows.terms.entry(*s_leg).or_default().push(FactoredTerm {
                            row: lower_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: Q::one(),
                        });
                    }
                }
            }
            // Exact Fréchet upper bound(s) (pointwise >= 0 in every admissible world):
            if *allowed_misses == 0 {
                // For each leg i: 1[leg_i=hit] + sum_j 1[leg_j=undet] - 1[out=Yes] >= 0
                for (s_leg, hit, _, _) in &leg_sets {
                    budget.check()?;
                    let upper_row = rows.row(Q::zero());
                    for &w in &out_yes {
                        rows.terms.entry(s_out).or_default().push(FactoredTerm {
                            row: upper_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: Q::one().neg(),
                        });
                    }
                    for &w in hit {
                        rows.terms.entry(*s_leg).or_default().push(FactoredTerm {
                            row: upper_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: Q::one(),
                        });
                    }
                    for (s_other, _, _, undet) in &leg_sets {
                        for &w in undet {
                            rows.terms.entry(*s_other).or_default().push(FactoredTerm {
                                row: upper_row,
                                world: w,
                                legs: Vec::new(),
                                coefficient: Q::one(),
                            });
                        }
                    }
                }
            } else if free < n - *allowed_misses {
                // The eliminated hits can contribute up to f/(n-k).
                let hit_weight = Q::one().over(
                    Sign::Pos,
                    &PosQ::whole(PosMag::from_u64(n - *allowed_misses).ok_or("positive")?),
                );
                let upper_row = rows.row(hit_weight.mul(&Q::from_u64(free)).neg());
                for &w in &out_yes {
                    rows.terms.entry(s_out).or_default().push(FactoredTerm {
                        row: upper_row,
                        world: w,
                        legs: Vec::new(),
                        coefficient: Q::one().neg(),
                    });
                }
                for (s_leg, hit, _, undet) in &leg_sets {
                    for &w in hit {
                        rows.terms.entry(*s_leg).or_default().push(FactoredTerm {
                            row: upper_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: hit_weight.clone(),
                        });
                    }
                    for &w in undet {
                        rows.terms.entry(*s_leg).or_default().push(FactoredTerm {
                            row: upper_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: Q::one(),
                        });
                    }
                }
            }
        }
    }
    Ok((atoms, needed))
}

/// Assemble the decision problem at a cut.
///
/// `rates` is each pool's measured shadow price of capital per second, keyed by origin and
/// asset; a pool absent from it has none measured.
pub fn assemble(
    scoped: &Scoped,
    bankroll: &BankrollState,
    credal: &CredalSet,
    rates: &BTreeMap<view::state::AccountKey, Q>,
) -> Result<Joint, String> {
    let laws = LawBook::new(&credal.laws, &[]);
    assemble_until(&PricingCut::new(scoped, bankroll), &laws, rates, &Budget::default())
        .map_err(|err| match err {
            BuildError::Invalid(reason) => reason,
            BuildError::Interrupted => unreachable!("unbounded construction"),
        })
}

#[derive(Default)]
struct Budget<'a> {
    deadline: Option<Instant>,
    interrupt: Option<&'a AtomicBool>,
}

enum BuildError {
    Interrupted,
    Invalid(String),
}

impl From<String> for BuildError {
    fn from(reason: String) -> Self {
        Self::Invalid(reason)
    }
}

impl From<&str> for BuildError {
    fn from(reason: &str) -> Self {
        Self::Invalid(reason.to_owned())
    }
}

impl Budget<'_> {
    fn check(&self) -> Result<(), BuildError> {
        if self.interrupt.is_some_and(|flag| flag.load(Ordering::Relaxed))
            || self.deadline.is_some_and(|end| Instant::now() >= end)
        {
            return Err(BuildError::Interrupted);
        }
        Ok(())
    }
}

/// Immutable inputs common to the active decision, every contingent
/// branch and each shadow-price iteration. Neither laws nor rates enter
/// the executable geometry. A different cut must bind new coordinates.
pub struct PricingCut<'a> {
    scoped: &'a Scoped,
    bankroll: &'a BankrollState,
    funding: std::sync::Mutex<Option<Arc<Funding>>>,
    family: Option<adverse::Family<'a>>,
    state: Option<&'a FundingState>,
    classifier: Option<&'a (dyn Fn(&Column) -> Sleeve + Sync)>,
}

/// Matrix coordinates and completed economic certificates have separate
/// lifetimes. Neither supplies current evidence or dispatch authority.
#[derive(Default)]
pub struct FundingState {
    screening: std::sync::Mutex<Option<Arc<adverse::Basis>>>,
    geometry: std::sync::Mutex<Option<Arc<Geometry>>>,
    incidence: incidence::Cache,
    comparison: std::sync::Mutex<Option<Arc<Comparison>>>,
}

/// A new native batch can compile to the same optimization problem. Save
/// mathematical coordinates only. Orders, release clocks and attribution
/// always come from this cut's joint, even when the certificate survives.
struct Comparison {
    version: Arc<()>,
    problem: FactoredProblem,
    hold: Arc<Vec<Q>>,
    depth: Arc<depth::Depth>,
    precision: Q,
    eligible: Vec<bool>,
    goal: Goal,
    decision: Decision,
}

impl Comparison {
    fn covers(&self, joint: &Joint, eligible: &[bool], goal: Goal) -> bool {
        if self.goal != goal || self.precision != joint.precision || self.eligible != eligible {
            return false;
        }
        // The first native rows are exactly the per-column quantity caps.
        // Linear rows alone do not certify executable prefixes or aliases.
        let funding = Arc::ptr_eq(&self.version, &joint.version)
            || (self.hold == joint.hold
                && self.problem.portfolio_b == joint.problem.portfolio_b
                && self.problem.portfolio_a == joint.problem.portfolio_a
                && self.depth.same_constraints(&joint.depth));
        funding && self.problem.domain == joint.problem.domain
    }
}

struct NativeSpan {
    range: std::ops::Range<usize>,
    orders: super::menu::BatchId,
    // Deliveries may settle only when their assets have current marks.
    grid: std::sync::Weak<super::world::WorldGrid>,
    working: bool,
}

struct Geometry {
    structure: Arc<FundingStructure>,
    version: Arc<()>,
    capital: BankrollState,
    bounds: proposer::factored::Bounds,
    free: Q,
}

impl std::ops::Deref for Geometry {
    type Target = FundingStructure;

    fn deref(&self) -> &Self::Target {
        &self.structure
    }
}

/// Ordered matrix coordinates and the exact incidence of their cash limits.
struct FundingStructure {
    hold: Arc<Vec<Q>>,
    standing: Vec<Q>,
    shared_rows: Vec<(usize, usize)>,
    native: Vec<usize>,
    spans: BTreeMap<usize, NativeSpan>,
    // Each span keeps its allocation alive through a Weak. Addresses are
    // lookup keys only, never coordinates, ordering or replay evidence.
    by_batch: BTreeMap<usize, usize>,
    exposure: Arc<ExposureIndex>,
    columns: Arc<Vec<Column>>,
    depth: Arc<depth::Depth>,
    pool_rows: Vec<Option<usize>>,
    // Numeraire amount before normalization by the current wealth scale.
    tick: Option<Q>,
}

/// Original wallet and shared-collateral right-hand sides depend on
/// available cash, independently owned balances and outstanding orders.
/// Both initial construction and cash revisions use these same expressions.
struct CashRows<'a> {
    bankroll: &'a BankrollState,
    standing: &'a [Q],
}

impl CashRows<'_> {
    fn free(&self, scale: &PosQ) -> Q {
        let mut free = Q::zero();
        for (pool, kept) in self.bankroll.pools.iter().zip(self.standing) {
            let owned = self.bankroll.owned_cash(pool, kept);
            free = free.add(&owned.mul(&pool.numeraire_rate));
        }
        free.over(Sign::Pos, scale)
    }

    fn pool(&self, k: usize) -> Q {
        let pool = &self.bankroll.pools[k];
        pool.available_cash.sub(&pool.maintenance_floor).max(&Q::zero())
    }

    fn shared(&self, group: usize) -> (Q, bool) {
        let mut owned = Q::zero();
        let mut capacity = Q::zero();
        let mut locked = Q::zero();
        for &k in &self.bankroll.shared[group] {
            let pool = &self.bankroll.pools[k];
            let kept = &self.standing[k];
            let rate = &pool.numeraire_rate;
            owned = owned.add(&self.bankroll.owned_cash(pool, kept).mul(rate));
            capacity = capacity.max(&pool.available_cash.add(kept).mul(rate));
            locked = locked.add(&kept.mul(rate));
        }
        (owned.max(&capacity).sub(&locked).max(&Q::zero()), locked.is_positive())
    }
}

impl Geometry {
    fn bind_cash(self: &Arc<Self>, bankroll: &BankrollState, scale: &PosQ) -> Result<Arc<Self>, BuildError> {
        if self.capital.same_funding(bankroll) {
            return Ok(self.clone());
        }
        let cash = CashRows { bankroll, standing: &self.standing };
        let mut changes = BTreeMap::new();
        for (k, row) in self.pool_rows.iter().enumerate() {
            if let Some(row) = row {
                let bound = cash.pool(k);
                if self.bounds[*row] != bound {
                    changes.insert(*row, bound);
                }
            }
        }
        for &(group, row) in &self.shared_rows {
            let (bound, _) = cash.shared(group);
            if self.bounds[row] != bound {
                changes.insert(row, bound);
            }
        }
        Ok(Arc::new(Self {
            structure: self.structure.clone(),
            version: Arc::default(),
            capital: bankroll.clone(),
            bounds: self.bounds.revised(changes)?,
            free: cash.free(scale),
        }))
    }

    /// Account inference reads the ordered pool identities. Delivery legs
    /// also read mark membership. Both must survive before reusing a complete
    /// native batch. Working orders are rebound to custody on every cut.
    fn prior_scope(&self, scope: usize, menu: &Menu) -> Option<usize> {
        if !menu.working.is_empty() || menu.alternatives.len() <= 1 {
            return None;
        }
        let orders = menu.alternatives.identity();
        let prior = match self.spans.get(&scope) {
            Some(span) if span.orders.ptr_eq(&orders) => scope,
            _ => *self.by_batch.get(&orders.as_ptr().addr())?,
        };
        let span = &self.spans[&prior];
        (!span.working && span.orders.ptr_eq(&orders)
            && span.grid.ptr_eq(&menu.domain.grid_identity())
            && menu.alternatives.len() == span.range.len() + 1).then_some(prior)
    }

    fn current(&self, scoped: &Scoped, columns: &[Column]) -> bool {
        if self.columns.len() != columns.len() {
            return false;
        }
        for (prior, current) in self.columns.iter().zip(columns) {
            if prior.source != current.source {
                return false;
            }
            if matches!(current.source, Source::Working { .. }) {
                return false;
            }
        }
        for (&scope, span) in &self.spans {
            if !span.orders.ptr_eq(&scoped.menus[scope].alternatives.identity()) {
                return false;
            }
        }
        self.depth.current(scoped)
    }
}

struct Funding {
    classifications: Arc<[Sleeve]>,
    // One incidence index per immutable menu cut. Every scenario binds
    // through the same native coordinates, including duplicate listings.
    claims: Arc<incidence::Index>,
    held: BTreeSet<usize>,
    geometry: Arc<Geometry>,
    projected: Arc<adverse::Projection>,
    total: PosQ,
    scale: PosQ,
    precision: Q,
    refusals: BTreeMap<String, u64>,
}

impl std::ops::Deref for Funding {
    type Target = Geometry;
    fn deref(&self) -> &Geometry {
        &self.geometry
    }
}

impl<'a> PricingCut<'a> {
    pub fn new(scoped: &'a Scoped, bankroll: &'a BankrollState) -> Self {
        Self { scoped, bankroll, funding: Default::default(), family: None, state: None, classifier: None }
    }

    pub fn for_family(
        scoped: &'a Scoped,
        bankroll: &'a BankrollState,
        active: &'a LawBook<'a>,
        branches: &'a [super::observation::ConditionalLaw],
    ) -> Self {
        Self {
            family: Some(adverse::Family { active, branches }),
            ..Self::new(scoped, bankroll)
        }
    }

    /// Classification reads this cut's prediction and incentive evidence.
    /// It expires with the cut even when the underlying funding matrix survives.
    pub fn with_classifier(mut self, classify: &'a (dyn Fn(&Column) -> Sleeve + Sync)) -> Self {
        self.classifier = Some(classify);
        self.funding = Default::default();
        self
    }

    pub fn maintain(mut self, state: &'a FundingState) -> Self {
        self.state = Some(state);
        self
    }

    /// Bind another law to this exact portfolio, including for resizes.
    /// Interrupted assembly has no executable or comparable result.
    pub fn assemble_bounded(
        &self,
        credal: &LawBook<'_>,
        rates: &BTreeMap<view::state::AccountKey, Q>,
        deadline: Option<Instant>,
    ) -> Result<Option<Joint>, String> {
        let budget = Budget { deadline, interrupt: None };
        match assemble_until(self, credal, rates, &budget) {
            Ok(joint) => Ok(Some(joint)),
            Err(BuildError::Interrupted) => Ok(None),
            Err(BuildError::Invalid(reason)) => Err(reason),
        }
    }

    fn funding(&self, budget: &Budget<'_>) -> Result<Arc<Funding>, BuildError> {
        let mut cache = self.funding.lock().map_err(|_| "funding construction failed")?;
        budget.check()?;
        if let Some(funding) = &*cache {
            return Ok(funding.clone());
        }
        let funding = Arc::new(build_funding(self, budget)?);
        *cache = Some(funding.clone());
        Ok(funding)
    }
}

fn classify_columns(
    columns: &[Column],
    classify: &dyn Fn(&Column) -> Sleeve,
    budget: &Budget<'_>,
) -> Result<Arc<[Sleeve]>, BuildError> {
    let mut result = Vec::with_capacity(columns.len());
    for column in columns {
        budget.check()?;
        result.push(classify(column));
    }
    Ok(result.into())
}

fn build_funding(cut: &PricingCut<'_>, budget: &Budget<'_>) -> Result<Funding, BuildError> {
    let scoped = cut.scoped;
    let bankroll = cut.bankroll;
    let family = cut.family.as_ref();
    let state = cut.state;
    let total = bankroll.total_liquid_numeraire()?;
    let scale = power_of_two_scale(&total)?;
    let mut refusals: BTreeMap<String, u64> = scoped.refusals.clone();
    let threads = match std::thread::available_parallelism() {
        Ok(n) => n.get(),
        Err(_) => 1,
    };
    // classified(measured_machine): parallel thread dispatch threshold avoids spawning overhead on small cuts
    let parallel_threshold = 64usize;
    let basis = adverse::Basis::new(bankroll);
    let basis = if let Some(cache) = state {
        let mut prior = cache.screening.lock().map_err(|_| "screening history poisoned")?;
        if prior.as_deref() != Some(&basis) {
            *prior = Some(Arc::new(basis));
        }
        prior.as_ref().expect("screening basis installed").clone()
    } else {
        Arc::new(basis)
    };
    let (claims, held) = match state {
        Some(history) => history.incidence.bind(&scoped.menus, budget)?,
        None => incidence::Cache::default().bind(&scoped.menus, budget)?,
    };
    let restrictions = family.map(|f| f.index(&claims.coupled, budget)).transpose()?;
    let previous = match state {
        Some(cache) => cache.geometry.lock().map_err(|_| "funding history poisoned")?.clone(),
        None => None,
    };
    let compatible = previous.as_ref().filter(|prior| prior.capital.same_funding_structure(bankroll));
    type ScopeBuiltCols = Result<(Vec<Column>, Vec<(usize, usize)>, BTreeMap<String, u64>, adverse::Witnesses, Option<Q>), BuildError>;
    let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let reused_projections = std::sync::atomic::AtomicUsize::default();
    let build_scope_cols = |range: std::ops::Range<usize>| -> ScopeBuiltCols {
        let mut local_cols = Vec::new();
        let mut retained = Vec::new();
        let mut projected = adverse::Witnesses::default();
        let mut tick: Option<Q> = None;
        let mut local_refusals: BTreeMap<String, u64> = BTreeMap::new();
        for s in range {
            budget.check()?;
            let menu = &scoped.menus[s];
            let required = restrictions.as_ref()
                .and_then(|rules| adverse::requirements(menu, rules));
            let screen = required.and_then(|row| adverse::reuse(menu, row, &basis));
            if let Some(adverse::ResultKind::Project(proof, precision)) = screen {
                if profile {
                    reused_projections.fetch_add(1, Ordering::Relaxed);
                }
                if let Some(value) = precision {
                    tick = Some(match tick { Some(old) => old.min(&value), None => value });
                }
                projected.push(s, proof);
                continue;
            }
            // A completed negative witness search keeps every native column.
            // Reuse its debits only under the original full funding geometry.
            if let Some(old) = compatible
                .filter(|_| screen.is_some() || required.is_none())
                .and_then(|prior| prior.prior_scope(s, menu))
            {
                retained.push((s, old));
                continue;
            }
            let start = local_cols.len();
            for (a, alt) in menu.alternatives.iter().enumerate() {
                budget.check()?;
                if alt.kind == ActKind::Hold {
                    continue;
                }
                match funded_alternative(bankroll, &menu.domain, alt) {
                    Ok((unit, units, debits)) => {
                        local_cols.push(Column {
                            source: Source::Menu { scope: s, alternative: a },
                            native: Arc::new(NativeColumn {
                                spot: OnceLock::new(),
                                kind: alt.kind,
                                sequential: alt.sequential,
                                unit,
                                units,
                                hold: Q::zero(),
                                debits,
                            }),
                        });
                    }
                    Err(reason) => {
                        *local_refusals.entry(format!("column: {reason}")).or_default() += 1;
                    }
                }
            }
            if let Some(row) = required {
                let added = &local_cols[start..];
                if let Some(proof) = adverse::witness(menu, added, bankroll, row, budget)? {
                    let precision = added.iter()
                        .filter_map(|column| tick_value(bankroll, &column.unit[0]))
                        .reduce(|a, b| a.min(&b));
                    adverse::remember(menu, row, &basis,
                        adverse::ResultKind::Project(proof.clone(), precision.clone()));
                    if let Some(value) = precision {
                        tick = Some(match tick { Some(old) => old.min(&value), None => value });
                    }
                    projected.push(s, proof);
                    local_cols.truncate(start);
                } else if !added.is_empty() && added.len() + 1 == menu.alternatives.len() {
                    adverse::remember(menu, row, &basis,
                        adverse::ResultKind::Retain);
                }
            }
            for working in &menu.working {
                let mut leg = working.leg.clone();
                bind_account(bankroll, &mut leg)?;
                let debits = reservation(bankroll, std::slice::from_ref(&leg))?;
                local_cols.push(Column {
                    source: Source::Working { scope: s, order: working.order },
                    native: Arc::new(NativeColumn {
                        spot: OnceLock::new(),
                        kind: ActKind::CancelOrder,
                        sequential: false,
                        unit: vec![leg],
                        units: Q::one(),
                        hold: Q::one(),
                        debits,
                    }),
                });
            }
        }
        Ok((local_cols, retained, local_refusals, projected, tick))
    };
    let mut fresh = Vec::new();
    let mut retained = Vec::new();
    let mut projected = adverse::Witnesses::default();
    let mut precision: Option<Q> = None;
    let chunks = if threads > 1 && scoped.menus.len() >= parallel_threshold {
        let chunk_size = scoped.menus.len().div_ceil(threads);
        let mut ranges = Vec::new();
        let mut start = 0usize;
        while start < scoped.menus.len() {
            let end = (start + chunk_size).min(scoped.menus.len());
            ranges.push(start..end);
            start = end;
        }
        let slots: Vec<std::sync::Mutex<Option<ScopeBuiltCols>>> =
            (0..ranges.len()).map(|_| std::sync::Mutex::new(None)).collect();
        crate::parallel::pool().scope(|sc| {
            for (range, slot) in ranges.into_iter().zip(&slots) {
                let run = &build_scope_cols;
                sc.spawn(move |_| {
                    *slot.lock().expect("assemble columns slot") = Some(run(range));
                });
            }
        });
        slots
            .into_iter()
            .map(|slot| {
                slot.into_inner()
                    .expect("assemble columns slot")
                    .expect("assemble columns slot filled")
            })
            .collect()
    } else {
        vec![build_scope_cols(0..scoped.menus.len())]
    };
    for chunk in chunks {
        let (local_cols, unchanged, local_refusals, proofs, tick) = chunk?;
        projected.append(proofs);
        if let Some(value) = tick {
            precision = Some(match precision { Some(old) => old.min(&value), None => value });
        }
        retained.extend(unchanged);
        if !local_cols.is_empty() {
            fresh.push(local_cols);
        }
        for (reason, count) in local_refusals {
            *refusals.entry(reason).or_default() += count;
        }
    }


    // If all spans survived, reuse them in place. Otherwise weave only
    // retained spans and fresh native columns in canonical scope order.
    let unchanged = compatible.filter(|prior| fresh.is_empty()
        && retained.len() == prior.spans.len()
        && retained.iter().all(|(scope, old)| scope == old)
        && prior.depth.current(scoped));
    if profile && !scoped.menus.is_empty() {
        let kept = retained.len() + reused_projections.load(Ordering::Relaxed);
        eprintln!("funding_scopes {}", serde_json::json!({
            "cut": scoped.cut, "visited": scoped.menus.len(), "unchanged": kept,
            "recomputed": scoped.menus.len() - kept, "matrix_reused": unchanged.is_some(),
            "fresh_native_columns": fresh.iter().map(Vec::len).sum::<usize>(),
        }));
    }
    let geometry_start = Instant::now();
    let geometry = if let Some(prior) = unchanged {
        prior.bind_cash(bankroll, &scale)?
    } else {
        let retained_count = retained.iter().map(|(_, scope)| {
            compatible.expect("retained span has funding").spans[scope].range.len()
        }).sum::<usize>();
        let count = retained_count + fresh.iter().map(Vec::len).sum::<usize>();
        let mut columns = Vec::with_capacity(count);
        let mut fresh = fresh.into_iter().flatten().peekable();
        for (s, old) in retained {
            budget.check()?;
            while fresh.peek().is_some_and(|column| match column.source {
                Source::Menu { scope, .. } | Source::Working { scope, .. } => scope < s,
            }) {
                budget.check()?;
                columns.push(fresh.next().expect("preceding column"));
            }
            let prior = compatible.expect("retained span has funding");
            for index in prior.spans[&old].range.clone() {
                budget.check()?;
                let mut column = prior.columns[index].clone();
                let Source::Menu { scope, .. } = &mut column.source else {
                    return Err("working order in retained native batch".into());
                };
                *scope = s;
                columns.push(column);
            }
        }
        for column in fresh {
            budget.check()?;
            columns.push(column);
        }
        match compatible {
            Some(prior) if prior.current(scoped, &columns) => prior.bind_cash(bankroll, &scale)?,
            _ => Arc::new(compile_geometry(scoped, bankroll, columns, &scale, budget)?),
        }
    };
    if profile {
        eprintln!("geometry {}", serde_json::json!({
            "cut": scoped.cut, "seconds": geometry_start.elapsed().as_secs_f64(),
            "same_matrix": previous.as_ref().is_some_and(|old| Arc::ptr_eq(old, &geometry)),
        }));
    }
    if let Some(cache) = state {
        if !previous.as_ref().is_some_and(|old| Arc::ptr_eq(old, &geometry)) {
            *cache.geometry.lock().map_err(|_| "funding history poisoned")? = Some(geometry.clone());
        }
    }
    if let Some(tick) = &geometry.tick {
        precision = Some(match precision { Some(old) => old.min(tick), None => tick.clone() });
    }
    let precision = match precision {
        Some(value) => value.over(Sign::Pos, &scale),
        None => Q::one(),
    };
    let classifications = match cut.classifier {
        Some(classify) => classify_columns(&geometry.columns, classify, budget)?,
        None => Arc::default(),
    };
    Ok(Funding {
        classifications,
        projected: Arc::new(projected.bind(&claims)),
        claims,
        held,
        geometry,
        total,
        scale,
        precision,
        refusals,
    })
}

fn compile_geometry(
    scoped: &Scoped,
    bankroll: &BankrollState,
    columns: Vec<Column>,
    scale: &PosQ,
    budget: &Budget<'_>,
) -> Result<Geometry, BuildError> {
    // Portfolio rows: each column's units, each pool's budget, each route and resource.
    let mut rows = Rows {
        entries: Vec::with_capacity(columns.len()),
        bounds: Vec::new(),
    };
    let mut solicitations = BTreeMap::new();
    for (c, column) in columns.iter().enumerate() {
        budget.check()?;
        let r = rows.row(column.units.clone());
        rows.add(r, c, Q::one());
        if let Some(leg) = column.unit.first() {
            if let Some(plan) = &leg.quote {
                let key = (&leg.origin, &plan.rfq_id);
                let row = solicitations.entry(key).or_insert_with(|| rows.row(Q::one()));
                rows.add(*row, c, Q::one());
            }
        }
    }
    constrain_exits(&mut rows, bankroll, &columns)?;
    // Transpose once. A working order is already reserved and cannot fund
    // another column until its release is acknowledged.
    let mut draws = vec![Vec::new(); bankroll.pools.len()];
    let mut standing = vec![Q::zero(); bankroll.pools.len()];
    for (c, column) in columns.iter().enumerate() {
        budget.check()?;
        for (k, debit) in &column.debits {
            if column.hold.is_zero() {
                draws[*k].push((c, debit));
            } else {
                standing[*k] = standing[*k].add(&debit.mul(&column.hold));
            }
        }
    }
    let cash = CashRows { bankroll, standing: &standing };
    let free = cash.free(scale);
    let mut pool_rows = vec![None; bankroll.pools.len()];
    for (k, uses) in draws.iter().enumerate() {
        if !uses.is_empty() {
            let row = rows.row(cash.pool(k));
            pool_rows[k] = Some(row);
            for &(c, debit) in uses {
                rows.add(row, c, debit.clone());
            }
        }
    }
    // Wallets sharing collateral retain their individual rows. The joint
    // row sums all draws on the group, including simultaneous exercises.
    let mut shared_rows = Vec::new();
    for (index, group) in bankroll.shared.iter().enumerate() {
        let (bound, locked) = cash.shared(index);
        let mut costs = BTreeMap::<usize, Q>::new();
        for &k in group {
            let rate = &bankroll.pools[k].numeraire_rate;
            for &(c, debit) in &draws[k] {
                budget.check()?;
                let cost = costs.entry(c).or_insert_with(Q::zero);
                *cost = cost.add(&debit.mul(rate));
            }
        }
        if locked || costs.values().any(Q::is_positive) {
            let row = rows.row(bound);
            shared_rows.push((index, row));
            for (c, cost) in costs {
                rows.add(row, c, cost);
            }
        }
    }
    drop(draws);
    let depth = depth::Depth::bind_until(scoped, &columns, budget)?;
    // Necessary linear conditions. Recheck the exact walk at the chosen quantities.
    if let Some(menu) = scoped.menus.first() {
        let inventory = &menu.inventory;
        let mut standing: BTreeMap<u64, Q> = BTreeMap::new();
        for u in menu.reserved_uses.iter() {
            let slot = standing.entry(u.route_id).or_insert_with(Q::zero);
            *slot = slot.add(&u.quantity);
        }
        // IDs are allocated as segments change. Live and replay may
        // allocate them in different orders. Number rows by the first
        // consuming column and leg, independent of those local addresses.
        let mut order = Vec::new();
        let mut uses: BTreeMap<u64, Vec<(usize, Q)>> = BTreeMap::new();
        for (c, u) in depth.touches() {
            budget.check()?;
            let users = uses.entry(u.route_id).or_insert_with(|| {
                order.push(u.route_id);
                Vec::new()
            });
            users.push((c, u.quantity.over(Sign::Pos, &positive(&columns[c].units)?)));
        }
        let mut resources = Vec::new();
        let mut by_resource = BTreeMap::<u64, Vec<exact::liquidity::RouteCapacity>>::new();
        for id in order {
            budget.check()?;
            let route = inventory.route_capacity(id).ok_or("missing portfolio route")?;
            let held = match standing.get(&id) {
                Some(q) => q.clone(),
                None => Q::zero(),
            };
            let row = rows.row(route.capacity.sub(&held));
            for (c, quantity) in &uses[&id] {
                rows.add(row, *c, quantity.clone());
            }
            by_resource.entry(route.resource_id).or_insert_with(|| {
                resources.push(route.resource_id);
                Vec::new()
            }).push(route);
        }
        // Standing uses on aliases outside the proposed routes still draw
        // on their shared resource. Count each alias once.
        for id in standing.keys().filter(|id| !uses.contains_key(id)) {
            budget.check()?;
            let route = inventory.route_capacity(*id).ok_or("missing reserved route")?;
            if let Some(routes) = by_resource.get_mut(&route.resource_id) {
                routes.push(route);
            }
        }
        for id in resources {
            budget.check()?;
            let routes = &by_resource[&id];
            let resource = inventory.resource_capacity(id).ok_or("missing shared depth")?;
            let mut held = Q::zero();
            for route in routes {
                if let Some(q) = standing.get(&route.id) {
                    held = held.add(&q.mul(&route.units));
                }
            }
            let r = rows.row(resource.capacity.sub(&held));
            for route in routes {
                if let Some(users) = uses.get(&route.id) {
                    for (c, q) in users {
                        rows.add(r, *c, q.mul(&route.units));
                    }
                }
            }
        }
    }

    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        use super::observation::q_f64;
        for (c, column) in columns.iter().enumerate() {
            budget.check()?;
            for leg in column.unit.iter().filter(|leg| leg.closing) {
                let Source::Menu { scope, alternative } = column.source else { continue };
                let menu = &scoped.menus[scope];
                let alt = &menu.alternatives[alternative];
                let slices: Vec<_> = alt.route_uses.iter()
                    .zip(alt.legs.iter().filter(|l| l.mode.immediate()))
                    .flat_map(|(path, order)| path.prefix(&order.quantity))
                    .map(|(_, r)| (r.route_id, q_f64(&r.quantity))).collect();
                eprintln!("exit {c} {} {} {:?} price {} qty {} depth {slices:?}",
                    leg.origin, String::from_utf8_lossy(&leg.listing.1), leg.order_intent()?,
                    q_f64(&leg.limit), q_f64(&leg.quantity.mul(&column.units)));
            }
        }
    }
    let mut tick: Option<Q> = None;
    let mut spans = BTreeMap::new();
    let mut hold = Vec::with_capacity(columns.len());
    for (index, column) in columns.iter().enumerate() {
        hold.push(column.hold.clone());
        let scope = match column.source {
            Source::Menu { scope, .. } | Source::Working { scope, .. } => scope,
        };
        let alternatives = &scoped.menus[scope].alternatives;
        let span = spans.entry(scope).or_insert_with(|| NativeSpan {
            range: index..index,
            orders: alternatives.identity(),
            grid: scoped.menus[scope].domain.grid_identity(),
            working: false,
        });
        span.range.end = index + 1;
        span.working |= matches!(column.source, Source::Working { .. });
        budget.check()?;
        for leg in &column.unit {
            if let Some(v) = tick_value(bankroll, leg) {
                tick = Some(match tick {
                    None => v,
                    Some(p) => p.min(&v),
                });
            }
        }
    }
    let native = columns.len();
    let n_rows = rows.bounds.len();
    let mut coefficients = rows.entries;
    coefficients.reserve(n_rows);
    for r in 0..n_rows {
        budget.check()?;
        coefficients.push(SparseCoefficient {
            row: r,
            column: native + r,
            value: Q::one(),
        });
    }
    budget.check()?;
    coefficients.sort_unstable_by_key(|e| (e.row, e.column));
    coefficients.dedup_by(|next, prior| {
        if next.row == prior.row && next.column == prior.column {
            prior.value = prior.value.add(&next.value);
            true
        } else {
            false
        }
    });
    let exposure = ExposureIndex::new(
        &columns,
        SparseMatrix { rows: n_rows, columns: native + n_rows, coefficients },
    );
    Ok(Geometry {
        structure: Arc::new(FundingStructure {
            hold: Arc::new(hold),
            standing,
            shared_rows,
            native: spans.keys().copied().collect(),
            by_batch: spans.iter().map(|(&scope, span)| (span.orders.as_ptr().addr(), scope)).collect(),
            spans,
            exposure: Arc::new(exposure),
            columns: Arc::new(columns),
            depth: Arc::new(depth),
            pool_rows,
            tick,
        }),
        version: Arc::default(),
        capital: bankroll.clone(),
        bounds: rows.bounds.into(),
        free,
    })
}

fn assemble_until(
    cut: &PricingCut<'_>,
    credal: &LawBook<'_>,
    rates: &BTreeMap<view::state::AccountKey, Q>,
    budget: &Budget<'_>,
) -> Result<Joint, BuildError> {
    budget.check()?;
    let profile = std::env::var_os("SEMARB_JOINT_PROFILE").is_some();
    let t_start = Instant::now();
    let scoped = cut.scoped;
    let bankroll = cut.bankroll;
    let funding = cut.funding(budget)?;
    let columns = &funding.columns;
    let precision = &funding.precision;
    let scale = &funding.scale;
    let t_funded = Instant::now();
    if !funding.projected.is_empty() && rates.values().any(Q::is_negative) {
        return Err("negative rate outside adverse proof".into());
    }
    // Laws constrain execution after construction. Lack of a fill estimate
    // leaves its bit free, including zero and every adverse realization.
    // Conditioning admission on a marginal would erase hedges and trades
    // whose surplus follows directly from the contract.
    if let Some(family) = &cut.family {
        credal.validate(family.active, &funding.projected)?;
    }
    let (refined_domains, truncated_unbounded) =
        refine_measured_domains(scoped, credal.settlement(), &funding)?;
    let settlement = credal.settlement();
    let threads = match std::thread::available_parallelism() {
        Ok(n) => n.get(),
        Err(_) => 1,
    };
    // classified(measured_machine): parallel thread dispatch threshold avoids spawning overhead on small cuts
    let parallel_threshold = 64usize;
    // Each discount factor within an eighth of it.
    let enclosure = precision.over(Sign::Pos, &PosQ::whole(two_to(3)));


    // Scopes: worlds, held wealth, legs, and the credal laws that speak to them.
    let mut credal_rows = Credal {
        bounds: Vec::new(),
        terms: BTreeMap::new(),
    };
    let events_start = Instant::now();
    let (mut atoms, needed) =
        world_events(scoped, &refined_domains, settlement, &funding, &mut credal_rows, budget)?;
    let kept = needed.ordered();
    let events_end = Instant::now();
    struct LocalScopeBuilt {
        scope_idx: usize,
        scope: FactoredScope,
        releases: Vec<(usize, Option<Q>)>,
        local_bounds: Vec<Q>,
        local_terms: Vec<FactoredTerm>,
    }
    let work = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let credit_ns = std::sync::atomic::AtomicU64::default();
    let credits = std::sync::atomic::AtomicUsize::default();
    let reused = std::sync::atomic::AtomicUsize::default();
    let build_one_scope = |s: usize| -> Result<LocalScopeBuilt, BuildError> {
        budget.check()?;
        let menu = &scoped.menus[s];
        let is_refined = refined_domains.contains_key(&s);
        let domain = scope_domain(scoped, &refined_domains, s);
        let clock = Clock {
            now: &menu.now,
            rates,
            precision: enclosure.clone(),
            zero: Q::zero(),
        };
        let worlds = domain.worlds.len();
        let mut base = Vec::with_capacity(worlds);
        for w in 0..worlds {
            budget.check()?;
            base.push(held_wealth(bankroll, scale, &clock, menu, domain, w)?);
        }
        let mut legs: Vec<FactoredLeg> = Vec::new();
        let mut orders: Vec<(usize, &Leg)> = Vec::new();
        let mut lot_sizes = Vec::new();
        let span = match funding.spans.get(&s) {
            Some(span) => span.range.clone(),
            None => 0..0, // settlement or held claim without native columns
        };
        let mut releases = Vec::with_capacity(span.len());
        let mut local_bounds: Vec<Q> = Vec::new();
        let mut local_terms: Vec<FactoredTerm> = Vec::new();
        let push_local_row = |bounds: &mut Vec<Q>, b: Q| -> usize {
            bounds.push(b);
            bounds.len() - 1
        };
        let mut horizons = BTreeMap::<usize, Option<Q>>::new();
        for c in span {
            budget.check()?;
            let column = &columns[c];
            let slot = (cut.state.is_some() && rates.is_empty() && !is_refined).then_some(&column.spot);
            let prior = slot.and_then(OnceLock::get)
                .filter(|profile| profile.current(domain, scale, &column.unit));
            let first_leg = legs.len();
            let mut latest: Option<Q> = Some(Q::zero());
            for (i, leg) in columns[c].unit.iter().enumerate() {
                let compiled = match columns[c].source {
                    Source::Menu { scope, alternative } => scoped.menus[scope].alternatives[alternative].compiled(),
                    Source::Working { .. } => None,
                };
                let (cash, last) = if let Some(saved) = prior {
                    // Many limit prices share the same release schedule.
                    // Never carry an absolute or relative deadline across cuts.
                    let last = match saved.claims[i] {
                        Some(claim) => {
                            let entry = horizons.entry(claim);
                            match entry {
                                std::collections::btree_map::Entry::Occupied(row) => row.get().clone(),
                                std::collections::btree_map::Entry::Vacant(row) => {
                                    let mut last = Some(Q::zero());
                                    for w in 0..worlds {
                                        let due = leg_release(&clock, domain, w, leg)?;
                                        last = last.zip(due).map(|(a, b)| a.max(&b));
                                    }
                                    row.insert(last).clone()
                                }
                            }
                        }
                        None => leg_release(&clock, domain, 0, leg)?,
                    };
                    (saved.cash[i].clone(), last)
                } else {
                    leg_profile(bankroll, scale, &clock, domain, leg, compiled)?
                };
                latest = latest.zip(last).map(|(a, b)| a.max(&b));
                legs.push(FactoredLeg { column: c, cash });
                let issued = match columns[c].source {
                    Source::Menu { scope, alternative } => {
                        &scoped.menus[scope].alternatives[alternative].legs[i]
                    }
                    Source::Working { .. } => leg,
                };
                lot_sizes.push(&leg.quantity);
                orders.push((c, issued));
            }
            if let Some(slot) = slot {
                slot.get_or_init(|| Box::new(SpotProfile {
                    grid: domain.grid_identity(),
                    credit: Default::default(),
                    scale: scale.clone(),
                    claims: column.unit.iter()
                        .map(|leg| domain.claim_index(&leg.origin, &leg.listing))
                        .collect(),
                    cash: legs[first_leg..].iter().map(|leg| leg.cash.clone()).collect(),
                }));
            }
            if columns[c].kind == ActKind::RfqQuote && columns[c].unit.len() == 2 {
                let row = push_local_row(&mut local_bounds, Q::zero());
                let end = legs.len();
                for world in 0..worlds {
                    local_terms.push(FactoredTerm {
                        row,
                        world,
                        legs: vec![end - 2, end - 1],
                        coefficient: Q::one().neg(),
                    });
                }
            }
            if columns[c].sequential && columns[c].unit.len() > 1 {
                // Structural contingency: a contingent child leg cannot fill when its
                // parent probe leg misses: Pr(F_0 = 0, F_k = 1) = 0 <=> [F_0, F_k] - [F_k] >= 0.
                let end = legs.len();
                for child_leg in (first_leg + 1)..end {
                    let row = push_local_row(&mut local_bounds, Q::zero());
                    for world in 0..worlds {
                        local_terms.push(FactoredTerm {
                            row,
                            world,
                            legs: vec![first_leg, child_leg],
                            coefficient: Q::one(),
                        });
                        local_terms.push(FactoredTerm {
                            row,
                            world,
                            legs: vec![child_leg],
                            coefficient: Q::one().neg(),
                        });
                    }
                }
            }
            releases.push((c, latest));
        }
        let mut accruals: Vec<(usize, FactoredLeg, Q)> = Vec::new();
        let mut applicable = BTreeMap::new();
        let is_contingent_child = |l: usize, orders: &[(usize, &Leg)]| -> bool {
            let col = orders[l].0;
            columns[col].sequential && l > 0 && orders[l - 1].0 == col
        };
        for (l, (_, leg)) in orders.iter().enumerate() {
            if is_contingent_child(l, &orders) {
                continue;
            }
            let key = super::credal::OrderKey::of(leg);
            for (i, law) in credal.orders(key) {
                let (_, candidates) = applicable.entry(i).or_insert_with(|| (law, Vec::new()));
                if candidates.last() != Some(&l) {
                    candidates.push(l);
                }
            }
        }
        // Any leg covered by a calibrated joint `(filled, paid)` `$Z^*$` `JointRead` is governed
        // directly by that calibrated joint distribution — never clobbered by legacy pre-`$Z^*$`
        // marginal/conditional fill heuristics in the same `LawBook`.
        let mut zstar_covered = vec![false; orders.len()];
        for (law, candidates) in applicable.values() {
            if let Law::Event { parts, .. } = law {
                if !parts.iter().any(|p| p.paid.is_some()) {
                    continue;
                }
                let covers = |part: &Part, l: usize| part.order.covers(orders[l].1);
                if parts.len() == 1 {
                    for &l in candidates {
                        if covers(&parts[0], l) {
                            zstar_covered[l] = true;
                        }
                    }
                } else {
                    for mine in candidates.chunk_by(|&a, &b| orders[a].0 == orders[b].0) {
                        if let Some(assigned) = assign(parts, mine, &covers) {
                            for l in assigned {
                                zstar_covered[l] = true;
                            }
                        }
                    }
                }
            }
        }
        for (law, candidates) in applicable.into_values() {
            budget.check()?;
            match law {
                Law::Contact { order, upper } => {
                    for l in candidates {
                        let leg = orders[l].1;
                        if order.covers(leg) {
                            let row = push_local_row(&mut local_bounds, upper.neg());
                            for world in 0..worlds {
                                local_terms.push(FactoredTerm {
                                    row,
                                    world,
                                    legs: vec![l],
                                    coefficient: Q::one().neg(),
                                });
                            }
                        }
                    }
                }
                Law::ConditionalFill {
                    order,
                    positive,
                    lower,
                } => {
                    for l in candidates {
                        if zstar_covered[l] {
                            continue;
                        }
                        let leg = orders[l].1;
                        if !order.covers(leg) {
                            continue;
                        }
                        let row = push_local_row(&mut local_bounds, Q::zero());
                        for w in 0..worlds {
                            budget.check()?;
                            let Resolution::Determined(award) =
                                resolution_of(domain, &domain.worlds[w], leg)?
                            else {
                                continue;
                            };
                            if award.is_positive() != *positive {
                                continue;
                            }
                            local_terms.push(FactoredTerm {
                                row,
                                world: w,
                                legs: Vec::new(),
                                coefficient: lower.neg(),
                            });
                            local_terms.push(FactoredTerm {
                                row,
                                world: w,
                                legs: vec![l],
                                coefficient: Q::one(),
                            });
                        }
                    }
                }
                Law::Accrual(accrual) => {
                    let super::credal::Accrual {
                        order,
                        asset,
                        amount,
                        release,
                        lower,
                        ..
                    } = &**accrual;
                    for l in candidates {
                        let (c, leg) = &orders[l];
                        if leg.mode.immediate() || !order.covers(leg) {
                            continue;
                        }
                        if accruals.iter().any(|(of, _, _)| *of == l) {
                            continue;
                        }
                        let Some(whole) = positive_or_none(&order.quantity) else {
                            continue;
                        };
                        let credit_start = work.then(Instant::now);
                        let (part, current) = lot_credit(
                            columns[*c].spot.get().map(Box::as_ref), amount, lot_sizes[l], &whole, scale,
                        )?;
                        if work {
                            credits.fetch_add(1, Ordering::Relaxed);
                            if current {
                                reused.fetch_add(1, Ordering::Relaxed);
                            }
                        }
                        let rate = rate_of(
                            clock.rates,
                            &leg.origin,
                            leg.account.as_deref(),
                            asset,
                            &clock.zero,
                        );
                        // Conversion and discount are homogeneous in the
                        // payment under positive wealth normalization.
                        let cash = if *asset == bankroll.numeraire {
                            vec![discounted(&part, release.as_ref(), rate, &clock.precision)?; worlds]
                        } else {
                            let mut cash = Vec::with_capacity(worlds);
                            for world in &domain.worlds {
                                let value = in_numeraire(
                                    bankroll, world, &leg.origin, leg.account.as_deref(), asset, &part,
                                )?;
                                cash.push(discounted(&value, release.as_ref(), rate, &clock.precision)?);
                            }
                            cash
                        };
                        if let Some(start) = credit_start {
                            let ns = u64::try_from(start.elapsed().as_nanos()).expect("credit elapsed ns");
                            credit_ns.fetch_add(ns, Ordering::Relaxed);
                        }
                        accruals.push((l, FactoredLeg { column: *c, cash }, lower.clone()));
                    }
                }
                Law::SequentialFill { parent, child, lower } => {
                    if !lower.is_positive() {
                        continue;
                    }
                    for p in candidates {
                        let (col, parent_leg) = orders[p];
                        if !columns[col].sequential || is_contingent_child(p, &orders) || !parent.covers(parent_leg) {
                            continue;
                        }
                        let mut c_l = p + 1;
                        while c_l < orders.len() && orders[c_l].0 == col {
                            if child.covers(orders[c_l].1) {
                                let row = push_local_row(&mut local_bounds, Q::zero());
                                for w in 0..worlds {
                                    local_terms.push(FactoredTerm {
                                        row,
                                        world: w,
                                        legs: vec![p, c_l],
                                        coefficient: Q::one(),
                                    });
                                    local_terms.push(FactoredTerm {
                                        row,
                                        world: w,
                                        legs: vec![p],
                                        coefficient: lower.neg(),
                                    });
                                }
                            }
                            c_l += 1;
                        }
                    }
                }
                Law::SequentialConditionalFill {
                    parent,
                    child,
                    positive,
                    lower,
                } => {
                    if !lower.is_positive() {
                        continue;
                    }
                    for p in candidates {
                        let (col, parent_leg) = orders[p];
                        if !columns[col].sequential || is_contingent_child(p, &orders) || !parent.covers(parent_leg) {
                            continue;
                        }
                        let mut c_l = p + 1;
                        while c_l < orders.len() && orders[c_l].0 == col {
                            let child_leg = orders[c_l].1;
                            if child.covers(child_leg) {
                                let row = push_local_row(&mut local_bounds, Q::zero());
                                for w in 0..worlds {
                                    budget.check()?;
                                    let Resolution::Determined(award) =
                                        resolution_of(domain, &domain.worlds[w], child_leg)?
                                    else {
                                        continue;
                                    };
                                    if award.is_positive() != *positive {
                                        continue;
                                    }
                                    local_terms.push(FactoredTerm {
                                        row,
                                        world: w,
                                        legs: vec![p, c_l],
                                        coefficient: Q::one(),
                                    });
                                    local_terms.push(FactoredTerm {
                                        row,
                                        world: w,
                                        legs: vec![p],
                                        coefficient: lower.neg(),
                                    });
                                }
                            }
                            c_l += 1;
                        }
                    }
                }
                Law::World { .. } | Law::Rows { .. } | Law::Combination { .. } => {}
                Law::Event {
                    parts,
                    lower,
                    upper,
                } => {
                    let marginal_fill_only = parts.len() == 1 && parts[0].paid.is_none();
                    let covers = |part: &Part, l: usize| part.order.covers(orders[l].1);
                    let mut matches: Vec<Vec<usize>> = Vec::new();
                    if parts.len() == 1 {
                        for l in candidates {
                            if marginal_fill_only && zstar_covered[l] {
                                continue;
                            }
                            if covers(&parts[0], l) {
                                matches.push(vec![l]);
                            }
                        }
                    } else {
                        for mine in candidates.chunk_by(|&a, &b| orders[a].0 == orders[b].0) {
                            if let Some(assigned) = assign(parts, mine, &covers) {
                                matches.push(assigned);
                            }
                        }
                    }
                    for matched in matches {
                        budget.check()?;
                        let mut bound_rows = Vec::new();
                        let transfers = |floor: bool| {
                            parts.iter().zip(&matched).all(|(part, &l)| {
                                part.filled.is_none_or(|filled| filled == floor)
                                    || part.order.quantity == *lot_sizes[l]
                            })
                        };
                        if lower.is_positive() && transfers(true) {
                            bound_rows.push((push_local_row(&mut local_bounds, lower.clone()), Q::one()));
                        }
                        if upper.compare(&Q::one()) == Cmp::Less && transfers(false) {
                            bound_rows.push((
                                push_local_row(&mut local_bounds, upper.neg()),
                                Q::one().neg(),
                            ));
                        }
                        for (row, sign) in bound_rows {
                            for (w, world) in domain.worlds.iter().enumerate() {
                                let mut holds = true;
                                for (part, &l) in parts.iter().zip(&matched) {
                                    if let Some(paid) = part.paid {
                                        if pays(domain, world, orders[l].1)? != paid {
                                            holds = false;
                                        }
                                    }
                                }
                                if !holds {
                                    continue;
                                }
                                local_terms.extend(event_terms(row, w, parts, &matched, &sign));
                            }
                        }
                    }
                }
            }
        }
        for (order_leg, accrual, lower) in accruals {
            let reward_leg = legs.len();
            legs.push(accrual);
            let row = push_local_row(&mut local_bounds, lower);
            for w in 0..worlds {
                budget.check()?;
                local_terms.push(FactoredTerm {
                    row,
                    world: w,
                    legs: vec![reward_leg],
                    coefficient: Q::one(),
                });
                local_terms.push(FactoredTerm {
                    row,
                    world: w,
                    legs: vec![order_leg, reward_leg],
                    coefficient: Q::one().neg(),
                });
            }
        }
        Ok(LocalScopeBuilt {
            scope_idx: s,
            scope: FactoredScope {
                worlds,
                base,
                continuation: vec![Q::zero(); worlds],
                legs,
                terms: Vec::new(),
            },
            releases,
            local_bounds,
            local_terms,
        })
    };
    let built_scopes: Vec<LocalScopeBuilt> =
        if threads > 1 && kept.len() >= parallel_threshold {
            let chunk_size = kept.len().div_ceil(threads);
            let results: Vec<Result<Vec<LocalScopeBuilt>, BuildError>> =
                crate::parallel::map_chunks(&kept, chunk_size, |chunk| {
                    let mut out = Vec::with_capacity(chunk.len());
                    for &s in chunk {
                        out.push(build_one_scope(s)?);
                    }
                    Ok(out)
                });
            let mut flat = Vec::with_capacity(kept.len());
            for batch in results {
                flat.extend(batch?);
            }
            flat
        } else {
            let mut flat = Vec::with_capacity(kept.len());
            for &s in kept.iter() {
                flat.push(build_one_scope(s)?);
            }
            flat
        };
    let scopes_end = Instant::now();
    let mut scopes = Vec::with_capacity(kept.len());
    let mut release: Vec<Option<Q>> = vec![None; columns.len()];
    for built in built_scopes {
        budget.check()?;
        let base_row = credal_rows.bounds.len();
        credal_rows.bounds.extend(built.local_bounds);
        let mut terms = built.local_terms;
        for term in &mut terms {
            term.row += base_row;
        }
        if let Some(mut settlement) = credal_rows.terms.remove(&built.scope_idx) {
            settlement.append(&mut terms);
            terms = settlement;
        }
        terms.sort_by(|a, b| (a.world, a.row, &a.legs).cmp(&(b.world, b.row, &b.legs)));
        terms.dedup_by(|next, prior| {
            if next.world == prior.world && next.row == prior.row && next.legs == prior.legs {
                prior.coefficient = prior.coefficient.add(&next.coefficient);
                true
            } else {
                false
            }
        });
        terms.retain(|t| !t.coefficient.is_zero());
        let mut scope = built.scope;
        scope.terms = terms;
        scopes.push(scope);
        for (c, rel) in built.releases {
            release[c] = rel;
        }
    }
    for atom in &mut atoms {
        for test in &mut atom.tests {
            test.scope = kept
                .binary_search(&test.scope)
                .map_err(|_| "settlement scope omitted")?;
        }
    }
    let native = columns.len();
    if work && !scoped.menus.is_empty() {
        let visited = credits.load(Ordering::Relaxed);
        let unchanged = reused.load(Ordering::Relaxed);
        eprintln!("assembly {}", serde_json::json!({
            "cut": scoped.cut, "columns": native, "funding": (t_funded - t_start).as_secs_f64(),
            "world_events": (events_end - events_start).as_secs_f64(),
            "scope_build": (scopes_end - events_end).as_secs_f64(),
            "pricing": t_funded.elapsed().as_secs_f64(), "credits": {
                "summed_worker_ns": credit_ns.load(Ordering::Relaxed),
                "visited": visited, "unchanged": unchanged, "recomputed": visited - unchanged,
            },
        }));
    }
    if profile {
        eprintln!("assemble: {native} cols, {} scopes, funding={:?} pricing={:?}",
                  scopes.len(), t_funded - t_start, t_funded.elapsed());
    }
    // Build `#![no_std]` tail-solvency monitors, unbounded-close guards, and exact `WorldMdd`
    // symbolic `2^N`-void solvency monitors for compact-void scopes.
    let mut tail_checks: Vec<TailScopeCheck> = Vec::new();
    let mut mdd_checks: Vec<MddScopeCheck> = Vec::new();
    let mut blocked_unbounded_close: BTreeSet<usize> = BTreeSet::new();
    for (factored_scope_idx, &s) in kept.iter().enumerate() {
        let menu = &scoped.menus[s];
        let domain_arc = match refined_domains.get(&s) {
            Some(d) => Arc::clone(d),
            None => Arc::clone(&menu.domain),
        };
        if domain_arc.compact_void_basis {
            let clock = Clock {
                now: &menu.now,
                rates,
                precision: enclosure.clone(),
                zero: Q::zero(),
            };
            let mut mark_combos: Vec<&[AssetMark]> = Vec::new();
            for world in &domain_arc.worlds {
                let slice: &[AssetMark] = &world.asset_marks;
                if !mark_combos.contains(&slice) {
                    mark_combos.push(slice);
                }
            }
            if mark_combos.is_empty() {
                mark_combos.push(&[]);
            }
            let outcomes = domain_arc.mdd.outcomes();
            let mut per_mark = Vec::with_capacity(mark_combos.len());
            for marks in mark_combos {
                let mut held_payoffs: BTreeMap<usize, Vec<Q>> = BTreeMap::new();
                for &h in &menu.holdings {
                    let held = &bankroll.holdings[h];
                    let Some(i) = domain_arc.claim_index(&held.origin, &held.holding.listing) else {
                        continue;
                    };
                    let asset = view::scoped_key(held.settlement.asset.id());
                    let rate =
                        rate_of(clock.rates, &held.origin, Some(&held.account), &asset, &clock.zero);
                    let entry = held_payoffs
                        .entry(i)
                        .or_insert_with(|| vec![Q::zero(); outcomes.len()]);
                    for (sym, (res, tag)) in outcomes.iter().enumerate() {
                        let paid = match res {
                            Resolution::Determined(unit) => {
                                held.settlement.pay(held.holding.side, &held.holding.quantity, unit)?
                            }
                            Resolution::VoidRefund => held.principal_basis.clone(),
                            Resolution::Pending => {
                                return Err(
                                    "a held claim is unresolved at the decision's horizon".into()
                                );
                            }
                        };
                        let value = in_numeraire_marks(
                            bankroll,
                            marks,
                            &held.origin,
                            Some(&held.account),
                            &asset,
                            &paid,
                        )?;
                        let rel = release_seconds(clock.now, &domain_arc.claims[i], tag)?;
                        let disc = discounted(&value, rel.as_ref(), rate, &clock.precision)?;
                        entry[sym] = entry[sym].add(&disc.over(Sign::Pos, scale));
                    }
                }
                let mut col_legs = Vec::new();
                if let Some(span) = funding.spans.get(&s) {
                    for c in span.range.clone() {
                        let mut claim_legs = Vec::new();
                        let mut unscoped = Vec::new();
                        for leg in &columns[c].unit {
                            match leg.law() {
                                None | Some(reading::outcome::Law::Exchange(_)) => {
                                    let (cash, _) = leg_cash_at(
                                        bankroll,
                                        &clock,
                                        marks,
                                        None,
                                        &Resolution::Pending,
                                        None,
                                        leg,
                                    )?;
                                    unscoped.push(cash.over(Sign::Pos, scale));
                                }
                                Some(_) => {
                                    if let Some(i) =
                                        domain_arc.claim_index(&leg.origin, &leg.listing)
                                    {
                                        let mut table = Vec::with_capacity(outcomes.len());
                                        for (res, tag) in outcomes {
                                            let (cash, _) = leg_cash_at(
                                                bankroll,
                                                &clock,
                                                marks,
                                                Some(&domain_arc.claims[i]),
                                                res,
                                                Some(tag),
                                                leg,
                                            )?;
                                            table.push(cash.over(Sign::Pos, scale));
                                        }
                                        claim_legs.push((i, table));
                                    }
                                }
                            }
                        }
                        if !claim_legs.is_empty() || !unscoped.is_empty() {
                            col_legs.push(MddColLegs {
                                column: c,
                                claim_legs,
                                unscoped,
                            });
                        }
                    }
                }
                per_mark.push(MddMarkTable {
                    held_payoffs,
                    col_legs,
                });
            }
            mdd_checks.push(MddScopeCheck {
                domain: Arc::clone(&domain_arc),
                factored_scope_idx,
                per_mark,
            });
        }
        let has_unbounded = domain_arc
            .claims
            .iter()
            .any(|c| c.settlement.measurement().is_some_and(|m| m.upper.is_none()));
        if !has_unbounded {
            continue;
        }
        let mut held_signed = vec![Q::zero(); domain_arc.claims.len()];
        for &h in &menu.holdings {
            let held = &bankroll.holdings[h];
            if let Some(i) = domain_arc.claim_index(&held.origin, &held.holding.listing) {
                let delta = match held.holding.side {
                    exact::schema::Side::Buy => held.holding.quantity.clone(),
                    exact::schema::Side::Sell => held.holding.quantity.neg(),
                };
                held_signed[i] = held_signed[i].add(&delta);
            }
        }
        let mut col_legs = Vec::new();
        if let Some(span) = funding.spans.get(&s) {
            for c in span.range.clone() {
                for leg in &columns[c].unit {
                    if let Some(i) = domain_arc.claim_index(&leg.origin, &leg.listing) {
                        let signed_qty = match leg.side {
                            exact::schema::Side::Buy => leg.quantity.clone(),
                            exact::schema::Side::Sell => leg.quantity.neg(),
                        };
                        col_legs.push((c, i, signed_qty));
                        if leg.closing
                            && leg.side == exact::schema::Side::Sell
                            && truncated_unbounded.contains(&(s, i))
                        {
                            blocked_unbounded_close.insert(c);
                        }
                    }
                }
            }
        }
        tail_checks.push(TailScopeCheck {
            domain: domain_arc,
            held_signed,
            col_legs,
        });
    }

    Ok(Joint {
        version: funding.version.clone(),
        classifications: funding.classifications.clone(),
        exposure: Arc::clone(&funding.exposure),
        depth: funding.depth.clone(),
        projected: funding.projected.clone(),
        problem: FactoredProblem {
            domain: FactoredDomain {
                atoms,
                free_wealth: funding.free.clone(),
                scopes,
                bounds: credal_rows.bounds,
                columns: native,
            }.into(),
            portfolio_a: funding.exposure.matrix.clone(),
            portfolio_b: funding.bounds.clone(),
        },
        columns: columns.clone(),
        hold: funding.hold.clone(),
        bankroll: funding.total.clone(),
        wealth_scale: scale.clone(),
        precision: precision.clone(),
        refusals: funding.refusals.clone(),
        pool_rows: funding.pool_rows.clone(),
        release,
        tail_checks: Arc::from(tail_checks),
        mdd_checks: Arc::from(mdd_checks),
        blocked_unbounded_close: Arc::new(blocked_unbounded_close),
    })
}

/// The breakpoint refinement and log enclosure that hold a bracket within `precision`: secants
/// within a quarter of it (`2^(-2r) / 8 <= precision / 4`, i.e. `2^(-2r) <= 2 · precision`) and
/// a logarithm enclosure no wider than a quarter of it at the domain's wealth range.
fn resolution(domain: &FactoredDomain, x: &[Q], precision: &Q) -> Result<(u32, u64), String> {
    let twice = precision.add(precision);
    let mut r = 1u32;
    while Q::one()
        .over(
            Sign::Pos,
            &PosQ::whole(two_to(r.checked_mul(2).ok_or("refinement overflow")?)),
        )
        .compare(&twice)
        == Cmp::Greater
    {
        r = r.checked_add(1).ok_or("refinement overflow")?;
    }
    let (low, high) = exact::factored::wealth_range(domain, x);
    let quarter = precision.over(Sign::Pos, &PosQ::whole(two_to(2)));
    // classified(wire_fact): enclosure series lengths are tried in steps of eight terms
    let step = 8u64;
    let mut terms = step;
    loop {
        let mut wide = false;
        for z in [&low, &high] {
            if !z.is_positive() {
                return Err("a joint world leaves no wealth".into());
            }
            let Opt::Some { value } = log_interval(z, terms) else {
                return Err("no logarithm".into());
            };
            if value.upper.sub(&value.lower).compare(&quarter) == Cmp::Greater {
                wide = true;
            }
        }
        if !wide {
            return Ok((r, terms));
        }
        terms = terms.checked_add(step).ok_or("log terms overflow")?;
    }
}

/// Optimize the improvement over the incumbent under each common law.
pub fn decide(joint: &Joint) -> Result<Decision, String> {
    decide_with_sleeves_bounded(joint, &SleeveLedger::new(), &[], None)
}

/// Decide at the cut under an optional hard wall-clock search deadline.
pub fn decide_bounded(joint: &Joint, deadline: Option<Instant>) -> Result<Decision, String> {
    decide_with_sleeves_bounded(joint, &SleeveLedger::new(), &[], deadline)
}

/// Decide at the cut with local suspensions of unsupported incremental risk.
pub fn decide_with_sleeves(
    joint: &Joint,
    sleeves: &SleeveLedger,
    column_sleeves: &[Sleeve],
) -> Result<Decision, String> {
    decide_with_sleeves_bounded(joint, sleeves, column_sleeves, None)
}

/// Solve over every jointly admissible direction and price new worlds as needed.
pub fn decide_with_sleeves_bounded(
    joint: &Joint,
    sleeves: &SleeveLedger,
    column_sleeves: &[Sleeve],
    deadline: Option<Instant>,
) -> Result<Decision, String> {
    fast::decide_exact(joint, sleeves, column_sleeves, deadline, Goal::CloseGap, None)
}

/// Reserve the already selected exercises without crediting proceeds or
/// moving any shared column. Native depth uses actual prefixes, while the
/// sparse problem retains its necessary linear bounds. The caller still
/// certifies the complete selection against the original portfolio.
pub fn decide_remaining(
    joint: &mut Joint,
    added: &BTreeMap<usize, Q>,
    sleeves: &SleeveLedger,
    column_sleeves: &[Sleeve],
    unavailable: &dyn Fn(&Column) -> bool,
    deadline: Option<Instant>,
) -> Result<Decision, String> {
    if deadline.is_some_and(|end| Instant::now() >= end) {
        return Ok(fast::timed_out_decision(joint));
    }
    for (&index, amount) in added {
        let column = joint.columns.get(index).ok_or("unknown armed column")?;
        if !amount.is_positive() || column.hold.add(amount).compare(&column.units) == Cmp::Greater {
            return Err("invalid armed reservation or unacknowledged release".into());
        }
    }
    let changed = joint.exposure.remaining(added, &joint.problem.portfolio_b)?;
    let remaining = joint.problem.portfolio_b.revised(changed)?;
    let residual = fast::Residual {
        added,
        unavailable,
        reserved: joint.depth.with_armed(added)?,
    };
    let bounds = std::mem::replace(&mut joint.problem.portfolio_b, remaining);
    let decision = fast::decide_exact(
        joint, sleeves, column_sleeves, deadline, Goal::CloseGap, Some(&residual),
    );
    joint.problem.portfolio_b = bounds;
    decision
}

/// A decision under the rate each pool's capital earns, found with it.
pub struct Priced {
    pub joint: Joint,
    pub decision: Decision,
    /// The rate, per second, each pool's flows were discounted at in `joint`.
    pub rates: BTreeMap<view::state::AccountKey, Q>,
    /// The searches made: one, where no pool's budget binds.
    pub searches: usize,
}

/// The rate of capital each pool's binding budget implies at a decision: the shadow price of
/// its budget row (growth per unit of the pool's asset) over the capital-weighted time the
/// decision's columns lock that pool, in bankroll units. Nothing where the budget does not
/// bind, where the decision draws nothing on the pool, or where what it draws states no
/// release.
fn binding_rates(
    joint: &Joint,
    decision: &Decision,
    bankroll: &BankrollState,
) -> Result<BTreeMap<view::state::AccountKey, Q>, String> {
    let mut out = BTreeMap::new();
    // The dual of a tangent with an open gap bounds opportunity, but
    // its resource prices are not the marginal prices of the executable
    // incumbent. Never capitalize those prices into its opportunity cost.
    let (Some(upper), Some(gain)) = (&decision.portfolio_upper, &decision.same_law_lower) else {
        return Ok(out);
    };
    if upper.sub(gain).compare(&joint.precision) == Cmp::Greater {
        return Ok(out);
    }
    // compile_geometry charges standing orders before creating each pool
    // row. Only new positive quantities enter its left side. Cancellation
    // cannot restore headroom. Read the exact same sparse rows as resize.
    let mut added = BTreeMap::new();
    for &column in &decision.changed {
        let units = decision.units[column].sub(&joint.hold[column]);
        if units.is_positive() {
            added.insert(column, units);
        }
    }
    let slack = joint.exposure.remaining(&added, &joint.problem.portfolio_b)?;
    for (k, pool) in bankroll.pools.iter().enumerate() {
        let Some(row) = joint.pool_rows[k] else {
            continue;
        };
        if !slack.get(&row).is_some_and(Q::is_zero) {
            continue;
        }
        let Some(price) = decision.prices.get(row).filter(|p| p.is_positive()) else {
            continue;
        };
        let mut drawn = Q::zero();
        let mut drawn_seconds = Q::zero();
        let mut stated = true;
        for (&c, units) in &added {
            let Some((_, debit)) = joint.columns[c].debits.iter().find(|(pool, _)| *pool == k) else {
                continue;
            };
            let taken = units.mul(debit);
            if !taken.is_positive() {
                continue;
            }
            match &joint.release[c] {
                Some(seconds) => {
                    drawn = drawn.add(&taken);
                    drawn_seconds = drawn_seconds.add(&taken.mul(seconds));
                }
                None => stated = false,
            }
        }
        let (Some(time), true) = (positive_or_none(&drawn_seconds), stated) else {
            continue;
        };
        let Some(per_numeraire) = positive_or_none(&pool.numeraire_rate) else {
            continue;
        };
        // price [growth per asset unit] × bankroll / rate-to-numeraire, over mean lock seconds.
        let rate = price
            .mul(&joint.bankroll.to_q())
            .over(Sign::Pos, &per_numeraire)
            .mul(&drawn)
            .over(Sign::Pos, &time);
        out.insert(pool.key(), rate);
    }
    Ok(out)
}

/// Decide at the cut with capital priced by the decision itself.
///
/// A dollar has a time value only where a pool's budget binds: then what it is locked in keeps
/// it from the next use, and the rate it forgoes is the growth its marginal use adds over the
/// time that use locks it. That rate is the root of Dinkelbach's iteration for the greatest
/// growth per unit of capital-time: search at the rates in hand (`base`: what the desk's own
/// decisions have measured, nothing before the first); where the search acts and a pool's
/// budget binds, raise that pool's rate by its budget's shadow price over the mean time the
/// decision locks it, and search again. The iteration ends where no budget binds, or where at
/// the raised rates nothing beats holding or the same units are taken again. The decision is
/// the last search that acted: at the root an act is worth exactly what it forgoes, so it is
/// judged against holding at the rates before the last raise, not at the root. A pool whose
/// budget never binds keeps its base rate, so idle cash locks for nothing.
pub fn decide_priced(
    scoped: &Scoped,
    bankroll: &BankrollState,
    credal: &CredalSet,
    base: &BTreeMap<view::state::AccountKey, Q>,
) -> Result<Priced, String> {
    decide_priced_with_sleeves(
        scoped,
        bankroll,
        credal,
        base,
        Goal::CloseGap,
        &SleeveLedger::new(),
        None,
        None,
    )
}

/// Decide at the cut with capital priced by the decision itself, under an optional hard
/// wall-clock `search_budget`.
pub fn decide_priced_bounded(
    scoped: &Scoped,
    bankroll: &BankrollState,
    credal: &CredalSet,
    base: &BTreeMap<view::state::AccountKey, Q>,
    search_budget: Option<Duration>,
) -> Result<Priced, String> {
    decide_priced_with_sleeves(
        scoped,
        bankroll,
        credal,
        base,
        Goal::Publish,
        &SleeveLedger::new(),
        None,
        search_budget,
    )
}

/// Price funding across competing uses, respecting calibration and search deadlines.
#[allow(clippy::too_many_arguments)]
pub fn decide_priced_with_sleeves(
    scoped: &Scoped,
    bankroll: &BankrollState,
    credal: &CredalSet,
    base: &BTreeMap<view::state::AccountKey, Q>,
    goal: Goal,
    sleeves: &SleeveLedger,
    sleeve_of: Option<&dyn Fn(&Column) -> Sleeve>,
    search_budget: Option<Duration>,
) -> Result<Priced, String> {
    decide_priced_with_interrupt(
        scoped,
        bankroll,
        credal,
        base,
        goal,
        sleeves,
        sleeve_of,
        search_budget,
        None,
    )
}

/// Price funding across competing uses, honoring both a wall-clock `search_budget` and
/// an optional shared cooperative `interrupt` flag (so an early funded grant on the
/// hot path can halt remaining `Goal::Publish` searches cleanly before expiry).
#[allow(clippy::too_many_arguments)]
pub fn decide_priced_with_interrupt(
    scoped: &Scoped,
    bankroll: &BankrollState,
    credal: &CredalSet,
    base: &BTreeMap<view::state::AccountKey, Q>,
    goal: Goal,
    sleeves: &SleeveLedger,
    sleeve_of: Option<&dyn Fn(&Column) -> Sleeve>,
    search_budget: Option<Duration>,
    interrupt: Option<Arc<AtomicBool>>,
) -> Result<Priced, String> {
    price_until(
        scoped, bankroll, credal, base, goal, sleeves, sleeve_of,
        SearchBudget {
            duration: search_budget,
            interrupt,
        },
    )
}

/// Wall-clock duration and cooperative cancellation signal bounding a live search across rate
/// iterations (`ACCEPTANCE.md` Meta-Law #4: async execution scheduling is never replay gauge).
#[derive(Default)]
pub struct SearchBudget {
    pub duration: Option<Duration>,
    pub interrupt: Option<Arc<AtomicBool>>,
}

#[allow(clippy::too_many_arguments)]
pub fn price_until(
    scoped: &Scoped,
    bankroll: &BankrollState,
    credal: &CredalSet,
    base: &BTreeMap<view::state::AccountKey, Q>,
    goal: Goal,
    sleeves: &SleeveLedger,
    sleeve_of: Option<&dyn Fn(&Column) -> Sleeve>,
    control: SearchBudget,
) -> Result<Priced, String> {
    let laws = LawBook::new(&credal.laws, &[]);
    PricingCut::new(scoped, bankroll).price_until(&laws, base, goal, sleeves, sleeve_of, control)
}

/// Inputs for solving a single `(Resource ∪ World-Factor)` connected component of a
/// [`PricingCut`] (used by §IV `ConditionalLaw` branches so a branch touching a few scopes
/// never re-solves thousands of unrelated dormant scopes while checking full spend-right slices).
pub struct ComponentQuery<'a> {
    pub affected: &'a BTreeSet<(&'a String, &'a Key)>,
    pub credal: &'a LawBook<'a>,
    pub base: &'a BTreeMap<view::state::AccountKey, Q>,
    pub goal: Goal,
    pub sleeves: &'a SleeveLedger,
    pub sleeve_of: Option<&'a dyn Fn(&Column) -> Sleeve>,
    /// Optional already-assembled full-cut `Joint` (e.g. from the active solve on the same cut)
    /// reused when `sub_priced.rates == *base` to avoid re-assembling 40k+ scopes per qualifying
    /// conditional branch. Only its funding/exposure/column coordinates are read — never its
    /// `problem.domain`.
    pub reference: Option<&'a Joint>,
    /// Optional predicate excluding unavailable columns (e.g. `conditional_only` legs not covered
    /// by this branch) so any re-solve runs against `sub_priced.joint.problem.domain` (which
    /// holds the branch's true replaced `ConditionalLaw`) before lifting onto `reference`.
    pub unavailable: Option<&'a dyn Fn(&Column) -> bool>,
}

fn uf_find(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

fn uf_union(parent: &mut [usize], a: usize, b: usize) {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra != rb {
        if ra < rb {
            parent[rb] = ra;
        } else {
            parent[ra] = rb;
        }
    }
}

impl PricingCut<'_> {
    /// Automatic `(Resource ∪ World-Factor)` connected component(s) of `self.scoped.menus`
    /// touching `affected` (plus any scope carrying open inventory or working orders so
    /// incumbent wealth stays exact). Zero closed venue enumerations: edges come strictly from
    /// shared listings/depth resources, delivery assets, and `credal` world factors.
    pub fn connected_scopes(
        &self,
        affected: &BTreeSet<(&String, &Key)>,
        credal: &LawBook<'_>,
    ) -> Vec<usize> {
        let n = self.scoped.menus.len();
        if n == 0 || affected.is_empty() {
            return Vec::new();
        }
        let mut parent: Vec<usize> = (0..n).collect();
        let mut by_listing: std::collections::HashMap<&Key, usize> =
            std::collections::HashMap::with_capacity(n);
        let mut by_asset: std::collections::HashMap<Key, usize> =
            std::collections::HashMap::new();
        let mut touched_scopes = BTreeSet::new();

        let held_keys: std::collections::HashSet<(&str, &Key)> = self
            .bankroll
            .holdings
            .iter()
            .map(|h| (h.origin.as_str(), &h.holding.listing))
            .collect();

        for (s, menu) in self.scoped.menus.iter().enumerate() {
            if !menu.working.is_empty() {
                touched_scopes.insert(s);
            }
            for claim in &menu.domain.claims {
                let first = *by_listing.entry(&claim.listing).or_insert(s);
                uf_union(&mut parent, first, s);
                if affected.contains(&(&claim.origin, &claim.listing))
                    || held_keys.contains(&(claim.origin.as_str(), &claim.listing))
                {
                    touched_scopes.insert(s);
                }
                if let super::Venue::Delivery(_, exchange) = claim.venue.as_ref() {
                    for asset in [exchange.base.id(), exchange.quote.id()] {
                        let key = view::scoped_key(asset);
                        if key != self.bankroll.numeraire {
                            let first = *by_asset.entry(key).or_insert(s);
                            uf_union(&mut parent, first, s);
                        }
                    }
                }
            }
            for working in &menu.working {
                let first = *by_listing.entry(&working.leg.listing).or_insert(s);
                uf_union(&mut parent, first, s);
                if affected.contains(&(&working.leg.origin, &working.leg.listing)) {
                    touched_scopes.insert(s);
                }
            }
            for alt in menu.alternatives.iter() {
                for leg in &alt.legs {
                    let first = *by_listing.entry(&leg.listing).or_insert(s);
                    uf_union(&mut parent, first, s);
                    if affected.contains(&(&leg.origin, &leg.listing)) {
                        touched_scopes.insert(s);
                    }
                }
            }
        }

        // Union scopes linked by any multi-claim settlement law / combination / joint world row.
        for law in credal.settlement() {
            match law {
                Law::Combination { output, legs, .. } => {
                    let mut first = by_listing.get(output).copied();
                    for (leg, _) in legs {
                        if let Some(&s) = by_listing.get(leg) {
                            match first {
                                Some(root) => uf_union(&mut parent, root, s),
                                None => first = Some(s),
                            }
                        }
                    }
                }
                Law::Rows { claims, .. } => {
                    let mut first = None;
                    for claim in claims {
                        if let Some(&s) = by_listing.get(claim) {
                            match first {
                                Some(root) => uf_union(&mut parent, root, s),
                                None => first = Some(s),
                            }
                        }
                    }
                }
                Law::World { at, .. } => {
                    let mut first = None;
                    for (_, key, _) in at.iter() {
                        if let Some(&s) = by_listing.get(key) {
                            match first {
                                Some(root) => uf_union(&mut parent, root, s),
                                None => first = Some(s),
                            }
                        }
                    }
                }
                Law::Event { .. }
                | Law::ConditionalFill { .. }
                | Law::Contact { .. }
                | Law::Accrual(_)
                | Law::SequentialFill { .. }
                | Law::SequentialConditionalFill { .. } => {}
            }
        }

        let roots: BTreeSet<usize> = touched_scopes
            .into_iter()
            .map(|s| uf_find(&mut parent, s))
            .collect();
        (0..n)
            .filter(|&s| roots.contains(&uf_find(&mut parent, s)))
            .collect()
    }

    /// Solve only the `(Resource ∪ World-Factor)` connected component(s) touching `query.affected`,
    /// lift any winning allocation onto the full `Joint`'s column coordinates, and verify its
    /// checked spend-right slice & shared depth on the full `Joint`. Returns `Ok(None)` when the
    /// component covers the entire cut or requires full-cut fallback.
    pub fn price_component_reporting(
        &self,
        query: ComponentQuery<'_>,
        control: SearchBudget,
        mut report: impl FnMut(&Priced),
    ) -> Result<Option<Priced>, String> {
        let sub_scopes = self.connected_scopes(query.affected, query.credal);
        if sub_scopes.is_empty() || sub_scopes.len() >= self.scoped.menus.len() {
            return Ok(None);
        }
        let sub_scoped = Scoped {
            cut: self.scoped.cut,
            chain: self.scoped.chain,
            menus: sub_scopes
                .iter()
                .map(|&s| self.scoped.menus[s].clone())
                .collect(),
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let mut sub_cut = PricingCut::new(&sub_scoped, self.bankroll);
        if let Some(classifier) = self.classifier {
            sub_cut = sub_cut.with_classifier(classifier);
        }
        let deadline = control.duration.map(|b| Instant::now() + b);
        let interrupt = control.interrupt.clone();
        let budget = Budget {
            deadline,
            interrupt: interrupt.as_deref(),
        };
        let mut sub_claims: std::collections::HashSet<(String, Key)> =
            std::collections::HashSet::with_capacity(sub_scoped.menus.len());
        for menu in &sub_scoped.menus {
            for claim in &menu.domain.claims {
                sub_claims.insert((claim.origin.clone(), claim.listing.clone()));
            }
        }
        let sub_credal = query.credal.for_claims(sub_claims);
        let mut sub_priced = sub_cut.price_reporting(
            &sub_credal,
            query.base,
            query.goal,
            query.sleeves,
            query.sleeve_of,
            control,
            &mut report,
        )?;
        if let Some(unavailable) = query.unavailable {
            if sub_priced.decision.tier.is_some()
                && sub_priced
                    .decision
                    .changed
                    .iter()
                    .any(|&i| unavailable(&sub_priced.joint.columns[i]))
            {
                let interrupted = sub_priced.decision.interrupted_after;
                let sub_sleeves = sub_priced.joint.classifications();
                sub_priced.decision = decide_remaining(
                    &mut sub_priced.joint,
                    &BTreeMap::new(),
                    query.sleeves,
                    &sub_sleeves,
                    unavailable,
                    deadline,
                )?;
                if sub_priced.decision.timed_out {
                    return Ok(Some(sub_priced));
                }
                sub_priced.decision.interrupted_after = interrupted;
                sub_priced.searches += 1;
            }
        }
        if sub_priced.decision.timed_out || sub_priced.decision.tier.is_none() {
            return Ok(Some(sub_priced));
        }
        let chosen_cash_floor = match &sub_priced.decision.chosen {
            Some(chosen) => {
                let lower = proposer::factored::envelope::cash_difference_floor(
                    &sub_priced.joint.problem.domain,
                    &sub_priced.decision.units,
                    &sub_priced.joint.hold,
                    chosen,
                )
                .map_err(|e| e.to_string())?;
                Some(if sub_priced.joint.wealth_scale == PosQ::one() {
                    lower
                } else {
                    lower.mul(&sub_priced.joint.wealth_scale.to_q())
                })
            }
            None => None,
        };

        // Lift the qualified component decision onto the full cut's `Joint` and check its spend-right
        // slice (`can_arm`) and shared depth (`shared_depth_available`) on the full matrix.
        // Reuse the cut's already-assembled `reference` when rates did not change so qualifying
        // conditional branches never rebuild 40k+ scopes from scratch.
        let full_joint = if let Some(reference) = query.reference.filter(|_| sub_priced.rates == *query.base) {
            reference.clone()
        } else {
            match assemble_until(self, query.credal, &sub_priced.rates, &budget) {
                Ok(joint) => joint,
                Err(BuildError::Interrupted) => {
                    let mut timed = sub_priced;
                    timed.decision.timed_out = true;
                    timed.decision.tier = None;
                    timed.decision.changed.clear();
                    return Ok(Some(timed));
                }
                Err(BuildError::Invalid(reason)) => return Err(reason),
            }
        };
        let mut source_to_col: std::collections::HashMap<(bool, usize, usize), usize> =
            std::collections::HashMap::with_capacity(full_joint.columns.len());
        for (j, col) in full_joint.columns.iter().enumerate() {
            let key = match col.source {
                Source::Menu { scope, alternative } => (false, scope, alternative),
                Source::Working { scope, order } => (true, scope, order),
            };
            source_to_col.insert(key, j);
        }
        let mut full_units = (*full_joint.hold).clone();
        let mut full_changed = Vec::with_capacity(sub_priced.decision.changed.len());
        let mut armed_check: BTreeMap<usize, Q> = BTreeMap::new();
        for &local_j in &sub_priced.decision.changed {
            let key = match sub_priced.joint.columns[local_j].source {
                Source::Menu { scope, alternative } => (false, sub_scopes[scope], alternative),
                Source::Working { scope, order } => (true, sub_scopes[scope], order),
            };
            let Some(&full_j) = source_to_col.get(&key) else {
                return Ok(None);
            };
            let val = sub_priced.decision.units[local_j].clone();
            let delta = val.sub(&full_joint.hold[full_j]);
            if delta.is_positive() {
                armed_check.insert(full_j, delta);
            }
            full_units[full_j] = val;
            full_changed.push(full_j);
        }
        full_changed.sort_unstable();
        if !full_joint.can_arm(&armed_check)? || !full_joint.shared_depth_available(&full_units)? {
            return Ok(None);
        }
        let mut full_prices = vec![Q::zero(); full_joint.problem.portfolio_b.len()];
        for (&sub_row, &full_row) in sub_priced
            .joint
            .pool_rows
            .iter()
            .zip(&full_joint.pool_rows)
        {
            if let (Some(sr), Some(fr)) = (sub_row, full_row) {
                if let Some(price) = sub_priced.decision.prices.get(sr) {
                    full_prices[fr] = price.clone();
                }
            }
        }
        let lifted = Decision {
            tier: sub_priced.decision.tier,
            units: Arc::new(full_units),
            changed: full_changed,
            chosen: sub_priced.decision.chosen,
            holding: sub_priced.decision.holding,
            same_law_lower: sub_priced.decision.same_law_lower,
            portfolio_upper: sub_priced.decision.portfolio_upper,
            generated: sub_priced.decision.generated,
            rounds: sub_priced.decision.rounds,
            refusals: full_joint.refusals.clone(),
            prices: Arc::new(full_prices),
            timed_out: false,
            interrupted_after: sub_priced.decision.interrupted_after,
            chosen_cash_floor,
        };
        Ok(Some(Priced {
            joint: full_joint,
            decision: lifted,
            rates: sub_priced.rates,
            searches: sub_priced.searches,
        }))
    }

    pub fn price_until(
        &self,
        credal: &LawBook<'_>,
        base: &BTreeMap<view::state::AccountKey, Q>,
        goal: Goal,
        sleeves: &SleeveLedger,
        sleeve_of: Option<&dyn Fn(&Column) -> Sleeve>,
        control: SearchBudget,
    ) -> Result<Priced, String> {
        self.price_reporting(credal, base, goal, sleeves, sleeve_of, control, |_| {})
    }

    /// Report a completed comparison before continuing to reprice binding
    /// capital. Stopping at this boundary returns that same funded portfolio
    /// with its completed iteration count for replay.
    #[allow(clippy::too_many_arguments)]
    pub fn price_reporting(
        &self,
        credal: &LawBook<'_>,
        base: &BTreeMap<view::state::AccountKey, Q>,
        goal: Goal,
        sleeves: &SleeveLedger,
        sleeve_of: Option<&dyn Fn(&Column) -> Sleeve>,
        control: SearchBudget,
        mut report: impl FnMut(&Priced),
    ) -> Result<Priced, String> {
        let scoped = self.scoped;
        let bankroll = self.bankroll;
        let SearchBudget { duration: search_budget, interrupt } = control;
        let deadline = search_budget.map(|b| Instant::now() + b);
        let budget = Budget { deadline, interrupt: interrupt.as_deref() };
        let mut rates = base.clone();
        let mut searches = 0usize;
        let mut acted: Option<Priced> = None;
        let mut taken = Vec::new();
        if self.classifier.is_some() && sleeve_of.is_some() {
            return Err("pricing cut already binds its sleeve classifier".into());
        }
        let mut local_sleeves = None;
        loop {
            let joint = match assemble_until(self, credal, &rates, &budget) {
                Ok(joint) => joint,
                Err(BuildError::Invalid(reason)) => return Err(reason),
                Err(BuildError::Interrupted) => break,
            };
            if let Some(classify) = sleeve_of.filter(|_| searches == 0) {
                local_sleeves = match classify_columns(&joint.columns, classify, &budget) {
                    Ok(rows) => Some(rows),
                    Err(BuildError::Interrupted) => break,
                    Err(BuildError::Invalid(reason)) => return Err(reason),
                };
            }
            let col_sleeves = match &local_sleeves {
                Some(rows) => rows.as_ref(),
                None => joint.classifications.as_ref(),
            };
            if budget.check().is_err() {
                break;
            }
            // Only the original active comparison is shared. Future laws,
            // shadow repricing and residual reservations have their own K or rows.
            let reusable = self.state.filter(|_| searches == 0 && !joint.columns.is_empty()
                && self.family.as_ref().is_some_and(|family| std::ptr::eq(family.active, credal)));
            let solve = |target| proposer::factored::with_interrupt(interrupt.clone(), || {
                fast::decide_exact(&joint, sleeves, col_sleeves, deadline, target, None)
            });
            let decision = if let Some(state) = reusable {
                let eligible: Vec<_> = col_sleeves.iter().map(|&s| sleeves.is_active(s)).collect();
                let slot = || state.comparison.lock().map_err(|_| "comparison state poisoned");
                // A competing or interrupted solve cannot withdraw a completed
                // comparison. Replace it only after another solve finishes.
                let prior = slot()?.clone();
                let visited = usize::from(prior.is_some());
                let matched = prior.filter(|saved| saved.covers(&joint, &eligible, goal));
                if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                    eprintln!("comparison {}", serde_json::json!({
                        "cut": scoped.cut, "columns": joint.columns.len(), "reused": matched.is_some(),
                        "rebound": matched.as_ref().is_some_and(|v| !Arc::ptr_eq(&v.version, &joint.version)),
                        "visited": visited, "invalidated": visited - usize::from(matched.is_some()),
                        "recomputed": usize::from(matched.is_none()), "unchanged": usize::from(matched.is_some()),
                    }));
                }
                if let Some(saved) = matched {
                    if budget.check().is_err() {
                        break;
                    }
                    let mut decision = saved.decision.clone();
                    decision.refusals.clone_from(&joint.refusals);
                    decision
                } else {
                    let decision = solve(goal)?;
                    if !decision.timed_out {
                        let certificate = Arc::new(Comparison {
                            version: joint.version.clone(),
                            problem: joint.problem.clone(),
                            hold: joint.hold.clone(),
                            depth: joint.depth.clone(),
                            precision: joint.precision.clone(),
                            eligible,
                            goal,
                            decision: decision.clone(),
                        });
                        let _retired = slot()?.replace(certificate);
                    }
                    decision
                }
            } else {
                solve(goal)?
            };
            if decision.timed_out {
                break;
            }
            searches += 1;
            if decision.tier.is_none() || taken.contains(&decision.units) {
                return Ok(match acted {
                    Some(mut last) => {
                        last.searches = searches;
                        last
                    }
                    None => Priced {
                        joint,
                        decision,
                        rates,
                        searches,
                    },
                });
            }
            taken.push(decision.units.clone());
            let raise = binding_rates(&joint, &decision, bankroll)?;
            let current = Priced {
                joint,
                decision,
                rates: rates.clone(),
                searches,
            };
            if raise.is_empty() {
                return Ok(current);
            }
            for (pool, more) in raise {
                let slot = rates.entry(pool).or_insert_with(Q::zero);
                *slot = slot.add(&more);
            }
            report(&current);
            acted = Some(current);
        }
        if let Some(mut last) = acted {
            last.decision.interrupted_after = Some(searches);
            last.searches = searches;
            return Ok(last);
        }
        // Never publish a prefix of the matrix. Live and replay both carry zero
        // evaluated columns and no comparison if no certificate was completed.
        let unevaluated = Scoped {
            cut: scoped.cut,
            chain: scoped.chain,
            menus: Vec::new(),
            refusals: scoped.refusals.clone(),
            timing: BTreeMap::new(),
        };
        let joint = assemble(&unevaluated, bankroll, &CredalSet::vacuous(), base)?;
        Ok(Priced {
            decision: fast::timed_out_decision(&joint),
            joint,
            rates,
            searches: 0,
        })
    }

}

/// The orders a decision sends: every column taken at more units than holding keeps, each order
/// at its unit quantity times the units, with its column and its place among the column's
/// orders; and, with their columns, the working orders it no longer keeps.
#[allow(clippy::type_complexity)]
pub fn orders(
    joint: &Joint,
    decision: &Decision,
) -> Result<(Vec<(usize, usize, Leg)>, Vec<(usize, usize)>), String> {
    let mut send = Vec::new();
    let mut cancel = Vec::new();
    for &c in &decision.changed {
        let column = &joint.columns[c];
        let units = &decision.units[c];
        match &column.source {
            Source::Working { order, .. } => {
                if units.compare(&column.hold) == Cmp::Less {
                    cancel.push((c, *order));
                }
            }
            Source::Menu { .. } => {
                if !units.is_positive() {
                    continue;
                }
                for (l, leg) in column.unit.iter().enumerate() {
                    send.push((c, l, leg.with_quantity(leg.quantity.mul(units))?));
                }
            }
        }
    }
    Ok((send, cancel))
}

#[cfg(test)]
mod mdd_solvency_tests {
    use super::*;
    use crate::outcome::{
        world::{HeldClaim, PoolAccount, ScopeFactor},
        Holding, LimitMode, Order,
    };
    use exact::schema::Side;

    #[test]
    fn verify_mdd_solvency_catches_2_of_20_partial_void_insolvency_and_allows_safe_trades() {
        // Live-shaped 20-claim voidable scope (`2^20 = 1,048,576 > 1,024`, so `compact_void_basis == true`
        // keeps `domain.worlds` compact while `domain.mdd` holds the full 2^20 closure):
        // - Every nominal seed has `c_0 + c_1 + c_2 == 2` (`(1,1,0)`, `(1,0,1)`, `(0,1,1)`), so
        //   every nominal seed AND every 1-claim void in `domain.worlds` still has at least one of
        //   `{c_0, c_1, c_2}` paying `+$100`.
        // - Holding `Buy 100` on `c_0, c_1, c_2` (`principal_basis = 0`) + buying `c_3` for the
        //   full `available_cash` (`debit == available_cash`) is strictly positive (`> 0`) on EVERY
        //   world in compact `domain.worlds` (including all-20-void, where `c_3` refunds principal),
        //   YET hits `wealth == 0` (insolvent!) on the 2-of-20 partial-void world
        //   `(c_0=Void, c_1=Void, c_2=0, c_3=0, ...)` inside `domain.mdd`.
        let (base_scoped, base_bankroll, base_leg) = crate::outcome::tests::decision::one_take(10);
        let base_menu = &base_scoped.menus[0];
        let template = base_menu.domain.claims[0].clone();
        let n = 20usize;
        let claims: Vec<ClaimEntry> = (0..n)
            .map(|i| {
                let listing = (b"kalshi market".to_vec(), format!("VOID-{i:02}").into_bytes());
                let mut c = template.clone();
                c.listing = listing.clone();
                c.admits_void_refund = true;
                c.settlement = Arc::new(reading::outcome::Settlement {
                    listing,
                    ..(*template.settlement).clone()
                });
                c
            })
            .collect();
        let mk_row = |c0: u64, c1: u64, c2: u64, c3: u64| -> Vec<Option<Resolution>> {
            let mut r = vec![Some(Resolution::Determined(Q::zero())); n];
            r[0] = Some(Resolution::Determined(Q::from_u64(c0)));
            r[1] = Some(Resolution::Determined(Q::from_u64(c1)));
            r[2] = Some(Resolution::Determined(Q::from_u64(c2)));
            r[3] = Some(Resolution::Determined(Q::from_u64(c3)));
            r
        };
        let factor = ScopeFactor::Rows {
            claims: (0..n).collect(),
            rows: vec![
                mk_row(1, 1, 0, 0),
                mk_row(1, 0, 1, 0),
                mk_row(0, 1, 1, 0),
                mk_row(1, 1, 0, 1),
            ],
            observation: true,
        };
        let domain = WorldDomain::compile(claims.clone(), &[factor], &[])
            .expect("20-claim voidable scope compiles");
        assert!(
            domain.compact_void_basis,
            "20-claim voidable scope must use compact_void_basis=true"
        );

        let take_leg = Leg::claim(
            Order {
                origin: "kalshi".into(),
                listing: claims[3].listing.clone(),
                side: Side::Buy,
                mode: LimitMode::IOC,
                limit: base_leg.limit.clone(),
                quantity: Q::from_u64(10),
                closing: false,
            },
            Arc::clone(&claims[3].venue),
            Arc::clone(&claims[3].settlement),
        )
        .expect("build c_3 buy leg");
        let (postings, _) = least_role_course(
            &take_leg,
            &Q::one(),
            &Resolution::Determined(Q::zero()),
        )
        .expect("evaluate 1-lot c_3 loss");
        let order_loss = postings
            .iter()
            .fold(Q::zero(), |acc, p| acc.add(&p.amount))
            .neg()
            .mul(&Q::from_u64(10));
        assert!(order_loss.is_positive());

        let numeraire = base_bankroll.numeraire.clone();
        let holdings: Vec<HeldClaim> = (0..3usize)
            .map(|i| HeldClaim {
                origin: "kalshi".into(),
                account: "control".into(),
                holding: Holding {
                    listing: claims[i].listing.clone(),
                    side: Side::Buy,
                    quantity: Q::from_u64(100),
                },
                principal_basis: Q::zero(),
                venue: Arc::clone(&claims[i].venue),
                settlement: Arc::clone(&claims[i].settlement),
            })
            .collect();
        let bankroll = BankrollState::new(
            numeraire.clone(),
            vec![PoolAccount {
                origin: "kalshi".into(),
                account: "control".into(),
                asset: numeraire.clone(),
                available_cash: order_loss.clone(),
                numeraire_rate: Q::one(),
                maintenance_floor: Q::zero(),
            }],
            holdings,
            Vec::new(),
        )
        .expect("build bankroll with exact order_loss free cash");

        let take_alt = Alternative::orders(
            ActKind::Take,
            vec![take_leg],
            vec![PosQ::one()],
            Vec::new(),
        )
        .expect("build take alternative");
        let menu = Menu::build(
            base_menu.cut,
            base_menu.at,
            base_menu.now.clone(),
            base_menu.chain,
            numeraire.clone(),
            domain.clone(),
            Arc::clone(&base_menu.inventory),
            Arc::new(Vec::new()),
            vec![Alternative::hold(), take_alt.clone()],
            vec![0, 1, 2],
            Vec::new(),
        )
        .expect("build 20-claim menu");
        let scoped = Scoped {
            cut: base_scoped.cut,
            chain: base_scoped.chain,
            menus: vec![menu],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let joint = assemble(&scoped, &bankroll, &CredalSet::vacuous(), &BTreeMap::new())
            .expect("assemble 20-claim compact-void Joint");
        assert_eq!(joint.mdd_checks.len(), 1, "compact-void scope must register MddScopeCheck");
        assert_eq!(joint.columns.len(), 1);

        // Take 10 lots (full unit = 10 -> consumes full `order_loss == available_cash`).
        let insolvent_units = vec![Q::from_u64(10)];
        let (low_finite, _) = exact::factored::wealth_range(&joint.problem.domain, &insolvent_units);
        assert!(
            low_finite.is_positive(),
            "compact domain.worlds alone sees positive wealth (missing 2-of-20 partial void)"
        );
        let verdict = joint.verify_mdd_solvency(&insolvent_units, Some(Tier::CredalGrowth));
        assert_eq!(
            verdict,
            Err("mdd solvency: partial-void world breaches positive wealth".to_owned()),
            "verify_mdd_solvency must catch 2-of-20 partial-void insolvency"
        );
        // Meta-Law #3 isolation control: holding the same 3 positions UNCHANGED (`units == hold == 0`)
        // with strictly positive solvent wealth (`order_loss > 0`) MUST NOT fail the island on a
        // partial-void gap below `min_worlds` when zero columns change on this scope.
        assert!(
            joint
                .verify_mdd_solvency(&[Q::zero()], Some(Tier::CredalGrowth))
                .is_ok(),
            "unchanged solvent holding on compact-void scope must not crash unrelated scopes in the island"
        );

        // Positive control: a safe single-leg Buy on `c_3` with zero holdings on `c_0..c_2` and
        // ample cash has identical worst case on `domain.worlds` and `domain.mdd` -> passes Ok(()).
        let safe_bankroll = BankrollState::new(
            numeraire.clone(),
            vec![PoolAccount {
                origin: "kalshi".into(),
                account: "control".into(),
                asset: numeraire.clone(),
                available_cash: order_loss.add(&Q::from_u64(50)),
                numeraire_rate: Q::one(),
                maintenance_floor: Q::zero(),
            }],
            Vec::new(),
            Vec::new(),
        )
        .expect("build safe bankroll");
        let safe_menu = Menu::build(
            base_menu.cut,
            base_menu.at,
            base_menu.now.clone(),
            base_menu.chain,
            numeraire,
            domain,
            Arc::clone(&base_menu.inventory),
            Arc::new(Vec::new()),
            vec![Alternative::hold(), take_alt],
            Vec::new(),
            Vec::new(),
        )
        .expect("build safe 20-claim menu");
        let safe_scoped = Scoped {
            cut: base_scoped.cut,
            chain: base_scoped.chain,
            menus: vec![safe_menu],
            refusals: BTreeMap::new(),
            timing: BTreeMap::new(),
        };
        let safe_joint = assemble(&safe_scoped, &safe_bankroll, &CredalSet::vacuous(), &BTreeMap::new())
            .expect("assemble safe 20-claim Joint");
        assert!(
            safe_joint
                .verify_mdd_solvency(&[Q::from_u64(10)], Some(Tier::CredalGrowth))
                .is_ok(),
            "safe 1-leg buy on 20-claim voidable scope must pass verify_mdd_solvency"
        );
    }

    #[test]
    fn world_events_tightens_redundant_identical_predicate_laws_without_duplicate_rows() {
        let (scoped, bankroll, leg) = crate::outcome::tests::decision::one_take(10);
        let at: Arc<[(String, Key, Resolution)]> = Arc::from([(
            leg.origin.clone(),
            leg.listing.clone(),
            Resolution::Determined(Q::one()),
        )]);
        // 50 redundant Law::World bounds on the exact same predicate must collapse into
        // exactly 2 credal rows (max lower = 60/100, min upper = 75/100), NOT 100 rows!
        let mut redundant = Vec::new();
        for i in 1..=50u64 {
            let lo = Q::from_u64_ratio(
                Sign::Pos,
                10 + i,
                exact::num::PosMag::from_u64(100).unwrap(),
            );
            let hi = Q::from_u64_ratio(
                Sign::Pos,
                100 - (i / 2),
                exact::num::PosMag::from_u64(100).unwrap(),
            );
            redundant.push(Law::World {
                at: Arc::clone(&at),
                lower: lo,
                upper: hi,
            });
        }
        let tight = vec![Law::World {
            at: Arc::clone(&at),
            lower: Q::from_u64_ratio(
                Sign::Pos,
                60,
                exact::num::PosMag::from_u64(100).unwrap(),
            ),
            upper: Q::from_u64_ratio(
                Sign::Pos,
                75,
                exact::num::PosMag::from_u64(100).unwrap(),
            ),
        }];
        let j_redundant = assemble(
            &scoped,
            &bankroll,
            &CredalSet { laws: redundant },
            &BTreeMap::new(),
        )
        .expect("assemble redundant");
        let j_tight = assemble(
            &scoped,
            &bankroll,
            &CredalSet { laws: tight },
            &BTreeMap::new(),
        )
        .expect("assemble tight");
        assert_eq!(
            j_redundant.problem.domain.bounds.len(),
            j_tight.problem.domain.bounds.len(),
            "redundant identical-predicate Law::World rows must collapse to exact tightened bounds"
        );
        assert!(
            j_redundant.problem.domain.bounds == j_tight.problem.domain.bounds,
            "tightened credal bounds must match bit-for-bit"
        );
        assert_eq!(
            j_redundant.problem.domain.scopes[0].terms.len(),
            j_tight.problem.domain.scopes[0].terms.len()
        );

        // Adversarial: contradictory bounds (lo = 80/100, hi = 20/100) from two different laws
        // on the same predicate MUST preserve both rows so credal infeasibility is never dropped.
        let conflicting = vec![
            Law::World {
                at: Arc::clone(&at),
                lower: Q::from_u64_ratio(
                    Sign::Pos,
                    80,
                    exact::num::PosMag::from_u64(100).unwrap(),
                ),
                upper: Q::one(),
            },
            Law::World {
                at,
                lower: Q::zero(),
                upper: Q::from_u64_ratio(
                    Sign::Pos,
                    20,
                    exact::num::PosMag::from_u64(100).unwrap(),
                ),
            },
        ];
        let j_conflict = assemble(
            &scoped,
            &bankroll,
            &CredalSet { laws: conflicting },
            &BTreeMap::new(),
        )
        .expect("assemble conflicting");
        assert_eq!(
            j_conflict.problem.domain.bounds.len(),
            2,
            "conflicting lo > hi bounds across two laws must both be retained"
        );
    }
}
