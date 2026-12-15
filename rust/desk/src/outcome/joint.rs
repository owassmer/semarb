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
//! search stops within it. The decision acts only where its certified lower bound exceeds
//! holding's certified upper bound, both over the same credal set.

use super::{
    credal::{CredalSet, Law, Part},
    menu::{least_role_course, ActKind, Menu, Scoped},
    opposite,
    world::{BankrollState, ClaimEntry, RuleBasisTag, WorldDomain, WorldPoint},
    Due, Leg, Resolution,
};
use exact::{
    factored::{FactoredDomain, FactoredLeg, FactoredScope, FactoredTerm},
    funding::least_fills,
    logarithm::log_interval,
    instant::UtcInstant,
    num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q},
    opt::Opt,
    sparse::{SparseCoefficient, SparseMatrix},
};
use proposer::{
    factored::{solve, with_deadline, worst_case, FactoredProblem, WorstCase},
    qmath::{q_floor_on_grid, ProposerError},
};
use std::collections::BTreeMap;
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
    pub kind: ActKind,
    /// The act's orders at one unit.
    pub unit: Vec<Leg>,
    pub units: Q,
    pub hold: Q,
}

/// A decision problem assembled from a cut's scopes, ready for the factored search.
pub struct Joint {
    pub problem: FactoredProblem,
    pub columns: Vec<Column>,
    /// Holding: every column's units when nothing new is done.
    pub hold: Vec<Q>,
    /// The bankroll, in the numeraire, that wealth is counted in units of.
    pub bankroll: PosQ,
    /// The precision of the comparison with holding, in bankroll units.
    pub precision: Q,
    /// Alternatives, orders and laws not in the problem, by reason.
    pub refusals: BTreeMap<String, u64>,
    /// Each pool's budget row among the portfolio rows; `None` where no column draws on it.
    pub pool_rows: Vec<Option<usize>>,
    /// Per column, what one unit reserves of each pool.
    pub reserved: Vec<Vec<Q>>,
    /// Per column, the seconds until what it locks is released: the latest of its orders'
    /// releases, each at the world that releases it soonest. `None` where an order states none.
    pub release: Vec<Option<Q>>,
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
pub struct Decision {
    /// `None` where holding is kept.
    pub tier: Option<Tier>,
    /// Units of every column the decision takes (holding's where it holds).
    pub units: Vec<Q>,
    /// The worst cases of what is taken and of holding; `None` where the cut offers no act at
    /// all, so holding is all there is and nothing is compared.
    pub chosen: Option<WorstCase>,
    pub holding: Option<WorstCase>,
    /// Joint worlds generated for the search, and its rounds.
    pub generated: usize,
    pub rounds: usize,
    pub refusals: BTreeMap<String, u64>,
    /// The shadow price of every portfolio row at the searched portfolio: the growth one more
    /// unit of the row's bound would add. Empty where nothing was searched.
    pub prices: Vec<Q>,
    /// True when a hard wall-clock search budget expired and the decision held cleanly so the
    /// decider could re-decide on fresh evidence instead of one solve owning the process.
    pub timed_out: bool,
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
fn in_numeraire(
    bankroll: &BankrollState,
    world: &WorldPoint,
    origin: &str,
    account: Option<&str>,
    asset: &Key,
    amount: &Q,
) -> Result<Q, String> {
    if *asset == bankroll.numeraire {
        return Ok(amount.clone());
    }
    if let Some(mark) = world.asset_marks.iter().find(|m| &m.asset == asset) {
        return Ok(amount.mul(&mark.rate_in_numeraire));
    }
    let k = bankroll.pool_index(origin, account, asset)?;
    Ok(amount.mul(&bankroll.pools[k].numeraire_rate))
}

fn resolution_of(domain: &WorldDomain, world: &WorldPoint, leg: &Leg) -> Result<Resolution, String> {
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
fn leg_release(
    clock: &Clock<'_>,
    domain: &WorldDomain,
    w: usize,
    leg: &Leg,
) -> Result<Option<Q>, String> {
    match domain.claim_index(&leg.origin, &leg.listing) {
        Some(i) => release_seconds(clock.now, &domain.claims[i], &domain.worlds[w].basis_tags[i]),
        None => {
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
            Ok(Some(at.sub(&ticks_q(clock.now)).over(
                Sign::Pos,
                &positive(&Q::from_u64(NS_PER_SECOND))?,
            )))
        }
    }
}

/// What one unit of `leg` brings at world `w` when it fills whole, valued now, in bankroll
/// units: every posting of its least-favourable role at its limit, each at its release
/// discounted at its pool's rate, less, for an order that closes a held claim, the award that
/// claim would have paid at its release.
fn leg_cash(
    bankroll: &BankrollState,
    total: &PosQ,
    clock: &Clock<'_>,
    domain: &WorldDomain,
    w: usize,
    leg: &Leg,
) -> Result<Q, String> {
    let world = &domain.worlds[w];
    let resolution = resolution_of(domain, world, leg)?;
    let (postings, _) = least_role_course(leg, &leg.quantity, &resolution)?;
    let release = leg_release(clock, domain, w, leg)?;
    let mut cash = Q::zero();
    for p in &postings {
        let value = in_numeraire(bankroll, world, &p.origin, leg.account.as_deref(), &p.asset, &p.amount)?;
        let rate = rate_of(clock.rates, &p.origin, leg.account.as_deref(), &p.asset, &clock.zero);
        let now = match p.due {
            Due::Execution | Due::Epoch => value,
            Due::Settlement(_) => discounted(&value, release.as_ref(), rate, &clock.precision)?,
        };
        cash = cash.add(&now);
    }
    if leg.closing {
        let held = opposite(leg.side);
        let forgone = match &resolution {
            Resolution::Determined(unit) => Some(leg.award(held, &leg.quantity, unit)?),
            Resolution::Pending | Resolution::VoidRefund => None,
        };
        if let Some(award) = forgone {
            let asset = leg.asset()?;
            let value = in_numeraire(bankroll, world, &leg.origin, leg.account.as_deref(), &asset, &award)?;
            let rate = rate_of(clock.rates, &leg.origin, leg.account.as_deref(), &asset, &clock.zero);
            cash = cash.add(&discounted(&value.neg(), release.as_ref(), rate, &clock.precision)?);
        }
    }
    Ok(cash.over(Sign::Pos, total))
}

/// The wealth the scope's held claims carry at world `w`, valued now at their release, in
/// bankroll units.
fn held_wealth(
    bankroll: &BankrollState,
    total: &PosQ,
    clock: &Clock<'_>,
    menu: &Menu,
    w: usize,
) -> Result<Q, String> {
    let world = &menu.domain.worlds[w];
    let mut wealth = Q::zero();
    for &h in &menu.holdings {
        let held = &bankroll.holdings[h];
        let i = menu
            .domain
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
        let release = release_seconds(clock.now, &menu.domain.claims[i], &world.basis_tags[i])?;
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
fn release_seconds(now: &UtcInstant, claim: &ClaimEntry, tag: &RuleBasisTag) -> Result<Option<Q>, String> {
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
    Ok(Some(ns.over(Sign::Pos, &positive(&Q::from_u64(NS_PER_SECOND))?)))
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
    while x.over(Sign::Pos, &PosQ::whole(two_to(k))).compare(&Q::one()) == Cmp::Greater {
        k = k.checked_add(1).ok_or("exponent overflow")?;
    }
    let y = x.over(Sign::Pos, &PosQ::whole(two_to(k)));
    // Squaring k times multiplies an error by at most 2^k; hold the series' tail below that.
    let tail = precision.over(Sign::Pos, &PosQ::whole(two_to(k.checked_add(2).ok_or("overflow")?)));
    let mut lower = Q::one();
    let mut upper = Q::one();
    let mut term = Q::one();
    let mut n = 0u64;
    loop {
        n += 1;
        term = term.mul(&y).over(Sign::Pos, &positive(&Q::from_u64(n))?).neg();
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
        return Ok(if amount.is_negative() { amount.clone() } else { Q::zero() });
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

/// Every pool's worst-case debit for one unit of an act.
fn reservation(bankroll: &BankrollState, unit: &[Leg]) -> Result<Vec<Q>, String> {
    let mut reserved = vec![Q::zero(); bankroll.pools.len()];
    for leg in unit {
        for p in leg.reserve()? {
            if p.amount.is_negative() {
                let k = bankroll.pool_index(&p.origin, leg.account.as_deref(), &p.asset)?;
                reserved[k] = reserved[k].add(&p.amount.neg());
            }
        }
    }
    Ok(reserved)
}

/// What a tick on a least fill of `leg` is worth in bankroll units, where its venue states both.
fn tick_value(bankroll: &BankrollState, total: &PosQ, leg: &Leg) -> Option<Q> {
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
    let value = tick.mul(&lot).mul(&rate).over(Sign::Pos, total);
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
    // Row, then column, then value: the coefficients of the native columns.
    entries: BTreeMap<(usize, usize), Q>,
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
        let slot = self.entries.entry((row, column)).or_insert_with(Q::zero);
        *slot = slot.add(&value);
    }
}

/// The credal terms one scope carries, in world-then-row order, and their right-hand sides.
struct Credal {
    bounds: Vec<Q>,
    terms: Vec<Vec<FactoredTerm>>,
}

impl Credal {
    fn row(&mut self, bound: Q) -> usize {
        self.bounds.push(bound);
        self.bounds.len() - 1
    }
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
    let total = bankroll.total_liquid_numeraire()?;
    let mut refusals: BTreeMap<String, u64> = scoped.refusals.clone();
    let refuse = |r: &mut BTreeMap<String, u64>, reason: String| {
        *r.entry(reason).or_default() += 1;
    };
    // An act none of whose orders any fill law speaks to cannot raise the worst case: the
    // adversary may leave all its orders unfilled and so keep holding's value at every law. It is
    // dominated, exactly, and left out. A working order stays: cancelling it can raise the worst
    // case, since leaving it working leaves its fills to the adversary.
    let evidenced = |legs: &[Leg]| {
        legs.iter().any(|leg| {
            credal.laws.iter().any(|law| match law {
                Law::Event { parts, .. } => parts
                    .iter()
                    .any(|p| p.filled.is_some() && p.order.covers(leg)),
                Law::World { .. } | Law::Rows { .. } | Law::Accrual(_) => false,
            })
        })
    };
    let mut columns: Vec<Column> = Vec::new();
    // Per scope: the columns on it, in column order.
    let mut on_scope: Vec<Vec<usize>> = vec![Vec::new(); scoped.menus.len()];
    for (s, menu) in scoped.menus.iter().enumerate() {
        for (a, alt) in menu.alternatives.iter().enumerate() {
            if alt.kind == ActKind::Hold {
                continue;
            }
            if !evidenced(&alt.legs) {
                refuse(
                    &mut refusals,
                    "column: no fill law speaks to its orders, so it cannot raise the worst case"
                        .to_owned(),
                );
                continue;
            }
            match unit_of(&alt.legs, &alt.lots) {
                Ok((unit, units)) => {
                    on_scope[s].push(columns.len());
                    columns.push(Column {
                        source: Source::Menu {
                            scope: s,
                            alternative: a,
                        },
                        kind: alt.kind,
                        unit,
                        units,
                        hold: Q::zero(),
                    });
                }
                Err(reason) => refuse(&mut refusals, format!("column: {reason}")),
            }
        }
        for working in &menu.working {
            on_scope[s].push(columns.len());
            columns.push(Column {
                source: Source::Working {
                    scope: s,
                    order: working.order,
                },
                kind: ActKind::CancelOrder,
                unit: vec![working.leg.clone()],
                units: Q::one(),
                hold: Q::one(),
            });
        }
    }

    // A leg carried from an account-free constructor may only be bound
    // implicitly if its funding coordinate is unique.
    for column in &mut columns {
        for leg in &mut column.unit {
            if leg.account.is_none() {
                let k = bankroll.pool_index(&leg.origin, None, &leg.asset()?)?;
                leg.account = Some(bankroll.pools[k].account.clone());
            }
        }
    }

    // Portfolio rows: each column's units, each pool's budget, each route and resource.
    let mut rows = Rows {
        entries: BTreeMap::new(),
        bounds: Vec::new(),
    };
    let mut reserved: Vec<Vec<Q>> = Vec::with_capacity(columns.len());
    for (c, column) in columns.iter().enumerate() {
        let r = rows.row(column.units.clone());
        rows.add(r, c, Q::one());
        reserved.push(reservation(bankroll, &column.unit)?);
    }
    let mut pool_rows: Vec<Option<usize>> = vec![None; bankroll.pools.len()];
    for (k, pool) in bankroll.pools.iter().enumerate() {
        // What working orders already hold is held again by keeping them.
        let mut kept = Q::zero();
        for (c, column) in columns.iter().enumerate() {
            kept = kept.add(&reserved[c][k].mul(&column.hold));
        }
        let headroom = pool.available_cash.sub(&pool.maintenance_floor).add(&kept);
        if columns.iter().enumerate().all(|(c, _)| reserved[c][k].is_zero()) {
            continue;
        }
        let r = rows.row(headroom);
        pool_rows[k] = Some(r);
        for (c, debits) in reserved.iter().enumerate() {
            rows.add(r, c, debits[k].clone());
        }
    }
    // Margin buying power may be backed by several wallets. Each native
    // budget still binds separately, and together they draw on the same
    // owned funds. Keeping a working order consumes the same row.
    for group in &bankroll.shared {
        let mut owned = Q::zero();
        let mut capacity = Q::zero();
        let mut costs = vec![Q::zero(); columns.len()];
        for &k in group {
            let pool = &bankroll.pools[k];
            let mut kept = Q::zero();
            for (c, column) in columns.iter().enumerate() {
                kept = kept.add(&reserved[c][k].mul(&column.hold));
                costs[c] = costs[c].add(&reserved[c][k].mul(&pool.numeraire_rate));
            }
            owned = owned.add(&bankroll.owned_cash(pool, &kept).mul(&pool.numeraire_rate));
            capacity = capacity.max(&pool.available_cash.add(&kept).mul(&pool.numeraire_rate));
        }
        if costs.iter().any(Q::is_positive) {
            let row = rows.row(owned.max(&capacity));
            for (c, cost) in costs.into_iter().enumerate() {
                if cost.is_positive() {
                    rows.add(row, c, cost);
                }
            }
        }
    }
    // Shared depth: one inventory for the cut, every column's uses per unit.
    if let Some(menu) = scoped.menus.first() {
        let inventory = &menu.inventory;
        let mut standing: BTreeMap<u64, Q> = BTreeMap::new();
        for u in menu.reserved_uses.iter() {
            let slot = standing.entry(u.route_id).or_insert_with(Q::zero);
            *slot = slot.add(&u.quantity);
        }
        let mut uses: BTreeMap<u64, Vec<(usize, Q)>> = BTreeMap::new();
        for (c, column) in columns.iter().enumerate() {
            let Source::Menu { scope, alternative } = &column.source else {
                continue;
            };
            let alt = &scoped.menus[*scope].alternatives[*alternative];
            for u in &alt.route_uses {
                uses.entry(u.route_id)
                    .or_default()
                    .push((c, u.quantity.over(Sign::Pos, &positive(&column.units)?)));
            }
        }
        // The cut's routes by id and by resource, read once and only where a column takes depth.
        let mut by_id: BTreeMap<u64, &exact::liquidity::RouteCapacity> = BTreeMap::new();
        let mut by_resource: BTreeMap<u64, Vec<&exact::liquidity::RouteCapacity>> = BTreeMap::new();
        if !uses.is_empty() {
            for route in &inventory.routes {
                by_id.insert(route.id, route);
                by_resource.entry(route.resource_id).or_default().push(route);
            }
        }
        let mut used_resources: std::collections::BTreeSet<u64> = std::collections::BTreeSet::new();
        for (route_id, users) in &uses {
            let Some(route) = by_id.get(route_id) else {
                return Err("a column takes depth from a route the cut's inventory lacks".into());
            };
            used_resources.insert(route.resource_id);
            let held = match standing.get(route_id) {
                Some(q) => q.clone(),
                None => Q::zero(),
            };
            let r = rows.row(route.capacity.sub(&held));
            for (c, q) in users {
                rows.add(r, *c, q.clone());
            }
        }
        for resource in &inventory.resources {
            if !used_resources.contains(&resource.id) {
                continue;
            }
            let Some(routes) = by_resource.get(&resource.id) else {
                continue;
            };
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

    // The comparison's precision: what a tick on a least fill of any column is worth.
    let mut precision: Option<Q> = None;
    for column in &columns {
        for leg in &column.unit {
            if let Some(v) = tick_value(bankroll, &total, leg) {
                precision = Some(match precision {
                    None => v,
                    Some(p) => p.min(&v),
                });
            }
        }
    }
    // With no traded order there is nothing finer than the bankroll to resolve.
    let precision = match precision {
        Some(p) => p,
        None => Q::one(),
    };
    // Each discount factor within an eighth of it.
    let enclosure = precision.over(Sign::Pos, &PosQ::whole(two_to(3)));

    // Scopes: worlds, held wealth, legs, and the credal laws that speak to them.
    let mut credal_rows = Credal {
        bounds: Vec::new(),
        terms: vec![Vec::new(); scoped.menus.len()],
    };
    let mut scopes = Vec::with_capacity(scoped.menus.len());
    let mut kept: Vec<usize> = Vec::new();
    let mut release: Vec<Option<Q>> = vec![None; columns.len()];
    for (s, menu) in scoped.menus.iter().enumerate() {
        // A scope with no column and no held claim moves no wealth in any world.
        if on_scope[s].is_empty() && menu.holdings.is_empty() {
            continue;
        }
        kept.push(s);
        let clock = Clock {
            now: &menu.now,
            rates,
            precision: enclosure.clone(),
            zero: Q::zero(),
        };
        let worlds = menu.domain.worlds.len();
        let mut base = Vec::with_capacity(worlds);
        for w in 0..worlds {
            base.push(held_wealth(bankroll, &total, &clock, menu, w)?);
        }
        let mut legs: Vec<FactoredLeg> = Vec::new();
        // Per leg of the scope: its column and the order.
        let mut orders: Vec<(usize, &Leg)> = Vec::new();
        for &c in &on_scope[s] {
            let mut latest: Option<Q> = Some(Q::zero());
            for leg in &columns[c].unit {
                let mut cash = Vec::with_capacity(worlds);
                let mut soonest: Option<Q> = None;
                let mut stated = true;
                for w in 0..worlds {
                    cash.push(leg_cash(bankroll, &total, &clock, &menu.domain, w, leg)?);
                    match leg_release(&clock, &menu.domain, w, leg)? {
                        Some(seconds) => {
                            soonest = Some(match soonest {
                                Some(least) => least.min(&seconds),
                                None => seconds,
                            })
                        }
                        None => stated = false,
                    }
                }
                latest = match (latest, soonest) {
                    (Some(a), Some(b)) if stated => Some(a.max(&b)),
                    (Some(_), Some(_)) | (None, _) | (_, None) => None,
                };
                legs.push(FactoredLeg { column: c, cash });
                orders.push((c, leg));
            }
            release[c] = latest;
        }
        // What a venue pays a resting order for resting: one more leg of the order's column, set
        // where the reward accrues, with the law that it accrues, unfilled, at least so often.
        let mut accruals: Vec<(usize, FactoredLeg, Q)> = Vec::new();
        for law in &credal.laws {
            match law {
                Law::Accrual(accrual) => {
                    let super::credal::Accrual {
                        order,
                        asset,
                        amount,
                        release,
                        lower,
                    } = &**accrual;
                    for (l, (c, leg)) in orders.iter().enumerate() {
                        if leg.mode.immediate() || !order.covers(leg) {
                            continue;
                        }
                        if accruals.iter().any(|(of, _, _)| *of == l) {
                            continue;
                        }
                        let Some(whole) = positive_or_none(&order.quantity) else {
                            continue;
                        };
                        let part = amount.mul(&leg.quantity).over(Sign::Pos, &whole);
                        let rate = rate_of(clock.rates, &leg.origin, leg.account.as_deref(), asset, &clock.zero);
                        let mut cash = Vec::with_capacity(worlds);
                        for world in &menu.domain.worlds {
                            let value = in_numeraire(bankroll, world, &leg.origin, leg.account.as_deref(), asset, &part)?;
                            cash.push(
                                discounted(&value, release.as_ref(), rate, &clock.precision)?
                                    .over(Sign::Pos, &total),
                            );
                        }
                        accruals.push((l, FactoredLeg { column: *c, cash }, lower.clone()));
                    }
                }
                Law::World { at, lower, upper } => {
                    let mut indices = Vec::with_capacity(at.len());
                    for (origin, listing, _) in at {
                        match menu.domain.claim_index(origin, listing) {
                            Some(i) => indices.push(i),
                            None => break,
                        }
                    }
                    if indices.len() != at.len() {
                        continue;
                    }
                    let inside: Vec<usize> = (0..worlds)
                        .filter(|&w| {
                            indices
                                .iter()
                                .zip(at)
                                .all(|(&i, (_, _, r))| menu.domain.worlds[w].resolutions[i] == *r)
                        })
                        .collect();
                    if lower.is_positive() {
                        let row = credal_rows.row(lower.clone());
                        for &w in &inside {
                            credal_rows.terms[s].push(FactoredTerm {
                                row,
                                world: w,
                                legs: Vec::new(),
                                coefficient: Q::one(),
                            });
                        }
                    }
                    if upper.compare(&Q::one()) == Cmp::Less {
                        let row = credal_rows.row(upper.neg());
                        for &w in &inside {
                            credal_rows.terms[s].push(FactoredTerm {
                                row,
                                world: w,
                                legs: Vec::new(),
                                coefficient: Q::one().neg(),
                            });
                        }
                    }
                }
                Law::Rows {
                    claims,
                    rows,
                    lower,
                } => {
                    // The law projected onto the claims this scope holds: the mass on the worlds
                    // whose held claims resolve as some row has them is at least the factor's.
                    let held: Vec<(usize, usize)> = claims
                        .iter()
                        .enumerate()
                        .filter_map(|(k, key)| {
                            menu.domain
                                .claims
                                .iter()
                                .position(|c| &c.listing == key)
                                .map(|i| (k, i))
                        })
                        .collect();
                    if held.is_empty() || !lower.is_positive() {
                        continue;
                    }
                    let inside: Vec<usize> = (0..worlds)
                        .filter(|&w| {
                            let at = &menu.domain.worlds[w].resolutions;
                            rows.iter().any(|row| {
                                held.iter().all(|&(k, i)| match (&row[k], &at[i]) {
                                    (Some(r), held_r) => r == held_r,
                                    (None, Resolution::Determined(_)) => true,
                                    (None, Resolution::VoidRefund | Resolution::Pending) => false,
                                })
                            })
                        })
                        .collect();
                    let row = credal_rows.row(lower.clone());
                    for &w in &inside {
                        credal_rows.terms[s].push(FactoredTerm {
                            row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: Q::one(),
                        });
                    }
                }
                Law::Event {
                    parts,
                    lower,
                    upper,
                } => {
                    let covers = |part: &Part, leg: &Leg| part.order.covers(leg);
                    // Each set of legs the event speaks to, in part order.
                    let mut matches: Vec<Vec<usize>> = Vec::new();
                    if parts.len() == 1 {
                        for (l, (_, leg)) in orders.iter().enumerate() {
                            if covers(&parts[0], leg) {
                                matches.push(vec![l]);
                            }
                        }
                    } else {
                        for &c in &on_scope[s] {
                            let mine: Vec<usize> =
                                (0..orders.len()).filter(|&l| orders[l].0 == c).collect();
                            if let Some(assigned) =
                                assign(parts, &mine, &|p, l| covers(p, orders[l].1))
                            {
                                matches.push(assigned);
                            }
                        }
                    }
                    for matched in matches {
                        let mut bound_rows = Vec::new();
                        if lower.is_positive() {
                            bound_rows.push((credal_rows.row(lower.clone()), Q::one()));
                        }
                        if upper.compare(&Q::one()) == Cmp::Less {
                            bound_rows.push((credal_rows.row(upper.neg()), Q::one().neg()));
                        }
                        for (row, sign) in bound_rows {
                            for (w, world) in menu.domain.worlds.iter().enumerate() {
                                let mut holds = true;
                                for (part, &l) in parts.iter().zip(&matched) {
                                    if let Some(paid) = part.paid {
                                        if pays(&menu.domain, world, orders[l].1)? != paid {
                                            holds = false;
                                        }
                                    }
                                }
                                if !holds {
                                    continue;
                                }
                                credal_rows.terms[s].extend(event_terms(
                                    row, w, parts, &matched, &sign,
                                ));
                            }
                        }
                    }
                }
            }
        }
        for (order_leg, accrual, lower) in accruals {
            // P(accrued and unfilled) >= lower: at every world, the accrual's bit less the
            // product of it and the order's fill bit.
            let reward_leg = legs.len();
            legs.push(accrual);
            let row = credal_rows.row(lower);
            for w in 0..worlds {
                credal_rows.terms[s].push(FactoredTerm {
                    row,
                    world: w,
                    legs: vec![reward_leg],
                    coefficient: Q::one(),
                });
                credal_rows.terms[s].push(FactoredTerm {
                    row,
                    world: w,
                    legs: vec![order_leg, reward_leg],
                    coefficient: Q::one().neg(),
                });
            }
        }
        scopes.push(FactoredScope {
            worlds,
            base,
            continuation: vec![Q::zero(); worlds],
            legs,
            terms: Vec::new(),
        });
    }
    for (scope, &s) in scopes.iter_mut().zip(&kept) {
        let mut terms = std::mem::take(&mut credal_rows.terms[s]);
        terms.sort_by_key(|t| (t.world, t.row));
        scope.terms = terms;
    }

    // Free wealth: every pool's cash, held again where working orders already reserve it.
    let mut free = Q::zero();
    for (k, pool) in bankroll.pools.iter().enumerate() {
        let kept = columns.iter().enumerate().fold(Q::zero(), |sum, (c, column)| {
            sum.add(&reserved[c][k].mul(&column.hold))
        });
        free = free.add(&bankroll.owned_cash(pool, &kept).mul(&pool.numeraire_rate));
    }
    let native = columns.len();
    let n_rows = rows.bounds.len();
    let mut coefficients = Vec::with_capacity(rows.entries.len() + n_rows);
    for ((row, column), value) in rows.entries {
        coefficients.push(SparseCoefficient { row, column, value });
    }
    for r in 0..n_rows {
        coefficients.push(SparseCoefficient {
            row: r,
            column: native + r,
            value: Q::one(),
        });
    }
    coefficients.sort_by_key(|e| (e.row, e.column));
    let hold: Vec<Q> = columns.iter().map(|c| c.hold.clone()).collect();
    Ok(Joint {
        problem: FactoredProblem {
            domain: FactoredDomain {
                free_wealth: free.over(Sign::Pos, &total),
                scopes,
                bounds: credal_rows.bounds,
                columns: native,
            },
            portfolio_a: SparseMatrix {
                rows: n_rows,
                columns: native + n_rows,
                coefficients,
            },
            portfolio_b: rows.bounds,
        },
        columns,
        hold,
        bankroll: total,
        precision,
        refusals,
        pool_rows,
        reserved,
        release,
    })
}

/// The breakpoint refinement and log enclosure that hold a bracket within `precision`: secants
/// within a quarter of it (`2^(-2r) / 8 <= precision / 4`, i.e. `2^(-2r) <= 2 · precision`) and
/// a logarithm enclosure no wider than a quarter of it at the domain's wealth range.
fn resolution(domain: &FactoredDomain, x: &[Q], precision: &Q) -> Result<(u32, u64), String> {
    let twice = precision.add(precision);
    let mut r = 1u32;
    while Q::one()
        .over(Sign::Pos, &PosQ::whole(two_to(r.checked_mul(2).ok_or("refinement overflow")?)))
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

fn floor_units(x: &Q) -> Q {
    match x {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => {
            let q = size.numer().as_mag().div_rem(size.denom()).quot;
            Q::from_ratio(Sign::Pos, q, PosMag::one())
        }
        Q::Zero | Q::Of { .. } => Q::zero(),
    }
}

fn timed_out_decision(joint: &Joint) -> Decision {
    let mut refusals = joint.refusals.clone();
    *refusals
        .entry("search: wall-clock budget exceeded".to_owned())
        .or_default() += 1;
    Decision {
        tier: None,
        units: joint.hold.clone(),
        chosen: None,
        holding: None,
        generated: 0,
        rounds: 0,
        refusals,
        prices: Vec::new(),
        timed_out: true,
    }
}

/// Decide at the cut: search the joint portfolio, take its whole units, and act only where the
/// units' certified worst case exceeds holding's certified upper bound. The same comparison
/// with no credal laws names a certified surplus.
pub fn decide(joint: &Joint) -> Result<Decision, String> {
    decide_bounded(joint, None)
}

/// Decide at the cut under an optional hard wall-clock search deadline. When the deadline expires
/// inside any simplex pivot, cutting-plane step, or world-generation round, aborts cleanly and
/// returns a hold (`timed_out: true`) without changing solver semantics when within budget.
pub fn decide_bounded(joint: &Joint, deadline: Option<Instant>) -> Result<Decision, String> {
    let domain = &joint.problem.domain;
    if joint.columns.is_empty() || domain.scopes.is_empty() {
        return Ok(Decision {
            tier: None,
            units: joint.hold.clone(),
            chosen: None,
            holding: None,
            generated: 0,
            rounds: 0,
            refusals: joint.refusals.clone(),
            prices: Vec::new(),
            timed_out: false,
        });
    }
    if deadline.is_some_and(|d| Instant::now() >= d) {
        return Ok(timed_out_decision(joint));
    }
    with_deadline(deadline, || decide_inner(joint, deadline))
}

fn decide_inner(joint: &Joint, deadline: Option<Instant>) -> Result<Decision, String> {
    let domain = &joint.problem.domain;
    // Adaptive coarse-to-fine exact certification: start at `max(joint.precision, 1/4096)`
    // (`r <= 5`, 32 secants instead of 1024 on fractional $0.0001/bankroll grids) so clear wins
    // and clear holds certify in tens of milliseconds instead of 24+ seconds; only refine toward
    // `joint.precision` when the certified coarse bracket still straddles holding.
    // classified(measured_machine): 1/4096 (~2.4 bps) initial coarse refinement before exact adaptive refinement
    let coarse_floor = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(4_096).ok_or("4096")?);
    // classified(measured_machine): 16x precision refinement factor (r += 2) per adaptive pass
    let refine_step = PosQ::whole(PosMag::from_u64(16).ok_or("16")?);
    let mut prec = joint.precision.max(&coarse_floor);
    let (acts, units, chosen, holding, solution, prices, r_final, terms_final, r_hold, terms_hold) =
        loop {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return Ok(timed_out_decision(joint));
            }
            let (r, terms) = resolution(domain, &joint.hold, &prec)?;
            let (holding, generated) = match worst_case(domain, &joint.hold, &[], terms, r) {
                Ok(v) => v,
                Err(ProposerError::BudgetExceeded) => return Ok(timed_out_decision(joint)),
                Err(e) => return Err(e.to_string()),
            };
            let solution = match solve(
                &joint.problem,
                &joint.hold,
                &generated,
                terms,
                &prec,
                r,
            ) {
                Ok(v) => v,
                Err(ProposerError::BudgetExceeded) => return Ok(timed_out_decision(joint)),
                Err(e) => return Err(e.to_string()),
            };
            let units: Vec<Q> = solution.candidate.iter().map(floor_units).collect();
            // The master's row duals are of the cost it minimises, so a row's price is its negative.
            let prices: Vec<Q> = solution
                .proposal
                .certificate
                .witness
                .portfolio_dual
                .iter()
                .map(Q::neg)
                .collect();
            let lp_upper = &solution.proposal.certificate.checked.upper;
            if units == joint.hold {
                let ambiguous = prec.compare(&joint.precision) == Cmp::Greater
                    && lp_upper.compare(&holding.lower.lower) == Cmp::Greater;
                if !ambiguous {
                    return Ok(Decision {
                        tier: None,
                        units,
                        chosen: Some(holding.clone()),
                        holding: Some(holding),
                        generated: solution.generated.len(),
                        rounds: solution.rounds,
                        refusals: joint.refusals.clone(),
                        prices,
                        timed_out: false,
                    });
                }
            } else {
                let (r_units, terms_units) = resolution(domain, &units, &prec)?;
                let (chosen, _) =
                    match worst_case(domain, &units, &solution.generated, terms_units, r_units) {
                        Ok(v) => v,
                        Err(ProposerError::BudgetExceeded) => return Ok(timed_out_decision(joint)),
                        Err(e) => return Err(e.to_string()),
                    };
                let acts = chosen.lower.lower.compare(&holding.upper) == Cmp::Greater;
                let ambiguous = !acts
                    && prec.compare(&joint.precision) == Cmp::Greater
                    && lp_upper.compare(&holding.lower.lower) == Cmp::Greater;
                if !ambiguous {
                    break (
                        acts,
                        units,
                        chosen,
                        holding,
                        solution,
                        prices,
                        r_units,
                        terms_units,
                        r,
                        terms,
                    );
                }
            }
            prec = prec.over(Sign::Pos, &refine_step).max(&joint.precision);
        };
    let tier = if !acts {
        None
    } else {
        // The same comparison over every law of the joint worlds.
        let mut bare = domain.clone();
        bare.bounds = Vec::new();
        for scope in &mut bare.scopes {
            scope.terms = Vec::new();
        }
        let (surplus, gen) = match worst_case(&bare, &units, &[], terms_final, r_final) {
            Ok(v) => v,
            Err(ProposerError::BudgetExceeded) => return Ok(timed_out_decision(joint)),
            Err(e) => return Err(e.to_string()),
        };
        let (bare_hold, _) = match worst_case(&bare, &joint.hold, &gen, terms_hold, r_hold) {
            Ok(v) => v,
            Err(ProposerError::BudgetExceeded) => return Ok(timed_out_decision(joint)),
            Err(e) => return Err(e.to_string()),
        };
        if surplus.lower.lower.compare(&bare_hold.upper) == Cmp::Greater {
            Some(Tier::CertifiedSurplus)
        } else {
            Some(Tier::CredalGrowth)
        }
    };
    Ok(Decision {
        tier,
        units: if acts { units } else { joint.hold.clone() },
        chosen: Some(chosen),
        holding: Some(holding),
        generated: solution.generated.len(),
        rounds: solution.rounds,
        refusals: joint.refusals.clone(),
        prices,
        timed_out: false,
    })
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
    for (k, pool) in bankroll.pools.iter().enumerate() {
        let Some(row) = joint.pool_rows[k] else {
            continue;
        };
        let Some(price) = decision.prices.get(row).filter(|p| p.is_positive()) else {
            continue;
        };
        let mut drawn = Q::zero();
        let mut drawn_seconds = Q::zero();
        let mut stated = true;
        for (c, units) in decision.units.iter().enumerate() {
            let taken = units.sub(&joint.hold[c]).mul(&joint.reserved[c][k]);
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
    decide_priced_bounded(scoped, bankroll, credal, base, None, false)
}

/// Decide at the cut with capital priced by the decision itself, under an optional hard
/// wall-clock `search_budget`. When `search_budget` expires inside any search round (or when
/// `force_budget_hit` is `true` during deterministic `decide replay` of a recorded timeout),
/// returns the last completed acting decision if any or else a clean hold (`timed_out: true`).
pub fn decide_priced_bounded(
    scoped: &Scoped,
    bankroll: &BankrollState,
    credal: &CredalSet,
    base: &BTreeMap<view::state::AccountKey, Q>,
    search_budget: Option<Duration>,
    force_budget_hit: bool,
) -> Result<Priced, String> {
    let deadline = search_budget.map(|b| Instant::now() + b);
    let mut rates = base.clone();
    let mut searches = 0usize;
    let mut acted: Option<Priced> = None;
    let mut taken: Vec<Vec<Q>> = Vec::new();
    // classified(measured_machine): Dinkelbach quadratic convergence bound preventing discrete lot-rounding oscillations from stalling live decisions
    let max_searches = 8usize;
    loop {
        let joint = assemble(scoped, bankroll, credal, &rates)?;
        if force_budget_hit || deadline.is_some_and(|d| Instant::now() >= d) {
            return Ok(match acted {
                Some(mut last) => {
                    last.searches = searches.max(1);
                    last
                }
                None => Priced {
                    decision: timed_out_decision(&joint),
                    joint,
                    rates,
                    searches: searches.max(1),
                },
            });
        }
        let decision = decide_bounded(&joint, deadline)?;
        searches += 1;
        if decision.timed_out {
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
        if decision.tier.is_none() || taken.contains(&decision.units) || searches >= max_searches {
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
        acted = Some(current);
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
    for (c, (column, units)) in joint.columns.iter().zip(&decision.units).enumerate() {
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
