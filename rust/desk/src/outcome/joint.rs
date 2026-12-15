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

mod depth;
mod fast;

use super::{
    credal::{CredalSet, Law, Part},
    menu::{least_role_course, ActKind, Menu, Scoped},
    opposite,
    sleeve::{Sleeve, SleeveLedger},
    world::{BankrollState, ClaimEntry, RuleBasisTag, WorldDomain, WorldPoint},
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
    depth: depth::Depth,
    pub problem: FactoredProblem,
    pub columns: Vec<Column>,
    /// Holding: every column's units when nothing new is done.
    pub hold: Vec<Q>,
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
    /// Per column, what one unit reserves of each pool.
    pub reserved: Vec<Vec<Q>>,
    /// Latest stated release across all filled outcomes of each column.
    /// Unknown if a reachable release has no stated date.
    pub release: Vec<Option<Q>>,
}

impl Joint {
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
pub struct Decision {
    /// `None` where holding is kept.
    pub tier: Option<Tier>,
    /// Units of every column the decision takes (holding's where it holds).
    pub units: Vec<Q>,
    /// The worst cases of what is taken and of holding; `None` where the cut offers no act at
    /// all, so holding is all there is and nothing is compared.
    pub chosen: Option<WorstCase>,
    pub holding: Option<WorstCase>,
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
fn leg_release(
    clock: &Clock<'_>,
    domain: &WorldDomain,
    w: usize,
    leg: &Leg,
) -> Result<Option<Q>, String> {
    match domain.claim_index(&leg.origin, &leg.listing) {
        Some(i) => release_seconds(
            clock.now,
            &domain.claims[i],
            &domain.worlds[w].basis_tags[i],
        ),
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
            Ok(Some(
                at.sub(&ticks_q(clock.now))
                    .over(Sign::Pos, &positive(&Q::from_u64(NS_PER_SECOND))?),
            ))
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
) -> Result<(Q, Option<Q>), String> {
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
    Ok((cash.over(Sign::Pos, total), release))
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
) -> Result<(Vec<Q>, Option<Q>), String> {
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
        let (value, release) = leg_cash(bankroll, total, clock, domain, w, leg)?;
        cash.push(value);
        latest = latest.zip(release).map(|(a, b)| a.max(&b));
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

/// Bind funding before adding a column. An unavailable debit or an
/// unmarked receipt rejects the complete new alternative, including
/// every leg in a conversion circuit. Existing obligations stay binding.
fn funded_unit(
    bankroll: &BankrollState,
    domain: &WorldDomain,
    legs: &[Leg],
    lots: &[PosQ],
) -> Result<(Vec<Leg>, Q, Vec<Q>), String> {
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

/// Every pool's worst-case debit for one unit of an act.
pub(super) fn reservation(bankroll: &BankrollState, unit: &[Leg]) -> Result<Vec<Q>, String> {
    let mut reserved = vec![Q::zero(); bankroll.pools.len()];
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
                    reserved[k] = reserved[k].sub(&p.amount);
                }
            }
        }
        for (k, total) in exercise {
            reserved[k] = reserved[k].max(&total);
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

/// Bind `Law::World`, `Law::Rows` (single- or multi-scope), and certified `Law::Combination`
/// Fréchet constraints once across scopes without materializing Cartesian world tables.
fn world_events(
    scoped: &Scoped,
    laws: &[Law],
    on_scope: &[Vec<usize>],
    rows: &mut Credal,
) -> Result<(Vec<JointAtom>, Vec<bool>), String> {
    let mut locations = BTreeMap::new();
    let mut by_listing: BTreeMap<&Key, Vec<(usize, usize)>> = BTreeMap::new();
    for (s, menu) in scoped.menus.iter().enumerate() {
        for (i, claim) in menu.domain.claims.iter().enumerate() {
            locations
                .entry((&claim.origin, &claim.listing))
                .or_insert_with(Vec::new)
                .push((s, i));
            by_listing
                .entry(&claim.listing)
                .or_default()
                .push((s, i));
        }
    }
    let mut needed = vec![false; scoped.menus.len()];
    let mut atoms = Vec::new();
    for law in laws {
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
                for (origin, listing, resolution) in at {
                    let claims = locations
                        .get(&(origin, listing))
                        .ok_or_else(|| format!("unbound settlement event at {origin} {listing:?}"))?;
                    for &(s, i) in claims {
                        needed[s] = true;
                        predicates
                            .entry(s)
                            .or_insert_with(Vec::new)
                            .push((i, resolution));
                    }
                }
                let tests: Vec<_> = predicates
                    .into_iter()
                    .map(|(scope, matches)| {
                        let worlds = scoped.menus[scope]
                            .domain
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
                            rows.terms[test.scope].push(FactoredTerm {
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
                if *upper != Q::one() {
                    bind(upper.neg(), Q::one().neg());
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
                    let menu = &scoped.menus[s];
                    let inside: Vec<usize> = (0..menu.domain.worlds.len())
                        .filter(|&w| {
                            let at = &menu.domain.worlds[w].resolutions;
                            allowed_rows.iter().any(|row| {
                                held.iter().all(|&(k, i)| match (&row[k], &at[i]) {
                                    (Some(r), held_r) => r == held_r,
                                    (None, Resolution::Determined(_)) => true,
                                    (None, Resolution::VoidRefund | Resolution::Pending) => false,
                                })
                            })
                        })
                        .collect();
                    needed[s] = true;
                    let row = rows.row(lower.clone());
                    for &w in &inside {
                        rows.terms[s].push(FactoredTerm {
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
                        let mut tests = Vec::with_capacity(scopes_list.len());
                        let mut empty = false;
                        for (s, held) in &scopes_list {
                            let menu = &scoped.menus[*s];
                            let worlds: Vec<usize> = (0..menu.domain.worlds.len())
                                .filter(|&w| {
                                    let at = &menu.domain.worlds[w].resolutions;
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
                            needed[*s] = true;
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
            Law::Combination { .. }
            | Law::Event { .. }
            | Law::Accrual(_)
            | Law::ConditionalFill { .. }
            | Law::Contact { .. } => {}
        }
    }
    // Second pass: certified combination laws `output = at_least(n - k, legs)` bound
    // whenever `output` is active (has a column, holding, or upstream law).
    for law in laws {
        let Law::Combination {
            output,
            legs,
            allowed_misses,
        } = law
        else {
            continue;
        };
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
        for &(s_out, i_out) in out_locs {
            let active_out = !on_scope[s_out].is_empty()
                || !scoped.menus[s_out].holdings.is_empty()
                || needed[s_out];
            if !active_out {
                continue;
            }
            needed[s_out] = true;
            for &((s_leg, _), _) in &leg_locs {
                needed[s_leg] = true;
            }
            let out_worlds = &scoped.menus[s_out].domain.worlds;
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
                for (w, pt) in scoped.menus[s_leg].domain.worlds.iter().enumerate() {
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
            // Exact Fréchet lower bound (pointwise >= 1 in every admissible world,
            // including partial voids/pending):
            //   1[out=Yes|Void] + sum_i (1/(k+1) * 1[leg_i=miss] + 1[leg_i=undet]) >= 1
            let miss_weight = Q::one().over(
                Sign::Pos,
                &PosQ::whole(PosMag::from_u64(*allowed_misses + 1).ok_or("positive")?),
            );
            let lower_row = rows.row(Q::one());
            for &w in out_yes.iter().chain(&out_void) {
                rows.terms[s_out].push(FactoredTerm {
                    row: lower_row,
                    world: w,
                    legs: Vec::new(),
                    coefficient: Q::one(),
                });
            }
            for (s_leg, _, miss, undet) in &leg_sets {
                for &w in miss {
                    rows.terms[*s_leg].push(FactoredTerm {
                        row: lower_row,
                        world: w,
                        legs: Vec::new(),
                        coefficient: miss_weight.clone(),
                    });
                }
                for &w in undet {
                    rows.terms[*s_leg].push(FactoredTerm {
                        row: lower_row,
                        world: w,
                        legs: Vec::new(),
                        coefficient: Q::one(),
                    });
                }
            }
            // Exact Fréchet upper bound(s) (pointwise >= 0 in every admissible world):
            if *allowed_misses == 0 {
                // For each leg i: 1[leg_i=hit] + sum_j 1[leg_j=undet] - 1[out=Yes] >= 0
                for (s_leg, hit, _, _) in &leg_sets {
                    let upper_row = rows.row(Q::zero());
                    for &w in &out_yes {
                        rows.terms[s_out].push(FactoredTerm {
                            row: upper_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: Q::one().neg(),
                        });
                    }
                    for &w in hit {
                        rows.terms[*s_leg].push(FactoredTerm {
                            row: upper_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: Q::one(),
                        });
                    }
                    for (s_other, _, _, undet) in &leg_sets {
                        for &w in undet {
                            rows.terms[*s_other].push(FactoredTerm {
                                row: upper_row,
                                world: w,
                                legs: Vec::new(),
                                coefficient: Q::one(),
                            });
                        }
                    }
                }
            } else {
                // sum_i (1/(n-k) * 1[leg_i=hit] + 1[leg_i=undet]) - 1[out=Yes] >= 0
                let hit_weight = Q::one().over(
                    Sign::Pos,
                    &PosQ::whole(PosMag::from_u64(n - *allowed_misses).ok_or("positive")?),
                );
                let upper_row = rows.row(Q::zero());
                for &w in &out_yes {
                    rows.terms[s_out].push(FactoredTerm {
                        row: upper_row,
                        world: w,
                        legs: Vec::new(),
                        coefficient: Q::one().neg(),
                    });
                }
                for (s_leg, hit, _, undet) in &leg_sets {
                    for &w in hit {
                        rows.terms[*s_leg].push(FactoredTerm {
                            row: upper_row,
                            world: w,
                            legs: Vec::new(),
                            coefficient: hit_weight.clone(),
                        });
                    }
                    for &w in undet {
                        rows.terms[*s_leg].push(FactoredTerm {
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
    let total = bankroll.total_liquid_numeraire()?;
    let scale = power_of_two_scale(&total)?;
    let mut refusals: BTreeMap<String, u64> = scoped.refusals.clone();
    let refuse = |r: &mut BTreeMap<String, u64>, reason: String| {
        *r.entry(reason).or_default() += 1;
    };
    // Laws constrain execution after construction. Lack of a fill estimate
    // leaves its bit free, including zero and every adverse realization.
    // Conditioning admission on a marginal would erase hedges and trades
    // whose surplus follows directly from the contract.
    let mut by_order = BTreeMap::new();
    for (i, law) in credal.laws.iter().enumerate() {
        let mut index = |order: &super::credal::OrderRef| {
            let key = order.key();
            by_order.entry(key).or_insert_with(Vec::new).push(i);
        };
        match law {
            Law::Event { parts, .. } => {
                for part in parts {
                    index(&part.order);
                }
            }
            Law::Accrual(accrual) => index(&accrual.order),
            Law::ConditionalFill { order, .. } | Law::Contact { order, .. } => index(order),
            Law::Rows { .. } | Law::World { .. } | Law::Combination { .. } => {} // Bound once by world_events.
        }
    }
    let matching = |leg: &Leg| {
        let order = super::credal::OrderRef::of(leg);
        let key = order.key();
        by_order.get(&key).into_iter().flatten().copied()
    };
    let mut columns: Vec<Column> = Vec::new();
    let mut reserved = Vec::new();
    // Per scope: the columns on it, in column order.
    let mut on_scope: Vec<Vec<usize>> = vec![Vec::new(); scoped.menus.len()];
    for (s, menu) in scoped.menus.iter().enumerate() {
        for (a, alt) in menu.alternatives.iter().enumerate() {
            if alt.kind == ActKind::Hold {
                continue;
            }
            match funded_unit(bankroll, &menu.domain, &alt.legs, &alt.lots) {
                Ok((unit, units, debits)) => {
                    reserved.push(debits);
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
            let mut leg = working.leg.clone();
            bind_account(bankroll, &mut leg)?;
            reserved.push(reservation(bankroll, std::slice::from_ref(&leg))?);
            on_scope[s].push(columns.len());
            columns.push(Column {
                source: Source::Working {
                    scope: s,
                    order: working.order,
                },
                kind: ActKind::CancelOrder,
                unit: vec![leg],
                units: Q::one(),
                hold: Q::one(),
            });
        }
    }

    // Portfolio rows: each column's units, each pool's budget, each route and resource.
    let mut rows = Rows {
        entries: BTreeMap::new(),
        bounds: Vec::new(),
    };
    let mut solicitations = BTreeMap::new();
    for (c, column) in columns.iter().enumerate() {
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
    let mut pool_rows: Vec<Option<usize>> = vec![None; bankroll.pools.len()];
    for (k, pool) in bankroll.pools.iter().enumerate() {
        // available_cash already excludes working orders. A cancel
        // request cannot finance a new order until release is observed.
        let headroom = pool.available_cash.sub(&pool.maintenance_floor);
        if columns
            .iter()
            .enumerate()
            .all(|(c, column)| column.hold.is_positive() || reserved[c][k].is_zero())
        {
            continue;
        }
        let r = rows.row(headroom);
        pool_rows[k] = Some(r);
        for (c, debits) in reserved.iter().enumerate() {
            if columns[c].hold.is_zero() {
                rows.add(r, c, debits[k].clone());
            }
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
            let standing = costs.iter().zip(&columns).fold(Q::zero(), |a, (q, col)| {
                a.add(&q.mul(&col.hold))
            });
            let row = rows.row(owned.max(&capacity).sub(&standing));
            for (c, cost) in costs.into_iter().enumerate() {
                if columns[c].hold.is_zero() && cost.is_positive() {
                    rows.add(row, c, cost);
                }
            }
        }
    }
    let depth = depth::Depth::bind(scoped, &columns)?;
    // Necessary linear conditions. Recheck the exact walk at the chosen quantities.
    if let Some(menu) = scoped.menus.first() {
        let inventory = &menu.inventory;
        let mut standing: BTreeMap<u64, Q> = BTreeMap::new();
        for u in menu.reserved_uses.iter() {
            let slot = standing.entry(u.route_id).or_insert_with(Q::zero);
            *slot = slot.add(&u.quantity);
        }
        let mut uses: BTreeMap<u64, Vec<(usize, Q)>> = BTreeMap::new();
        for (c, u) in depth.touches() {
            uses.entry(u.route_id)
                .or_default()
                .push((c, u.quantity.over(Sign::Pos, &positive(&columns[c].units)?)));
        }
        // The cut's routes by id and by resource, read once and only where a column takes depth.
        let mut by_id: BTreeMap<u64, &exact::liquidity::RouteCapacity> = BTreeMap::new();
        let mut by_resource: BTreeMap<u64, Vec<&exact::liquidity::RouteCapacity>> = BTreeMap::new();
        if !uses.is_empty() {
            for route in &inventory.routes {
                by_id.insert(route.id, route);
                by_resource
                    .entry(route.resource_id)
                    .or_default()
                    .push(route);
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

    if std::env::var_os("SEMARB_JOINT_PROFILE").is_some() {
        use super::observation::q_f64;
        for (c, column) in columns.iter().enumerate() {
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
    // The comparison's precision: what a tick on a least fill of any column is worth.
    let mut precision: Option<Q> = None;
    for column in &columns {
        for leg in &column.unit {
            if let Some(v) = tick_value(bankroll, &scale, leg) {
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
    let (mut atoms, needed) = world_events(scoped, &credal.laws, &on_scope, &mut credal_rows)?;
    let mut scopes = Vec::with_capacity(scoped.menus.len());
    let mut kept: Vec<usize> = Vec::new();
    let mut release: Vec<Option<Q>> = vec![None; columns.len()];
    for (s, menu) in scoped.menus.iter().enumerate() {
        // A scope with no column and no held claim moves no wealth in any world.
        if on_scope[s].is_empty() && menu.holdings.is_empty() && !needed[s] {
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
            base.push(held_wealth(bankroll, &scale, &clock, menu, w)?);
        }
        let mut legs: Vec<FactoredLeg> = Vec::new();
        // Per leg of the scope: its column and the order.
        let mut orders: Vec<(usize, &Leg)> = Vec::new();
        let mut lot_sizes = Vec::new();
        // Cash coefficients are per lot. A probability constraint must
        // cover the entire size the optimizer may actually send.
        for &c in &on_scope[s] {
            let mut latest: Option<Q> = Some(Q::zero());
            for (i,leg) in columns[c].unit.iter().enumerate() {
                let (cash, last) = leg_profile(bankroll, &scale, &clock, &menu.domain, leg)?;
                latest = latest.zip(last).map(|(a, b)| a.max(&b));
                legs.push(FactoredLeg { column: c, cash });
                // Match a forecast against the order it was issued for,
                // including the original account binding and full size.
                // Settlement and reservation still use the funded unit.
                let issued = match columns[c].source {
                    Source::Menu { scope, alternative } =>
                        &scoped.menus[scope].alternatives[alternative].legs[i],
                    Source::Working { .. } => leg,
                };
                lot_sizes.push(&leg.quantity);
                orders.push((c, issued));
            }
            if columns[c].kind == ActKind::RfqQuote && columns[c].unit.len() == 2 {
                // -E[exercise_yes * exercise_no] >= 0. No exercise and
                // either partial side remain reachable on every world.
                let row = credal_rows.row(Q::zero());
                let end = legs.len();
                for world in 0..worlds {
                    credal_rows.terms[s].push(FactoredTerm {
                        row, world, legs: vec![end - 2, end - 1], coefficient: Q::one().neg(),
                    });
                }
            }
            release[c] = latest;
        }
        // What a venue pays a resting order for resting: one more leg of the order's column, set
        // where the reward accrues, with the law that it accrues, unfilled, at least so often.
        let mut accruals: Vec<(usize, FactoredLeg, Q)> = Vec::new();
        // Preserve law and leg order. The key narrows the join while covers
        // still checks the issued size. A multipart law may index a leg twice.
        let mut applicable: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (l, (_, leg)) in orders.iter().enumerate() {
            for i in matching(leg) {
                let candidates = applicable.entry(i).or_default();
                if candidates.last() != Some(&l) {
                    candidates.push(l);
                }
            }
        }
        for (i, candidates) in applicable {
            match &credal.laws[i] {
                Law::Contact { order, upper } => {
                    for l in candidates {
                        let leg = orders[l].1;
                        if order.covers(leg) {
                            let row = credal_rows.row(upper.neg());
                            for world in 0..worlds {
                                credal_rows.terms[s].push(FactoredTerm {
                                    row, world, legs: vec![l], coefficient: Q::one().neg(),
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
                        let leg = orders[l].1;
                        if !order.covers(leg) {
                            continue;
                        }
                        let row = credal_rows.row(Q::zero());
                        for w in 0..worlds {
                            let Resolution::Determined(award) =
                                resolution_of(&menu.domain, &menu.domain.worlds[w], leg)?
                            else {
                                continue;
                            };
                            if award.is_positive() != *positive {
                                continue;
                            }
                            credal_rows.terms[s].push(FactoredTerm {
                                row,
                                world: w,
                                legs: Vec::new(),
                                coefficient: lower.neg(),
                            });
                            credal_rows.terms[s].push(FactoredTerm {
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
                        let part = amount.mul(lot_sizes[l]).over(Sign::Pos, &whole);
                        let rate = rate_of(clock.rates, &leg.origin, leg.account.as_deref(), asset, &clock.zero);
                        let mut cash = Vec::with_capacity(worlds);
                        for world in &menu.domain.worlds {
                            let value = in_numeraire(bankroll, world, &leg.origin, leg.account.as_deref(), asset, &part)?;
                            cash.push(
                                discounted(&value, release.as_ref(), rate, &clock.precision)?
                                    .over(Sign::Pos, &scale),
                            );
                        }
                        accruals.push((l, FactoredLeg { column: *c, cash }, lower.clone()));
                    }
                }
                Law::World { .. } | Law::Rows { .. } | Law::Combination { .. } => {} // Already bound once by world_events.
                Law::Event {
                    parts,
                    lower,
                    upper,
                } => {
                    let covers = |part: &Part, l: usize| {
                        part.order.covers(orders[l].1)
                    };
                    // Each set of legs the event speaks to, in part order.
                    let mut matches: Vec<Vec<usize>> = Vec::new();
                    if parts.len() == 1 {
                        for l in candidates {
                            if covers(&parts[0], l) {
                                matches.push(vec![l]);
                            }
                        }
                    } else {
                        // Orders are appended in column order. Every leg
                        // that can match a part is among these candidates.
                        for mine in candidates.chunk_by(|&a, &b| orders[a].0 == orders[b].0) {
                            if let Some(assigned) = assign(parts, mine, &covers) {
                                matches.push(assigned);
                            }
                        }
                    }
                    for matched in matches {
                        let mut bound_rows = Vec::new();
                        // Shrinking an order can turn a partial into a
                        // whole fill. Each inequality transfers only if
                        // the event is monotone in the right direction.
                        let transfers = |floor: bool| parts.iter().zip(&matched).all(|(part, &l)| {
                            part.filled.is_none_or(|filled| filled == floor)
                                || part.order.quantity == *lot_sizes[l]
                        });
                        if lower.is_positive() && transfers(true) {
                            bound_rows.push((credal_rows.row(lower.clone()), Q::one()));
                        }
                        if upper.compare(&Q::one()) == Cmp::Less && transfers(false) {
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
                                credal_rows.terms[s]
                                    .extend(event_terms(row, w, parts, &matched, &sign));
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
    for atom in &mut atoms {
        for test in &mut atom.tests {
            test.scope = kept
                .binary_search(&test.scope)
                .map_err(|_| "settlement scope omitted")?;
        }
    }
    for (scope, &s) in scopes.iter_mut().zip(&kept) {
        let mut terms = std::mem::take(&mut credal_rows.terms[s]);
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
        depth,
        problem: FactoredProblem {
            domain: FactoredDomain {
                atoms,
                free_wealth: free.over(Sign::Pos, &scale),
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
        wealth_scale: scale,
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
    fast::decide_exact(joint, sleeves, column_sleeves, deadline, Goal::CloseGap)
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
    let point = proposer::factored::hold_point(&joint.problem, &decision.units)
        .map_err(|e| e.to_string())?;
    for (k, pool) in bankroll.pools.iter().enumerate() {
        let Some(row) = joint.pool_rows[k] else {
            continue;
        };
        if point[joint.columns.len() + row].is_positive() {
            continue;
        }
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
    decide_priced_with_sleeves(
        scoped,
        bankroll,
        credal,
        base,
        Goal::CloseGap,
        &SleeveLedger::new(),
        None,
        None,
        false,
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
    force_budget_hit: bool,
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
        force_budget_hit,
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
    force_budget_hit: bool,
) -> Result<Priced, String> {
    let deadline = search_budget.map(|b| Instant::now() + b);
    let mut rates = base.clone();
    let mut searches = 0usize;
    let mut acted: Option<Priced> = None;
    let mut taken: Vec<Vec<Q>> = Vec::new();
    loop {
        let joint = assemble(scoped, bankroll, credal, &rates)?;
        if force_budget_hit || deadline.is_some_and(|d| Instant::now() >= d) {
            return Ok(match acted {
                Some(mut last) => {
                    last.searches = searches.max(1);
                    last
                }
                None => Priced {
                    decision: fast::timed_out_decision(&joint),
                    joint,
                    rates,
                    searches: searches.max(1),
                },
            });
        }
        let col_sleeves: Vec<Sleeve> = match sleeve_of {
            Some(f) => joint.columns.iter().map(f).collect(),
            None => Vec::new(),
        };
        let decision = fast::decide_exact(&joint, sleeves, &col_sleeves, deadline, goal)?;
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
