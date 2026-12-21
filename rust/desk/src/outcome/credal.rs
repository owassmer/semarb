//! The credal set `K`: every law of a decision's joint worlds and fills that the evidence allows.
//! A law restricts the joint law; none removes a world from `Γ`, and solvency is held at every
//! joint world whatever mass a law leaves it.
//!
//! Fill and payment are one event, never two marginals. Whether an order fills and whether its
//! claim then pays its side depend on each other (being filled because the order was stale is
//! adverse selection), and both depend on the state at the cut: the book and its queue, time to
//! close, the upstream series the claim reads, the route's latency. So the evidence is a
//! conditional joint read: for an act the desk may send, the state model's chance of every joint
//! cell of its orders' fills and their claims' payments given the whole state at the cut, with
//! the radius its calibration gives it (the committed e-process over its past reads, scored on
//! the fold's joint labels). A read within total-variation radius `r` of the truth puts every
//! event's chance within `r` of the read's, so each cell is a law with that interval. Several
//! orders of one act are one read, so their joint fills (who else races for the same mispricing)
//! are in it too.
//!
//! The fold's counted joint table (`markout::table`) is the label stream these reads are trained
//! on and scored against, and the baseline they must beat. It is not itself a law: a cell keyed
//! by an order's price alone conditions on almost nothing the fill and payment depend on.

use super::{Leg, Resolution};
use reading::semantic::egraph::{
    single_claim_wall_outcomes, Allowed, LoweredJointRelation, LoweredReading, WallAuthority,
};
use std::collections::BTreeMap;
use std::sync::{Arc, Weak};
use exact::{
    num::{Cmp, PosMag, Sign, Q},
    schema::Side,
};
use view::Key;

/// The desk's total risk: the chance it accepts that some evidence bound it trades on fails,
/// across every bound and all time. Every calibration that states a read's radius states it at
/// a share of this.
pub fn total_risk() -> Q {
    // classified(owner_directive): Owen 2026-12-14 04:2xZ chose a 1% total evidence risk
    Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(100).expect("positive"))
}

/// The share of the desk's total evidence risk the `k`-th source of `K` is held to: `1/((k+1)(k+2))`
/// of it, so the shares stay within the total however many sources join. Z*'s joint reads are
/// the first source, the observation head the second, System One's credal factors the third.
pub fn source_risk(k: u64) -> Q {
    let n = (k + 1) * (k + 2);
    total_risk().over(
        Sign::Pos,
        &exact::num::PosQ::whole(PosMag::from_u64(n).expect("positive")),
    )
}

/// A claim at a resolution.
pub type At = (String, Key, Resolution);

/// Exact rational wrapper with total order via `Q::compare`, eliminating `format_ratio`
/// heap allocations in hot order-index and deduplication keys.
#[derive(Clone)]
pub(super) struct OrderedQ<T = Q>(pub T);

impl<T: std::borrow::Borrow<Q>> PartialEq for OrderedQ<T> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl<T: std::borrow::Borrow<Q>> Eq for OrderedQ<T> {}

impl<T: std::borrow::Borrow<Q>> PartialOrd for OrderedQ<T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: std::borrow::Borrow<Q>> Ord for OrderedQ<T> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match self.0.borrow().compare(other.0.borrow()) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => std::cmp::Ordering::Equal,
            Cmp::Greater => std::cmp::Ordering::Greater,
        }
    }
}

/// What identifies an order a read speaks to: where it is sent, on which listing, its side, how
/// it executes, its limit, and the quantity it was read at. An order of the same identity at a
/// smaller quantity fills whole at least as often.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderRef {
    pub solicitation: Option<String>,
    pub origin: String,
    pub account: Option<String>,
    pub closing: bool,
    pub listing: Key,
    pub buy: bool,
    pub immediate: bool,
    pub post_only: bool,
    pub limit: Q,
    pub quantity: Q,
}

/// Borrow immutable identity coordinates from the frozen cut. Quantity
/// stays separate because larger whole fills cover smaller orders.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct OrderKey<'a> {
    origin: &'a str,
    account: Option<&'a str>,
    solicitation: Option<&'a str>,
    pub(super) listing: &'a Key,
    buy: bool,
    closing: bool,
    immediate: bool,
    post_only: bool,
    limit: OrderedQ<&'a Q>,
}

impl<'a> OrderKey<'a> {
    pub(super) fn of(leg: &'a Leg) -> Self {
        Self {
            origin: &leg.origin,
            account: leg.account.as_deref(),
            solicitation: leg.quote.as_ref().map(|plan| plan.rfq_id.as_str()),
            listing: &leg.listing,
            buy: leg.side == Side::Buy,
            closing: leg.closing,
            immediate: leg.mode.immediate(),
            post_only: leg.mode.post_only,
            limit: OrderedQ(&leg.limit),
        }
    }

    pub(super) fn sized(leg: &'a Leg) -> (Self, OrderedQ<&'a Q>) {
        (Self::of(leg), OrderedQ(&leg.quantity))
    }

    /// Account-agnostic, opening-canon market key matching causally isolated `$Z^*$` reads
    /// (`account: None, closing: false`) against any authenticated opening or closing leg on
    /// the identical `(origin, solicitation, listing, buy, immediate, post_only, limit)` order.
    pub(super) fn market_agnostic(&self) -> Self {
        Self {
            origin: self.origin,
            account: None,
            solicitation: self.solicitation,
            listing: self.listing,
            buy: self.buy,
            closing: false,
            immediate: self.immediate,
            post_only: self.post_only,
            limit: OrderedQ(self.limit.0),
        }
    }

    pub(super) fn has_account_or_closing(&self) -> bool {
        self.account.is_some() || self.closing
    }
}

impl OrderRef {
    pub(super) fn key(&self) -> OrderKey<'_> {
        OrderKey {
            origin: &self.origin,
            account: self.account.as_deref(),
            solicitation: self.solicitation.as_deref(),
            listing: &self.listing,
            buy: self.buy,
            closing: self.closing,
            immediate: self.immediate,
            post_only: self.post_only,
            limit: OrderedQ(&self.limit),
        }
    }

    pub fn of(leg: &Leg) -> Self {
        Self {
            solicitation: leg.quote.as_ref().map(|p| p.rfq_id.clone()),
            origin: leg.origin.clone(),
            account: leg.account.clone(),
            closing: leg.closing,
            listing: leg.listing.clone(),
            buy: leg.side == Side::Buy,
            immediate: leg.mode.immediate(),
            post_only: leg.mode.post_only,
            limit: leg.limit.clone(),
            quantity: leg.quantity.clone(),
        }
    }

    /// For each key store the earliest expiry among all reads that
    /// cover a given size. A larger read also covers a smaller order.
    pub fn validity<'a>(
        orders: impl IntoIterator<Item = (&'a Self, u64)>,
    ) -> impl Fn(&Leg) -> Option<u64> + 'a {
        let mut by_key = BTreeMap::<_, BTreeMap<OrderedQ<&Q>, u64>>::new();
        for (order, until) in orders {
            let sizes = by_key.entry(order.key()).or_default();
            let deadline = sizes.entry(OrderedQ(&order.quantity)).or_insert(until);
            *deadline = (*deadline).min(until);
        }
        for sizes in by_key.values_mut() {
            let mut first = u64::MAX;
            for deadline in sizes.values_mut().rev() {
                first = first.min(*deadline);
                *deadline = first;
            }
        }
        move |leg| {
            if by_key.is_empty() {
                return None;
            }
            let (key, quantity) = OrderKey::sized(leg);
            let exact = by_key
                .get(&key)
                .and_then(|sizes| sizes.range(quantity.clone()..).next().map(|(_, &u)| u));
            let agnostic = if key.account.is_some() || key.closing {
                by_key
                    .get(&key.market_agnostic())
                    .and_then(|sizes| sizes.range(quantity..).next().map(|(_, &u)| u))
            } else {
                None
            };
            match (exact, agnostic) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            }
        }
    }

    pub fn coverage<'a>(orders: impl IntoIterator<Item = &'a Self>) -> impl Fn(&Leg) -> bool + 'a {
        let valid = Self::validity(orders.into_iter().map(|order| (order, u64::MAX)));
        move |leg| valid(leg).is_some()
    }

    /// Whether `leg` is this order at no more than the quantity read: exact identity match, or a
    /// causally isolated account-agnostic market read (`account: None, closing: false`, as emitted
    /// by `$Z^*$`) matching any authenticated opening or closing leg on the same market order.
    pub fn covers(&self, leg: &Leg) -> bool {
        let leg_key = OrderKey::of(leg);
        let key_matches = if self.account.is_none() && !self.closing {
            self.key() == leg_key.market_agnostic()
        } else {
            self.key() == leg_key
        };
        key_matches && leg.quantity.compare(&self.quantity) != Cmp::Greater
    }
}

/// One order's part of an event: whether it fills whole, whether its own claim pays its side,
/// or both; `None` leaves that part free.
#[derive(Clone, PartialEq, Eq)]
pub struct Part {
    pub order: OrderRef,
    pub filled: Option<bool>,
    pub paid: Option<bool>,
}

/// One law of the credal set.
#[derive(Clone)]
pub enum Law {
    /// `lower <= P(every named claim at its resolution) <= upper`.
    World { at: Arc<[At]>, lower: Q, upper: Q },
    /// `lower <= P(the claims' joint resolution is one of the rows)`: a credal factor of System
    /// One's, over claims by listing. `None` in a row is any award the claim's terms allow.
    Rows {
        claims: Vec<Key>,
        rows: Vec<Vec<Option<Resolution>>>,
        lower: Q,
    },
    /// Certified combination relation `output = at_least(n - allowed_misses, legs)` lowered
    /// into linear cross-scope Fréchet inequalities over separate scopes (zero 3^N Cartesian blowup).
    Combination {
        output: Key,
        legs: Vec<(Key, bool)>,
        allowed_misses: u64,
    },
    /// `lower <= P(every part holds) <= upper`, for the orders the parts name sent together.
    Event { parts: Vec<Part>, lower: Q, upper: Q },
    /// Probability of any execution, including a partial, for all sizes
    /// through this quote. This also bounds every whole-fill probability.
    Contact { order: Box<OrderRef>, upper: Q },
    /// P(whole fill, settled category) >= lower * P(settled category).
    /// The category refers to the long award. Both sides may receive a
    /// positive payoff on a graded settlement. Voids and pending outcomes
    /// do not belong to either category.
    ConditionalFill { order: Box<OrderRef>, positive: bool, lower: Q },
    /// Conditional whole-fill floor for a contingent child IOC leg that fires
    /// strictly after `parent` confirms filled: `Pr(F_child = 1 | F_parent = 1) >= lower`,
    /// priced at honest sequential latency `age(book_child) + RTT(parent) + RTT(child)`.
    SequentialFill { parent: Box<OrderRef>, child: Box<OrderRef>, lower: Q },
    /// Adverse-selection conditional whole-fill floor for a contingent child IOC leg:
    /// `Pr(F_child = 1 | F_parent = 1, Y_child positive/nonpositive) >= lower`.
    SequentialConditionalFill {
        parent: Box<OrderRef>,
        child: Box<OrderRef>,
        positive: bool,
        lower: Q,
    },
    /// What a venue pays a resting order for resting.
    Accrual(Box<Accrual>),
}

/// `lower <= P(the order rests unfilled and is paid `amount` of `asset` for resting)`: what a
/// venue's incentive program pays the whole order, credited `release` seconds from now (`None`:
/// at no stated time). A part of the order is paid at least its part of it.
#[derive(Clone)]
pub struct Accrual {
    pub order: OrderRef,
    pub asset: Key,
    pub amount: Q,
    /// Exposure used for both execution hazard and conditional credit.
    pub seconds: Q,
    pub release: Option<Q>,
    pub lower: Q,
}

/// A conditional joint read at a cut: for the orders of one act, the chance of each joint cell
/// of their fills and payments, given the state at `cut`, within total-variation `radius`.
#[derive(Clone)]
pub struct JointRead {
    pub cut: u64,
    pub orders: Vec<OrderRef>,
    /// Each cell: per order, whether it filled whole and whether its claim paid its side; and
    /// the read's chance of it. The cells are every combination, each once.
    pub cells: Vec<(Vec<(bool, bool)>, Q)>,
    pub radius: Q,
}

impl JointRead {
    /// A repeated outcome cannot take the place of a missing one, even if
    /// their stated masses happen to add to unity.
    pub fn validate(&self) -> Result<(), String> {
        let width = u32::try_from(self.orders.len()).map_err(|_| "read too wide")?;
        let expected = 4usize.checked_pow(width).ok_or("read too wide")?;
        if width == 0 || self.cells.len() != expected || self.radius.is_negative()
            || self.radius.compare(&Q::one()) == Cmp::Greater
        {
            return Err("invalid joint support or total variation radius".into());
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut total = Q::zero();
        for (cell, mass) in &self.cells {
            if cell.len() != self.orders.len() || mass.is_negative() || !seen.insert(cell) {
                return Err("a read states every joint cell of its orders once".into());
            }
            total = total.add(mass);
        }
        if total != Q::one() {
            return Err("a read's cells are a law".into());
        }
        Ok(())
    }
}

/// The credal set: every law the evidence states.
#[derive(Clone, Default)]
pub struct CredalSet {
    pub laws: Vec<Law>,
}

/// A publication owns both the governing programs and their measured
/// authority counts. Publication edits use Arc::make_mut, which detaches
/// this weak handle even when the editor is the only remaining owner.
#[derive(Default)]
pub struct SystemLaws {
    source: Weak<LoweredJointRelation>,
    kinds: BTreeMap<String, u64>,
    pub credal: Arc<CredalSet>,
    pub refusals: BTreeMap<String, u64>,
}

impl SystemLaws {
    pub fn at(
        &mut self,
        source: &Arc<LoweredJointRelation>,
        kinds: &mut BTreeMap<String, u64>,
    ) -> Result<&Self, String> {
        let identity = Arc::downgrade(source);
        if !self.source.ptr_eq(&identity) || self.kinds != *kinds {
            let (credal, refusals) = CredalSet::from_system_one(source, &source_risk(2), kinds)?;
            *self = Self {
                source: identity,
                kinds: kinds.clone(),
                credal: Arc::new(credal),
                refusals,
            };
        }
        Ok(self)
    }
}

impl CredalSet {
    /// No evidence: every law over the joint worlds and fills.
    pub fn vacuous() -> Self {
        Self::default()
    }

    /// The laws the conditional joint reads issued at or before `cut` state: every cell's chance
    /// within its read's radius. A read issued after the cut is not evidence at the cut.
    pub fn from_reads(reads: &[JointRead], cut: u64) -> Result<Self, String> {
        let mut laws = Vec::new();
        for read in reads {
            if read.cut > cut {
                return Err("a read issued after the decision's cut".into());
            }
            read.validate()?;
            let mut settlement_marginals: BTreeMap<Vec<bool>, Q> = BTreeMap::new();
            for (cell, mass) in &read.cells {
                let paid_key: Vec<bool> = cell.iter().map(|&(_, paid)| paid).collect();
                let entry = settlement_marginals.entry(paid_key).or_insert_with(Q::zero);
                *entry = entry.add(mass);
                let lower = mass.sub(&read.radius).max(&Q::zero());
                let upper = mass.add(&read.radius).min(&Q::one());
                if !lower.is_positive() && upper == Q::one() {
                    continue;
                }
                laws.push(Law::Event {
                    parts: read
                        .orders
                        .iter()
                        .zip(cell)
                        .map(|(order, &(filled, paid))| Part {
                            order: order.clone(),
                            filled: Some(filled),
                            paid: Some(paid),
                        })
                        .collect(),
                    lower,
                    upper,
                });
            }
            // Exact Total-Variation ball settlement marginals `|P(Y = y) - Q(Y = y)| <= radius`
            // (`filled: None` on every leg): strictly size-invariant across all `q <= order.quantity`,
            // so multi-lot reads (`bound.quantity > lot_size`) retain exact upper bounds on losing
            // outcomes instead of letting unfilled winning mass convert into filled losing mass.
            for (paid_key, mass) in settlement_marginals {
                let lower = mass.sub(&read.radius).max(&Q::zero());
                let upper = mass.add(&read.radius).min(&Q::one());
                if !lower.is_positive() && upper == Q::one() {
                    continue;
                }
                laws.push(Law::Event {
                    parts: read
                        .orders
                        .iter()
                        .zip(&paid_key)
                        .map(|(order, &paid)| Part {
                            order: order.clone(),
                            filled: None,
                            paid: Some(paid),
                        })
                        .collect(),
                    lower,
                    upper,
                });
            }
            // For multi-leg (`K >= 2`) reads (including cross-venue pairs spanning separate
            // single-claim scopes), emit each constituent leg's exact 1-leg TV-ball `(filled, paid)`
            // cells and size-invariant 1-leg settlement marginals so every leg binds directly
            // inside its own scope while the `K`-leg settlement marginals couple the scopes jointly.
            if read.orders.len() > 1 {
                for (leg_idx, order) in read.orders.iter().enumerate() {
                    let mut leg_cells: BTreeMap<(bool, bool), Q> = BTreeMap::new();
                    let mut leg_paid: BTreeMap<bool, Q> = BTreeMap::new();
                    for (cell, mass) in &read.cells {
                        let (filled, paid) = cell[leg_idx];
                        let ce = leg_cells.entry((filled, paid)).or_insert_with(Q::zero);
                        *ce = ce.add(mass);
                        let pe = leg_paid.entry(paid).or_insert_with(Q::zero);
                        *pe = pe.add(mass);
                    }
                    for ((filled, paid), mass) in leg_cells {
                        let lower = mass.sub(&read.radius).max(&Q::zero());
                        let upper = mass.add(&read.radius).min(&Q::one());
                        if !lower.is_positive() && upper == Q::one() {
                            continue;
                        }
                        laws.push(Law::Event {
                            parts: vec![Part {
                                order: order.clone(),
                                filled: Some(filled),
                                paid: Some(paid),
                            }],
                            lower,
                            upper,
                        });
                    }
                    for (paid, mass) in leg_paid {
                        let lower = mass.sub(&read.radius).max(&Q::zero());
                        let upper = mass.add(&read.radius).min(&Q::one());
                        if !lower.is_positive() && upper == Q::one() {
                            continue;
                        }
                        laws.push(Law::Event {
                            parts: vec![Part {
                                order: order.clone(),
                                filled: None,
                                paid: Some(paid),
                            }],
                            lower,
                            upper,
                        });
                    }
                }
            }
        }
        Ok(Self { laws })
    }

    /// The laws System One's credal factors state. A factor resting on inferred authorities
    /// keeps its rows with at least one less the most its authorities' disagreement rates can
    /// be: each kind's rate bounded from its settled pairs and disagreements, anytime, at its
    /// share of `risk` (System One's share of the desk's total), the k-th kind to appear taking
    /// `1/((k+1)(k+2))` of it. `kinds` holds each kind's order of first appearance, kept across
    /// decisions so a kind's share never moves. A kind with no settled pair has no measure, and
    /// a factor resting on one states no law.
    pub fn from_system_one(
        lowered: &LoweredJointRelation,
        risk: &Q,
        kinds: &mut BTreeMap<String, u64>,
    ) -> Result<(Self, BTreeMap<String, u64>), String> {
        let risk = super::observation::q_f64(risk);
        let mut laws = Vec::new();
        let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
        for factor in &lowered.factors {
            if let Allowed::Function { program } = &factor.allowed {
                if let Some(combo) = extract_combination(&factor.claims, program.graph()) {
                    laws.push(Law::Combination {
                        output: combo.output,
                        legs: combo.legs,
                        allowed_misses: combo.allowed_misses,
                    });
                }
            }
        }
        let mut inferred_lower = |authorities: &[WallAuthority],
                                  refusals: &mut BTreeMap<String, u64>|
         -> Result<Option<Q>, String> {
            let mut most = 0.0;
            let mut measured = true;
            for authority in authorities {
                let WallAuthority::Inferred {
                    reader_version,
                    kind,
                    pairs,
                    disagreements,
                } = authority
                else {
                    continue;
                };
                if *pairs == 0 {
                    measured = false;
                    break;
                }
                let name = format!("{reader_version} {kind}");
                let next = u64::try_from(kinds.len()).map_err(|_| "kinds")?;
                let k = *kinds.entry(name).or_insert(next);
                let share = risk / super::observation::fk(k);
                let n = super::observation::f_count(*pairs);
                let log_inv = (1.0 / share).ln() + (n * (n + 1.0)).ln();
                most += super::observation::kl_bounds(*pairs, *disagreements, log_inv).1;
            }
            if !measured {
                *refusals
                    .entry("system one: a credal factor of a kind no settled pair measures".into())
                    .or_default() += 1;
                return Ok(None);
            }
            let lower = super::observation::down(1.0 - most);
            if !lower.is_positive() {
                *refusals
                    .entry("system one: a credal factor its counts bound to nothing".into())
                    .or_default() += 1;
                return Ok(None);
            }
            Ok(Some(lower))
        };
        let mut covered_by_credal_factor = std::collections::BTreeSet::new();
        for factor in &lowered.credal_factors {
            let Allowed::Rows(rows) = &factor.allowed else {
                *refusals
                    .entry("system one: a credal combination is no law over rows".into())
                    .or_default() += 1;
                continue;
            };
            let Some(lower) = inferred_lower(&factor.authorities, &mut refusals)? else {
                continue;
            };
            if let Some(obs) = &factor.observation {
                for c in &factor.claims {
                    covered_by_credal_factor.insert((obs.clone(), super::menu::claim_key(c)));
                }
            }
            let claims: Vec<Key> = factor.claims.iter().map(super::menu::claim_key).collect();
            let rows: Vec<Vec<Option<Resolution>>> = rows
                .iter()
                .map(|row| row.iter().map(super::menu::resolution_of).collect())
                .collect();
            laws.push(Law::Rows {
                claims,
                rows,
                lower,
            });
        }
        // Consume standalone inferred unary `credal_walls` (single-claim coordinate restrictions
        // not already emitted into `credal_factors`), weighting them strictly via anytime-valid KL
        // bounds in `K` so reading failure is priced as a losing completion and never shrinks `Γ`.
        if !lowered.credal_walls.is_empty() {
            let mut claims_by_obs: BTreeMap<&reading::semantic::egraph::CoordSpan, Vec<&reading::semantic::egraph::LoweredClaim>> =
                BTreeMap::new();
            for c in &lowered.claims {
                let settled = match c.reading {
                    LoweredReading::Collapsed { .. } => true,
                    LoweredReading::Competing { .. } => c.construction.is_some(),
                };
                if settled && c.basis.is_some() {
                    claims_by_obs.entry(&c.observation).or_default().push(c);
                }
            }
            for wall in &lowered.credal_walls {
                if wall.coords.len() != 1 {
                    continue;
                }
                let Some(members) = claims_by_obs.get(&wall.coords[0]) else {
                    continue;
                };
                let mut wall_auths = vec![wall.authority.clone()];
                for lc in members {
                    let ck = super::menu::claim_key(&lc.claim);
                    if covered_by_credal_factor.contains(&(wall.coords[0].clone(), ck.clone())) {
                        continue;
                    }
                    let Ok(narrowed) =
                        single_claim_wall_outcomes(lc, std::slice::from_ref(&wall.predicate))?
                    else {
                        continue;
                    };
                    if narrowed.is_empty() {
                        continue;
                    }
                    let Ok(full) = single_claim_wall_outcomes(lc, &[])? else {
                        continue;
                    };
                    if narrowed == full {
                        continue;
                    }
                    wall_auths.truncate(1);
                    if let Some(b) = &lc.basis {
                        if !wall_auths.contains(b) {
                            wall_auths.push(b.clone());
                        }
                    }
                    let Some(lower) = inferred_lower(&wall_auths, &mut refusals)? else {
                        continue;
                    };
                    let rows: Vec<Vec<Option<Resolution>>> = narrowed
                        .into_iter()
                        .map(|o| vec![super::menu::resolution_of(&o)])
                        .collect();
                    laws.push(Law::Rows {
                        claims: vec![ck],
                        rows,
                        lower,
                    });
                }
            }
        }
        Ok((Self { laws }, refusals))
    }

    /// The same set with the laws `other` states added.
    pub fn with(mut self, other: CredalSet) -> Self {
        self.laws.extend(other.laws);
        self
    }
}

struct CombinationSpec {
    output: Key,
    legs: Vec<(Key, bool)>,
    allowed_misses: u64,
}

/// Extract `(output, legs_with_polarity, allowed_misses)` from a venue-declared
/// `combination_program` graph so arbitrary-arity combinations lower into O(n) linear
/// cross-scope Fréchet constraints without materializing 3^n joint world tables.
fn extract_combination(
    claims: &[reading::semantic::egraph::ClaimKey],
    graph: &reading::formula::Graph,
) -> Option<CombinationSpec> {
    use reading::formula::ValueExpr as E;
    let (out_claim, leg_claims) = claims.split_last()?;
    if leg_claims.is_empty() {
        return None;
    }
    let [flow] = graph.flows.as_slice() else {
        return None;
    };
    fn parse_hit(expr: &E) -> Option<(usize, bool)> {
        if let E::Input { name } = expr {
            let bytes = name.as_bytes();
            if bytes.get(..3) != Some(b"leg") {
                return None;
            }
            let tail = match std::str::from_utf8(bytes.get(3..)?) {
                Ok(s) => s,
                Err(_) => return None,
            };
            let idx = match tail.parse::<usize>() {
                Ok(n) => n,
                Err(_) => return None,
            };
            return Some((idx, true));
        }
        if let E::Add { a, b } = expr {
            if let (E::Const { value }, E::Neg { a: inner }) = (&**a, &**b) {
                if *value == Q::one() {
                    let (idx, true) = parse_hit(inner)? else {
                        return None;
                    };
                    return Some((idx, false));
                }
            }
            if let (E::Neg { a: inner }, E::Const { value }) = (&**a, &**b) {
                if *value == Q::one() {
                    let (idx, true) = parse_hit(inner)? else {
                        return None;
                    };
                    return Some((idx, false));
                }
            }
        }
        None
    }
    fn collect_mul<'a>(expr: &'a E, out: &mut Vec<&'a E>) {
        if let E::Mul { a, b } = expr {
            collect_mul(a, out);
            collect_mul(b, out);
        } else {
            out.push(expr);
        }
    }
    fn collect_add<'a>(expr: &'a E, out: &mut Vec<&'a E>) {
        if let E::Add { a, b } = expr {
            if parse_hit(expr).is_some() {
                out.push(expr);
            } else {
                collect_add(a, out);
                collect_add(b, out);
            }
        } else {
            out.push(expr);
        }
    }
    let mut terms = Vec::new();
    let allowed_misses = if let E::IfLe {
        a,
        b,
        when_le,
        otherwise,
    } = &flow.amount
    {
        let E::Const { value: needed } = &**a else {
            return None;
        };
        let E::Const { value: one } = &**when_le else {
            return None;
        };
        let E::Const { value: zero } = &**otherwise else {
            return None;
        };
        if *one != Q::one() || !zero.is_zero() {
            return None;
        }
        collect_add(b, &mut terms);
        let n = match u64::try_from(leg_claims.len()) {
            Ok(v) => v,
            Err(_) => return None,
        };
        let miss_q = Q::from_u64(n).sub(needed);
        let floor_i = match super::observation::int_i128(&miss_q.floored().floor) {
            Ok(v) => v,
            Err(_) => return None,
        };
        let misses = match u64::try_from(floor_i) {
            Ok(v) => v,
            Err(_) => return None,
        };
        if Q::from_u64(misses) != miss_q || misses >= n {
            return None;
        }
        misses
    } else {
        collect_mul(&flow.amount, &mut terms);
        0u64
    };
    if terms.len() != leg_claims.len() {
        return None;
    }
    let mut polarities: Vec<Option<bool>> = vec![None; leg_claims.len()];
    for term in terms {
        let (idx, yes) = parse_hit(term)?;
        if idx >= polarities.len() || polarities[idx].is_some() {
            return None;
        }
        polarities[idx] = Some(yes);
    }
    let legs: Vec<(Key, bool)> = leg_claims
        .iter()
        .zip(polarities)
        .map(|(claim, yes)| Some((super::menu::claim_key(claim), yes?)))
        .collect::<Option<_>>()?;
    Some(CombinationSpec {
        output: super::menu::claim_key(out_claim),
        legs,
        allowed_misses,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::amount::ScalarExpr as E;
    use reading::formula::{Bindings, Clock, Flow, FlowKey, Graph, Program, Requirement};
    use reading::semantic::determination::{port_name, Port};
    use reading::semantic::egraph::{
        ClaimKey, ClauseId, CoordSpan, Layer, LoweredClaim, LoweredWall,
    };
    use reading::semantic::graph::ByteSpan;

    #[test]
    fn from_system_one_consumes_credal_walls_via_anytime_kl_bounds_and_refuses_unmeasured() {
        let layer = Layer::new("L-CW");
        let span = ByteSpan::new(0, 6).expect("span");
        let obs = CoordSpan::new(layer.clone(), span).expect("coord");
        let clause = ClauseId::new(layer, span).expect("clause");
        let stated = E::Input { name: port_name(Port::Stated) };
        let cond = E::IfLe {
            a: Box::new(E::Const { value: Q::from_u64(5).neg() }),
            b: Box::new(stated),
            when_le: Box::new(E::Const { value: Q::one() }),
            otherwise: Box::new(E::Const { value: Q::zero() }),
        };
        let doc = reading::corpus::Document::field(b"layer", b"terms", Arc::from(b"payoff".as_slice())).unwrap();
        let ev = vec![doc.passage(0..6).unwrap().into()];
        let graph = Graph {
            requirements: vec![Requirement {
                obligation: "pay".into(),
                when: cond.clone(),
                evidence: ev.clone(),
            }],
            flows: vec![Flow {
                key: FlowKey {
                    obligation: "pay".into(),
                    asset: (b"currency".to_vec(), b"USD".to_vec()),
                    observation: Clock::Event("settle".into()),
                    due: Clock::Event("settle".into()),
                },
                when: cond,
                amount: E::Const { value: Q::one() },
                evidence: ev,
            }],
        };
        let prog = Program::new(graph);
        let claim = LoweredClaim {
            claim: ClaimKey { registry: "market".into(), code: "C-1".into() },
            clause: clause.clone(),
            edge: "E-0".into(),
            construction: None,
            basis: Some(WallAuthority::Compiled {
                compiler: "test".into(),
                evidence: vec!["ev".into()],
            }),
            observation: obs.clone(),
            fixed: Bindings::new(),
            slots: 0,
            programs: vec![prog.clone()],
            reading: LoweredReading::Collapsed { program: prog },
            observation_term: None,
            depends: Default::default(),
        };
        let non_neg = E::IfLe {
            a: Box::new(E::Const { value: Q::zero() }),
            b: Box::new(E::Input { name: "x0".into() }),
            when_le: Box::new(E::Const { value: Q::one() }),
            otherwise: Box::new(E::Const { value: Q::zero() }),
        };

        // Positive control: well-calibrated inferred wall (pairs=500, disagreements=0) emits a
        // calibrated `Law::Rows` in `K` with `0 < lower < 1` (retaining losing completion mass!).
        let lowered_good = LoweredJointRelation {
            claims: vec![claim.clone()],
            credal_walls: vec![LoweredWall {
                clause: clause.clone(),
                edge: "CW-GOOD".into(),
                coords: vec![obs.clone()],
                predicate: non_neg.clone(),
                authority: WallAuthority::Inferred {
                    reader_version: "v1".into(),
                    kind: "inferred-nonneg".into(),
                    pairs: 500,
                    disagreements: 0,
                },
            }],
            ..LoweredJointRelation::default()
        };
        let mut kinds = BTreeMap::new();
        let (set, refusals) =
            CredalSet::from_system_one(&lowered_good, &source_risk(2), &mut kinds).expect("credal");
        assert!(refusals.is_empty());
        assert_eq!(set.laws.len(), 1);
        let Law::Rows { claims: law_claims, rows, lower } = &set.laws[0] else {
            panic!("expected Law::Rows from credal_wall")
        };
        assert_eq!(law_claims.len(), 1);
        assert!(
            *rows == vec![vec![Some(Resolution::Determined(Q::one()))]],
            "credal_wall must narrow single-claim rows to [Determined(1)]"
        );
        assert!(lower.is_positive() && lower.compare(&Q::one()) == Cmp::Less);

        // Adversarial control: unmeasured inferred wall (`pairs = 0`) is refused cleanly.
        let lowered_bad = LoweredJointRelation {
            claims: vec![claim],
            credal_walls: vec![LoweredWall {
                clause,
                edge: "CW-BAD".into(),
                coords: vec![obs],
                predicate: non_neg,
                authority: WallAuthority::Inferred {
                    reader_version: "v1".into(),
                    kind: "inferred-unmeasured".into(),
                    pairs: 0,
                    disagreements: 0,
                },
            }],
            ..LoweredJointRelation::default()
        };
        let (set_bad, refusals_bad) =
            CredalSet::from_system_one(&lowered_bad, &source_risk(2), &mut kinds).expect("credal");
        assert!(set_bad.laws.is_empty());
        assert!(!refusals_bad.is_empty());
    }
}
