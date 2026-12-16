//! Extend any law of the retained problem with one deterministic settlement
//! and fill pattern per independent, inventory-free claim. Every forced fill
//! must lose or tie at that SAME settlement. An unconstrained order can
//! remain unfilled, but a possible nonpositive singleton fill must also
//! refute strict structural surplus. No draw, route or reward may finance
//! another action by taking one of these columns.
use super::{
    BankrollState, Budget, BuildError, Column, Key, Law, LawBook, Menu, Q,
};
use crate::outcome::{credal::OrderRef, menu::least_role_course, observation::ConditionalLaw, Due};
use crate::outcome::world::WorldGrid;
use exact::schema::Side;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Weak};

#[derive(Default, Clone, Copy, PartialEq, Eq)]
pub(super) struct Requirements {
    pub(super) coupled: bool,
    buy: bool,
    sell: bool,
}

impl Requirements {
    pub(super) fn include(&mut self, other: Self) {
        self.coupled |= other.coupled;
        self.buy |= other.buy;
        self.sell |= other.sell;
    }
}

fn restrictions<'a>(law: &'a Law, mut visit: impl FnMut(&'a Key, Option<bool>)) {
    let valid = |lower: &Q| !lower.is_negative() && !lower.sub(&Q::one()).is_positive();
    let force = |order: &'a OrderRef| (&order.listing, Some(order.buy));
    match law {
        Law::World { at, .. } => {
            for (_, key, _) in at {
                visit(key, None);
            }
        }
        Law::Rows { claims, .. } => {
            for key in claims {
                visit(key, None);
            }
        }
        Law::Combination { output, legs, .. } => {
            visit(output, None);
            for (key, _) in legs {
                visit(key, None);
            }
        }
        Law::Accrual(credit) => visit(&credit.order.listing, None),
        Law::Contact { order, .. } => visit(&order.listing, None),
        Law::ConditionalFill { order, lower, .. } if valid(lower) => {
            let (key, side) = force(order);
            visit(key, side);
        }
        Law::ConditionalFill { order, .. } => visit(&order.listing, None),
        Law::Event {
            parts,
            lower,
            upper,
        } => {
            for part in parts {
                if parts.len() == 1
                    && part.filled == Some(true)
                    && part.paid.is_none()
                    && valid(lower)
                    && *upper == Q::one()
                {
                    let (key, side) = force(&part.order);
                    visit(key, side);
                } else {
                    visit(&part.order.listing, None);
                }
            }
        }
    }
}

pub(super) struct Family<'a> {
    pub active: &'a LawBook<'a>,
    pub branches: &'a [ConditionalLaw],
}

pub(super) struct Rules<'a> {
    active: &'a LawBook<'a>,
    coupled: &'a BTreeSet<Key>,
    conditional: BTreeSet<&'a Key>,
}

impl Family<'_> {
    pub fn index<'a>(
        &'a self,
        coupled: &'a BTreeSet<Key>,
        budget: &Budget<'_>,
    ) -> Result<Rules<'a>, BuildError> {
        let mut conditional = BTreeSet::new();
        for branch in self.branches {
            budget.check()?;
            for (_, key) in &branch.claims {
                conditional.insert(key);
            }
        }
        Ok(Rules { active: self.active, coupled, conditional })
    }
}

#[derive(Clone)]
pub(super) struct Witness {
    pub world: usize,
    pub columns: usize,
}

/// Workers traverse disjoint, increasing scope ranges. Retain that order
/// and bind it to the immutable incidence used for the same funding cut.
#[derive(Default)]
pub(super) struct Witnesses {
    worlds: Vec<(usize, usize)>,
    columns: usize,
}

impl Witnesses {
    pub fn push(&mut self, scope: usize, proof: Witness) {
        debug_assert!(self.worlds.last().is_none_or(|&(last, _)| last < scope));
        self.columns += proof.columns;
        self.worlds.push((scope, proof.world));
    }

    pub fn append(&mut self, mut other: Self) {
        if let (Some(&(last, _)), Some(&(first, _))) = (self.worlds.last(), other.worlds.first()) {
            debug_assert!(last < first);
        }
        self.columns += other.columns;
        self.worlds.append(&mut other.worlds);
    }

    pub fn bind(self, claims: &Arc<super::incidence::Index>) -> Projection {
        Projection { claims: claims.clone(), proofs: self }
    }
}

pub(super) struct Projection {
    claims: Arc<super::incidence::Index>,
    proofs: Witnesses,
}

impl Projection {
    pub fn columns(&self) -> usize {
        self.proofs.columns
    }

    pub fn is_empty(&self) -> bool {
        self.proofs.worlds.is_empty()
    }

    pub fn world(&self, key: &Key) -> Option<usize> {
        // Duplicate listings were coupled before any screening decision.
        let [(scope, _)] = self.claims.positions.get(key)?.as_slice() else {
            return None;
        };
        let worlds = &self.proofs.worlds;
        match worlds.binary_search_by_key(scope, |&(s, _)| s) {
            Ok(i) => Some(worlds[i].1),
            Err(_) => None,
        }
    }
}

pub(super) fn record<'a>(law: &'a Law, rows: &mut BTreeMap<&'a Key, Requirements>) {
    restrictions(law, |key, side| {
        let row = rows.entry(key).or_default();
        match side {
            Some(true) => row.buy = true,
            Some(false) => row.sell = true,
            None => row.coupled = true,
        }
    });
}

/// The same native orders and structural grid give the same fee-inclusive
/// witness for every nonnegative price of capital. Weak references exclude
/// reused addresses without retaining retired market data.
#[derive(Clone)]
pub(super) enum ResultKind {
    Project(Witness, Option<Q>),
    Retain,
}

// Lives on the immutable batch, including the exact admitted subset. A
// replacement of any order detaches the entire screening result.
#[derive(Default)]
pub(in crate::outcome) struct Screening(std::sync::Mutex<Option<Box<Cached>>>);

impl Screening {
    fn slot(&self) -> std::sync::MutexGuard<'_, Option<Box<Cached>>> {
        match self.0.lock() {
            Ok(slot) => slot,
            Err(poisoned) => {
                // Invalidate the interrupted publication and rescreen the batch.
                let mut slot = poisoned.into_inner();
                *slot = None;
                self.0.clear_poison();
                slot
            }
        }
    }
}

/// The adverse proof uses the funding coordinate, conversion rate and
/// sign of slack at hold. The magnitude of positive slack can enlarge the
/// feasible set, but the proof covers every quantity in the immutable batch.
/// A revised batch or changed pool membership still requires new witnesses.
#[derive(PartialEq, Eq)]
pub(super) struct Basis {
    numeraire: Key,
    pools: Vec<(view::state::AccountKey, Q, exact::num::Cmp)>,
}

impl Basis {
    pub fn new(bankroll: &BankrollState) -> Self {
        Self {
            numeraire: bankroll.numeraire.clone(),
            pools: bankroll.pools.iter().map(|pool| {
                (pool.key(), pool.numeraire_rate.clone(), pool.available_cash.compare(&pool.maintenance_floor))
            }).collect(),
        }
    }
}

struct Cached {
    grid: Weak<WorldGrid>,
    basis: Arc<Basis>,
    requirements: Requirements,
    result: ResultKind,
}

pub(super) fn requirements(menu: &Menu, rules: &Rules<'_>) -> Option<Requirements> {
    let [claim] = menu.domain.claims.as_slice() else {
        return None;
    };
    if !menu.holdings.is_empty() || !menu.working.is_empty() || !menu.reserved_uses.is_empty() {
        return None;
    }
    if rules.coupled.contains(&claim.listing) || rules.conditional.contains(&claim.listing) {
        return None;
    }
    let row = rules.active.requirements(&claim.listing);
    (!row.coupled).then_some(row)
}

pub(super) fn reuse(
    menu: &Menu,
    required: Requirements,
    basis: &Arc<Basis>,
) -> Option<ResultKind> {
    let first = menu.alternatives.get(1)?;
    first.compiled()?;
    let guard = menu.alternatives.screening().slot();
    let cached = guard.as_ref()?;
    let claim = &menu.domain.claims[0];
    let leg = first.legs.first()?;
    if required != cached.requirements
        || claim.origin != leg.origin
        || claim.listing != leg.listing
        || !cached.grid.ptr_eq(&menu.domain.grid_identity())
        || (!Arc::ptr_eq(&cached.basis, basis) && cached.basis != *basis)
    {
        return None;
    }
    Some(cached.result.clone())
}

pub(super) fn remember(
    menu: &Menu,
    required: Requirements,
    basis: &Arc<Basis>,
    result: ResultKind,
) {
    if menu.alternatives[1].compiled().is_none() {
        return;
    }
    *menu.alternatives.screening().slot() = Some(Box::new(Cached {
        grid: menu.domain.grid_identity(),
        basis: basis.clone(),
        requirements: required,
        result,
    }));
}

pub(super) fn witness(
    menu: &Menu,
    columns: &[Column],
    bankroll: &BankrollState,
    fills: Requirements,
    budget: &Budget<'_>,
) -> Result<Option<Witness>, BuildError> {
    if columns.is_empty() || columns.len() + 1 != menu.alternatives.len() {
        return Ok(None);
    }
    let claim = &menu.domain.claims[0];
    let mut possible = vec![true; menu.domain.worlds.len()];
    for column in columns {
        budget.check()?;
        let [leg] = column.unit.as_slice() else {
            return Ok(None);
        };
        if leg.closing
            || leg.quote.is_some()
            || leg.settlement().is_none()
            || leg.origin != claim.origin
            || leg.listing != claim.listing
            || leg.asset()? != bankroll.numeraire
            || column.debits.iter().any(|(k, _)| {
                let pool = &bankroll.pools[*k];
                pool.available_cash
                    .sub(&pool.maintenance_floor)
                    .is_negative()
            })
        {
            return Ok(None);
        }
        let forced = if leg.side == Side::Buy {
            fills.buy
        } else {
            fills.sell
        };
        let mut refuted = false;
        for (w, world) in menu.domain.worlds.iter().enumerate() {
            budget.check()?;
            if forced && !possible[w] {
                continue;
            }
            let resolution = super::resolution_of(&menu.domain, world, leg)?;
            let (flows, _) = least_role_course(leg, &leg.quantity, &resolution)?;
            // Upper envelope at every nonnegative shadow rate: execution
            // posts now, positive settlement cannot exceed face, and
            // negative settlement can at most vanish.
            let mut upper = Q::zero();
            for flow in flows {
                if flow.asset != bankroll.numeraire {
                    return Ok(None);
                }
                if !matches!(flow.due, Due::Settlement(_)) || flow.amount.is_positive() {
                    upper = upper.add(&flow.amount);
                }
            }
            if upper.is_positive() {
                if forced {
                    possible[w] = false;
                }
            } else {
                refuted = true;
                if !forced {
                    break;
                }
            }
        }
        if !refuted {
            return Ok(None);
        }
    }
    Ok(possible.iter().position(|&yes| yes).map(|world| Witness {
        world,
        columns: columns.len(),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{
        joint::{LawBook, PricingCut},
        menu::Alternative,
        tests::decision::one_take,
    };

    #[test]
    fn displaced_native_batch_reuses_debits_at_current_coordinates() {
        use crate::outcome::{
            joint::{FundingState, Source},
            menu::{Menu, Scoped},
            world::WorldDomain,
        };
        let (mut scoped, funds, leg) = one_take(10);
        let menu = &mut scoped.menus[0];
        let alt = &mut menu.alternatives[1];
        let bound = leg.in_account(&funds.pools[0].account);
        *alt = Alternative::orders(alt.kind, vec![bound], alt.lots.clone(), Vec::new()).unwrap();
        let empty = Menu::build(
            menu.cut, menu.at, menu.now.clone(), menu.chain, menu.numeraire.clone(),
            WorldDomain::compile(Vec::new(), &[], &[]).unwrap(),
            menu.inventory.clone(), menu.reserved_uses.clone(), vec![Alternative::hold()],
            Vec::new(), Vec::new(),
        ).unwrap();
        let state = FundingState::default();
        let price = |scoped: &Scoped, history: &FundingState| {
            PricingCut::new(scoped, &funds).maintain(history)
                .assemble_bounded(&LawBook::new(&[], &[]), &BTreeMap::new(), None)
                .unwrap().unwrap()
        };
        let first = price(&scoped, &state);
        scoped.menus.insert(0, empty);
        for (old, current) in [(0, 1), (1, 0)] {
            {
                let cache = state.geometry.lock().unwrap();
                let prior = cache.as_ref().unwrap();
                assert_eq!(prior.prior_scope(current, &scoped.menus[current]), Some(old));
            }
            let moved = price(&scoped, &state);
            let cold = price(&scoped, &FundingState::default());
            assert!(!moved.shares_exposure(&first));
            assert_eq!(moved.columns.len(), 1);
            assert!(Arc::ptr_eq(&first.columns[0].native, &moved.columns[0].native));
            assert!(moved.columns[0].debits == cold.columns[0].debits);
            assert!(moved.columns[0].source == Source::Menu { scope: current, alternative: 1 });
            assert!(moved.problem.portfolio_a == cold.problem.portfolio_a);
            let bounds = &moved.problem.portfolio_b;
            assert_eq!(bounds.len(), cold.problem.portfolio_b.len());
            assert!((0..bounds.len()).all(|row| bounds[row] == cold.problem.portfolio_b[row]));
            scoped.menus.swap(0, 1);
        }
    }

    #[test]
    fn retained_native_span_is_rescreened_on_structural_change() {
        use crate::outcome::{
            joint::FundingState,
            world::{ScopeFactor, WorldDomain},
            Resolution,
        };
        let (mut scoped, funds, leg) = one_take(10);
        let menu = &mut scoped.menus[0];
        let alt = &mut menu.alternatives[1];
        let bound = leg.clone().in_account(&funds.pools[0].account);
        *alt = Alternative::orders(alt.kind, vec![bound], alt.lots.clone(), Vec::new()).unwrap();
        let original = menu.domain.clone();
        let mut claims = original.claims.clone();
        claims[0].admits_void_refund = false;
        let paid = ScopeFactor::Rows {
            claims: vec![0],
            rows: vec![vec![Some(Resolution::Determined(Q::one()))]],
            observation: true,
        };
        menu.domain = Arc::new(WorldDomain::compile(claims, &[paid], &[]).unwrap());
        let base = LawBook::new(&[], &[]);
        let state = FundingState::default();
        let price = |scoped: &crate::outcome::menu::Scoped| {
            PricingCut::for_family(scoped, &funds, &base, &[])
                .maintain(&state)
                .assemble_bounded(&base, &BTreeMap::new(), None)
                .unwrap()
                .unwrap()
        };
        let first = price(&scoped);
        assert_eq!(first.columns.len(), 1);
        let rules = Rules {
            active: &base,
            coupled: &BTreeSet::new(),
            conditional: BTreeSet::new(),
        };
        let required = requirements(&scoped.menus[0], &rules).unwrap();
        let basis = Arc::new(Basis::new(&funds));
        assert!(matches!(
            reuse(&scoped.menus[0], required, &basis),
            Some(ResultKind::Retain)
        ));
        assert!(first.shares_exposure(&price(&scoped)));
        scoped.menus[0].domain = original;
        assert!(reuse(&scoped.menus[0], required, &basis).is_none());
        let revised = price(&scoped);
        assert_eq!(revised.projected_columns(), 1);
        assert!(revised.columns.is_empty());
    }

    #[test]
    fn recorded_projection_rechecks_orders_evidence_and_capital() {
        let (mut scoped, mut funds, leg) = one_take(10);
        let alt = &mut scoped.menus[0].alternatives[1];
        let bound = leg.clone().in_account(&funds.pools[0].account);
        *alt = Alternative::orders(alt.kind, vec![bound], alt.lots.clone(), Vec::new()).unwrap();
        let base = LawBook::new(&[], &[]);
        let cut = PricingCut::for_family(&scoped, &funds, &base, &[]);
        let joint = cut
            .assemble_bounded(&base, &BTreeMap::new(), None)
            .unwrap()
            .unwrap();
        let rules = Rules {
            active: &base,
            coupled: &BTreeSet::new(),
            conditional: BTreeSet::new(),
        };
        let scale = &joint.wealth_scale;
        let menu = &scoped.menus[0];
        let required = requirements(menu, &rules).unwrap();
        let Some(ResultKind::Project(proof, tick)) = reuse(menu, required, &Arc::new(Basis::new(&funds))) else {
            panic!("missing adverse projection");
        };
        assert_eq!(Some(proof.world), joint.adverse_world(&leg.listing));
        assert!(tick.map(|v| v.over(exact::num::Sign::Pos, scale)) == Some(joint.precision.clone()));
        let coupled = Rules { conditional: BTreeSet::from([&leg.listing]), ..rules };
        assert!(requirements(menu, &coupled).is_none());
        let prior = funds.pools[0].available_cash.clone();
        funds.pools[0].available_cash = Q::one();
        let basis = Arc::new(Basis::new(&funds));
        assert!(matches!(reuse(menu, required, &basis), Some(ResultKind::Project(..))));
        let revised = PricingCut::for_family(&scoped, &funds, &base, &[])
            .assemble_bounded(&base, &BTreeMap::new(), None).unwrap().unwrap();
        assert_eq!(revised.projected_columns(), joint.projected_columns());
        assert!(revised.precision.mul(&revised.wealth_scale.to_q())
            == joint.precision.mul(&joint.wealth_scale.to_q()));
        funds.pools[0].available_cash = Q::zero();
        assert!(reuse(menu, required, &Arc::new(Basis::new(&funds))).is_none());
        funds.pools[0].available_cash = prior;
        scoped.menus[0].alternatives[1].legs[0].limit = Q::zero();
        assert!(reuse(&scoped.menus[0], required, &Arc::new(Basis::new(&funds))).is_none());
    }
}
