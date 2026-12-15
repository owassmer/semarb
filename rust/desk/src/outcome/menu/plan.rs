//! Immutable native alternatives live as long as the funding, depth,
//! terms and sizing inputs that established them.
use super::{Alternative, Alternatives, Anchors, Arc, BTreeMap, BookLevel, LiveBook};
use crate::outcome::{reward::AnchorQuote, world::PoolAccount, Holding};
use std::sync::Mutex;

#[derive(Default)]
pub(super) struct Plans(Mutex<Option<Plan>>);

struct Plan {
    bids: Arc<[BookLevel]>,
    asks: Arc<[BookLevel]>,
    immediate: bool,
    resting: bool,
    admits_buy: bool,
    admits_sell: bool,
    funding: Arc<[PoolAccount]>,
    exposed: bool,
    holdings: Vec<Holding>,
    anchors: [Vec<AnchorQuote>; 2],
    orders: Alternatives,
    refusals: BTreeMap<String, u64>,
}

impl Plans {
    pub(super) fn invalidate(&self) {
        *self.0.lock().expect("order plan poisoned") = None;
    }
}

pub(super) struct Inputs<'a> {
    pub book: &'a LiveBook,
    pub funding: &'a Arc<[PoolAccount]>,
    pub exposed: bool,
    pub held: Vec<Holding>,
    pub rewards: &'a Anchors,
}

impl Inputs<'_> {
    fn anchors(&self, buy: bool) -> &[AnchorQuote] {
        let m = self.book;
        match self
            .rewards
            .quotes
            .get(&(m.origin.clone(), m.key.clone(), buy))
        {
            Some(anchors) => anchors,
            None => &[],
        }
    }

    pub fn reuse(
        &self,
        alternatives: &mut Alternatives,
        refusals: &mut BTreeMap<String, u64>,
    ) -> Result<bool, String> {
        let m = self.book;
        let plans = m.plans.0.lock().map_err(|_| "order plan poisoned")?;
        let Some(plan) = plans.as_ref() else {
            return Ok(false);
        };
        if !Arc::ptr_eq(&plan.bids, &m.bids)
            || !Arc::ptr_eq(&plan.asks, &m.asks)
            || plan.immediate != m.immediate
            || plan.resting != m.resting
            || plan.admits_buy != m.admits_buy
            || plan.admits_sell != m.admits_sell
            || !Arc::ptr_eq(&plan.funding, self.funding)
            || plan.exposed != self.exposed
            || plan.holdings != self.held
            || plan.anchors[0] != self.anchors(true)
            || plan.anchors[1] != self.anchors(false)
        {
            return Ok(false);
        }
        if alternatives.len() == 1 {
            *alternatives = plan.orders.clone();
        } else {
            alternatives.extend_from_slice(&plan.orders[1..]);
        }
        for (reason, count) in &plan.refusals {
            *refusals.entry(reason.clone()).or_default() += count;
        }
        Ok(true)
    }

    pub fn remember(
        self,
        acts: &Alternatives,
        start: usize,
        refusals: BTreeMap<String, u64>,
    ) -> Result<(), String> {
        let m = self.book;
        let plan = Plan {
            bids: m.bids.clone(),
            asks: m.asks.clone(),
            immediate: m.immediate,
            resting: m.resting,
            admits_buy: m.admits_buy,
            admits_sell: m.admits_sell,
            funding: self.funding.clone(),
            exposed: self.exposed,
            anchors: [self.anchors(true).to_vec(), self.anchors(false).to_vec()],
            holdings: self.held,
            orders: if start == 1 {
                acts.clone()
            } else {
                let mut native = vec![Alternative::hold()];
                native.extend_from_slice(&acts[start..]);
                native.into()
            },
            refusals,
        };
        *m.plans.0.lock().map_err(|_| "order plan poisoned")? = Some(plan);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::Q;
    use crate::outcome::{
        credal::CredalSet,
        joint::assemble,
        tests::{decision::one_take, eth_market},
    };

    #[test]
    fn recorded_claim_reuses_only_identical_native_columns() {
        let (mut scope, funds, leg) = one_take(10);
        let (fold, agreement, _, _, lot, _, _) = eth_market();
        let account = &funds.pools[0].account;
        let order = leg.in_account(account);
        let book = super::super::LiveBook {
            account: account.clone(),
            origin: order.origin.clone(),
            listing: Arc::new(fold.view().listing(&agreement).unwrap()),
            key: order.listing.clone(),
            agreement,
            bids: Arc::from([]),
            asks: Arc::from([]),
            venue: order.venue().unwrap().clone(),
            settlement: order.settlement().cloned(),
            lot,
            tick: super::super::PosQ::one(),
            units: Q::one(),
            admits_buy: true,
            admits_sell: true,
            quotes: Vec::new(),
            immediate: true,
            resting: false,
            plans: Arc::default(),
            compiled_scope: Default::default(),
            buy_routes: Default::default(),
            sell_routes: Default::default(),
        };
        let alt = &mut scope.menus[0].alternatives[1];
        *alt = Alternative::orders(alt.kind, vec![order], alt.lots.clone(), Vec::new()).unwrap();
        let mut cold = alt.clone();
        let _ = std::ops::DerefMut::deref_mut(&mut cold);
        let funding = funds.pools.clone().into();
        assert!(alt.compiled().is_some());
        assert!(alt.id() == cold.id());
        let anchors = Anchors::default();
        let inputs = || Inputs {
            book: &book,
            funding: &funding,
            exposed: false,
            held: Vec::new(),
            rewards: &anchors,
        };
        let batch = &scope.menus[0].alternatives;
        inputs().remember(batch, 1, BTreeMap::new()).unwrap();
        let mut next = Alternatives::from(vec![Alternative::hold()]);
        assert!(inputs().reuse(&mut next, &mut BTreeMap::new()).unwrap());
        next.admit(|_, _| true);
        assert!(batch.identity().ptr_eq(&next.identity()));
        next.admit(|order, _| order.legs.is_empty());
        assert!(!batch.identity().ptr_eq(&next.identity()));
        assert_eq!(next.len(), 1);
        assert_eq!(batch.len(), 2);
        let mut ladder = batch.clone();
        ladder.push(batch[1].clone());
        let filter = |mut orders: Alternatives| {
            let mut visits = Vec::new();
            orders.admit(|order, count| {
                visits.push(count);
                order.legs.is_empty()
            });
            assert_eq!(visits, [1, 2]);
            orders
        };
        let filtered = filter(ladder.clone());
        assert!(filtered.identity().ptr_eq(&filter(ladder.clone()).identity()));
        ladder.pop();
        let mut counts = Vec::new();
        ladder.admit(|_, count| { counts.push(count); true });
        assert_eq!(counts, [1, 1]);
        let laws = CredalSet::vacuous();
        let rates = BTreeMap::new();
        let first = assemble(&scope, &funds, &laws, &rates).unwrap();
        assert!(!first.columns.is_empty());
        let mut changed = funds.clone();
        changed.pools[0].available_cash = Q::from_u64(300);
        for rate in [Q::zero(), Q::one()] {
            let rates = BTreeMap::from([(changed.pools[0].key(), rate)]);
            let warm = assemble(&scope, &changed, &laws, &rates).unwrap();
            let cached = std::mem::replace(&mut scope.menus[0].alternatives[1], cold.clone());
            let fresh = assemble(&scope, &changed, &laws, &rates).unwrap();
            assert!(warm.problem.domain == fresh.problem.domain);
            assert!(warm.problem.portfolio_a == fresh.problem.portfolio_a);
            assert!(warm.problem.portfolio_b == fresh.problem.portfolio_b);
            assert!(warm.columns.iter().map(|c| &c.debits).eq(fresh.columns.iter().map(|c| &c.debits)));
            assert!(warm.release == fresh.release);
            scope.menus[0].alternatives[1] = cached;
        }
        let alt = &mut scope.menus[0].alternatives[1];
        alt.legs[0].quantity = book.lot.to_q();
        assert!(alt.compiled().is_none());
        assert!(alt.id() != cold.id());
        alt.legs[0] = cold.legs[0].clone();
        alt.legs[0].account = None;
        assert!(alt.compiled().is_none());
    }
}
