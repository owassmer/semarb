//! Reuse sizing and executable price grids across cuts. Route ids and the
//! currently cited settlement are always rebound from the issuing cut.
use super::{
    bind_leg, ActKind, Alternative, Anchors, Arc, BTreeMap, BookLevel, LimitMode, LiveBook,
    PortfolioInventory, Side, Q,
};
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
    basis: Arc<Basis>,
    orders: Vec<Arc<OrderShape>>,
    refusals: BTreeMap<String, u64>,
}

struct Basis {
    account: String,
    venue: Arc<crate::markout::cash::Venue>,
    lot: super::PosQ,
    settlement: Option<Arc<super::Settlement>>,
}

impl Basis {
    fn matches(&self, settlement: Option<&Arc<super::Settlement>>) -> bool {
        match (self.settlement.as_ref(), settlement) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a.origin == b.origin
                    && a.listing == b.listing
                    && a.asset == b.asset
                    && a.law == b.law
                    && a.fixing == b.fixing
                    && a.schedule == b.schedule
                    && a.quotation_multiplier == b.quotation_multiplier
            }
            _ => false,
        }
    }
}

pub(super) struct OrderShape {
    basis: Arc<Basis>,
    pub id: super::OnceLock<super::AlternativeId>,
    pub column: super::super::joint::CompiledOrder,
    kind: ActKind,
    side: Side,
    mode: LimitMode,
    closing: bool,
    limit: Q,
    quantity: Q,
}

impl OrderShape {
    // Alternative legs are also resized and rebound by contingent callers.
    // Only the original native claim may reuse its unit, postings or digest.
    pub fn matches(&self, act: &Alternative) -> bool {
        let ([leg], [lot]) = (act.legs.as_slice(), act.lots.as_slice()) else {
            return false;
        };
        let Some(settlement) = leg.settlement() else {
            return false;
        };
        self.kind == act.kind
            && leg.quote.is_none()
            && self.side == leg.side
            && self.mode == leg.mode
            && self.closing == leg.closing
            && self.limit == leg.limit
            && self.quantity == leg.quantity
            && self.basis.lot == *lot
            && leg.account.as_ref() == Some(&self.basis.account)
            && leg.origin == settlement.origin
            && leg.listing == settlement.listing
            && leg
                .venue()
                .is_some_and(|v| Arc::ptr_eq(v, &self.basis.venue))
            && self.basis.matches(Some(settlement))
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
        inventory: &PortfolioInventory,
        alternatives: &mut Vec<Alternative>,
        refusals: &mut BTreeMap<String, u64>,
    ) -> Result<bool, String> {
        let m = self.book;
        let plans = m.plans.0.lock().map_err(|_| "order plan poisoned")?;
        let Some(plan) = plans.as_ref() else {
            return Ok(false);
        };
        if !plan.basis.matches(m.settlement.as_ref())
            || !Arc::ptr_eq(&plan.bids, &m.bids)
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
        let start = alternatives.len();
        for order in &plan.orders {
            let bound = bind_leg(
                m,
                order.side,
                order.mode,
                order.limit.clone(),
                order.quantity.clone(),
                order.closing,
                inventory,
            );
            let Ok((leg, lot, uses)) = bound else {
                // Rebuild with the current route refusal and its exact reason.
                alternatives.truncate(start);
                return Ok(false);
            };
            let mut act = Alternative::orders(order.kind, vec![leg], vec![lot], uses)?;
            act.shape = Some(order.clone());
            alternatives.push(act);
        }
        for (reason, count) in &plan.refusals {
            *refusals.entry(reason.clone()).or_default() += count;
        }
        Ok(true)
    }

    pub fn remember(
        self,
        acts: &mut [Alternative],
        refusals: BTreeMap<String, u64>,
    ) -> Result<(), String> {
        let m = self.book;
        let basis = Arc::new(Basis {
            account: m.account.clone(),
            venue: m.venue.clone(),
            lot: m.lot.clone(),
            settlement: m.settlement.clone(),
        });
        let orders = acts
            .iter_mut()
            .map(|act| {
                let [leg] = act.legs.as_slice() else {
                    return Err("one leg per native book order");
                };
                let order = Arc::new(OrderShape {
                    basis: basis.clone(),
                    id: Default::default(),
                    column: Default::default(),
                    kind: act.kind,
                    side: leg.side,
                    mode: leg.mode,
                    closing: leg.closing,
                    limit: leg.limit.clone(),
                    quantity: leg.quantity.clone(),
                });
                act.shape = Some(order.clone());
                Ok(order)
            })
            .collect::<Result<Vec<_>, _>>()?;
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
            basis,
            orders,
            refusals,
        };
        *m.plans.0.lock().map_err(|_| "order plan poisoned")? = Some(plan);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
            buy_routes: Default::default(),
            sell_routes: Default::default(),
        };
        let alt = &mut scope.menus[0].alternatives[1];
        alt.legs[0] = order;
        let cold = alt.clone();
        let funding = funds.pools.clone().into();
        Inputs {
            book: &book,
            funding: &funding,
            exposed: false,
            held: Vec::new(),
            rewards: &Anchors::default(),
        }
        .remember(std::slice::from_mut(alt), BTreeMap::new())
        .unwrap();
        assert!(alt.compiled().is_some());
        assert!(alt.id() == cold.id());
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
            assert!(warm.reserved == fresh.reserved && warm.release == fresh.release);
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
