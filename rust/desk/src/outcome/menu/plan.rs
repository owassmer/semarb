//! Reuse sizing and executable price grids across cuts. Route ids and the
//! currently cited settlement are always rebound from the issuing cut.
use super::{bind_leg, ActKind, Alternative, Anchors, Arc, BTreeMap, BookLevel, LimitMode,
            LiveBook, PortfolioInventory, Q, Side};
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
    orders: Vec<OrderShape>,
    refusals: BTreeMap<String, u64>,
}

struct OrderShape {
    kind: ActKind,
    side: Side,
    mode: LimitMode,
    closing: bool,
    limit: Q,
    quantity: Q,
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
        match self.rewards.quotes.get(&(m.origin.clone(), m.key.clone(), buy)) {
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
        let Some(plan) = plans.as_ref() else { return Ok(false) };
        if !Arc::ptr_eq(&plan.bids, &m.bids) || !Arc::ptr_eq(&plan.asks, &m.asks)
            || plan.immediate != m.immediate || plan.resting != m.resting
            || plan.admits_buy != m.admits_buy || plan.admits_sell != m.admits_sell
            || !Arc::ptr_eq(&plan.funding, self.funding)
            || plan.exposed != self.exposed || plan.holdings != self.held
            || plan.anchors[0] != self.anchors(true) || plan.anchors[1] != self.anchors(false)
        {
            return Ok(false);
        }
        let start = alternatives.len();
        for order in &plan.orders {
            let bound = bind_leg(m, order.side, order.mode, order.limit.clone(),
                                 order.quantity.clone(), order.closing, inventory);
            let Ok((leg, lot, uses)) = bound else {
                // Rebuild with the current route refusal and its exact reason.
                alternatives.truncate(start);
                return Ok(false);
            };
            alternatives.push(Alternative::orders(order.kind, vec![leg], vec![lot], uses)?);
        }
        for (reason, count) in &plan.refusals {
            *refusals.entry(reason.clone()).or_default() += count;
        }
        Ok(true)
    }

    pub fn remember(self, acts: &[Alternative], refusals: BTreeMap<String, u64>) -> Result<(), String> {
        let m = self.book;
        let orders = acts.iter().map(|act| {
            let [leg] = act.legs.as_slice() else {
                return Err("one leg per native book order");
            };
            Ok(OrderShape {
                kind: act.kind, side: leg.side, mode: leg.mode, closing: leg.closing,
                limit: leg.limit.clone(), quantity: leg.quantity.clone(),
            })
        }).collect::<Result<Vec<_>, _>>()?;
        let plan = Plan {
            bids: m.bids.clone(), asks: m.asks.clone(),
            immediate: m.immediate, resting: m.resting,
            admits_buy: m.admits_buy, admits_sell: m.admits_sell,
            funding: self.funding.clone(),
            exposed: self.exposed,
            anchors: [self.anchors(true).to_vec(), self.anchors(false).to_vec()],
            holdings: self.held,
            orders, refusals,
        };
        *m.plans.0.lock().map_err(|_| "order plan poisoned")? = Some(plan);
        Ok(())
    }
}
