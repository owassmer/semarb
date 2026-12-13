//! Assemble admissible public instructions before measuring execution. A group
//! contributes at most one alternative (itself possibly a multi-leg hedge).
//! One scenario is one draw of *all* potential executions, not independent
//! per-leg probabilities. The projected law is a hypothesis, not a license:
//! each resulting portfolio gets its own exposure panel and funding check.
use super::*;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::settlement) struct Portfolio {
    estimator_sha256: [u8; 32],
    transport: Option<transport::Transfer>,
    recovery_drift: Option<String>,
    horizon_ns: u64,
    orders: Vec<Order>,
    groups: Vec<Vec<Vec<usize>>>,
    scenarios: Vec<Scenario>,
}

impl Portfolio {
    pub(in crate::settlement) fn recovery_terms(&self) -> (u64, Option<&str>) {
        (
            self.horizon_ns,
            self.transport.as_ref().map(|t| t.opportunity_cost.as_str()),
        )
    }

    pub(in crate::settlement) fn ceilings(&self) -> Result<Option<serde_json::Value>, String> {
        self.transport
            .as_ref()
            .map(transport::Transfer::ceilings)
            .transpose()
    }

    pub(in crate::settlement) fn has_transport(&self) -> bool {
        self.transport.is_some()
    }
    fn generated(&self) -> bool {
        self.orders.is_empty()
            && self.groups.is_empty()
            && self.scenarios.is_empty()
            && (self.recovery_drift.is_none() || self.transport.is_some())
    }
    pub(in crate::settlement) fn check_generated(&self, condition: &str) -> Result<(), String> {
        if !self.generated() || self.estimator_sha256 == [0; 32] || self.horizon_ns == 0 {
            return Err("ambiguous discovery portfolio".into());
        }
        time_in_force(condition)?;
        check_transport(
            self.transport.as_ref(),
            self.horizon_ns,
            self.recovery_drift.as_deref(),
        )
    }

    /// All limits on a native sweep use the same touch and original book
    /// lineage for a given claim, route and side. The actual ordered tickets
    /// and all combinations stay in the manifest for valuation and replay.
    pub(in crate::settlement) fn sweep_evidence(
        &self,
        view: &View,
        domain: &NativeDomain,
        menu: &intake::forecast::PublicMenu,
        condition: &str,
    ) -> Result<Vec<u64>, String> {
        use std::collections::btree_map::{BTreeMap, Entry};
        self.check_generated(condition)?;
        let mut receipts = BTreeSet::new();
        let mut sides = BTreeMap::new();
        let may_rest = !self.has_transport()
            && time_in_force(condition)? == intake::order_wire::TimeInForce::GoodTillCanceled;
        for ticket in &menu.orders {
            let slot = (ticket.claim, ticket.origin.as_str(), ticket.buy);
            let (seq, touch) = match sides.entry(slot) {
                Entry::Occupied(e) => e.into_mut(),
                Entry::Vacant(e) => {
                    let order = Order::public(ticket, menu, domain, condition);
                    let (_, book) = order.quoted(view, domain)?;
                    cite_book(&mut receipts, &book, Some(ticket.book_seq))?;
                    let side = if ticket.buy { Side::Sell } else { Side::Buy };
                    let price = book.touch(side).map(|(price, _)| price);
                    e.insert((book.authority.cut, price))
                }
            };
            if *seq != ticket.book_seq || !number(&ticket.quantity)?.is_positive() {
                return Err("unbound sweep ticket".into());
            }
            let price = number(&ticket.limit)?;
            if !may_rest && !crosses(ticket.buy, &price, touch.as_ref()) {
                return Err("nonmarketable sweep ticket".into());
            }
        }
        Ok(receipts.into_iter().collect())
    }

    // A variable roster is lifted from public declarations inside derive(),
    // then sealed in the manifest. No caller can amend the level, quantity,
    // membership or term evidence on the way to the activation boundary.
    pub(in crate::settlement) fn realize_roster(
        &self,
        m: &intake::forecast::PublicMenu,
        domain: &NativeDomain,
        condition: &str,
    ) -> Result<Option<Design>, String> {
        self.check_generated(condition)?;
        if m.orders.is_empty() && m.alternatives.is_empty() {
            return Ok(None);
        }
        let orders = m
            .orders
            .iter()
            .map(|leg| Order::public(leg, m, domain, condition))
            .collect();
        let menu = Self {
            orders,
            groups: vec![m.alternatives.clone()],
            scenarios: vec![],
            transport: self.transport.clone(),
            horizon_ns: self.horizon_ns,
            estimator_sha256: self.estimator_sha256,
            recovery_drift: self.recovery_drift.clone(),
        };
        let mut design = menu.design(domain.rows.len())?;
        for (index, b) in design.baskets.iter_mut().enumerate() {
            // Cohorts track the public rule and its execution shape. Rank
            // alone cannot transfer a singleton's fills to a portfolio.
            let shape = b
                .legs
                .iter()
                .map(|l| (&l.origin, l.buy, &l.quantity, &l.condition))
                .collect::<Vec<_>>();
            let digest =
                tape::blob::sha256_bytes(&serde_json::to_vec(&shape).map_err(|e| e.to_string())?);
            b.tag = format!("rank:{index}:{}", tape::blob::digest_hex(&digest));
        }
        Ok(Some(design))
    }
    /// Discovery is public. Bind the registered roster to the exact price,
    /// quantity, side and physical book used by the interval producer. A
    /// different touch or a larger sweep is not equivalent evidence.
    pub(in crate::settlement) fn matches(
        &self,
        view: &View,
        domain: &NativeDomain,
        legs: &[crate::economic::interval::Order],
    ) -> Result<bool, String> {
        if legs.len() != self.orders.len() {
            return Ok(false);
        }
        for (i, (order, native)) in self.orders.iter().zip(legs).enumerate() {
            if order.claim != i
                || order.origin != native.origin
                || order.buy != (native.side == Side::Buy)
                || order.reduce_only
                || number(&order.quantity)? != native.quantity
            {
                return Ok(false);
            }
            let observed = order.at(view, domain)?;
            if observed.listing != native.listing
                || observed.limit != native.limit
                || observed.book_seq != Some(native.book_seq)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
    pub(in crate::settlement) fn design(&self, grades: usize) -> Result<Design, String> {
        if let Some(t) = &self.transport {
            t.check(self.horizon_ns)?;
        }
        if self.orders.is_empty() || self.groups.is_empty() || grades == 0 {
            return Err("empty portfolio universe".into());
        }
        let mut seen = BTreeSet::new();
        let mut menus = vec![Vec::new()];
        for group in &self.groups {
            if group.is_empty() {
                return Err("empty opportunity group".into());
            }
            let prior = menus.len();
            let mut alternatives = BTreeSet::new();
            let mut group_orders = BTreeSet::new();
            for bundle in group {
                if bundle.is_empty()
                    || !alternatives.insert(bundle)
                    || bundle
                        .iter()
                        .any(|i| *i >= self.orders.len() || seen.contains(i))
                    || bundle.iter().collect::<BTreeSet<_>>().len() != bundle.len()
                {
                    return Err("ambiguous or repeated portfolio instruction".into());
                }
                group_orders.extend(bundle.iter().copied());
                for j in 0..prior {
                    let mut choice = menus[j].clone();
                    choice.extend_from_slice(bundle);
                    menus.push(choice);
                }
            }
            seen.extend(group_orders);
        }
        if seen.len() != self.orders.len() {
            return Err("order outside portfolio universe".into());
        }
        for path in &self.scenarios {
            if path.fills.len() != self.orders.len()
                || path
                    .trajectory
                    .as_ref()
                    .is_some_and(|steps| steps.iter().any(|s| s.leg >= self.orders.len()))
            {
                return Err("joint scenario differs from order roster".into());
            }
        }
        let mut baskets = Vec::new();
        for choice in menus {
            let legs = choice.iter().map(|&i| self.orders[i].clone()).collect();
            let tag = serde_json::to_string(&choice).map_err(|e| e.to_string())?;
            // No declared executions means open through horizon, not a law of
            // certain nonexecution. The empty choice never needs a wire.
            let outcomes = if choice.is_empty() || self.scenarios.is_empty() {
                (0..grades)
                    .map(|settlement_row| Scenario {
                        trajectory: None,
                        fills: vec![vec![]; choice.len()],
                        settlement_row,
                        elapsed_ns: self.horizon_ns,
                        released: false,
                        successor: "observation horizon".into(),
                        weight: "1".into(),
                    })
                    .collect()
            } else {
                self.scenarios
                    .iter()
                    .map(|path| {
                        let mut s = path.clone();
                        s.fills = choice.iter().map(|&i| path.fills[i].clone()).collect();
                        if let Some(steps) = &mut s.trajectory {
                            steps.retain_mut(|step| {
                                if let Some(leg) = choice.iter().position(|i| *i == step.leg) {
                                    step.leg = leg;
                                    true
                                } else {
                                    false
                                }
                            });
                        }
                        s
                    })
                    .collect()
            };
            baskets.push(Offer {
                tag,
                legs,
                outcomes,
            });
        }
        Ok(Design {
            estimator_sha256: self.estimator_sha256,
            transport: self.transport.clone(),
            recovery_drift: self.recovery_drift.clone(),
            horizon_ns: self.horizon_ns,
            baskets,
        })
    }
}

impl Order {
    fn public(
        leg: &intake::forecast::PublicOrder,
        m: &intake::forecast::PublicMenu,
        domain: &NativeDomain,
        condition: &str,
    ) -> Self {
        Self {
            claim: leg.claim,
            delivery: m.delivery(domain, leg.claim).cloned(),
            origin: leg.origin.clone(),
            buy: leg.buy,
            limit: leg.limit.clone(),
            quantity: leg.quantity.clone(),
            condition: condition.into(),
            rest_until_ns: None,
            reduce_only: false,
        }
    }
}
