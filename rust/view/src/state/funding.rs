//! Physical clearing dependencies. A reachable obligation can consume
//! funds, but reaching an account never grants a transfer from it.
use super::*;
use exact::conservation::{liability_closed, LiabilityEdge};

impl View {
    /// Accounts that may consume a common resource, including two
    /// dependents of a single backer. No transfer rights follow from
    /// membership. An unmarked intermediate account still joins a group.
    pub fn collateral_groups(&self) -> Vec<BTreeSet<(&str, &str)>> {
        let mut graph: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        for source in self.accounts().values() {
            let parent = (source.origin.as_str(), source.account.as_str());
            for (origin, account, _) in &source.recourse {
                let child = (origin.as_str(), account.as_str());
                graph.entry(parent).or_default().insert(child);
                graph.entry(child).or_default().insert(parent);
            }
        }
        let mut rows = Vec::new();
        while let Some((&root, _)) = graph.first_key_value() {
            let mut stack = vec![root];
            let mut group = BTreeSet::new();
            while let Some(key) = stack.pop() {
                if let Some(next) = graph.remove(&key) {
                    stack.extend(next);
                    group.insert(key);
                }
            }
            rows.push(group);
        }
        rows
    }

    /// Orders with remaining execution rights whose account has no
    /// matching reservation. The exchange can report them before the
    /// listing or its terms. That affects this clearing component only.
    pub fn orders_without_reserve<'a>(
        &'a self,
        ledger: &'a AccountLedger,
    ) -> impl Iterator<Item = &'a OrderRecord> + 'a {
        ledger.live_orders.iter().filter_map(|id| {
            let order = ledger.orders.get(id)?;
            let key = (
                ledger.origin.clone(),
                ledger.account.clone(),
                held_order_client_key(id, &order.client_order_id),
            );
            let bound = self.open_reserves.get(&key).is_some_and(|reserve| {
                reserve.asset == ledger.asset
                    && reserve.listing.as_ref() == Some(&order.listing)
                    && reserve.order_intent == Some(order.intent)
                    && self.reserve_matches_ticket(&key, order)
            });
            (!bound).then_some(order)
        })
    }

    /// Follow directed clearing links and every unit of an undivided
    /// account. A currency match alone creates no edge.
    pub fn funding_component(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
    ) -> Result<Vec<&AccountLedger>, &'static str> {
        let pools = self.accounts.values().collect::<Vec<_>>();
        let mut accounts = BTreeMap::<_, Vec<usize>>::new();
        let mut coordinates = BTreeMap::new();
        for (i, key) in self.accounts.keys().enumerate() {
            accounts.entry((&key.0, &key.1)).or_default().push(i);
            coordinates.insert(key, i);
        }
        let mut edges = Vec::new();
        // A star in both directions connects every pair of units in
        // the account, without constructing a quadratic set of edges.
        for units in accounts.values() {
            for &i in &units[1..] {
                edges.push(LiabilityEdge {
                    pool: units[0],
                    liable: i,
                });
                edges.push(LiabilityEdge {
                    pool: i,
                    liable: units[0],
                });
            }
        }
        let mut missing = vec![false; pools.len()];
        let mut adjacent = vec![Vec::new(); pools.len()];
        for (pool, ledger) in pools.iter().enumerate() {
            for target in &ledger.recourse {
                if let Some(&liable) = coordinates.get(target) {
                    edges.push(LiabilityEdge { pool, liable });
                } else {
                    missing[pool] = true;
                }
            }
        }
        for edge in &edges {
            adjacent[edge.pool].push(edge.liable);
        }
        let mut included = vec![false; pools.len()];
        let root = *coordinates
            .get(&(
                origin.to_owned(),
                account.to_owned(),
                scoped_key(asset.id()),
            ))
            .ok_or("missing funding coordinate")?;
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            if !included[i] {
                included[i] = true;
                stack.extend_from_slice(&adjacent[i]);
            }
        }
        let mut component = Vec::new();
        let mut covered = vec![false; pools.len()];
        for (i, ledger) in pools.into_iter().enumerate() {
            if !included[i] {
                continue;
            }
            component.push(ledger);
            let coverage = self.keeper_coverage(&ledger.origin, &ledger.account, &ledger.asset);
            covered[i] = !missing[i]
                && coverage.total.is_some()
                && coverage.available.is_some()
                && coverage.inventory.is_some()
                && ledger.holds_covered(&coverage)
                && ledger
                    .attested_total_cash
                    .as_ref()
                    .is_some_and(|q| !q.is_negative())
                && ledger
                    .attested_available
                    .as_ref()
                    .is_some_and(|q| !q.is_negative())
                && if i == root {
                    self.orders_without_reserve(ledger).next().is_none()
                } else {
                    ledger.live_orders.is_empty()
                }
                && conservation_admits(&self.check_pool_conservation(
                    &ledger.origin,
                    &ledger.account,
                    &ledger.asset,
                ));
        }
        if !liability_closed(&included, &covered, &edges) {
            return Err("uncovered clearing obligation");
        }
        Ok(component)
    }
}
