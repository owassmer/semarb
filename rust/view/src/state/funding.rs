//! Physical clearing dependencies. A reachable obligation can consume
//! funds, but reaching an account never grants a transfer from it.
use super::*;
use exact::conservation::{liability_closed, LiabilityEdge};

pub(super) type Receipt = (u64, u64, [u8; 32]);

impl View {
    pub fn record_decision_funding(&mut self, seq: u64, cut: u64, digest: Result<[u8; 32], String>) {
        self.decision_funding = Some(digest.map(|hash| (seq, cut, hash)));
    }

    pub fn decision_funding(&self) -> Result<Receipt, &str> {
        self.decision_funding.as_ref().ok_or("missing decision receipt")?
            .as_ref().copied().map_err(String::as_str)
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
                && coverage.hold == ledger.hold_cut
                && ledger
                    .attested_total_cash
                    .as_ref()
                    .is_some_and(|q| !q.is_negative())
                && ledger
                    .attested_available
                    .as_ref()
                    .is_some_and(|q| !q.is_negative())
                && (i == root || ledger.orders.values().all(|o| o.terminal))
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
