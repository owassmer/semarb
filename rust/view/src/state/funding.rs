//! Physical clearing dependencies. A reachable obligation can consume
//! funds, but reaching an account never grants a transfer from it.
use super::*;
use super::readiness::Revision;
use std::sync::{Arc, atomic::AtomicBool};
use exact::conservation::{liability_closed, LiabilityEdge};

impl AccountLedger {
    /// Same native order-id order as the keeper map, restricted to working orders.
    pub fn working_orders(&self) -> impl Iterator<Item = &OrderRecord> {
        self.live_orders.iter().map(|id| &self.orders[id])
    }
}

impl View {
    /// Positive principal still encumbered, including pending terminal reconciliation.
    pub fn reserved_debit(&self, key: &AccountKey) -> Q {
        match self.exposure().0.get(&(key.0.clone(), key.1.clone()))
            .and_then(|assets| assets.get(&key.2))
            .and_then(|amounts| amounts.get(&false))
        {
            Some(debit) => debit.clone(),
            None => Q::zero(),
        }
    }

    /// Cancellation certificates use the signed sum, including malformed
    /// negative holds that funding checks must still reject independently.
    pub(super) fn encumbrance(&self, origin: &str, account: &str, asset: &Key) -> Q {
        self.exposure().0.get(&(origin.to_owned(), account.to_owned()))
            .and_then(|wallets| wallets.get(asset))
            .into_iter().flat_map(|amounts| amounts.values())
            .fold(Q::zero(), |sum, value| sum.add(value))
    }

    fn exposure(&self) -> &Exposure {
        self.funding_index.exposure.get_or_init(|| {
            let mut totals = Exposure::default();
            for reserve in self.open_reserves.values() {
                totals.update(reserve, true);
            }
            totals
        })
    }

    /// A local witness for the interval between admission and intent commitment.
    pub fn funding_revision(&self, origin: &str, account: &str) -> Option<FundingRevision> {
        let pools = self.funding_pools();
        let graph = &pools.groups[pools.group(origin, account)?];
        pools.populated.get_or_init(|| ());
        Some(graph.revision.0.get_or_init(|| FundingRevision(Arc::new(Revision::new()))).clone())
    }

    /// Current collateral component, including the root and recourse-only
    /// coordinates. A missing root has no component and fails check_funded.
    pub fn funding_owners(&self, origin: &str, account: &str) -> impl Iterator<Item = &(String, String)> + Clone {
        let pools = self.funding_pools();
        pools.group(origin, account).into_iter().flat_map(|i| pools.groups[i].owners.iter())
    }

    /// Accounts that may consume a common resource, including two
    /// dependents of a single backer. No transfer rights follow from
    /// membership. An unmarked intermediate account still joins a group.
    pub fn collateral_groups(&self) -> Vec<BTreeSet<(&str, &str)>> {
        self.funding_pools().groups.iter()
            .filter(|graph| graph.has_recourse)
            .map(|graph| graph.owners.iter().map(|(o, a)| (o.as_str(), a.as_str())).collect())
            .collect()
    }

    fn connected_owners(&self) -> Vec<BTreeSet<(&str, &str)>> {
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

    /// The catalog can price only live tickets without matching custody.
    /// Preserve ledger and native order priority across restore and amendment.
    pub fn unreserved_orders(&self) -> impl Iterator<Item = (&AccountLedger, &OrderRecord)> {
        let index = &self.funding_index;
        let orders = index.unreserved.get_or_init(|| {
            let wallets = index.live_wallets.get_or_init(|| {
                self.accounts.iter()
                    .filter(|(_, ledger)| !ledger.live_orders.is_empty())
                    .map(|(key, _)| key.clone())
                    .collect()
            });
            let mut missing = Vec::new();
            for key in wallets {
                for order in self.orders_without_reserve(&self.accounts[key]) {
                    missing.push((key.clone(), order.order_id.clone()));
                }
            }
            missing
        });
        orders.iter().map(|(key, id)| {
            let ledger = &self.accounts[key];
            (ledger, &ledger.orders[id])
        })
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

    /// Same-origin parents naming this account through a directed recourse edge.
    pub fn clearing_parents(&self, origin: &str, account: &str) -> impl Iterator<Item = &str> {
        self.funding_pools().parents.get(&(origin.to_owned(), account.to_owned()))
            .into_iter().flatten().map(String::as_str)
    }

    /// Every asset of one owner has the same directed reachability because
    /// the liability graph connects its units in both directions. A live
    /// order can be covered only at its own root, never at a sibling wallet.
    fn clearing_component<'a>(
        &self,
        graph: &'a FundingGraph,
        root: usize,
    ) -> Result<std::borrow::Cow<'a, [usize]>, &'static str> {
        let key = &graph.keys[root];
        let Some(component) = graph.components.get(&(key.0.clone(), key.1.clone())) else {
            // Single-wallet owners have no sibling to reuse the traversal.
            let proof = self.prove_component(graph, root)?;
            return proof.for_root(root).map(|()| std::borrow::Cow::Owned(proof.wallets));
        };
        let proof = component.get_or_init(|| {
            self.funding_pools().populated.get_or_init(|| ());
            self.prove_component(graph, root)
        }).as_ref().map_err(|&reason| reason)?;
        proof.for_root(root)?;
        Ok(std::borrow::Cow::Borrowed(&proof.wallets))
    }

    pub fn funding_component(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
    ) -> Result<Vec<&AccountLedger>, &'static str> {
        let graph = self.funding_graph(origin, account)?;
        let root = graph.index(origin, account, asset)?;
        Ok(self.clearing_component(graph, root)?.iter()
            .map(|&i| &self.accounts[&graph.keys[i]]).collect())
    }

    fn prove_component(&self, graph: &FundingGraph, root: usize) -> Result<Component, &'static str> {
        let pools = graph.keys.iter().map(|key| &self.accounts[key]);
        let mut exclusive = None;
        let mut included = vec![false; pools.len()];
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            if !included[i] {
                included[i] = true;
                stack.extend_from_slice(&graph.adjacent[i]);
            }
        }
        let mut component = Vec::new();
        let mut covered = vec![false; pools.len()];
        for (i, ledger) in pools.enumerate() {
            if !included[i] {
                continue;
            }
            component.push(i);
            let orders_covered = ledger.live_orders.is_empty()
                || (exclusive.replace(i).is_none() && self.orders_without_reserve(ledger).next().is_none());
            let coverage = self.keeper_coverage(&ledger.origin, &ledger.account, &ledger.asset);
            covered[i] = !graph.missing[i]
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
                && orders_covered
                && conservation_admits(&self.check_pool_conservation(
                    &ledger.origin,
                    &ledger.account,
                    &ledger.asset,
                ));
        }
        if !liability_closed(&included, &covered, &graph.edges) {
            return Err("uncovered clearing obligation");
        }
        Ok(Component { wallets: component, exclusive })
    }
}

#[derive(Clone)]
struct Component {
    wallets: Vec<usize>,
    exclusive: Option<usize>,
}

impl Component {
    fn for_root(&self, root: usize) -> Result<(), &'static str> {
        if self.exclusive.is_some_and(|wallet| wallet != root) {
            return Err("uncovered clearing obligation");
        }
        Ok(())
    }
}

// A basis is a derived reading of one frozen ledger. Neither the caller's
// debit nor unreflected boundary reservations ever enter it. Checkpoint
// hydration starts cold and derives it from the restored keeper evidence.
#[derive(Default, Clone)]
pub(super) struct FundingIndex {
    live_wallets: std::sync::OnceLock<BTreeSet<AccountKey>>,
    unreserved: std::sync::OnceLock<Vec<(AccountKey, String)>>,
    exposure: std::sync::OnceLock<Exposure>,
    shards: std::sync::OnceLock<Shards>,
    pools: std::sync::OnceLock<FundingPools>,
    fills: std::sync::OnceLock<BTreeMap<(String, String), FillCell>>,
}

type FillCell = std::sync::OnceLock<Result<(), String>>;
type BasisCell = std::sync::OnceLock<Result<FundingBasis, FundingInvalid>>;

#[derive(Clone)]
pub(super) struct FundingBasis {
    pub(super) attested: Opt<Q>,
    pub(super) reserves: Vec<Opt<Q>>,
    accounts: std::sync::Arc<BTreeSet<Owner>>,
}

impl FundingBasis {
    pub(super) fn shares(&self, origin: &str, account: &str) -> bool {
        self.accounts
            .iter()
            .any(|(o, a)| o == origin && a == account)
    }
}

// Partition by undirected collateral dependence for invalidation only.
// The directed liability proof below still decides which units must cover
// a candidate. A backer never grants a transfer to its dependents.
#[derive(Default, Clone)]
struct FundingPools {
    owners: BTreeMap<Owner, usize>,
    parents: BTreeMap<Owner, BTreeSet<String>>,
    groups: Vec<FundingGraph>,
    // A burst of evidence between two funding reads clears the cells once.
    populated: std::sync::OnceLock<()>,
}

/// Not serializable. A restarted ledger must derive its own funding proof.
#[derive(Clone)]
pub struct FundingRevision(Arc<Revision>);

impl FundingRevision {
    pub fn current(&self) -> bool {
        self.0.current()
    }

    /// Signal when this clearing group's funding evidence is withdrawn.
    pub fn on_invalidate(&self, dirty: &Arc<AtomicBool>) {
        self.0.on_invalidate(dirty);
    }

    /// Weak, enqueue-only subscription. A stale proof signals immediately.
    pub fn notify(&self, listener: &std::sync::Arc<dyn Fn() + Send + Sync>) {
        self.0.notify(listener);
    }
}

#[derive(Default)]
struct RevisionOwner(std::sync::OnceLock<FundingRevision>);

impl Clone for RevisionOwner {
    fn clone(&self) -> Self {
        // A snapshot has an independent future, even at the same receipt.
        Self::default()
    }
}

impl Drop for RevisionOwner {
    fn drop(&mut self) {
        if let Some(revision) = self.0.get() {
            revision.0.invalidate();
        }
    }
}

#[derive(Default, Clone)]
struct FundingGraph {
    revision: RevisionOwner,
    has_recourse: bool,
    owners: std::sync::Arc<BTreeSet<Owner>>,
    keys: Vec<AccountKey>,
    edges: Vec<LiabilityEdge>,
    adjacent: Vec<Vec<usize>>,
    missing: Vec<bool>,
    cells: Vec<BasisCell>,
    components: BTreeMap<Owner, std::sync::OnceLock<Result<Component, &'static str>>>,
}

impl FundingPools {
    fn compile(view: &View) -> Self {
        let mut result = Self::default();
        for group in view.connected_owners() {
            let mut graph = FundingGraph { has_recourse: true, ..FundingGraph::default() };
            for (venue, account) in group {
                let owner = (venue.to_owned(), account.to_owned());
                result.owners.insert(owner.clone(), result.groups.len());
                std::sync::Arc::make_mut(&mut graph.owners).insert(owner);
            }
            result.groups.push(graph);
        }
        for (key, ledger) in &view.accounts {
            for (origin, account, _) in &ledger.recourse {
                if *origin == ledger.origin {
                    result.parents.entry((origin.clone(), account.clone()))
                        .or_default().insert(ledger.account.clone());
                }
            }
            let owner = (key.0.clone(), key.1.clone());
            let index = result.owners.entry(owner.clone()).or_insert_with(|| {
                let id = result.groups.len();
                result.groups.push(FundingGraph {
                    owners: BTreeSet::from([owner]).into(),
                    ..FundingGraph::default()
                });
                id
            });
            result.groups[*index].keys.push(key.clone());
        }
        for graph in &mut result.groups {
            graph.compile(view);
        }
        result
    }

    fn group(&self, origin: &str, account: &str) -> Option<usize> {
        self.owners.get(&(origin.to_owned(), account.to_owned())).copied()
    }
}

impl FundingGraph {
    fn index(&self, origin: &str, account: &str, asset: &Asset) -> Result<usize, &'static str> {
        let key = (origin.to_owned(), account.to_owned(), scoped_key(asset.id()));
        self.keys.binary_search(&key).map_err(|_| "missing funding coordinate")
    }

    fn invalidate(&mut self) {
        self.revision = RevisionOwner::default();
        for proof in self.components.values_mut() {
            proof.take();
        }
        for cell in &mut self.cells {
            cell.take();
        }
    }

    fn compile(&mut self, view: &View) {
        let mut accounts = BTreeMap::<_, Vec<usize>>::new();
        let mut coordinates = BTreeMap::new();
        for (i, key) in self.keys.iter().enumerate() {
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
        let mut missing = vec![false; self.keys.len()];
        let mut adjacent = vec![Vec::new(); self.keys.len()];
        for (pool, key) in self.keys.iter().enumerate() {
            let ledger = &view.accounts[key];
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
        self.edges = edges;
        self.adjacent = adjacent;
        self.missing = missing;
        self.cells.resize_with(self.keys.len(), BasisCell::default);
        for ((origin, account), units) in accounts {
            if units.len() > 1 {
                self.components.insert((origin.clone(), account.clone()), Default::default());
            }
        }
    }
}

impl FundingIndex {
    pub(super) fn order_coverage_changed(&mut self) {
        self.unreserved.take();
    }

    pub(super) fn live_orders_changed(&mut self, ledger: &AccountLedger) {
        self.order_coverage_changed();
        if let Some(wallets) = self.live_wallets.get_mut() {
            let key = (ledger.origin.clone(), ledger.account.clone(), scoped_key(ledger.asset.id()));
            if ledger.live_orders.is_empty() {
                wallets.remove(&key);
            } else {
                wallets.insert(key);
            }
        }
    }

    pub(super) fn clear(&mut self) {
        if let Some(pools) = self.pools.get_mut().filter(|pools| pools.populated.get().is_some()) {
            pools.populated.take();
            for graph in &mut pools.groups {
                graph.invalidate();
            }
        }
        self.fills.take();
    }

    pub(super) fn listing_changed(&mut self, code: &[u8]) {
        if self.shards.get().is_some_and(|index| index.dependencies.contains_key(code)) {
            self.shards.take();
            self.clear();
        }
    }

    pub(super) fn observe(&mut self, event: &Event) {
        if let Event::ListingDeclared { listing, .. } | Event::AgreementTerms { agreement: listing, .. } = event {
            self.listing_changed(listing.id().code());
        }
        if self.pools.get().is_none() && self.fills.get().is_none() {
            return;
        }
        let (origin, account) = match event {
            Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::StreamTick { .. }
            | Event::ForecastIssued { .. }
            // settle_cash_law fences precisely the declaration's readers
            // (including native-code aliases) and their clearing groups.
            | Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. } => return,
            // Only a bound participant ticket can change an existing reserve.
            // The ticket fold withdraws its owner's proof before changing it.
            Event::RfqSignal { .. } => return,
            Event::AccountEvidence { fact: AccountFact::Recourse { .. }, .. } => {
                self.pools.take();
                self.fills.take();
                return;
            }
            Event::WordStated { .. }
            | Event::ClockReading { .. }
            | Event::Maintenance { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::VenueTermDeclared(_)
            | Event::LifecycleSignal { .. }
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::OfficialRelease { .. } => return self.clear(),
            Event::AccountEvidence { origin, account, asset, .. }
            | Event::BalanceAttested { origin, account, asset, .. }
            | Event::CashPosting { origin, account, asset, .. }
            | Event::OrderState { origin, account, asset, .. }
            | Event::Fill { origin, account, asset, .. } => {
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                if self.pools.get().is_some_and(|pools| {
                    pools.group(origin, account).is_none_or(|i| pools.groups[i].keys.binary_search(&key).is_err())
                }) {
                    // A new wallet changes the component's required coverage.
                    self.pools.take();
                    self.fills.take();
                    return;
                }
                (origin, account)
            }
            Event::AccountSourceServed { origin, account, .. }
            | Event::OrderSubmitted { origin, account, .. }
            | Event::OrderDispatched {
                origin, account, ..
            }
            | Event::PositionEvidence {
                origin, account, ..
            }
            | Event::PositionAttested {
                origin, account, ..
            } => (origin, account),
        };
        self.account_changed(origin, account);
    }

    pub(super) fn account_changed(&mut self, origin: &str, account: &str) {
        if let Some(fills) = self.fills.get_mut() {
            fills.entry((origin.to_owned(), account.to_owned())).or_default().take();
        }
        if let Some(pools) = self.pools.get_mut() {
            if let Some(index) = pools.group(origin, account) {
                pools.groups[index].invalidate();
            }
        }
    }
}

impl View {
    /// All wallets in an account share the same native order namespace.
    /// Reuse its admission verdict only while the custody evidence is identical.
    pub fn check_account_fills(&self, origin: &str, account: &str) -> Result<(), String> {
        let accounts = self.funding_index.fills.get_or_init(|| {
            self.accounts.keys()
                .map(|(venue, owner, _)| ((venue.clone(), owner.clone()), FillCell::default()))
                .collect()
        });
        let check = || self.verify_account_fills(origin, account);
        match accounts.get(&(origin.to_owned(), account.to_owned())) {
            Some(cell) => cell.get_or_init(check).clone(),
            None => check(),
        }
    }

    fn funding_pools(&self) -> &FundingPools {
        self.funding_index.pools.get_or_init(|| FundingPools::compile(self))
    }

    fn funding_graph(&self, origin: &str, account: &str) -> Result<&FundingGraph, &'static str> {
        let pools = self.funding_pools();
        let index = pools.group(origin, account).ok_or("missing funding coordinate")?;
        Ok(&pools.groups[index])
    }

    #[cfg(test)]
    pub(super) fn has_basis(&self, key: &AccountKey) -> bool {
        self.funding_index.pools.get().is_some_and(|pools| {
            let Some(group) = pools.group(&key.0, &key.1) else { return false };
            let graph = &pools.groups[group];
            matches!(graph.keys.binary_search(key), Ok(index) if graph.cells[index].get().is_some())
        })
    }

    pub(super) fn funding_basis(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
    ) -> Result<&FundingBasis, FundingInvalid> {
        let graph = self.funding_graph(origin, account).map_err(|_| FundingInvalid::ConservationRefused)?;
        let index = graph.index(origin, account, asset).map_err(|_| FundingInvalid::ConservationRefused)?;
        graph.cells[index].get_or_init(|| {
            self.funding_pools().populated.get_or_init(|| ());
            self.derive_basis(origin, account, asset, graph, index)
        })
            .as_ref()
            .map_err(|reason| *reason)
    }

    fn derive_basis(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        graph: &FundingGraph,
        index: usize,
    ) -> Result<FundingBasis, FundingInvalid> {
        let Ok(component) = self.clearing_component(graph, index) else {
            return Err(FundingInvalid::ConservationRefused);
        };
        let coverage = self.keeper_coverage(origin, account, asset);
        // A unit's available figure can count cash other units hold: the units it is liable to
        // (its component), and the units liable for it with the rest of their accounts (a futures
        // account's buying power counts the spot cash that backs it). Every
        // posting in those units must be placed within the statement. An
        // open order on a backer may encumber the same cash.
        let root = (
            origin.to_owned(),
            account.to_owned(),
            scoped_key(asset.id()),
        );
        let units = || graph.keys.iter().map(|key| &self.accounts[key]);
        let backers: BTreeSet<(&str, &str)> = units()
            .filter(|unit| unit.recourse.contains(&root))
            .map(|unit| (unit.origin.as_str(), unit.account.as_str()))
            .collect();
        let restated = |reporting: &AccountLedger, cut: u64| {
            let own = |unit: &AccountLedger| {
                unit.origin == origin && unit.account == account && unit.asset == *asset
            };
            let none_since =
                |unit: &AccountLedger| self.unreflected(unit, reporting, cut).is_empty();
            component.iter().all(|&i| {
                let unit = &self.accounts[&graph.keys[i]];
                own(unit) || none_since(unit)
            })
                && units()
                    .filter(|unit| backers.contains(&(unit.origin.as_str(), unit.account.as_str())))
                    .all(|unit| {
                        none_since(unit) && unit.live_orders.is_empty()
                    })
        };
        // The balance an order is funded from: the latest available figure, less every debit
        // its statement cannot reflect, or the figure itself, whichever is lower.
        let attested = match self.account(origin, account, asset) {
            Some(ledger) if ledger.holds_covered(&coverage) => match coverage
                .available
                .filter(|cut| restated(ledger, *cut))
                .and_then(|cut| ledger.available_at(cut).map(|held| (cut, held)))
            {
                Some((cut, held)) => {
                    let latest = match &ledger.attested_available {
                        Some(avail) => Opt::Some {
                            value: avail.clone(),
                        },
                        None => Opt::None,
                    };
                    established_or_lower(
                        &less_debits(
                            &Opt::Some {
                                value: held.clone(),
                            },
                            &self.unreflected(ledger, ledger, cut),
                        ),
                        &latest,
                    )
                }
                None => Opt::None,
            },
            Some(_) | None => Opt::None,
        };
        let mut basis = FundingBasis {
            attested,
            accounts: graph.owners.clone(),
            reserves: Vec::new(),
        };
        let exposure = self.exposure();
        for owner in basis.accounts.iter() {
            let Some(wallets) = exposure.0.get(owner) else { continue };
            for (unit, amounts) in wallets {
                if owner.0 != origin || owner.1 != account || *unit != root.2 {
                    return Err(FundingInvalid::ReserveMissing);
                }
                basis.reserves.extend(amounts.values().cloned().map(|value| Opt::Some { value }));
            }
        }
        Ok(basis)
    }
}

// Keep negative debits separate so a positive hold cannot mask the exact
// verifier's ReserveNegative verdict. Empty coordinates carry no constraint.
type Owner = (String, String);
type Wallets = BTreeMap<Key, BTreeMap<bool, Q>>;

#[derive(Default, Clone)]
struct Exposure(BTreeMap<Owner, Wallets>);

fn adjust<K: Ord>(totals: &mut BTreeMap<K, Q>, key: K, value: &Q, adding: bool) {
    use std::collections::btree_map::Entry;
    if value.is_zero() {
        return;
    }
    match totals.entry(key) {
        Entry::Vacant(row) => {
            assert!(adding, "removing an unindexed reserve");
            row.insert(value.clone());
        }
        Entry::Occupied(mut row) => {
            let next = if adding { row.get().add(value) } else { row.get().sub(value) };
            if next.is_zero() {
                row.remove();
            } else {
                row.insert(next);
            }
        }
    }
}

impl Exposure {
    fn update(&mut self, reserve: &Reserve, adding: bool) {
        let owner = (reserve.origin.clone(), reserve.account.clone());
        let wallets = self.0.entry(owner.clone()).or_default();
        let asset = scoped_key(reserve.asset.id());
        let amounts = wallets.entry(asset.clone()).or_default();
        adjust(amounts, reserve.worst_debit.is_negative(), &reserve.worst_debit, adding);
        if amounts.is_empty() {
            wallets.remove(&asset);
        }
        if wallets.is_empty() {
            self.0.remove(&owner);
        }
    }
}

// A missing listing or shard charges every shard. Exact encoding preserves
// the same rational equality as the venue's exchange_index parameter.
#[derive(Clone, Default)]
struct Shards {
    totals: BTreeMap<(Owner, Option<Vec<u8>>), Q>,
    dependencies: BTreeMap<Vec<u8>, usize>,
}

impl Shards {
    fn update(&mut self, reserve: &Reserve, shard: Option<Vec<u8>>, codes: Vec<Vec<u8>>, adding: bool) {
        for code in codes {
            if adding {
                *self.dependencies.entry(code).or_default() += 1;
            } else {
                let count = self.dependencies.get_mut(&code).expect("indexed shard dependency");
                *count -= 1;
                if *count == 0 {
                    self.dependencies.remove(&code);
                }
            }
        }
        let owner = (reserve.origin.clone(), reserve.account.clone());
        adjust(&mut self.totals, (owner, shard), &reserve.worst_debit, adding);
    }
}

fn shard_key(value: &Q) -> Vec<u8> {
    use crate::encoding::Encoded;
    let mut bytes = Vec::new();
    value.encode(&mut bytes);
    bytes
}

impl View {
    fn reserve_shard(&self, reserve: &Reserve) -> (Option<Vec<u8>>, Vec<Vec<u8>>) {
        let Some(listing) = &reserve.listing else { return (None, Vec::new()) };
        let code = listing.id().code();
        let Ok(name) = std::str::from_utf8(code) else { return (None, Vec::new()) };
        let resolved = self.resolved_listing_by_code(&reserve.origin, name);
        let Some(raw) = resolved else { return (None, vec![code.to_vec()]) };
        let codes = self.agreement_lineage_keys(&raw.agreement).into_iter().map(|key| key.1).collect();
        let shard = raw.scalar(b"exchange_index").map(shard_key);
        (shard, codes)
    }

    pub(super) fn shard_held(&self, origin: &str, account: &str, shard: &Q) -> Q {
        let totals = self.funding_index.shards.get_or_init(|| {
            let mut rows = Shards::default();
            for reserve in self.open_reserves.values().filter(|r| r.worst_debit.is_positive()) {
                let (shard, codes) = self.reserve_shard(reserve);
                rows.update(reserve, shard, codes, true);
            }
            rows
        });
        let owner = (origin.to_owned(), account.to_owned());
        let known = totals.totals.get(&(owner.clone(), Some(shard_key(shard))));
        let unknown = totals.totals.get(&(owner, None));
        known.into_iter().chain(unknown).fold(Q::zero(), |sum, debit| sum.add(debit))
    }

    fn update_exposure(&mut self, reserve: &Reserve, adding: bool) {
        self.funding_index.account_changed(&reserve.origin, &reserve.account);
        self.funding_index.order_coverage_changed();
        if let Some(listing) = &reserve.listing {
            if adding {
                self.adoption.add(&self.pinned, &reserve.origin, listing);
            } else {
                self.adoption.remove(&reserve.origin, listing);
            }
        }
        if let Some(totals) = self.funding_index.exposure.get_mut() {
            totals.update(reserve, adding);
        }
        if reserve.worst_debit.is_positive() && self.funding_index.shards.get().is_some() {
            let (shard, codes) = self.reserve_shard(reserve);
            let totals = self.funding_index.shards.get_mut().expect("initialized shard totals");
            totals.update(reserve, shard, codes, adding);
        }
    }

    pub(super) fn put_reserve(&mut self, key: ReserveKey, reserve: Reserve) {
        let missing = self.missing_reservation(&key, &reserve);
        if missing {
            self.bindings.depth_gap(&key, true);
        }
        if let Some(id) = &reserve.listing {
            self.bindings.book_changed(&key.0, id);
        }
        self.update_exposure(&reserve, true);
        if let Some(old) = self.open_reserves.insert(key.clone(), reserve) {
            if let Some(id) = &old.listing {
                self.bindings.book_changed(&key.0, id);
            }
            self.update_exposure(&old, false);
        } else {
            self.recoveries.close_changed(&key, true);
        }
        self.refresh_reservation(&key);
        if !missing {
            self.bindings.depth_gap(&key, false);
        }
    }

    pub(super) fn remove_reserve(&mut self, key: &ReserveKey) -> Option<Reserve> {
        self.reserve_notices.changed(key);
        let removed = self.open_reserves.remove(key)?;
        if let Some(id) = &removed.listing {
            self.bindings.book_changed(&key.0, id);
        }
        self.update_exposure(&removed, false);
        self.recoveries.close_changed(key, self.committed_filled_loss.contains_key(key));
        self.refresh_reservation(key);
        if !self.liquidity_reservations.contains_key(key) {
            self.bindings.depth_gap(key, false);
        }
        Some(removed)
    }
}
