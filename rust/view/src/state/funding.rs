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

// A basis is a derived reading of one frozen ledger. Neither the caller's
// debit nor unreflected boundary reservations ever enter it. Checkpoint
// hydration starts cold and derives it from the restored keeper evidence.
#[derive(Default, Clone)]
pub(super) struct FundingIndex {
    pools: std::sync::OnceLock<BTreeMap<AccountKey, BasisCell>>,
    fills: std::sync::OnceLock<BTreeMap<(String, String), FillCell>>,
}

type FillCell = std::sync::OnceLock<Result<(), String>>;
type BasisCell = std::sync::OnceLock<Result<FundingBasis, FundingInvalid>>;

#[derive(Clone)]
pub(super) struct FundingBasis {
    pub(super) attested: Opt<Q>,
    pub(super) reserves: Vec<Opt<Q>>,
    accounts: BTreeSet<(String, String)>,
}

impl FundingBasis {
    pub(super) fn shares(&self, origin: &str, account: &str) -> bool {
        self.accounts
            .iter()
            .any(|(o, a)| o == origin && a == account)
    }
}

impl FundingIndex {
    pub(super) fn clear(&mut self) {
        self.pools.take();
        self.fills.take();
    }

    pub(super) fn observe(&mut self, event: &Event) {
        if self.pools.get().is_none() && self.fills.get().is_none() {
            return;
        }
        let (origin, account) = match event {
            Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::StreamTick { .. }
            | Event::ForecastIssued { .. } => return,
            // Invitation membership and its terms affect the prepared quote,
            // but only a participant ticket can change an existing reserve.
            Event::RfqSignal { action: RfqAction::Created | RfqAction::Deleted, .. } => return,
            Event::AccountEvidence { fact: AccountFact::Recourse { .. }, .. }
            | Event::WordStated { .. }
            | Event::ClockReading { .. }
            | Event::Maintenance { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::VenueTermDeclared(_)
            | Event::RfqSignal { .. }
            | Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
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
                if self.pools.get().is_some_and(|pools| !pools.contains_key(&key)) {
                    // A new wallet changes the component's required coverage.
                    return self.clear();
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
            for cell in pools.values_mut() {
                if cell.get().is_some_and(|result| match result {
                    Ok(basis) => basis.shares(origin, account),
                    Err(_) => true,
                }) {
                    cell.take();
                }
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

    pub(super) fn funding_basis(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
    ) -> Result<&FundingBasis, FundingInvalid> {
        let pools = self.funding_index.pools.get_or_init(|| {
            self.accounts
                .keys()
                .map(|key| (key.clone(), BasisCell::default()))
                .collect()
        });
        let key = (
            origin.to_owned(),
            account.to_owned(),
            scoped_key(asset.id()),
        );
        let cell = pools.get(&key).ok_or(FundingInvalid::ConservationRefused)?;
        cell.get_or_init(|| self.derive_basis(origin, account, asset))
            .as_ref()
            .map_err(|reason| *reason)
    }

    fn derive_basis(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
    ) -> Result<FundingBasis, FundingInvalid> {
        let Ok(component) = self.funding_component(origin, account, asset) else {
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
        let backers: BTreeSet<(&str, &str)> = self
            .accounts
            .values()
            .filter(|unit| unit.recourse.contains(&root))
            .map(|unit| (unit.origin.as_str(), unit.account.as_str()))
            .collect();
        let restated = |reporting: &AccountLedger, cut: u64| {
            let own = |unit: &AccountLedger| {
                unit.origin == origin && unit.account == account && unit.asset == *asset
            };
            let none_since =
                |unit: &AccountLedger| self.unreflected(unit, reporting, cut).is_empty();
            component.iter().all(|unit| own(unit) || none_since(unit))
                && self
                    .accounts
                    .values()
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
        let mut accounts = BTreeSet::from([(origin.to_owned(), account.to_owned())]);
        for group in self.collateral_groups() {
            if group.contains(&(origin, account)) {
                accounts.extend(group.into_iter().map(|(o, a)| (o.to_owned(), a.to_owned())));
            }
        }
        let mut basis = FundingBasis {
            attested,
            accounts,
            reserves: Vec::new(),
        };
        for r in self.open_reserves.values() {
            if r.worst_debit.is_zero() {
                continue;
            }
            if r.origin == origin && r.account == account && r.asset == *asset {
                basis.reserves.push(Opt::Some {
                    value: r.worst_debit.clone(),
                });
            } else if basis.shares(&r.origin, &r.account) {
                return Err(FundingInvalid::ReserveMissing);
            }
        }
        // Collapse only well-formed amounts. A negative row must still
        // reach the exact verifier and retain its typed rejection.
        if basis.reserves.len() > 1 {
            let amounts: Option<Vec<_>> = basis
                .reserves
                .iter()
                .map(|row| match row {
                    Opt::Some { value } if !value.is_negative() => Some(value.clone()),
                    Opt::None | Opt::Some { .. } => None,
                })
                .collect();
            if let Some(amounts) = amounts {
                basis.reserves = vec![Opt::Some {
                    value: sum_postings(&amounts),
                }];
            }
        }
        Ok(basis)
    }
}
