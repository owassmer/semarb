//! Retained structural and native compilation for one connected component.
//! Ordered book identities include clearing account, settlement and depth.
//! A route rebind detaches the book even if its displayed levels did not move.
use super::{
    layout, Alternatives, Anchors, Arc, BTreeMap, BTreeSet, BankrollState, Key, LiveBook, Menu,
    WorldDomain,
};
use crate::outcome::{reward::AnchorQuote, world::PoolAccount};
use std::sync::{Mutex, Weak};

/// Cash and minimum balances are account-local inputs to book sizing.
/// Asset marks also enter other accounts' world bounds. Keep that separate
/// identity in the same order as include_pool_marks (first quotation wins).
#[derive(Default)]
pub(super) struct Funding {
    pools: Vec<PoolAccount>,
    accounts: BTreeMap<String, BTreeMap<String, Arc<()>>>,
    marks: Arc<()>,
}

impl Funding {
    /// Update tracked funding pools and return ONLY the `(origin, account)` keys whose
    /// spendability (`available_cash > maintenance_floor`) flipped or whose pool set changed.
    /// `live_books` only depends on pool existence and spendability booleans — dollar-level
    /// headroom changes flow exclusively through `self.accounts` into downstream `Menu` sizing
    /// without invalidating venue-wide book bindings.
    pub fn update(&mut self, pools: &[PoolAccount]) -> BTreeSet<(String, String)> {
        let mut spendability_changed = BTreeSet::new();
        if self.pools == pools {
            return spendability_changed;
        }
        let mut previous: BTreeMap<_, _> = self.pools.iter().map(|p| (p.key(), p)).collect();
        let mut resized = BTreeSet::new();
        for pool in pools {
            let old = previous.remove(&pool.key());
            if old == Some(pool) {
                continue;
            }
            let account = (pool.origin.clone(), pool.account.clone());
            let spendable_now =
                pool.available_cash.compare(&pool.maintenance_floor) == exact::num::Cmp::Greater;
            let spendable_changed = match old {
                Some(prior) => {
                    let was = prior.available_cash.compare(&prior.maintenance_floor)
                        == exact::num::Cmp::Greater;
                    was != spendable_now
                }
                None => true,
            };
            if spendable_changed {
                spendability_changed.insert(account.clone());
            }
            if !old.is_some_and(|prior| {
                prior.available_cash.sub(&prior.maintenance_floor)
                    == pool.available_cash.sub(&pool.maintenance_floor)
            }) {
                resized.insert(account);
            }
        }
        for pool in previous.into_values() {
            let account = (pool.origin.clone(), pool.account.clone());
            spendability_changed.insert(account.clone());
            resized.insert(account);
        }
        if !self
            .pools
            .iter()
            .map(|p| (&p.asset, &p.numeraire_rate))
            .eq(pools.iter().map(|p| (&p.asset, &p.numeraire_rate)))
        {
            self.marks = Arc::default();
        }
        // Native plans bind orders to one origin and account. Do not pin
        // every historical wallet snapshot in plans for unrelated accounts.
        let mut accounts = BTreeMap::<String, BTreeMap<String, Arc<()>>>::new();
        for pool in pools {
            let by_name = accounts.entry(pool.origin.clone()).or_default();
            by_name.entry(pool.account.clone()).or_insert_with(|| {
                if !resized.contains(&(pool.origin.clone(), pool.account.clone())) {
                    if let Some(version) = self.account(&pool.origin, &pool.account) {
                        return version.clone();
                    }
                }
                Arc::default()
            });
        }
        self.accounts = accounts;
        self.pools = pools.to_vec();
        spendability_changed
    }

    pub fn account(&self, origin: &str, account: &str) -> Option<&Arc<()>> {
        self.accounts.get(origin)?.get(account)
    }

    pub fn marks(&self) -> Weak<()> {
        Arc::downgrade(&self.marks)
    }
}

#[derive(Default)]
pub(super) struct Slot(Mutex<Option<Arc<Compiled>>>);

// A copy-on-write book is a new set of inputs.
impl Clone for Slot {
    fn clone(&self) -> Self {
        Self::default()
    }
}

pub(super) struct Compiled {
    books: Vec<Weak<LiveBook>>,
    marks: Weak<()>,
    numeraire: Key,
    rewards: Rewards,
    pub factors: layout::Factors,
    pub domain: Arc<WorldDomain>,
    pub alternatives: Alternatives,
    pub refusals: BTreeMap<String, u64>,
}

#[derive(Default, PartialEq, Eq)]
struct Rewards {
    assets: Vec<(usize, BTreeSet<Key>)>,
    quotes: Vec<(usize, bool, Vec<AnchorQuote>)>,
}

pub(super) struct Inputs<'a> {
    slot: &'a Slot,
    markets: &'a [Arc<LiveBook>],
    members: &'a [usize],
    funding: &'a Funding,
    numeraire: &'a Key,
    rewards: Rewards,
}

impl<'a> Inputs<'a> {
    pub fn new(
        markets: &'a [Arc<LiveBook>],
        members: &'a [usize],
        bankroll: &'a BankrollState,
        funding: &'a Funding,
        anchors: &Anchors,
        unexposed: bool,
    ) -> Option<Self> {
        // Holdings and working orders also read the current ledger and
        // public listing. Rebind those scopes to the actual exposure.
        if !unexposed {
            return None;
        }
        let slot = &markets[*members.first()?].compiled_scope;
        let mut rewards = Rewards::default();
        for (position, &index) in members.iter().enumerate() {
            let book = &markets[index];
            if !book.quotes.is_empty() {
                return None;
            }
            if let Some(assets) = anchors.assets.get(&book.key) {
                rewards.assets.push((position, assets.clone()));
                if !anchors.quotes.is_empty() {
                    for buy in [true, false] {
                        let key = (book.origin.clone(), book.key.clone(), buy);
                        if let Some(quotes) = anchors.quotes.get(&key) {
                            rewards.quotes.push((position, buy, quotes.clone()));
                        }
                    }
                }
            }
        }
        Some(Self {
            slot,
            markets,
            members,
            funding,
            numeraire: &bankroll.numeraire,
            rewards,
        })
    }

    pub fn find(
        &self,
        projection: &layout::Projection<'_>,
    ) -> Result<Option<Arc<Compiled>>, String> {
        let prior = self
            .slot
            .0
            .lock()
            .map_err(|_| "scope compilation poisoned")?
            .clone();
        let Some(prior) = prior else { return Ok(None) };
        if prior.books.len() != self.members.len()
            || prior.numeraire != *self.numeraire
            || !prior.marks.ptr_eq(&Arc::downgrade(&self.funding.marks))
            || prior.rewards != self.rewards
            || !prior.books.iter().zip(self.members).all(|(book, &index)| {
                std::ptr::eq(book.as_ptr(), Arc::as_ptr(&self.markets[index]))
            })
            || !prior
                .factors
                .same(projection.factors(&prior.domain.claims)?)
        {
            return Ok(None);
        }
        Ok(Some(prior))
    }

    pub fn publish(
        self,
        menu: &Menu,
        factors: layout::Factors,
        refusals: BTreeMap<String, u64>,
    ) -> Result<(), String> {
        let compiled = Compiled {
            books: self
                .members
                .iter()
                .map(|&i| Arc::downgrade(&self.markets[i]))
                .collect(),
            marks: Arc::downgrade(&self.funding.marks),
            numeraire: self.numeraire.clone(),
            rewards: self.rewards,
            factors,
            domain: menu.domain.clone(),
            alternatives: menu.alternatives.clone(),
            refusals,
        };
        *self
            .slot
            .0
            .lock()
            .map_err(|_| "scope compilation poisoned")? = Some(Arc::new(compiled));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::num::{PosMag, Q, Sign};

    #[test]
    fn funding_update_dirties_books_only_on_spendability_or_pool_membership_change() {
        let usd = (b"currency".to_vec(), b"USD".to_vec());
        let q = |n: u64, d: u64| Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap());
        let mut funding = Funding::default();
        let mut pools = vec![
            PoolAccount {
                origin: "polymarket-us".into(),
                account: "acct".into(),
                asset: usd.clone(),
                available_cash: q(13104, 100),
                maintenance_floor: Q::zero(),
                numeraire_rate: Q::one(),
            },
            PoolAccount {
                origin: "coinbase".into(),
                account: "acct".into(),
                asset: usd,
                available_cash: q(21100, 100),
                maintenance_floor: Q::zero(),
                numeraire_rate: Q::one(),
            },
        ];
        // Initial insertion dirties both accounts.
        let initial = funding.update(&pools);
        assert_eq!(initial.len(), 2);
        let pmus_v0 = funding.account("polymarket-us", "acct").unwrap().clone();
        let cb_v0 = funding.account("coinbase", "acct").unwrap().clone();

        // 1-cent fill/reserve move on PMUS: spendability stays true -> ZERO book invalidation,
        // while PMUS's downstream `account` token updates and Coinbase's stays untouched.
        pools[0].available_cash = q(13103, 100);
        assert!(funding.update(&pools).is_empty());
        let pmus_v1 = funding.account("polymarket-us", "acct").unwrap().clone();
        assert!(!Arc::ptr_eq(&pmus_v0, &pmus_v1));
        assert!(Arc::ptr_eq(&cb_v0, funding.account("coinbase", "acct").unwrap()));

        // Coinbase numeraire_rate tick: ZERO book invalidation and ZERO account token churn.
        pools[1].numeraire_rate = q(101, 100);
        assert!(funding.update(&pools).is_empty());
        assert!(Arc::ptr_eq(&cb_v0, funding.account("coinbase", "acct").unwrap()));

        // Pool dropping to 0 flips spendable true -> false: dirties ONLY PMUS.
        pools[0].available_cash = Q::zero();
        let depleted = funding.update(&pools);
        assert_eq!(depleted.len(), 1);
        assert!(depleted.contains(&("polymarket-us".into(), "acct".into())));
    }
}
