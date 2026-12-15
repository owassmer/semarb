//! Retained structural and native compilation for one connected component.
//! Ordered book identities include clearing account, settlement and depth.
//! A route rebind detaches the book even if its displayed levels did not move.
use super::{
    scope_factors, Alternatives, Anchors, Arc, BTreeMap, BTreeSet, BankrollState, Key, LiveBook,
    LoweredJointRelation, Menu, ScopeFactor, WorldDomain,
};
use crate::outcome::{reward::AnchorQuote, world::PoolAccount};
use std::sync::{Mutex, Weak};

/// Cash and minimum balances are account-local inputs to book sizing.
/// Asset marks also enter other accounts' world bounds. Keep that separate
/// identity in the same order as include_pool_marks (first quotation wins).
#[derive(Default)]
pub(super) struct Funding {
    pub pools: Arc<[PoolAccount]>,
    marks: Arc<()>,
}

impl Funding {
    pub fn update(&mut self, pools: &[PoolAccount]) -> BTreeSet<(String, String)> {
        let mut affected = BTreeSet::new();
        if self.pools.as_ref() == pools {
            return affected;
        }
        let mut previous: BTreeMap<_, _> = self.pools.iter().map(|p| (p.key(), p)).collect();
        for pool in pools {
            if previous.remove(&pool.key()) != Some(pool) {
                affected.insert((pool.origin.clone(), pool.account.clone()));
            }
        }
        for pool in previous.into_values() {
            affected.insert((pool.origin.clone(), pool.account.clone()));
        }
        if !self
            .pools
            .iter()
            .map(|p| (&p.asset, &p.numeraire_rate))
            .eq(pools.iter().map(|p| (&p.asset, &p.numeraire_rate)))
        {
            self.marks = Arc::default();
        }
        self.pools = pools.into();
        affected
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
    factors: Vec<ScopeFactor>,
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
            }
            if !anchors.quotes.is_empty() {
                for buy in [true, false] {
                    let key = (book.origin.clone(), book.key.clone(), buy);
                    if let Some(quotes) = anchors.quotes.get(&key) {
                        rewards.quotes.push((position, buy, quotes.clone()));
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
        lowered: &LoweredJointRelation,
        factors: &BTreeMap<Key, Vec<usize>>,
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
            || prior.factors != scope_factors(lowered, factors, &prior.domain.claims)?
        {
            return Ok(None);
        }
        Ok(Some(prior))
    }

    pub fn publish(
        self,
        menu: &Menu,
        factors: Vec<ScopeFactor>,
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
