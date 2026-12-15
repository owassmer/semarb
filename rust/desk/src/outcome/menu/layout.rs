//! Ordered component membership depends on incidence, not prices or quantities.
//! Keep the public generation and exact relation alive by identity only. RFQs
//! without public books, holdings and current working legs supply extra nodes.
use super::{
    claim_key, directory::Markets, scoped_key, Allowed, Arc, BTreeMap, BankrollState, BoundWorking,
    Components, Key, LoweredJointRelation, Venue,
};
use std::sync::Weak;
use view::state::AccountKey;

#[derive(Default)]
pub(super) struct Cache(Option<Layout>);

#[derive(Default)]
pub(super) struct Job {
    pub books: Vec<usize>,
    pub holdings: Vec<usize>,
    pub working: Vec<usize>,
}

#[derive(PartialEq)]
struct Extra {
    numeraire: Key,
    bilateral: Vec<(AccountKey, bool, Vec<Key>)>,
    holdings: Vec<AccountKey>,
    working: Vec<(AccountKey, bool)>,
}

pub(super) struct Layout {
    public: Weak<()>,
    relation: Option<Weak<LoweredJointRelation>>,
    extra: Extra,
    pub jobs: Vec<Job>,
    pub factors: BTreeMap<Key, Vec<usize>>,
}

fn assets(venue: &Venue, numeraire: &Key) -> Vec<Key> {
    match venue {
        Venue::Delivery(_, exchange) => [
            scoped_key(exchange.base.id()),
            scoped_key(exchange.quote.id()),
        ]
        .into_iter()
        .filter(|a| a != numeraire)
        .collect(),
        Venue::Claim(_) => Vec::new(),
    }
}

impl Cache {
    pub fn bind(
        &mut self,
        markets: &Markets<'_>,
        bankroll: &BankrollState,
        working: &[BoundWorking],
        lowered: &LoweredJointRelation,
        publication: Option<&Arc<LoweredJointRelation>>,
    ) -> &Layout {
        let extra = Extra {
            numeraire: bankroll.numeraire.clone(),
            bilateral: markets[markets.public..]
                .iter()
                .map(|m| {
                    (
                        (m.origin.clone(), m.account.clone(), m.key.clone()),
                        m.settlement.is_some(),
                        assets(&m.venue, &bankroll.numeraire),
                    )
                })
                .collect(),
            holdings: bankroll
                .holdings
                .iter()
                .map(|h| {
                    (
                        h.origin.clone(),
                        h.account.clone(),
                        h.holding.listing.clone(),
                    )
                })
                .collect(),
            working: working
                .iter()
                .map(|(w, settlement)| {
                    (
                        (
                            w.leg.origin.clone(),
                            bankroll.working_orders[w.order].account.clone(),
                            w.leg.listing.clone(),
                        ),
                        settlement.is_some(),
                    )
                })
                .collect(),
        };
        let relation = publication.map(Arc::downgrade);
        let current = self.0.as_ref().is_some_and(|old| {
            old.public.ptr_eq(&markets.generation)
                && old
                    .relation
                    .as_ref()
                    .zip(relation.as_ref())
                    .is_some_and(|(a, b)| a.ptr_eq(b))
                && old.extra == extra
        });
        if !current {
            self.0 = Some(Layout::build(markets, lowered, relation, extra));
        }
        self.0.as_ref().expect("layout bound")
    }
}

impl Layout {
    fn build(
        markets: &Markets<'_>,
        lowered: &LoweredJointRelation,
        relation: Option<Weak<LoweredJointRelation>>,
        extra: Extra,
    ) -> Self {
        let mut components =
            Components::new(markets.len() + extra.holdings.len() + extra.working.len());
        let mut claims = BTreeMap::new();
        let mut by_asset = BTreeMap::new();
        let mut accounts = BTreeMap::new();
        let exposed = !extra.holdings.is_empty() || !extra.working.is_empty();
        for (i, book) in markets.iter().enumerate() {
            if exposed {
                accounts.insert(
                    (book.origin.clone(), book.account.clone(), book.key.clone()),
                    i,
                );
            }
            if book.settlement.is_some() {
                components.union(i, *claims.entry(book.key.clone()).or_insert(i));
            }
            for asset in assets(&book.venue, &extra.numeraire) {
                components.union(i, *by_asset.entry(asset).or_insert(i));
            }
        }
        let mut next = markets.len();
        let mut attach = |key: &AccountKey, claim: bool| {
            if let Some(&i) = accounts.get(key) {
                return i;
            }
            let i = next;
            next += 1;
            if claim {
                components.union(i, *claims.entry(key.2.clone()).or_insert(i));
            }
            i
        };
        let held: Vec<_> = extra.holdings.iter().map(|key| attach(key, true)).collect();
        let working: Vec<_> = extra
            .working
            .iter()
            .map(|(key, claim)| attach(key, *claim))
            .collect();

        // Only certified row relations merge worlds. Functional combinations
        // and credal dependence remain factored in the joint problem.
        let mut factors = BTreeMap::<Key, Vec<usize>>::new();
        for (index, factor) in lowered.factors.iter().enumerate() {
            let mut first = None;
            for claim in &factor.claims {
                let key = claim_key(claim);
                if matches!(factor.allowed, Allowed::Rows(_)) {
                    if let Some(&i) = claims.get(&key) {
                        components.union(i, *first.get_or_insert(i));
                    }
                }
                let indices = factors.entry(key).or_default();
                if indices.last() != Some(&index) {
                    indices.push(index);
                }
            }
        }
        let mut groups = BTreeMap::<usize, Job>::new();
        for i in 0..markets.len() {
            groups.entry(components.find(i)).or_default().books.push(i);
        }
        for (position, node) in held.into_iter().enumerate() {
            groups
                .entry(components.find(node))
                .or_default()
                .holdings
                .push(position);
        }
        for (position, node) in working.into_iter().enumerate() {
            groups
                .entry(components.find(node))
                .or_default()
                .working
                .push(position);
        }
        Self {
            public: markets.generation.clone(),
            relation,
            extra,
            jobs: groups.into_values().collect(),
            factors,
        }
    }
}
