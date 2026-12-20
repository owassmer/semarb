//! Ordered component membership depends on incidence, not prices or quantities.
//! Keep the public generation and exact relation alive by identity only. RFQs
//! without public books, holdings and current working legs supply extra nodes.
use super::{
    claim_key, directory::Markets, scoped_key, Allowed, Arc, BTreeMap, BankrollState, BoundWorking,
    Components, Key, LoweredJointRelation, Venue,
};
use std::sync::{OnceLock, Weak};
use view::state::AccountKey;

#[derive(Default)]
pub(super) struct Cache(Option<Layout>);

#[derive(Default)]
pub(super) struct Job {
    pub books: Vec<usize>,
    pub holdings: Vec<usize>,
    pub working: Vec<usize>,
    projection: OnceLock<Result<Factors, String>>,
}

// The layout fixes the ordered claim keys and the governing relation.
// Repricing a book may replace the grid or the order ladder, but cannot
// change how the relation projects onto these coordinates.
#[derive(Clone, Default)]
pub(super) struct Factors(Option<Arc<[super::ScopeFactor]>>);

impl Factors {
    pub fn rows(&self) -> &[super::ScopeFactor] {
        match &self.0 {
            Some(rows) => rows,
            None => &[],
        }
    }

    pub fn same(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right) || left == right,
            (None, None) => true,
            _ => false,
        }
    }
}

/// Every occurrence matters, including repeated inputs of a program.
pub(super) type Incidence = BTreeMap<Key, Vec<(usize, usize)>>;

pub(super) struct Projection<'a> {
    pub job: &'a Job,
    pub lowered: &'a LoweredJointRelation,
    pub by_claim: &'a Incidence,
}

impl<'a> Projection<'a> {
    pub fn factors(&self, claims: &[super::ClaimEntry]) -> Result<&'a Factors, String> {
        self.job
            .projection
            .get_or_init(|| {
                let rows = super::scope_factors(self.lowered, self.by_claim, claims)?;
                Ok(Factors((!rows.is_empty()).then(|| rows.into())))
            })
            .as_ref()
            .map_err(Clone::clone)
    }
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
    pub book_to_job: Vec<usize>,
    pub exposed_jobs: Vec<usize>,
    pub factors: Arc<Incidence>,
}

pub(super) fn delivery_assets(venue: &Venue) -> Option<[&exact::name::Scoped; 2]> {
    match venue {
        Venue::Delivery(_, exchange) => Some([exchange.base.id(), exchange.quote.id()]),
        Venue::Claim(_) => None,
    }
}

fn assets(venue: &Venue, numeraire: &Key) -> Vec<Key> {
    delivery_assets(venue)
        .into_iter()
        .flatten()
        .map(scoped_key)
        .filter(|a| a != numeraire)
        .collect()
}

impl Cache {
    pub fn bind(
        &mut self,
        markets: &Markets<'_>,
        bankroll: &BankrollState,
        working: &[BoundWorking],
        lowered: &LoweredJointRelation,
        publication: Option<&Arc<LoweredJointRelation>>,
    ) -> (&Layout, bool) {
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
        let previous = self.0.as_ref().filter(|old| match (&old.relation, &relation) {
            (None, None) => true,
            (Some(a), Some(b)) => a.ptr_eq(b),
            (Some(_), None) | (None, Some(_)) => false,
        });
        let rebuilt = !previous.is_some_and(|old| old.public.ptr_eq(&markets.generation) && old.extra == extra);
        if rebuilt {
            // Membership and custody can move between semantic publications.
            // They change which occurrences join, never the occurrences themselves.
            let factors = previous.map(|old| Arc::clone(&old.factors));
            self.0 = Some(Layout::build(markets, lowered, relation, extra, factors));
        }
        (self.0.as_ref().expect("layout bound"), rebuilt)
    }
}

impl Layout {
    fn build(
        markets: &Markets<'_>,
        lowered: &LoweredJointRelation,
        relation: Option<Weak<LoweredJointRelation>>,
        extra: Extra,
        prior: Option<Arc<Incidence>>,
    ) -> Self {
        let total_nodes = markets.len() + extra.holdings.len() + extra.working.len();
        let mut components = Components::new(total_nodes);
        let factors = if let Some(factors) = prior {
            factors
        } else {
            let mut factors = Incidence::new();
            for (index, factor) in lowered.factors.iter().enumerate() {
                for (position, claim) in factor.claims.iter().enumerate() {
                    factors.entry(claim_key(claim)).or_default().push((index, position));
                }
            }
            Arc::new(factors)
        };
        let (held, working) = {
            let mut claims: std::collections::HashMap<&Key, usize> =
                std::collections::HashMap::with_capacity(markets.len());
            let mut by_asset: std::collections::HashMap<Key, usize> =
                std::collections::HashMap::new();
            let mut exposed_keys: std::collections::HashSet<(&str, &str, &Key)> =
                std::collections::HashSet::with_capacity(
                    extra.holdings.len() + extra.working.len(),
                );
            for key in &extra.holdings {
                exposed_keys.insert((key.0.as_str(), key.1.as_str(), &key.2));
            }
            for (key, _) in &extra.working {
                exposed_keys.insert((key.0.as_str(), key.1.as_str(), &key.2));
            }
            let mut accounts: std::collections::HashMap<(&str, &str, &Key), usize> =
                std::collections::HashMap::with_capacity(exposed_keys.len());
            let exposed = !exposed_keys.is_empty();
            for (i, book) in markets.iter().enumerate() {
                if exposed {
                    let ak = (book.origin.as_str(), book.account.as_str(), &book.key);
                    if exposed_keys.contains(&ak) {
                        accounts.insert(ak, i);
                    }
                }
                if book.settlement.is_some() {
                    components.union(i, *claims.entry(&book.key).or_insert(i));
                }
                for asset in assets(&book.venue, &extra.numeraire) {
                    components.union(i, *by_asset.entry(asset).or_insert(i));
                }
            }
            let mut next = markets.len();
            let mut held = Vec::with_capacity(extra.holdings.len());
            for key in &extra.holdings {
                let node = match accounts.get(&(key.0.as_str(), key.1.as_str(), &key.2)) {
                    Some(&i) => i,
                    None => {
                        let i = next;
                        next += 1;
                        components.union(i, *claims.entry(&key.2).or_insert(i));
                        i
                    }
                };
                held.push(node);
            }
            let mut working = Vec::with_capacity(extra.working.len());
            for (key, claim) in &extra.working {
                let node = match accounts.get(&(key.0.as_str(), key.1.as_str(), &key.2)) {
                    Some(&i) => i,
                    None => {
                        let i = next;
                        next += 1;
                        if *claim {
                            components.union(i, *claims.entry(&key.2).or_insert(i));
                        }
                        i
                    }
                };
                working.push(node);
            }

            // Union always takes the least native coordinate as root, so
            // connected components are invariant to visit order.
            if !factors.is_empty() {
                let mut first = std::collections::HashMap::new();
                for (&key, &node) in &claims {
                    for &(index, _) in factors.get(key).into_iter().flatten() {
                        if matches!(lowered.factors[index].allowed, Allowed::Rows(_)) {
                            components.union(node, *first.entry(index).or_insert(node));
                        }
                    }
                }
            }
            (held, working)
        };
        let mut root_to_job = vec![usize::MAX; total_nodes];
        let mut jobs: Vec<Job> = Vec::with_capacity(markets.len());
        let mut job_slot = |root: usize, jobs: &mut Vec<Job>| -> usize {
            let slot = root_to_job[root];
            if slot != usize::MAX {
                slot
            } else {
                let idx = jobs.len();
                root_to_job[root] = idx;
                jobs.push(Job::default());
                idx
            }
        };
        let mut book_to_job = Vec::with_capacity(markets.len());
        for i in 0..markets.len() {
            let slot = job_slot(components.find(i), &mut jobs);
            jobs[slot].books.push(i);
            book_to_job.push(slot);
        }
        for (position, node) in held.into_iter().enumerate() {
            let slot = job_slot(components.find(node), &mut jobs);
            jobs[slot].holdings.push(position);
        }
        for (position, node) in working.into_iter().enumerate() {
            let slot = job_slot(components.find(node), &mut jobs);
            jobs[slot].working.push(position);
        }
        let mut exposed_jobs = Vec::new();
        for (j, job) in jobs.iter().enumerate() {
            if !job.holdings.is_empty() || !job.working.is_empty() {
                exposed_jobs.push(j);
            }
        }
        Self {
            public: markets.generation.clone(),
            relation,
            extra,
            jobs,
            book_to_job,
            exposed_jobs,
            factors,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{
        menu::{ClaimKey, NormativeOutcome},
        tests::decision::one_take,
    };
    use reading::semantic::egraph::JointFactor;

    #[test]
    fn projected_rows_follow_the_relation_and_ordered_claims() {
        let (scoped, mut bankroll, leg) = one_take(10);
        let claims = &scoped.menus[0].domain.claims;
        let key = ClaimKey {
            registry: String::from_utf8(leg.listing.0.clone()).unwrap(),
            code: String::from_utf8(leg.listing.1.clone()).unwrap(),
        };
        let mut lowered = LoweredJointRelation::default();
        lowered.factors.push(JointFactor {
            claims: vec![key.clone(), key],
            allowed: Allowed::Rows(vec![
                vec![NormativeOutcome::Void, NormativeOutcome::Void],
                vec![NormativeOutcome::Review, NormativeOutcome::Undefined],
                vec![NormativeOutcome::Undefined, NormativeOutcome::Review],
            ]),
            observation: None,
            authorities: Vec::new(),
            declared_by: None,
        });
        let publication = Arc::new(lowered.clone());
        let mut directory = super::super::directory::Directory::default();
        let (markets, _) = directory.materialize();
        let mut cache = Cache::default();
        let incidence = cache.bind(&markets, &bankroll, &[], &publication, Some(&publication))
            .0.factors.clone();
        assert_eq!(incidence[&leg.listing], [(0, 0), (0, 1)]);
        bankroll.holdings.push(crate::outcome::world::HeldClaim {
            origin: leg.origin.clone(),
            account: bankroll.pools[0].account.clone(),
            holding: crate::outcome::Holding {
                listing: leg.listing.clone(),
                side: leg.side,
                quantity: leg.quantity.clone(),
            },
            principal_basis: leg.limit.mul(&leg.quantity),
            venue: claims[0].venue.clone(),
            settlement: claims[0].settlement.clone(),
        });
        let (held_layout, _) = cache.bind(&markets, &bankroll, &[], &publication, Some(&publication));
        assert!(Arc::ptr_eq(&incidence, &held_layout.factors));
        assert_eq!(held_layout.jobs[0].holdings, [0]);
        let withdrawn = Arc::new(LoweredJointRelation::default());
        let (empty, _) = cache.bind(&markets, &bankroll, &[], &withdrawn, Some(&withdrawn));
        assert!(empty.factors.is_empty());
        let by_claim = incidence;
        let job = Job::default();
        let first = Projection {
            job: &job,
            lowered: &lowered,
            by_claim: &by_claim,
        };
        let held = first.factors(claims).unwrap();
        let [super::super::ScopeFactor::Rows {
            claims: positions,
            rows,
            ..
        }] = held.rows()
        else {
            panic!("missing projected rows");
        };
        assert_eq!(positions, &[0, 0]);
        let void = Some(super::super::Resolution::VoidRefund);
        assert!(rows.as_slice() == [vec![void.clone(), void], vec![None, None]]);
        assert!(std::ptr::eq(held, first.factors(claims).unwrap()));
        let mut lowered = lowered.clone();
        lowered.factors[0].allowed = Allowed::Rows(vec![vec![
            NormativeOutcome::Review,
            NormativeOutcome::Review,
        ]]);
        let revised = Projection {
            job: &Job::default(),
            lowered: &lowered,
            by_claim: &by_claim,
        };
        let updated = revised.factors(claims).unwrap();
        assert!(!held.same(updated));
        assert!(
            updated.rows() == super::super::scope_factors(&lowered, &by_claim, claims).unwrap()
        );
        let retired = Projection {
            job: &Job::default(),
            lowered: &lowered,
            by_claim: &by_claim,
        };
        assert!(retired.factors(&[]).unwrap().rows().is_empty());
    }
}
