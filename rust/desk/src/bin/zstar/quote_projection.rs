//! Dependency closure for a named quote query. The prepass never prices a book or makes a
//! listing eligible early: it computes a working set of coordinates to retain in the replay.
//! Selection and terms are still resolved in `View` at the receipt cut of each output row.

use std::collections::{HashMap, HashSet};

use exact::name::Agreement;
use exact::schema::{Param, ParamValue};
use view::Event;

/// Dense name IDs keep one copy of the registry and code bytes, not a copy per edge. Queries borrow
/// both byte strings and do not allocate per quote or other high-rate market update.
#[derive(Default)]
pub(super) struct Ancestry {
    names: HashMap<Vec<u8>, HashMap<Vec<u8>, usize>>,
    edges: HashSet<(usize, usize)>,
    count: usize,
}

impl Ancestry {
    fn intern(&mut self, name: &Agreement) -> usize {
        let id = name.id();
        if let Some(found) = self.names.get(id.registry()).and_then(|r| r.get(id.code())) {
            return *found;
        }
        let n = self.count;
        self.count += 1;
        self.names
            .entry(id.registry().to_vec())
            .or_default()
            .insert(id.code().to_vec(), n);
        n
    }

    fn declare(&mut self, child: &Agreement, params: &[Param]) {
        for param in params {
            if let ParamValue::Agreement { agreement } = &param.value {
                let c = self.intern(child);
                let p = self.intern(agreement);
                self.edges.insert((c, p));
            }
        }
    }

    pub(super) fn observe(&mut self, event: &Event) {
        if let Event::ListingDeclared {
            listing, params, ..
        }
        | Event::AgreementTerms {
            agreement: listing,
            params,
        } = event
        {
            self.declare(listing, params);
        }
    }

    pub(super) fn close(mut self, roots: &[Agreement]) -> Projection {
        let seeds: Vec<_> = roots.iter().map(|name| self.intern(name)).collect();
        let mut children = vec![Vec::new(); self.count];
        let mut parents = vec![Vec::new(); self.count];
        for &(c, p) in &self.edges {
            children[p].push(c);
            parents[c].push(p);
        }
        // Every listing that could match is downstream of a query name in the union of stated
        // edges. A revision can over-include but cannot hide a candidate; the replay uses the actual
        // parents across revisions, not this union. Include direct names even without a declaration.
        let books = reachable(seeds, &children);
        drop(children);
        // Their inherited terms may come from another parent that is not downstream of the query.
        // Walk only toward those parents. Descending again would pull in unrelated siblings.
        let declarations = reachable(books.iter().copied(), &parents);
        Projection {
            ancestry: self,
            book_ids: books,
            declaration_ids: declarations,
        }
    }
}

fn reachable(seeds: impl IntoIterator<Item = usize>, next: &[Vec<usize>]) -> HashSet<usize> {
    let mut reached = HashSet::new();
    let mut queue: Vec<_> = seeds.into_iter().collect();
    while let Some(n) = queue.pop() {
        if reached.insert(n) {
            queue.extend_from_slice(&next[n]);
        }
    }
    reached
}

pub(super) struct Projection {
    ancestry: Ancestry,
    book_ids: HashSet<usize>,
    declaration_ids: HashSet<usize>,
}

impl Projection {
    fn id(&self, name: &Agreement) -> Option<usize> {
        let id = name.id();
        self.ancestry
            .names
            .get(id.registry())?
            .get(id.code())
            .copied()
    }

    pub(super) fn counts(&self) -> (usize, usize, usize) {
        (
            self.ancestry.count,
            self.book_ids.len(),
            self.declaration_ids.len(),
        )
    }

    /// An edge absent from the plan would make its dependency closure uncertifiable. Check the
    /// exact name pair on every declaration in the full replay, before interpreting any quote.
    pub(super) fn covers(&self, event: &Event) -> bool {
        let (Event::ListingDeclared {
            listing: child,
            params,
            ..
        }
        | Event::AgreementTerms {
            agreement: child,
            params,
        }) = event
        else {
            return true;
        };
        params.iter().all(|p| {
            if let ParamValue::Agreement { agreement } = &p.value {
                match (self.id(child), self.id(agreement)) {
                    (Some(c), Some(p)) => self.ancestry.edges.contains(&(c, p)),
                    _ => false,
                }
            } else {
                true
            }
        })
    }

    pub(super) fn keeps_book(&self, name: &Agreement) -> bool {
        self.id(name).is_some_and(|n| self.book_ids.contains(&n))
    }

    pub(super) fn keeps(&self, event: &Event) -> bool {
        match event {
            Event::ListingDeclared { listing, .. }
            | Event::AgreementTerms {
                agreement: listing, ..
            } => self
                .id(listing)
                .is_some_and(|n| self.declaration_ids.contains(&n)),
            Event::BookSnapshot { listing, .. }
            | Event::BookUpdates { listing, .. }
            | Event::TradePrint { listing, .. }
            | Event::Determination { listing, .. }
            | Event::SettlementFinalized { listing, .. }
            | Event::LifecycleSignal {
                target: listing, ..
            } => self.keeps_book(listing),
            Event::VenueTermDeclared(_)
            | Event::Maintenance { .. }
            | Event::StreamTick { .. }
            | Event::ClockReading { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. } => true,
            Event::RfqSignal { .. }
            | Event::OfficialRelease { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::AccountSourceServed { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::HistoryWindow { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Quantity, Scoped};

    fn name(code: &str) -> Agreement {
        Agreement::of(Scoped::of(b"registry", code.as_bytes()))
    }

    fn terms(child: &Agreement, parents: &[&Agreement]) -> Event {
        Event::AgreementTerms {
            agreement: child.clone(),
            params: parents
                .iter()
                .enumerate()
                .map(|(i, parent)| Param {
                    quantity: Quantity::of(Scoped::of(b"parent", &i.to_le_bytes())),
                    value: ParamValue::Agreement {
                        agreement: (*parent).clone(),
                    },
                })
                .collect(),
        }
    }

    #[test]
    fn scope_follows_late_parents_revisions_and_multiple_parents_without_pulling_in_siblings() {
        let [series, event, market, other_series, sibling, direct] = [
            "series",
            "event",
            "market",
            "other_series",
            "sibling",
            "direct",
        ]
        .map(name);
        let mut d = Ancestry::default();
        // Revision away from and later to the query series; market appears before either.
        for ev in [
            terms(&market, &[&event, &other_series]),
            terms(&event, &[&other_series]),
            terms(&sibling, &[&other_series]),
            terms(&event, &[&series]),
        ] {
            d.observe(&ev);
        }
        let p = d.close(&[series.clone(), direct.clone()]);
        assert!(p.keeps_book(&market));
        assert!(p.keeps_book(&direct));
        assert!(p.keeps(&terms(&other_series, &[])));
        assert!(!p.keeps_book(&other_series));
        assert!(!p.keeps(&terms(&sibling, &[])));
        assert!(p.covers(&terms(&event, &[&series])));
        assert!(!p.covers(&terms(&sibling, &[&series])));
    }
}
