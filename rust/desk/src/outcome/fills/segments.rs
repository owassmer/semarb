//! Immutable per-claim fill rows. Only orders with no mutable queue
//! evidence can carry an arrival law through a clock change.
use super::{resting, BookIndex, Folded, Key, Law, Q};
use crate::outcome::{
    joint::FillBlock,
    menu::{BatchId, Menu},
};
use std::{
    collections::BTreeMap,
    sync::Arc,
};

type Name = (String, Key);
type Counts = BTreeMap<String, u64>;

pub(super) struct Segment {
    pub laws: FillBlock,
    pub refusals: Counts,
}

#[derive(Default)]
pub struct FillLaws {
    segments: Vec<Arc<Segment>>,
    count: usize,
}

impl FillLaws {
    pub fn law_count(&self) -> usize {
        self.count
    }

    pub(in crate::outcome) fn blocks(&self) -> impl Iterator<Item = &FillBlock> {
        self.segments.iter().map(|segment| &segment.laws)
    }

    pub fn iter(&self) -> impl Iterator<Item = &Law> {
        self.segments
            .iter()
            .flat_map(|segment| segment.laws.rows.iter())
    }

    pub(super) fn push(&mut self, segment: &Arc<Segment>, totals: &mut Counts) {
        for (reason, count) in &segment.refusals {
            *totals.entry(reason.clone()).or_default() += count;
        }
        if !segment.laws.rows.is_empty() {
            self.count += segment.laws.rows.len();
            self.segments.push(segment.clone());
        }
    }
}

pub(super) struct Cached {
    inputs: Inputs,
    orders: BatchId,
    pub segment: Arc<Segment>,
}

impl Cached {
    pub fn matches(&self, menu: &Menu, inputs: &Inputs) -> bool {
        self.inputs == *inputs && self.orders.ptr_eq(&menu.alternatives.identity())
    }
}

#[derive(PartialEq, Eq)]
pub(super) struct Inputs {
    pub name: Name,
    touch: Option<(Option<Q>, Option<Q>)>,
    priced: bool,
}

impl Inputs {
    pub fn of(
        menu: &Menu,
        flow: &resting::Flow,
        view: &Folded,
        books: &BookIndex,
        priced: &impl Fn(&Name) -> bool,
        prior: &BTreeMap<Name, Cached>,
    ) -> Option<Self> {
        let [claim] = menu.domain.claims.as_slice() else {
            return None;
        };
        let name = (claim.origin.clone(), claim.listing.clone());
        let prints = flow.tracks(&name);
        // A retained batch already established all legs have the same
        // native key. A newly tracked queue must still exclude passives.
        if prints || !prior.get(&name).is_some_and(|old| {
            old.orders.ptr_eq(&menu.alternatives.identity())
        }) {
            for alt in &menu.alternatives[1..] {
                let [leg] = alt.legs.as_slice() else {
                    return None;
                };
                if leg.origin != name.0
                    || leg.listing != name.1
                    || leg.quote.is_some()
                    || leg.settlement().is_none()
                    || (prints && !leg.mode.immediate())
                {
                    return None;
                }
            }
        }
        Some(Self {
            touch: books.touch(&view.market, &name).cloned(),
            priced: priced(&name),
            name,
        })
    }

    pub fn bind(self, menu: &Menu, segment: Arc<Segment>) -> Cached {
        Cached {
            inputs: self,
            orders: menu.alternatives.identity(),
            segment,
        }
    }
}
