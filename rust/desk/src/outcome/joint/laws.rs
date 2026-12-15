//! One immutable incidence index per evidence cut. A conditional publication
//! withdraws complete joint events and overlays settlement rows. It shares
//! the order index with the active decision, including on residual solves.
use super::{adverse, BuildError, Key, Law};
use crate::outcome::{credal::OrderKey, observation::ConditionalLaw};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

type Claim<'a> = (&'a String, &'a Key);

#[derive(Default)]
struct Index<'a> {
    orders: BTreeMap<OrderKey<'a>, Vec<(usize, &'a Law)>>,
    settlement: Vec<(usize, &'a Law)>,
    requirements: BTreeMap<&'a Key, adverse::Requirements>,
    prefix: usize,
}

pub struct LawBook<'a> {
    index: Arc<Index<'a>>,
    replacement: Option<&'a ConditionalLaw>,
    withdrawn_fills: BTreeSet<Claim<'a>>,
}

impl<'a> LawBook<'a> {
    pub fn new(base: impl IntoIterator<Item = &'a Law>, active_only: &'a [Law]) -> Self {
        let mut index = Index::default();
        for law in base {
            index.insert(index.prefix, law);
            index.prefix += 1;
        }
        for (offset, law) in active_only.iter().enumerate() {
            index.insert(index.prefix + offset, law);
        }
        Self {
            index: Arc::new(index),
            replacement: None,
            withdrawn_fills: BTreeSet::new(),
        }
    }

    pub fn replace(&self, branch: &'a ConditionalLaw) -> Result<Self, String> {
        let affected: BTreeSet<_> = branch.claims.iter().map(|(o, k)| (o, k)).collect();
        let mut withdrawn_fills = affected.clone();
        for replacement in &branch.credal.laws {
            let Law::World { at, .. } = replacement else {
                return Err("conditional observation must price settlement events".into());
            };
            if at.is_empty() {
                return Err("conditional settlement event has no claims".into());
            }
            for (origin, listing, _) in at {
                if !affected.contains(&(origin, listing)) {
                    return Err("conditional law prices a claim outside its coverage".into());
                }
                withdrawn_fills.remove(&(origin, listing));
            }
        }
        Ok(Self {
            index: self.index.clone(),
            replacement: Some(branch),
            withdrawn_fills,
        })
    }

    pub fn base_settlement(&self) -> impl Iterator<Item = &'a Law> + '_ {
        self.index
            .settlement
            .iter()
            .take_while(|(i, _)| *i < self.index.prefix)
            .map(|(_, law)| *law)
    }

    pub fn settlement(&self) -> impl Iterator<Item = &'a Law> + '_ {
        let retained = self.index.settlement.iter().filter_map(|&(id, law)| {
            if let Some(branch) = self.replacement {
                if id >= self.index.prefix {
                    return None;
                }
                if let Law::World { at, .. } = law {
                    if at.iter().any(|(o, k, _)| {
                        branch
                            .claims
                            .iter()
                            .any(|(origin, key)| o == origin && k == key)
                    }) {
                        return None;
                    }
                }
            }
            Some(law)
        });
        retained.chain(
            self.replacement
                .into_iter()
                .flat_map(|branch| &branch.credal.laws),
        )
    }

    pub(super) fn requirements(&self) -> &BTreeMap<&'a Key, adverse::Requirements> {
        &self.index.requirements
    }

    pub(super) fn validate(
        &self,
        active: &Self,
        projection: &adverse::Projection,
    ) -> Result<(), BuildError> {
        if !Arc::ptr_eq(&self.index, &active.index) {
            return Err("pricing law outside the projected family".into());
        }
        if let Some(branch) = self.replacement {
            for (_, key) in &branch.claims {
                if projection.contains_key(key) {
                    return Err("conditional observation outside the projected family".into());
                }
            }
        }
        Ok(())
    }

    pub(super) fn orders<'b>(&'b self, key: &OrderKey<'b>) -> impl Iterator<Item = (usize, &'b Law)> + 'b {
        self.index
            .orders
            .get(key)
            .into_iter()
            .flatten()
            .copied()
            .filter(|&(i, law)| {
                if self.replacement.is_none() {
                    return true;
                }
                if i >= self.index.prefix {
                    return false;
                }
                match law {
                    Law::ConditionalFill { order, .. } => !self
                        .withdrawn_fills
                        .contains(&(&order.origin, &order.listing)),
                    Law::World { .. }
                    | Law::Rows { .. }
                    | Law::Combination { .. }
                    | Law::Event { .. }
                    | Law::Contact { .. }
                    | Law::Accrual(_) => true,
                }
            })
    }
}

impl<'a> Index<'a> {
    fn insert(&mut self, id: usize, law: &'a Law) {
        adverse::record(law, &mut self.requirements);
        let mut index = |key| self.orders.entry(key).or_default().push((id, law));
        match law {
            Law::Event { parts, .. } => {
                for part in parts {
                    index(part.order.key());
                }
            }
            Law::Accrual(accrual) => index(accrual.order.key()),
            Law::ConditionalFill { order, .. } | Law::Contact { order, .. } => index(order.key()),
            Law::Rows { .. } | Law::World { .. } | Law::Combination { .. } => {
                self.settlement.push((id, law))
            }
        }
    }
}
