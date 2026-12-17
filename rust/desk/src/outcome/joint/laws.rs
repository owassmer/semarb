//! One immutable incidence index per evidence cut. A conditional publication
//! withdraws complete joint events and overlays settlement rows. It shares
//! the order index with the active decision, including on residual solves.
use super::{adverse, BuildError, Key, Law};
use crate::outcome::{
    credal::{OrderKey, OrderRef},
    fills::FillLaws,
    observation::{ConditionalLaw, ForecastDelta},
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

type Claim<'a> = (&'a String, &'a Key);

/// A native block keeps its incidence when unrelated claims move. Only
/// materialize the order permutation when a retained column needs it.
pub(in crate::outcome) struct FillBlock {
    pub rows: Vec<Law>,
    native: Option<adverse::Requirements>,
    permutation: OnceLock<Vec<usize>>,
}

impl FillBlock {
    pub fn new(rows: Vec<Law>) -> Self {
        let mut requirements = BTreeMap::new();
        for law in &rows {
            adverse::record(law, &mut requirements);
        }
        let native = if requirements.len() == 1 && rows.iter().all(|row| Self::order(row).is_some())
        {
            requirements.into_values().next()
        } else {
            None
        };
        Self {
            rows,
            native,
            permutation: OnceLock::new(),
        }
    }

    fn order(row: &Law) -> Option<&OrderRef> {
        match row {
            Law::Event { parts, .. } if parts.len() == 1 => Some(&parts[0].order),
            Law::ConditionalFill { order, .. } | Law::Contact { order, .. } => Some(order),
            Law::Event { .. }
            | Law::World { .. }
            | Law::Rows { .. }
            | Law::Combination { .. }
            | Law::SequentialFill { .. }
            | Law::SequentialConditionalFill { .. }
            | Law::Accrual(_) => None,
        }
    }

    pub(in crate::outcome) fn native_key(&self) -> Option<&Key> {
        self.native.map(|_| self.key(0).listing)
    }

    fn key(&self, i: usize) -> OrderKey<'_> {
        Self::order(&self.rows[i]).expect("native fill law").key()
    }

    fn matching(&self, key: &OrderKey<'_>) -> &[usize] {
        let order = self.permutation.get_or_init(|| {
            let mut ids: Vec<_> = (0..self.rows.len()).collect();
            ids.sort_by(|&a, &b| self.key(a).cmp(&self.key(b)));
            ids
        });
        let start = order.partition_point(|&i| self.key(i) < *key);
        let end = order.partition_point(|&i| self.key(i) <= *key);
        &order[start..end]
    }
}

#[derive(Default)]
struct Index<'a> {
    fills: Option<(usize, &'a FillLaws)>,
    orders: BTreeMap<OrderKey<'a>, Vec<(usize, &'a Law)>>,
    settlement: Vec<(usize, &'a Law)>,
    forecast: Option<&'a ForecastDelta>,
    before_forecast: usize,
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
        Self::with_fills(base, None, active_only)
    }

    pub fn with_fills(
        base: impl IntoIterator<Item = &'a Law>,
        fills: Option<&'a FillLaws>,
        active_only: &'a [Law],
    ) -> Self {
        Self::indexed(base, None, fills, active_only)
    }

    /// Forecast publications already carry exact incidence and ordered
    /// settlement segments. Borrow both without reindexing each event.
    pub fn with_forecast(
        base: &'a [Law],
        forecast: &'a ForecastDelta,
        fills: &'a FillLaws,
        active_only: impl IntoIterator<Item = &'a Law>,
    ) -> Self {
        Self::indexed(base, Some(forecast), Some(fills), active_only)
    }

    fn indexed(
        base: impl IntoIterator<Item = &'a Law>,
        forecast: Option<&'a ForecastDelta>,
        fills: Option<&'a FillLaws>,
        active_only: impl IntoIterator<Item = &'a Law>,
    ) -> Self {
        let mut index = Index::default();
        for law in base {
            index.insert(index.prefix, law);
            index.prefix += 1;
        }
        index.before_forecast = index.settlement.len();
        if let Some(delta) = forecast {
            index.forecast = Some(delta);
            index.prefix += delta.law_count();
        }
        if let Some(fills) = fills {
            index.fills = Some((index.prefix, fills));
            for (offset, block) in fills.other() {
                for (i, law) in block.rows.iter().enumerate() {
                    index.insert(index.prefix + offset + i, law);
                }
            }
            index.prefix += fills.law_count();
        }
        for (offset, law) in active_only.into_iter().enumerate() {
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
            for (origin, listing, _) in at.iter() {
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

    // Observation segments contain only world events. Combination
    // dependencies are wholly in the structured base.
    pub fn base_combinations(&self) -> impl Iterator<Item = &'a Law> + '_ {
        self.index.settlement.iter()
            .take_while(|(id, _)| *id < self.index.prefix)
            .filter_map(|&(_, law)| matches!(law, Law::Combination { .. }).then_some(law))
    }

    pub fn settlement(&self) -> impl Iterator<Item = &'a Law> + '_ {
        let (before, after) = self.index.settlement.split_at(self.index.before_forecast);
        let forecast = self.index.forecast.into_iter()
            .flat_map(|delta| delta.segments().values())
            .flat_map(|segment| segment.iter());
        let tail = after.iter()
            .take_while(|(id, _)| self.replacement.is_none() || *id < self.index.prefix)
            .map(|&(_, law)| law);
        let retained = before.iter().map(|&(_, law)| law)
            .chain(forecast)
            .chain(tail)
            .filter(|law| {
                if let (Some(branch), Law::World { at, .. }) = (self.replacement, law) {
                    return !at.iter().any(|(o, k, _)| {
                        branch.claims.iter().any(|(origin, key)| o == origin && k == key)
                    });
                }
                true
            });
        retained.chain(self.replacement.into_iter().flat_map(|branch| &branch.credal.laws))
    }

    pub(super) fn requirements(&self, origin: &str, key: &Key) -> adverse::Requirements {
        let mut row = match self.index.requirements.get(key) {
            Some(row) => *row,
            None => adverse::Requirements::default(),
        };
        if let Some((_, fills)) = self.index.fills {
            for (_, block) in fills.native(key) {
                row.include(block.native.expect("indexed native block"));
            }
        }
        if let Some(delta) = self.index.forecast {
            if !row.coupled && !row.preserve_settlement && delta.law_count() != 0 {
                row.preserve_settlement = delta.incidence()
                    .get(&(origin.to_owned(), key.clone()))
                    .is_some_and(|entry| !entry.laws.is_empty());
            }
        }
        row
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
                if projection.world(key).is_some() {
                    return Err("conditional observation outside the projected family".into());
                }
            }
        }
        Ok(())
    }

    pub(super) fn orders<'b>(
        &'b self,
        key: OrderKey<'b>,
    ) -> impl Iterator<Item = (usize, &'b Law)> + 'b {
        let other = self.index.orders.get(&key);
        let listing = key.listing;
        let native = self
            .index
            .fills
            .into_iter()
            .flat_map(move |(base, fills)| {
                fills
                    .native(listing)
                    .map(move |(offset, block)| (base + offset, block))
            })
            .map(move |(offset, block)| (offset, block, block.matching(&key)))
            .flat_map(|(offset, block, ids)| {
                ids.iter().map(move |&i| (offset + i, &block.rows[i]))
            });
        other
            .into_iter()
            .flatten()
            .copied()
            .chain(native)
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
                    Law::SequentialConditionalFill { child, .. } => !self
                        .withdrawn_fills
                        .contains(&(&child.origin, &child.listing)),
                    Law::World { .. }
                    | Law::Rows { .. }
                    | Law::Combination { .. }
                    | Law::Event { .. }
                    | Law::Contact { .. }
                    | Law::SequentialFill { .. }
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
            Law::SequentialFill { parent, .. }
            | Law::SequentialConditionalFill { parent, .. } => index(parent.key()),
            Law::Rows { .. } | Law::World { .. } | Law::Combination { .. } => {
                self.settlement.push((id, law))
            }
        }
    }
}
