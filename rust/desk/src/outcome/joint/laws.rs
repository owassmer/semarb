//! One immutable incidence index per evidence cut. A conditional publication
//! withdraws complete joint events and overlays settlement rows. It shares
//! the order index with the active decision, including on residual solves.
use super::{adverse, BuildError, Key, Law};
use crate::outcome::{
    credal::{OrderKey, OrderRef, Part},
    fills::FillLaws,
    observation::{grid_q, ConditionalLaw, ForecastDelta, SegmentId},
};
use exact::num::Q;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, OnceLock};

type Claim<'a> = (&'a String, &'a Key);

/// Clock-independent structure of a single-claim cold IOC fill segment. Shared across 4 s clock
/// ticks so updating quantized grid floors requires zero ladder checks, `OrderRef` clones, or
/// eager `Vec<Law>` materialization.
pub(in crate::outcome) struct ColdTemplate {
    listing: Key,
    orders: Arc<[OrderRef]>,
    native: adverse::Requirements,
    static_refusals: Arc<BTreeMap<String, u64>>,
}

impl ColdTemplate {
    pub(in crate::outcome) fn new(
        listing: Key,
        orders: Vec<OrderRef>,
        static_refusals: BTreeMap<String, u64>,
    ) -> Self {
        let mut buy = false;
        let mut sell = false;
        for order in &orders {
            if order.buy {
                buy = true;
            } else {
                sell = true;
            }
        }
        Self {
            listing,
            orders: orders.into(),
            native: adverse::Requirements::cold_ioc(buy, sell),
            static_refusals: Arc::new(static_refusals),
        }
    }

    pub(in crate::outcome) fn orders_len(&self) -> usize {
        self.orders.len()
    }

    pub(in crate::outcome) fn static_refusals(&self) -> &Arc<BTreeMap<String, u64>> {
        &self.static_refusals
    }

    fn materialize(&self, floors: (u64, u64, u64)) -> Vec<Law> {
        let (lo, fav, unfav) = floors;
        if lo == 0 || self.orders.is_empty() {
            return Vec::new();
        }
        let lo_q = grid_q(lo);
        let fav_q = (fav > 0).then(|| grid_q(fav));
        let unfav_q = (unfav > 0).then(|| grid_q(unfav));
        let per = 1 + usize::from(fav > 0) + usize::from(unfav > 0);
        let mut laws = Vec::with_capacity(self.orders.len() * per);
        for order in self.orders.iter() {
            laws.push(Law::Event {
                parts: vec![Part {
                    order: order.clone(),
                    filled: Some(true),
                    paid: None,
                }],
                lower: lo_q.clone(),
                upper: Q::one(),
            });
            let (positive, nonpositive) = if order.buy {
                (&fav_q, &unfav_q)
            } else {
                (&unfav_q, &fav_q)
            };
            if let Some(lower) = positive {
                laws.push(Law::ConditionalFill {
                    order: Box::new(order.clone()),
                    positive: true,
                    lower: lower.clone(),
                });
            }
            if let Some(lower) = nonpositive {
                laws.push(Law::ConditionalFill {
                    order: Box::new(order.clone()),
                    positive: false,
                    lower: lower.clone(),
                });
            }
        }
        laws
    }
}

enum BlockData {
    Eager(Vec<Law>),
    Cold {
        template: Arc<ColdTemplate>,
        floors: (u64, u64, u64),
        len: usize,
        rows: OnceLock<Vec<Law>>,
    },
}

/// A native block keeps its incidence when unrelated claims move. Only
/// materialize the order permutation (and lazy cold IOC rows) when a retained column needs it.
pub(in crate::outcome) struct FillBlock {
    data: BlockData,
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
            data: BlockData::Eager(rows),
            native,
            permutation: OnceLock::new(),
        }
    }

    pub(in crate::outcome) fn cold(template: Arc<ColdTemplate>, floors: (u64, u64, u64)) -> Self {
        let (lo, fav, unfav) = floors;
        if lo == 0 || template.orders.is_empty() {
            return Self::new(Vec::new());
        }
        let per = 1 + usize::from(fav > 0) + usize::from(unfav > 0);
        let len = template.orders.len() * per;
        let native = Some(template.native);
        Self {
            data: BlockData::Cold {
                template,
                floors,
                len,
                rows: OnceLock::new(),
            },
            native,
            permutation: OnceLock::new(),
        }
    }

    pub(in crate::outcome) fn len(&self) -> usize {
        match &self.data {
            BlockData::Eager(rows) => rows.len(),
            BlockData::Cold { len, .. } => *len,
        }
    }

    pub(in crate::outcome) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(in crate::outcome) fn rows(&self) -> &[Law] {
        match &self.data {
            BlockData::Eager(rows) => rows,
            BlockData::Cold {
                template,
                floors,
                rows,
                ..
            } => rows.get_or_init(|| template.materialize(*floors)),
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
        self.native?;
        match &self.data {
            BlockData::Eager(_) => Some(self.key(0).listing),
            BlockData::Cold { template, .. } => Some(&template.listing),
        }
    }

    fn key(&self, i: usize) -> OrderKey<'_> {
        Self::order(&self.rows()[i]).expect("native fill law").key()
    }

    fn matching(&self, key: &OrderKey<'_>) -> &[usize] {
        let order = self.permutation.get_or_init(|| {
            let mut ids: Vec<_> = (0..self.rows().len()).collect();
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
    /// Exact index of `Law::Rows` entries inside `ForecastDelta` keyed by listing, so `for_claims`
    /// and `for_origins` resolve `Law::Rows` in O(|claims|) without scanning all forecast segments.
    forecast_rows_by_key: HashMap<&'a Key, Vec<(&'a SegmentId, usize)>>,
    before_forecast: usize,
    requirements: BTreeMap<&'a Key, adverse::Requirements>,
    prefix: usize,
}

struct ScopeOrigins<'a> {
    origins: BTreeSet<String>,
    forecast_laws: Vec<&'a Law>,
}

struct ScopeClaims<'a> {
    by_origin: HashMap<String, HashSet<Key>>,
    listings: HashSet<Key>,
    forecast_laws: Vec<&'a Law>,
}

pub struct LawBook<'a> {
    index: Arc<Index<'a>>,
    replacement: Option<&'a ConditionalLaw>,
    withdrawn_fills: BTreeSet<Claim<'a>>,
    scope_origins: Option<Arc<ScopeOrigins<'a>>>,
    scope_claims: Option<Arc<ScopeClaims<'a>>>,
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
            for (seg_id, seg) in delta.segments() {
                if let SegmentId::Marginal((_, key)) = seg_id {
                    for (row_idx, law) in seg.iter().enumerate() {
                        if matches!(law, Law::Rows { .. }) {
                            index
                                .forecast_rows_by_key
                                .entry(key)
                                .or_default()
                                .push((seg_id, row_idx));
                        }
                    }
                }
            }
            index.prefix += delta.law_count();
        }
        if let Some(fills) = fills {
            index.fills = Some((index.prefix, fills));
            for (offset, block) in fills.other() {
                for (i, law) in block.rows().iter().enumerate() {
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
            scope_origins: None,
            scope_claims: None,
        }
    }

    /// Restrict `settlement()` world laws to an independent island's `origins` so foreign-venue
    /// `Law::World` entries from `ForecastDelta` or `CredalSet` never leak into a disjoint island.
    pub fn for_origins(mut self, origins: BTreeSet<String>) -> Self {
        let mut forecast_laws = Vec::new();
        if let Some(delta) = self.index.forecast {
            let mut refs: Vec<(&'a SegmentId, usize)> = Vec::new();
            let incidence = delta.incidence();
            for origin in &origins {
                let start = (origin.clone(), (Vec::new(), Vec::new()));
                for ((o, _), output) in incidence
                    .range(start..)
                    .take_while(|((o, _), _)| o == origin)
                {
                    let _ = o;
                    for (seg_id, rows) in &output.laws {
                        for &row_idx in rows {
                            refs.push((seg_id, row_idx));
                        }
                    }
                }
            }
            for entries in self.index.forecast_rows_by_key.values() {
                refs.extend(entries.iter().copied());
            }
            refs.sort_unstable();
            refs.dedup();
            let segments = delta.segments();
            forecast_laws.reserve(refs.len());
            for (seg_id, row_idx) in refs {
                if let Some(seg) = segments.get(seg_id) {
                    if let Some(law) = seg.get(row_idx) {
                        forecast_laws.push(law);
                    }
                }
            }
        }
        self.scope_origins = Some(Arc::new(ScopeOrigins {
            origins,
            forecast_laws,
        }));
        self
    }

    /// Restrict `settlement()` world laws to a connected component's `(origin, listing)` set so
    /// unrelated sibling-series `Law::World` entries never trigger `unbound settlement event`
    /// during component sub-problem pricing (`price_component_reporting`).
    pub fn for_claims(&self, claims: HashSet<(String, Key)>) -> Self {
        let mut by_origin: HashMap<String, HashSet<Key>> = HashMap::new();
        let mut listings: HashSet<Key> = HashSet::with_capacity(claims.len());
        let mut forecast_laws = Vec::new();
        if let Some(delta) = self.index.forecast {
            let mut refs: Vec<(&'a SegmentId, usize)> = Vec::new();
            let incidence = delta.incidence();
            for claim in &claims {
                if let Some(output) = incidence.get(claim) {
                    for (seg_id, rows) in &output.laws {
                        for &row_idx in rows {
                            refs.push((seg_id, row_idx));
                        }
                    }
                }
                if let Some(entries) = self.index.forecast_rows_by_key.get(&claim.1) {
                    refs.extend(entries.iter().copied());
                }
            }
            refs.sort_unstable();
            refs.dedup();
            let segments = delta.segments();
            forecast_laws.reserve(refs.len());
            for (seg_id, row_idx) in refs {
                if let Some(seg) = segments.get(seg_id) {
                    if let Some(law) = seg.get(row_idx) {
                        forecast_laws.push(law);
                    }
                }
            }
        }
        for (origin, key) in claims {
            listings.insert(key.clone());
            by_origin.entry(origin).or_default().insert(key);
        }
        Self {
            index: self.index.clone(),
            replacement: self.replacement,
            withdrawn_fills: self.withdrawn_fills.clone(),
            scope_origins: self.scope_origins.clone(),
            scope_claims: Some(Arc::new(ScopeClaims {
                by_origin,
                listings,
                forecast_laws,
            })),
        }
    }

    pub fn replace(&self, branch: &'a ConditionalLaw) -> Result<Self, String> {
        let affected: BTreeSet<_> = branch.claims.iter().map(|(o, k)| (o, k)).collect();
        let mut withdrawn_fills = affected.clone();
        for replacement in &branch.credal.laws {
            match replacement {
                Law::World { at, .. } => {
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
                Law::Rows { claims, .. } => {
                    if claims.is_empty() {
                        return Err("conditional settlement rows law has no claims".into());
                    }
                    for listing in claims {
                        let mut matched_any = false;
                        for (origin, key) in branch.claims.iter() {
                            if key == listing {
                                withdrawn_fills.remove(&(origin, key));
                                matched_any = true;
                            }
                        }
                        if !matched_any {
                            return Err("conditional law prices a claim outside its coverage".into());
                        }
                    }
                }
                Law::Combination { .. }
                | Law::Event { .. }
                | Law::Contact { .. }
                | Law::ConditionalFill { .. }
                | Law::SequentialFill { .. }
                | Law::SequentialConditionalFill { .. }
                | Law::Accrual(_) => {
                    return Err("conditional observation must price settlement events".into());
                }
            }
        }
        Ok(Self {
            index: self.index.clone(),
            replacement: Some(branch),
            withdrawn_fills,
            scope_origins: self.scope_origins.clone(),
            scope_claims: self.scope_claims.clone(),
        })
    }

    // Observation segments contain only world events. Combination
    // dependencies are wholly in the structured base.
    pub fn base_combinations(&self) -> impl Iterator<Item = &'a Law> + '_ {
        self.index.settlement.iter()
            .take_while(|(id, _)| *id < self.index.prefix)
            .filter_map(|&(_, law)| matches!(law, Law::Combination { .. }).then_some(law))
    }

    fn allows_law(&self, law: &Law) -> bool {
        match law {
            Law::World { at, .. } => {
                if let Some(ref so) = self.scope_origins {
                    if !at.iter().all(|(o, _, _)| so.origins.contains(o)) {
                        return false;
                    }
                }
                if let Some(ref sc) = self.scope_claims {
                    if !at.iter().all(|(o, k, _)| {
                        sc.by_origin
                            .get(o.as_str())
                            .is_some_and(|keys| keys.contains(k))
                    }) {
                        return false;
                    }
                }
            }
            Law::Rows {
                claims: row_claims, ..
            } => {
                if let Some(ref sc) = self.scope_claims {
                    if !row_claims.iter().all(|k| sc.listings.contains(k)) {
                        return false;
                    }
                }
            }
            Law::Event { parts, .. }
                if parts.len() > 1
                    && parts.iter().all(|p| p.filled.is_none() && p.paid.is_some()) =>
            {
                if let Some(ref so) = self.scope_origins {
                    if !parts.iter().all(|p| so.origins.contains(&p.order.origin)) {
                        return false;
                    }
                }
                if let Some(ref sc) = self.scope_claims {
                    if !parts.iter().all(|p| {
                        sc.by_origin
                            .get(p.order.origin.as_str())
                            .is_some_and(|keys| keys.contains(&p.order.listing))
                    }) {
                        return false;
                    }
                }
            }
            Law::Combination { .. }
            | Law::Event { .. }
            | Law::Contact { .. }
            | Law::ConditionalFill { .. }
            | Law::SequentialFill { .. }
            | Law::SequentialConditionalFill { .. }
            | Law::Accrual(_) => {}
        }
        true
    }

    pub fn settlement(&self) -> impl Iterator<Item = &'a Law> + '_ {
        let (before, after) = self.index.settlement.split_at(self.index.before_forecast);
        let (indexed_slice, full_delta): (&[&'a Law], Option<&'a ForecastDelta>) =
            if let Some(sc) = &self.scope_claims {
                (&sc.forecast_laws, None)
            } else if let Some(so) = &self.scope_origins {
                (&so.forecast_laws, None)
            } else {
                (&[], self.index.forecast)
            };
        let forecast = indexed_slice.iter().copied().chain(
            full_delta
                .into_iter()
                .flat_map(|delta| delta.segments().values())
                .flat_map(|segment| segment.iter()),
        );
        let tail = after.iter()
            .take_while(|(id, _)| self.replacement.is_none() || *id < self.index.prefix)
            .map(|&(_, law)| law);
        let retained = before.iter().map(|&(_, law)| law)
            .chain(forecast)
            .chain(tail)
            .filter(|law| {
                if !self.allows_law(law) {
                    return false;
                }
                if let Some(branch) = self.replacement {
                    match law {
                        Law::World { at, .. } => {
                            return !at.iter().any(|(o, k, _)| {
                                branch.claims.iter().any(|(origin, key)| o == origin && k == key)
                            });
                        }
                        Law::Rows { claims, .. } => {
                            return !claims.iter().any(|k| {
                                branch.claims.iter().any(|(_, key)| k == key)
                            });
                        }
                        Law::Combination { .. }
                        | Law::Event { .. }
                        | Law::Contact { .. }
                        | Law::ConditionalFill { .. }
                        | Law::SequentialFill { .. }
                        | Law::SequentialConditionalFill { .. }
                        | Law::Accrual(_) => {}
                    }
                }
                true
            });
        let replacement = self
            .replacement
            .into_iter()
            .flat_map(|branch| &branch.credal.laws)
            .filter(|law| self.allows_law(law));
        retained.chain(replacement)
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
            for (_, key) in branch.claims.iter() {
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
        let agnostic = key
            .has_account_or_closing()
            .then(|| self.index.orders.get(&key.market_agnostic()))
            .flatten();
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
                let rows = block.rows();
                ids.iter().map(move |&i| (offset + i, &rows[i]))
            });
        other
            .into_iter()
            .flatten()
            .copied()
            .chain(agnostic.into_iter().flatten().copied())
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

    /// Return every origin group of size >= 2 coupled by any settlement, order, sequential,
    /// or forecast law in this book so per-island partitioning preserves exact multi-venue
    /// coupling without serializing disjoint venues.
    pub fn cross_origin_couplings(
        &self,
        claim_origins: &BTreeMap<Key, Vec<String>>,
    ) -> Vec<Vec<String>> {
        let mut groups: Vec<Vec<String>> = Vec::new();
        let mut collect = |law: &Law| {
            let mut origins: BTreeSet<&str> = BTreeSet::new();
            match law {
                Law::World { at, .. } => {
                    for (origin, _, _) in at.iter() {
                        origins.insert(origin.as_str());
                    }
                }
                Law::Rows { claims, .. } => {
                    for key in claims {
                        if let Some(list) = claim_origins.get(key) {
                            for origin in list {
                                origins.insert(origin.as_str());
                            }
                        }
                    }
                }
                Law::Combination { output, legs, .. } => {
                    for key in std::iter::once(output).chain(legs.iter().map(|(k, _)| k)) {
                        if let Some(list) = claim_origins.get(key) {
                            for origin in list {
                                origins.insert(origin.as_str());
                            }
                        }
                    }
                }
                Law::Event { parts, .. } => {
                    for part in parts {
                        origins.insert(part.order.origin.as_str());
                    }
                }
                Law::SequentialFill { parent, child, .. }
                | Law::SequentialConditionalFill { parent, child, .. } => {
                    origins.insert(parent.origin.as_str());
                    origins.insert(child.origin.as_str());
                }
                Law::Contact { .. } | Law::ConditionalFill { .. } | Law::Accrual(_) => {}
            }
            if origins.len() > 1 {
                groups.push(origins.into_iter().map(str::to_owned).collect());
            }
        };
        for &(_, law) in &self.index.settlement {
            collect(law);
        }
        for rows in self.index.orders.values() {
            for &(_, law) in rows {
                collect(law);
            }
        }
        if let Some(forecast) = self.index.forecast {
            for segment in forecast.segments().values() {
                for law in segment.iter() {
                    collect(law);
                }
            }
        }
        groups
    }
}

impl<'a> Index<'a> {
    fn insert(&mut self, id: usize, law: &'a Law) {
        adverse::record(law, &mut self.requirements);
        let mut index = |key| self.orders.entry(key).or_default().push((id, law));
        match law {
            Law::Event { parts, .. } => {
                if parts.len() > 1
                    && parts.iter().all(|p| p.filled.is_none() && p.paid.is_some())
                {
                    self.settlement.push((id, law));
                } else {
                    for part in parts {
                        index(part.order.key());
                    }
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
