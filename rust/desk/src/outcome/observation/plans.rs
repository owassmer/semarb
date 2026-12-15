//! Persist the governing program and its compiled payout cells separately
//! from all market inputs. Menu and semantic publications advance independently.
use super::{
    claim_key, drivers, pricing, ClaimRegions, LoweredJointRelation, Refusal, Scoped, WallAuthority,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use view::{terms::Fixing, Key};

type Name = (String, Key);
type Active = Arc<BTreeMap<Name, Arc<Plan>>>;

#[derive(PartialEq)]
pub(super) struct Plan {
    pub(super) fixing: Fixing,
    pub(super) regions: ClaimRegions,
    pub(super) kinds: Vec<String>,
    pub(super) error: f64,
}

impl Plan {
    fn compile(pricing: pricing::Pricing<'_>) -> Result<Self, Refusal> {
        let mut kinds = Vec::new();
        let mut error = 0.0;
        for authority in pricing.authorities {
            authority
                .validate()
                .map_err(|_| "observation: invalid fixing or program evidence")?;
            if let WallAuthority::Inferred {
                reader_version,
                kind,
                pairs,
                disagreements,
            } = authority
            {
                kinds.push(format!("obs {reader_version} {kind}"));
                error += drivers::measurement_error(*disagreements, *pairs);
            }
        }
        Ok(Self {
            fixing: pricing.fixing.clone(),
            regions: pricing.regions,
            kinds,
            error,
        })
    }
}

#[derive(Clone, Default)]
pub(super) struct Plans(Arc<Mutex<State>>);

#[derive(Default)]
struct State {
    revision: Option<Revision>,
    projection: Projection,
    active: Active,
    awards: BTreeMap<Name, Option<view::terms::MeasuredAward>>,
    rejected: BTreeMap<Name, Refusal>,
    counts: BTreeMap<String, u64>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Revision {
    pub(super) cut: u64,
    pub(super) menu: u64,
    pub(super) semantics: u64,
}

pub(super) struct Changes<'a> {
    pub menu: &'a crate::outcome::menu::MenuDelta,
    pub semantic: &'a reading::semantic::publication::Delta,
    pub(super) current: Revision,
    pub(super) parent_cut: Option<u64>,
    pub(super) parent_semantics: Option<u64>,
    pub(super) names: &'a BTreeSet<Name>,
    pub(super) slots: &'a BTreeSet<usize>,
    pub(super) streams: &'a BTreeSet<(Key, Key)>,
    pub(super) declarations: &'a BTreeSet<Key>,
}

impl Changes<'_> {
    pub(super) fn follows(&self, previous: Revision) -> bool {
        (self.current.menu == previous.menu && self.current.cut == previous.cut
            || self.parent_cut == Some(previous.cut)
                && previous.menu.checked_add(1) == Some(self.current.menu))
            && (self.current.semantics == previous.semantics
                || self.parent_semantics == Some(previous.semantics))
    }
}

/// Market cells have immutable listing identities and append-only slots.
/// Read the current touch directly from the frozen market on every issue.
#[derive(Clone, Default)]
pub(super) struct Projection {
    pub(super) members: Arc<BTreeMap<Key, BTreeSet<String>>>,
    pub(super) slots: Arc<BTreeMap<Key, Vec<usize>>>,
    indexed: usize,
}

impl Projection {
    fn append(&mut self, market: &view::Market) {
        let cells = market.cells();
        if self.indexed > cells.len() {
            self.indexed = 0;
            self.slots = Arc::default();
        }
        if self.indexed == cells.len() {
            return;
        }
        let slots = Arc::make_mut(&mut self.slots);
        for (index, cell) in cells.iter().enumerate().skip(self.indexed) {
            slots
                .entry(view::scoped_key(cell.listing.id()))
                .or_default()
                .push(index);
        }
        self.indexed = cells.len();
    }
}

pub(super) struct Snapshot {
    pub(super) listings: BTreeSet<Key>,
    pub(super) menu_changed: bool,
    pub(super) touched: BTreeSet<Name>,
    pub(super) projection: Projection,
    pub(super) active: Active,
    pub(super) refusals: BTreeMap<String, u64>,
}

impl State {
    fn remove(&mut self, key: &Name) {
        let members = Arc::make_mut(&mut self.projection.members);
        if let Some(origins) = members.get_mut(&key.1) {
            origins.remove(&key.0);
            if origins.is_empty() {
                members.remove(&key.1);
            }
        }
        self.awards.remove(key);
        Arc::make_mut(&mut self.active).remove(key);
        if let Some(why) = self.rejected.remove(key) {
            if let Some(count) = self.counts.get_mut(why) {
                *count -= 1;
                if *count == 0 {
                    self.counts.remove(why);
                }
            }
        }
    }
}

pub(super) struct Input<'a> {
    pub(super) origin: &'a String,
    pub(super) listing: &'a Key,
    pub(super) award: Option<&'a view::terms::MeasuredAward>,
    pub(super) exchange: bool,
}

impl Plans {
    pub(super) fn resolve(
        &self,
        lowered: &LoweredJointRelation,
        scoped: &Scoped,
        market: &view::Market,
        changes: Option<&Changes<'_>>,
        reset: bool,
    ) -> Result<Snapshot, String> {
        if reset {
            self.0
                .lock()
                .map_err(|_| "observation plans interrupted")?
                .revision = None;
        }
        fn input(
            claim: &crate::outcome::world::ClaimEntry,
            cut: u64,
        ) -> Result<Input<'_>, Refusal> {
            let settlement = &claim.settlement;
            if settlement.origin != claim.origin
                || settlement.listing != claim.listing
                || settlement.cut > cut
            {
                return Err("observation: foreign or future settlement");
            }
            Ok(Input {
                exchange: matches!(settlement.law, reading::outcome::Law::Exchange(_)),
                origin: &claim.origin,
                listing: &claim.listing,
                award: settlement.measurement(),
            })
        }
        if let Some(change) = changes.filter(|_| !reset) {
            let inputs = change.names.iter().flat_map(|name| {
                change
                    .menu
                    .positions(name)
                    .iter()
                    .map(move |&(scope, row)| {
                        let claim = scoped
                            .menus
                            .get(scope)
                            .and_then(|m| m.domain.claims.get(row))
                            .ok_or("observation: claim position outside menu")?;
                        if claim.origin != name.0 || claim.listing != name.1 {
                            return Err("observation: misindexed menu claim");
                        }
                        input(claim, scoped.cut)
                    })
            });
            return self.update(scoped.cut, market, &lowered.claims, inputs, changes);
        }
        let inputs = scoped
            .menus
            .iter()
            .flat_map(|m| &m.domain.claims)
            .map(|claim| input(claim, scoped.cut));
        self.update(scoped.cut, market, &lowered.claims, inputs, changes)
    }

    pub(super) fn update<'a>(
        &self,
        cut: u64,
        market: &view::Market,
        lowered: &[super::LoweredClaim],
        inputs: impl IntoIterator<Item = Result<Input<'a>, Refusal>>,
        changes: Option<&Changes<'_>>,
    ) -> Result<Snapshot, String> {
        let mut state = self.0.lock().map_err(|_| "observation plans interrupted")?;
        let mut dirty = BTreeSet::new();
        let mut listings = BTreeSet::new();
        let current = changes.as_ref().map(|c| c.current);
        if current.is_some_and(|r| r.cut != cut) {
            return Err("observation: menu delta from a different decision".into());
        }
        let previous = state.revision.take();
        let incremental = match (changes, previous) {
            (Some(delta), Some(old)) if delta.follows(old) => {
                if old.menu != delta.current.menu {
                    dirty.extend(delta.names.iter().cloned());
                }
                if old.semantics != delta.current.semantics {
                    listings.extend(delta.semantic.changed_claims.iter().map(claim_key));
                }
                for name in &dirty {
                    state.remove(name);
                }
                true
            }
            _ => {
                *state = State::default();
                false
            }
        };
        // Menu edits replace retained settlement inputs. A semantic-only
        // edit reuses them, including claims whose last binding failed.
        if !incremental || !dirty.is_empty() {
            let mut seen = BTreeSet::new();
            for input in inputs {
                let Input {
                    origin,
                    listing,
                    award,
                    exchange,
                } = input?;
                let name = (origin.clone(), listing.clone());
                if !seen.insert(name.clone()) {
                    continue;
                }
                dirty.insert(name.clone());
                Arc::make_mut(&mut state.projection.members)
                    .entry(listing.clone())
                    .or_default()
                    .insert(origin.clone());
                if !exchange {
                    state.awards.insert(name, award.cloned());
                }
            }
        }
        for listing in &listings {
            if let Some(origins) = state.projection.members.get(listing) {
                dirty.extend(origins.iter().map(|o| (o.clone(), listing.clone())));
            }
        }
        let mut readings = BTreeMap::<Key, Vec<_>>::new();
        if !incremental {
            for claim in lowered {
                readings
                    .entry(claim_key(&claim.claim))
                    .or_default()
                    .push(claim);
            }
        }
        for name in &dirty {
            let Some(award) = state.awards.get(name) else {
                continue;
            };
            let listing = &name.1;
            let candidates = if incremental {
                let change = changes.ok_or("missing semantic revision")?;
                readings
                    .entry(listing.clone())
                    .or_insert_with(|| change.semantic.readings(listing).collect())
                    .as_slice()
            } else {
                match readings.get(listing) {
                    Some(rows) => rows.as_slice(),
                    None => &[],
                }
            };
            let next = pricing::bind(listing, award.as_ref(), candidates).and_then(Plan::compile);
            if let Some(why) = state.rejected.remove(name) {
                let count = state.counts.get_mut(why).expect("retained refusal");
                *count -= 1;
                if *count == 0 {
                    state.counts.remove(why);
                }
            }
            match next {
                Ok(plan) => {
                    Arc::make_mut(&mut state.active).insert(name.clone(), Arc::new(plan));
                }
                Err(why) => {
                    Arc::make_mut(&mut state.active).remove(name);
                    state.rejected.insert(name.clone(), why);
                    *state.counts.entry(why.to_owned()).or_default() += 1;
                }
            }
        }
        state.projection.append(market);
        state.revision = current;
        Ok(Snapshot {
            listings,
            menu_changed: !incremental || previous.map(|r| r.menu) != current.map(|r| r.menu),
            touched: dirty,
            projection: state.projection.clone(),
            active: state.active.clone(),
            refusals: state.counts.clone(),
        })
    }
}
