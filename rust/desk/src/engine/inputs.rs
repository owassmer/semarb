//! Book evidence and causal freshness admission for in-process [`super::Engine`].
//!
//! 256-shard CoW `Touches` + `alone_cached` O(1) quiet-book reuse + exact causal clock
//! ordering (`observed <= issued.monotonic_ns`) and `MakerTouch` external-touch guards.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use std::time::Duration;

use exact::name::{Agreement, Scoped as Name};
use exact::num::Q;
use exact::schema::Side;
use view::market::MarketClocks;
use view::{scoped_key, Act, GuardSource, Key, OrderRequest, QuoteGuard, Stamp};

use crate::outcome::menu::{BookIndex, DispatchOrder, MenuDelta};
use crate::outcome::observation::{ConditionalLaw, Fixings};
use crate::outcome::Leg;

type Book = (String, Key);
type Socket = (u64, u64);

// classified(measured_machine): 256 CoW shards per origin (~650 entries/shard at 168k books) so cloning Touches across cuts preserves alone_cached on all unaffected quiet books
const TOUCH_SHARDS: usize = 256;

fn touch_shard(key: &Key) -> usize {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    key.hash(&mut h);
    let mask = u64::try_from(TOUCH_SHARDS - 1).expect("shard mask fits u64");
    usize::try_from(h.finish() & mask).expect("shard index fits usize")
}

#[derive(Clone)]
pub(super) struct MakerTouch {
    pub(super) bid: Option<Q>,
    pub(super) ask: Option<Q>,
}

impl MakerTouch {
    pub(super) fn own(&self, side: Side) -> Result<&Q, String> {
        match side {
            Side::Buy => self.bid.as_ref().ok_or_else(|| "maker lacks bid".into()),
            Side::Sell => self.ask.as_ref().ok_or_else(|| "maker lacks ask".into()),
        }
    }

    pub(super) fn guard(
        &self,
        origin: &str,
        listing: Agreement,
        side: Side,
        limit: &Q,
    ) -> Result<QuoteGuard, String> {
        let external = self.own(side)?;
        let (low, high) = match side {
            Side::Buy => (Some(limit.min(external)), None),
            Side::Sell => (None, Some(limit.max(external))),
        };
        Ok(QuoteGuard {
            source: GuardSource::Book {
                origin: origin.to_owned(),
                listing,
            },
            low,
            high,
        })
    }
}

type TouchShard = Arc<HashMap<Key, MakerTouch>>;
type OriginTouchShards = Box<[TouchShard]>;

#[derive(Clone, Default)]
pub(super) struct Touches {
    by_origin: HashMap<String, OriginTouchShards>,
}

impl Touches {
    pub(super) fn get(&self, origin: &str, listing: &Key) -> Option<&MakerTouch> {
        let shards = self.by_origin.get(origin)?;
        shards[touch_shard(listing)].get(listing)
    }

    pub(super) fn insert(&mut self, origin: String, listing: Key, touch: MakerTouch) {
        let idx = touch_shard(&listing);
        let shards = self.by_origin.entry(origin).or_insert_with(|| {
            (0..TOUCH_SHARDS)
                .map(|_| Arc::new(HashMap::new()))
                .collect::<Vec<_>>()
                .into_boxed_slice()
        });
        Arc::make_mut(&mut shards[idx]).insert(listing, touch);
    }

    fn remove(&mut self, origin: &str, listing: &Key) {
        let Some(shards) = self.by_origin.get_mut(origin) else {
            return;
        };
        let idx = touch_shard(listing);
        if shards[idx].contains_key(listing) {
            Arc::make_mut(&mut shards[idx]).remove(listing);
        }
    }

    fn is_empty(&self) -> bool {
        self.by_origin.is_empty()
    }
}

type Check = Option<Result<usize, String>>;

#[derive(Default)]
struct Modes {
    immediate: Check,
    bid: Check,
    ask: Check,
}

#[derive(Default)]
struct AloneCached {
    immediate: Option<Result<(), String>>,
    bid: Option<Result<(), String>>,
    ask: Option<Result<(), String>>,
}

impl AloneCached {
    fn get(&self, immediate: bool, bid: bool) -> Option<&Result<(), String>> {
        if immediate {
            self.immediate.as_ref()
        } else if bid {
            self.bid.as_ref()
        } else {
            self.ask.as_ref()
        }
    }

    fn set(&mut self, immediate: bool, bid: bool, val: Result<(), String>) {
        if immediate {
            self.immediate = Some(val);
        } else if bid {
            self.bid = Some(val);
        } else {
            self.ask = Some(val);
        }
    }
}

struct Native {
    key: Book,
    socket: Option<usize>,
    revision: u64,
    observed_revision: u64,
    observed: Option<u64>,
    is_obs: bool,
    dirty: bool,
    maker_sides: Option<(bool, bool)>,
    alone: Modes,
    joint: Modes,
    alone_valid_at: u64,
    alone_cached: AloneCached,
}

#[derive(Default)]
pub(super) struct Index {
    rows: Vec<Native>,
    native: HashMap<String, HashMap<Key, usize>>,
    last: Option<usize>,
    touches: Touches,
    revision: u64,
    issued_ns: u64,
    next_slot: usize,
    socket_ids: HashMap<(String, Socket), usize>,
    socket_obs: Vec<Option<Option<u64>>>,
}

impl Index {
    pub(super) fn begin<'a>(
        &mut self,
        name: impl Fn(usize) -> Option<&'a Book>,
        delta: &MenuDelta,
        issued_ns: u64,
    ) -> Touches {
        if delta.parent.is_none() || self.revision.checked_add(1) != Some(delta.revision) {
            self.rows.clear();
            self.native.clear();
            self.last = None;
            self.socket_ids.clear();
            self.socket_obs.clear();
            self.touches = Touches::default();
        }
        let mut touches = self.touches.clone();
        self.last = None;
        for &slot in &delta.changed_slots {
            if self.native.is_empty() && touches.is_empty() {
                break;
            }
            let Some((origin, listing)) = name(slot) else {
                continue;
            };
            if let Some(by_listing) = self.native.get(origin) {
                if let Some(&idx) = by_listing.get(listing) {
                    self.rows[idx].dirty = true;
                }
            }
            touches.remove(origin, listing);
        }
        self.socket_obs.fill(None);
        self.revision = delta.revision;
        self.issued_ns = issued_ns;
        self.next_slot = 0;
        touches
    }

    pub(super) fn alloc_slot(&mut self) -> usize {
        let slot = self.next_slot;
        self.next_slot += 1;
        slot
    }

    pub(super) fn finish(&mut self, touches: &Touches) {
        self.touches = touches.clone();
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_with(
        &mut self,
        (origin, listing): (&str, &Key),
        books: &BookIndex,
        immediate: bool,
        bid: bool,
        joint: bool,
        is_obs: impl FnOnce() -> bool,
        evaluate: impl FnOnce(
            Option<u64>,
            bool,
            Option<(bool, bool)>,
            usize,
        ) -> Result<(usize, Option<(bool, bool)>), String>,
    ) -> Result<usize, String> {
        let hit_last = match self.last {
            Some(idx) if self.rows[idx].key.0 == origin && self.rows[idx].key.1 == *listing => {
                Some(idx)
            }
            Some(_) | None => None,
        };
        let row_idx = match hit_last {
            Some(idx) => idx,
            None => {
                let by_listing = self.native.entry(origin.to_owned()).or_default();
                let idx = match by_listing.get(listing) {
                    Some(&idx) => idx,
                    None => {
                        let idx = self.rows.len();
                        self.rows.push(Native {
                            key: (origin.to_owned(), listing.clone()),
                            socket: None,
                            revision: 0,
                            observed_revision: 0,
                            observed: None,
                            is_obs: false,
                            dirty: true,
                            maker_sides: None,
                            alone: Modes::default(),
                            joint: Modes::default(),
                            alone_valid_at: 0,
                            alone_cached: AloneCached::default(),
                        });
                        by_listing.insert(listing.clone(), idx);
                        idx
                    }
                };
                self.last = Some(idx);
                idx
            }
        };
        if self.rows[row_idx].dirty {
            let socket = books.clocks.shared_clock(&self.rows[row_idx].key).map(|sock| {
                let s_key = (self.rows[row_idx].key.0.clone(), sock);
                match self.socket_ids.get(&s_key) {
                    Some(&id) => id,
                    None => {
                        let id = self.socket_obs.len();
                        self.socket_ids.insert(s_key, id);
                        self.socket_obs.push(None);
                        id
                    }
                }
            });
            let row = &mut self.rows[row_idx];
            row.socket = socket;
            row.revision = 0;
            row.observed_revision = 0;
            row.observed = None;
            row.is_obs = false;
            row.maker_sides = None;
            row.alone = Modes::default();
            row.joint = Modes::default();
            row.alone_valid_at = 0;
            row.alone_cached = AloneCached::default();
            row.dirty = false;
        }
        let mut obs_computed: Option<bool> = None;
        let mut is_obs = Some(is_obs);
        let row = &mut self.rows[row_idx];
        if !joint
            && self.issued_ns > 0
            && row.alone_valid_at > 0
            && self.issued_ns >= row.alone_valid_at
            && !row.is_obs
        {
            let socket_ok = match row.socket {
                Some(sid) => {
                    let obs = match self.socket_obs[sid] {
                        Some(obs) => obs,
                        None => {
                            let obs = books.observed(&row.key);
                            self.socket_obs[sid] = Some(obs);
                            obs
                        }
                    };
                    row.observed = obs;
                    row.observed_revision = self.revision;
                    obs.is_some_and(|o| o <= self.issued_ns)
                }
                None => true,
            };
            if socket_ok {
                if row.revision != self.revision {
                    let obs_now = is_obs.take().expect("is_obs once")();
                    obs_computed = Some(obs_now);
                    if !obs_now {
                        row.alone = Modes::default();
                        row.joint = Modes::default();
                        row.revision = self.revision;
                        if let Some(cached) = row.alone_cached.get(immediate, bid) {
                            let out = match cached {
                                Ok(()) => {
                                    let s = self.next_slot;
                                    self.next_slot += 1;
                                    Ok(s)
                                }
                                Err(why) => Err(why.clone()),
                            };
                            let slot = if immediate {
                                &mut row.alone.immediate
                            } else if bid {
                                &mut row.alone.bid
                            } else {
                                &mut row.alone.ask
                            };
                            *slot = Some(out.clone());
                            return out;
                        }
                    } else {
                        row.alone_valid_at = 0;
                        row.alone_cached = AloneCached::default();
                    }
                } else if let Some(cached) = if immediate {
                    &row.alone.immediate
                } else if bid {
                    &row.alone.bid
                } else {
                    &row.alone.ask
                } {
                    return cached.clone();
                } else if let Some(cached) = row.alone_cached.get(immediate, bid) {
                    let out = match cached {
                        Ok(()) => {
                            let s = self.next_slot;
                            self.next_slot += 1;
                            Ok(s)
                        }
                        Err(why) => Err(why.clone()),
                    };
                    let slot = if immediate {
                        &mut row.alone.immediate
                    } else if bid {
                        &mut row.alone.bid
                    } else {
                        &mut row.alone.ask
                    };
                    *slot = Some(out.clone());
                    return out;
                }
            } else {
                row.alone_valid_at = 0;
                row.alone_cached = AloneCached::default();
            }
        }
        if row.observed_revision != self.revision {
            row.observed = match row.socket {
                Some(sid) => match self.socket_obs[sid] {
                    Some(obs) => obs,
                    None => {
                        let obs = books.observed(&row.key);
                        self.socket_obs[sid] = Some(obs);
                        obs
                    }
                },
                None => books.observed(&row.key),
            };
            row.observed_revision = self.revision;
        }
        if row.revision != self.revision {
            row.is_obs = match obs_computed {
                Some(v) => v,
                None => is_obs.take().expect("is_obs once")(),
            };
            row.alone = Modes::default();
            row.joint = Modes::default();
            row.revision = self.revision;
            if row.is_obs {
                row.alone_valid_at = 0;
                row.alone_cached = AloneCached::default();
            }
        }
        let observed = row.observed;
        let row_obs = row.is_obs;
        let maker_sides = row.maker_sides;
        let modes = if joint { &mut row.joint } else { &mut row.alone };
        let result = if immediate {
            &mut modes.immediate
        } else if bid {
            &mut modes.bid
        } else {
            &mut modes.ask
        };
        if let Some(cached) = result {
            return cached.clone();
        }
        let proposed_slot = self.next_slot;
        let (out, learned_sides) = match evaluate(observed, row_obs, maker_sides, proposed_slot) {
            Ok((slot, sides)) => {
                if slot == proposed_slot {
                    self.next_slot += 1;
                }
                (Ok(slot), sides)
            }
            Err(why) => (Err(why), None),
        };
        *result = Some(out.clone());
        if !joint
            && !row_obs
            && self.issued_ns > 0
            && observed.is_some_and(|obs| obs <= self.issued_ns)
        {
            row.alone_valid_at = self.issued_ns;
            row.alone_cached.set(
                immediate,
                bid,
                match &out {
                    Ok(_) => Ok(()),
                    Err(why) => Err(why.clone()),
                },
            );
        }
        if let Some(sides) = learned_sides {
            row.maker_sides = Some(sides);
        }
        out
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum GuardKey<'a> {
    Book(&'a str, &'a [u8], &'a [u8]),
    Stream(&'a [u8], &'a [u8], &'a [u8], &'a [u8]),
}

impl<'a> GuardKey<'a> {
    fn of(source: &'a GuardSource) -> Self {
        match source {
            GuardSource::Book { origin, listing } => {
                let id = listing.id();
                Self::Book(origin.as_str(), id.registry(), id.code())
            }
            GuardSource::Stream { party, quantity } => {
                let p = party.id();
                let q = quantity.id();
                Self::Stream(p.registry(), p.code(), q.registry(), q.code())
            }
        }
    }
}

#[derive(Default)]
struct GuardCache<'a> {
    entries: HashMap<GuardKey<'a>, Result<u64, String>>,
}

pub(super) struct InputTimes {
    pub(super) conditional_only: BTreeSet<(String, Key, bool)>,
    pub(super) clocks: Arc<MarketClocks>,
    pub(super) makers: Touches,
    pub(super) dispatch: DispatchOrder,
}

pub(super) struct InputContext<'a> {
    pub(super) books: &'a BookIndex,
    pub(super) fixings: &'a Fixings,
    pub(super) dependencies: &'a BTreeMap<(String, Key), Vec<QuoteGuard>>,
    pub(super) issued: Stamp,
    pub(super) replacements: &'a HashMap<(&'a str, &'a Key), Vec<(u64, u64)>>,
    pub(super) obs_keys: HashSet<(&'a str, &'a Key)>,
}

#[allow(clippy::type_complexity)]
pub(super) fn collect_replacements<'a>(
    conditional: &'a [ConditionalLaw],
    times: &InputTimes,
    at_mono: u64,
) -> (
    HashMap<(&'a str, &'a Key), Vec<(u64, u64)>>,
    HashSet<&'a Key>,
) {
    let mut replacements = HashMap::<(&'a str, &'a Key), Vec<(u64, u64)>>::new();
    let mut conditional_keys = HashSet::<&'a Key>::new();
    let mut guard_cache = GuardCache::default();
    for law in conditional {
        for (_, key) in law.claims.iter() {
            conditional_keys.insert(key);
        }
        if law.valid_until_ns <= at_mono || law.guards.is_empty() {
            continue;
        }
        let Ok(guard_oldest) = times.oldest_cached(at_mono, &law.guards, at_mono, &mut guard_cache)
        else {
            continue;
        };
        for (origin, key) in law.claims.iter() {
            let entry = replacements.entry((origin.as_str(), key)).or_default();
            if let Some((_, existing_until)) = entry.iter_mut().find(|(g, _)| *g == guard_oldest) {
                if law.valid_until_ns > *existing_until {
                    *existing_until = law.valid_until_ns;
                }
            } else {
                entry.push((guard_oldest, law.valid_until_ns));
            }
        }
    }
    (replacements, conditional_keys)
}

impl InputTimes {
    pub(super) fn from_clocks(clocks: Arc<MarketClocks>) -> Self {
        Self {
            conditional_only: BTreeSet::new(),
            clocks,
            makers: Touches::default(),
            dispatch: DispatchOrder::default(),
        }
    }

    pub(super) fn book(&self, origin: &str, listing: &Agreement) -> Result<u64, String> {
        self.clocks
            .observed(&(origin.to_owned(), scoped_key(listing.id())))
            .ok_or_else(|| format!("no current book at {origin}"))
    }

    pub(super) fn oldest(&self, mut first: u64, guards: &[QuoteGuard], at: u64) -> Result<u64, String> {
        if first > at {
            return Err("order cites a future book".into());
        }
        for guard in guards {
            let observed = match &guard.source {
                GuardSource::Book { origin, listing } => self.book(origin, listing)?,
                GuardSource::Stream { party, quantity } => self
                    .clocks
                    .stream(&(scoped_key(party.id()), scoped_key(quantity.id())))
                    .ok_or("guard lacks a unique publisher observation")?,
            };
            if observed > at {
                return Err("guard cites future evidence".into());
            }
            first = first.min(observed);
        }
        Ok(first)
    }

    fn oldest_cached<'g>(
        &self,
        mut first: u64,
        guards: &'g [QuoteGuard],
        at: u64,
        cache: &mut GuardCache<'g>,
    ) -> Result<u64, String> {
        if first > at {
            return Err("order cites a future book".into());
        }
        for guard in guards {
            let key = GuardKey::of(&guard.source);
            let observed = match cache.entries.get(&key) {
                Some(cached) => cached.clone()?,
                None => {
                    let res = match &guard.source {
                        GuardSource::Book { origin, listing } => self.book(origin, listing),
                        GuardSource::Stream { party, quantity } => self
                            .clocks
                            .stream(&(scoped_key(party.id()), scoped_key(quantity.id())))
                            .ok_or_else(|| "guard lacks a unique publisher observation".to_owned()),
                    };
                    let val = res.clone();
                    cache.entries.insert(key, res);
                    val?
                }
            };
            if observed > at {
                return Err("guard cites future evidence".into());
            }
            first = first.min(observed);
        }
        Ok(first)
    }

    pub(super) fn aged_flags<'a>(
        requests: impl Iterator<Item = &'a OrderRequest> + Clone,
    ) -> BTreeMap<String, bool> {
        let mut counts = BTreeMap::<(u64, u64), usize>::new();
        let mut parents = BTreeSet::<String>::new();
        for req in requests.clone() {
            if let Some(d) = &req.decision {
                *counts.entry((d.cut, d.alternative)).or_default() += 1;
            }
            if let Some(p) = &req.contingent {
                parents.insert(p.client_order_id.clone());
            }
        }
        let mut aged = BTreeMap::<String, bool>::new();
        for req in requests {
            let is_aged = match &req.act {
                Act::RfqQuote { .. } => true,
                Act::Cancel { .. } => false,
                Act::Enter { .. } => {
                    if req.contingent.is_some() {
                        true
                    } else if parents.contains(&req.client_order_id) {
                        false
                    } else {
                        req.decision.as_ref().is_some_and(|d| {
                            counts
                                .get(&(d.cut, d.alternative))
                                .copied()
                                .is_some_and(|n| n > 1)
                        })
                    }
                }
            };
            aged.insert(req.client_order_id.clone(), is_aged);
        }
        aged
    }

    pub(super) fn observed_with_age(
        &self,
        req: &OrderRequest,
        at: u64,
        aged: bool,
    ) -> Result<u64, String> {
        let mut own_unaged = None;
        let first = match &req.act {
            Act::Enter { listing, .. } => {
                let book_ns = self.book(&req.origin, listing)?;
                if book_ns > at {
                    return Err("order cites a future book".into());
                }
                if aged {
                    book_ns
                } else {
                    own_unaged = Some((req.origin.as_str(), listing));
                    at
                }
            }
            Act::RfqQuote { observed, .. } => observed.monotonic_ns,
            Act::Cancel { .. } => at,
        };
        let mut oldest = first;
        if oldest > at {
            return Err("order cites a future book".into());
        }
        for guard in &req.guards {
            let observed = match &guard.source {
                GuardSource::Book { origin, listing } => self.book(origin, listing)?,
                GuardSource::Stream { party, quantity } => self
                    .clocks
                    .stream(&(scoped_key(party.id()), scoped_key(quantity.id())))
                    .ok_or("guard lacks a unique publisher observation")?,
            };
            if observed > at {
                return Err("guard cites future evidence".into());
            }
            let is_own_unaged = matches!(
                (&guard.source, own_unaged),
                (GuardSource::Book { origin, listing }, Some((req_origin, req_listing)))
                    if origin == req_origin && listing == req_listing
            );
            if !is_own_unaged {
                oldest = oldest.min(observed);
            }
        }
        Ok(oldest)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn require_current(
        &mut self,
        context: &InputContext<'_>,
        origin: &str,
        listing: &Key,
        observed: Option<u64>,
        leg: &Leg,
        known_obs: Option<bool>,
        maker_sides: Option<(bool, bool)>,
    ) -> Result<Option<(bool, bool)>, String> {
        let InputContext {
            books,
            fixings,
            dependencies,
            issued,
            replacements,
            obs_keys,
        } = context;
        let issued = *issued;
        let at = issued.monotonic_ns;
        let native = match &leg.quote {
            Some(quote) => self.oldest(quote.oldest_input_ns, &quote.guards, at)?,
            None => observed.ok_or("order lacks a book")?,
        };
        if native > at {
            return Err("order cites future evidence".into());
        }
        let immediate = leg.quote.is_some() || leg.mode.immediate();
        let mut learned_sides = None;
        if leg.quote.is_none() && !leg.mode.immediate() {
            if let Some((has_bid, has_ask)) = maker_sides {
                match leg.side {
                    Side::Buy if !has_bid => return Err("maker lacks bid".into()),
                    Side::Sell if !has_ask => return Err("maker lacks ask".into()),
                    Side::Buy | Side::Sell => {}
                }
            } else if let Some(touch) = self.makers.get(origin, listing) {
                let sides = (touch.bid.is_some(), touch.ask.is_some());
                touch.own(leg.side)?;
                learned_sides = Some(sides);
            } else {
                let key = (origin.to_owned(), listing.clone());
                let (bid, ask) = books.touch(&key).ok_or("maker lacks priced book")?;
                let touch = MakerTouch { bid, ask };
                let sides = (touch.bid.is_some(), touch.ask.is_some());
                touch.own(leg.side)?;
                self.makers.insert(key.0, key.1, touch);
                learned_sides = Some(sides);
            }
        }
        let is_obs = match known_obs {
            Some(v) => v,
            None => obs_keys.contains(&(origin, listing)),
        };
        if !is_obs {
            return Ok(learned_sides);
        }
        let key = (origin.to_owned(), listing.clone());
        let current = || -> Result<u64, String> {
            let mut first = at;
            let mut cap = u64::MAX;
            if let Some(inputs) = dependencies.get(&key) {
                first = self.oldest(first, inputs, at)?;
            }
            if let Some(regions) = fixings.get(&key) {
                let (guards, deadline) = order_guards(leg, self, Some(regions), issued, 0)?;
                first = self.oldest(first, &guards, at)?;
                if deadline <= at {
                    return Err("fixing expired at decision cut".into());
                }
                cap = deadline;
            }
            if first > at {
                return Err("order cites future evidence".into());
            }
            Ok(cap)
        };
        let replacement = replacements
            .get(&(origin, listing))
            .into_iter()
            .flatten()
            .filter_map(|&(guard_oldest, valid_until_ns)| {
                (guard_oldest <= at && valid_until_ns > at).then_some(valid_until_ns)
            })
            .max();
        if let Err(reason) = current() {
            if replacement.is_none() {
                return Err(reason);
            }
            self.conditional_only.insert((key.0, key.1, immediate));
        }
        Ok(learned_sides)
    }
}

pub(super) fn order_guards(
    leg: &Leg,
    times: &InputTimes,
    regions: Option<&[crate::outcome::observation::FixingRegion]>,
    issued: Stamp,
    mut deadline: u64,
) -> Result<(Vec<QuoteGuard>, u64), String> {
    let mut guards = Vec::new();
    if let Some(quote) = &leg.quote {
        guards.extend_from_slice(&quote.guards);
    } else if !leg.mode.immediate() {
        let listing = Agreement::of(Name::of(&leg.listing.0, &leg.listing.1));
        let touch = times
            .makers
            .get(leg.origin.as_str(), &leg.listing)
            .ok_or("maker lacks priced book")?;
        guards.push(touch.guard(&leg.origin, listing, leg.side, &leg.limit)?);
    }
    if let Some(regions) = regions {
        let mut active = regions.iter().filter(|r| r.contains(&r.reference));
        let branch = active
            .next()
            .ok_or("reference outside certified fixing regions")?;
        if active.next().is_some() {
            return Err("overlapping fixing guards at reference".into());
        }
        let next_ms = u64::try_from(branch.next_sample_ms).map_err(|_| "invalid sample clock")?;
        let remaining = Duration::from_millis(next_ms)
            .checked_sub(Duration::from_nanos(issued.wall_ns))
            .ok_or("fixing guard expired at valuation")?;
        let remaining = u64::try_from(remaining.as_nanos())
            .map_err(|_| "sample clock overflow")?
            .checked_sub(1)
            .ok_or("sample at valuation instant")?;
        let last = issued
            .monotonic_ns
            .checked_add(remaining)
            .ok_or("sample deadline overflow")?;
        if last == 0 {
            return Err("sample deadline collides with unset wire deadline".into());
        }
        deadline = if deadline == 0 {
            last
        } else {
            deadline.min(last)
        };
        guards.push(branch.guard.clone());
    }
    Ok((guards, deadline))
}
