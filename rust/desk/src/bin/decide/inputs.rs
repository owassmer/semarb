//! Book evidence may survive a read. The socket clock and all admission
//! decisions are read again on each cut, even on an unchanged book.
use super::{BookIndex, Key, MakerTouch};
use std::{
    collections::HashMap,
    hash::{Hash, Hasher},
    sync::Arc,
};

type Book = (String, Key);
type Socket = (u64, u64);
// classified(measured_machine): 256 CoW shards per origin (~650 entries/shard at 168k books) so concurrent search workers never wipe alone_cached
const TOUCH_SHARDS: usize = 256;

fn touch_shard(key: &Key) -> usize {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    key.hash(&mut h);
    let mask = u64::try_from(TOUCH_SHARDS - 1).expect("shard mask fits u64");
    usize::try_from(h.finish() & mask).expect("shard index fits usize")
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

/// Each mode's check, alone and as one leg of a simultaneous multi-leg take:
/// the joint take holds its legs to their evidence's age, the lone leg does not.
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
    // Monotonic cut timestamp at which `alone_cached` was verified for a clean, non-obs book.
    // Whenever `!dirty && !is_obs && issued_ns >= alone_valid_at` and the book's observed clock
    // remains `<= issued_ns`, lone-leg admission depends solely on `start == at` and the unchanged
    // touch, skipping per-book `books.observed` lookups on unsequenced books and `require_current_inner`.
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
    pub(super) changed: usize,
    pub(super) reads: usize,
    pub(super) visited: usize,
    pub(super) checked: usize,
}

impl Index {
    /// Start a valuation's input checks: forget every touch of a slot the menu delta changed.
    /// `name` names a slot's book.
    pub(super) fn begin<'a>(
        &mut self,
        name: impl Fn(usize) -> Option<&'a Book>,
        delta: &desk::outcome::menu::MenuDelta,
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
        // Sharded CoW clone: concurrent search workers may still own the previous cut's `Touches`;
        // cloning `Arc` shard handles per origin takes microseconds and preserves `alone_cached`
        // across all ~210k unaffected quiet books instead of wiping the universe.
        let mut touches = self.touches.clone();
        self.changed = 0;
        self.last = None;
        for &slot in &delta.changed_slots {
            if self.native.is_empty() && touches.is_empty() {
                break;
            }
            let Some((origin, listing)) = name(slot) else { continue };
            if let Some(by_listing) = self.native.get(origin) {
                if let Some(&idx) = by_listing.get(listing) {
                    if !self.rows[idx].dirty {
                        self.rows[idx].dirty = true;
                        self.changed += 1;
                    }
                }
            }
            touches.remove(origin, listing);
        }
        self.socket_obs.fill(None);
        self.revision = delta.revision;
        self.issued_ns = issued_ns;
        self.next_slot = 0;
        self.reads = 0;
        self.visited = 0;
        self.checked = 0;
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

    #[cfg(test)]
    pub(super) fn check(
        &mut self,
        key: (&str, &Key),
        books: &BookIndex,
        immediate: bool,
        bid: bool,
        joint: bool,
        evaluate: impl FnOnce(Option<u64>) -> Result<usize, String>,
    ) -> Result<usize, String> {
        self.check_with(
            key,
            books,
            immediate,
            bid,
            joint,
            || false,
            |observed, _, _, _| evaluate(observed).map(|slot| (slot, None)),
        )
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
        evaluate: impl FnOnce(Option<u64>, bool, Option<(bool, bool)>, usize) -> Result<(usize, Option<(bool, bool)>), String>,
    ) -> Result<usize, String> {
        self.visited += 1;
        let hit_last = match self.last {
            Some(idx) if self.rows[idx].key.0 == origin && self.rows[idx].key.1 == *listing => {
                Some(idx)
            }
            Some(_) | None => None,
        };
        let row_idx = match hit_last {
            Some(idx) => idx,
            None => {
                let by_listing = match self.native.get_mut(origin) {
                    Some(map) => map,
                    None => self.native.entry(origin.to_owned()).or_default(),
                };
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
            // Share a socket clock only where the venue sequences deliveries on the stream;
            // unsequenced books (e.g. Polymarket US ws/markets) stand strictly on their own stamp.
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
        // Fast path across cuts for unchanged, non-observation lone legs: `start == at`,
        // `observed <= issued_ns`, and `maker_sides` did not change, so skip both per-book
        // `books.observed` lookups (on unsequenced books) and `require_current_inner` across the
        // ~200k quiet tail. Sequenced shared-socket books still check their O(1) per-socket clock.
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
                            self.reads += 1;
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
                        self.reads += 1;
                        let obs = books.observed(&row.key);
                        self.socket_obs[sid] = Some(obs);
                        obs
                    }
                },
                None => {
                    self.reads += 1;
                    books.observed(&row.key)
                }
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
        self.checked += 1;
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
        if !joint && !row_obs && self.issued_ns > 0 && observed.is_some_and(|obs| obs <= self.issued_ns) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use exact::num::Q;
    use view::Folded;

    #[test]
    fn inputs_preserves_alone_cache_while_concurrent_worker_holds_touches_arc() {
        let mut index = Index::default();
        let books = BookIndex::at(&Folded::default());
        let listing_a: Key = (b"polymarket-us market".to_vec(), b"QUIET-A".to_vec());
        let listing_b: Key = (b"polymarket-us market".to_vec(), b"DIRTY-B".to_vec());
        let mut delta1 = desk::outcome::menu::MenuDelta::default();
        delta1.revision = 1;
        delta1.parent = None;
        let mut touches1 = index.begin(|_| None, &delta1, 1_000);
        touches1.insert(
            "polymarket-us".into(),
            listing_a.clone(),
            MakerTouch { bid: Some(Q::one()), ask: Some(Q::one()) },
        );
        touches1.insert(
            "polymarket-us".into(),
            listing_b.clone(),
            MakerTouch { bid: Some(Q::one()), ask: Some(Q::one()) },
        );
        let mut evals_a = 0usize;
        let mut evals_b = 0usize;
        let _ = index
            .check_with(("polymarket-us", &listing_a), &books, false, true, false, || false, |_, _, _, slot| {
                evals_a += 1;
                Ok((slot, Some((true, true))))
            })
            .unwrap();
        let _ = index
            .check_with(("polymarket-us", &listing_b), &books, false, true, false, || false, |_, _, _, slot| {
                evals_b += 1;
                Ok((slot, Some((true, true))))
            })
            .unwrap();
        index.rows[0].alone_valid_at = 1_000;
        index.rows[0].alone_cached.set(false, true, Ok(()));
        index.rows[1].alone_valid_at = 1_000;
        index.rows[1].alone_cached.set(false, true, Ok(()));
        index.finish(&touches1);

        // Hold an active clone simulating an in-flight background search worker.
        let held_by_worker = touches1.clone();
        assert!(held_by_worker.get("polymarket-us", &listing_a).is_some());

        let mut delta2 = desk::outcome::menu::MenuDelta::default();
        delta2.revision = 2;
        delta2.parent = Some(1);
        delta2.changed_slots.insert(1);
        let name_b = ("polymarket-us".to_owned(), listing_b.clone());
        let touches2 = index.begin(|slot| (slot == 1).then_some(&name_b), &delta2, 2_000);
        // Dirty B was removed from `touches2` while `held_by_worker` retains its immutable snapshot,
        // and quiet A stayed in `touches2` AND kept its `alone_cached` hit (0 re-evaluations!).
        assert!(touches2.get("polymarket-us", &listing_b).is_none());
        assert!(held_by_worker.get("polymarket-us", &listing_b).is_some());
        assert!(touches2.get("polymarket-us", &listing_a).is_some());
        let _ = index
            .check_with(("polymarket-us", &listing_a), &books, false, true, false, || false, |_, _, _, slot| {
                evals_a += 1;
                Ok((slot, Some((true, true))))
            })
            .unwrap();
        assert_eq!(evals_a, 1, "quiet book must reuse alone_cached while worker holds Touches clone");

        // Adversarial control: dirty book B MUST re-evaluate on cut 2 instead of reusing stale cache.
        let _ = index
            .check_with(("polymarket-us", &listing_b), &books, false, true, false, || false, |_, _, _, slot| {
                evals_b += 1;
                Ok((slot, Some((true, true))))
            })
            .unwrap();
        assert_eq!(evals_b, 2, "dirty book must invalidate alone_cached and re-evaluate");
    }
}
