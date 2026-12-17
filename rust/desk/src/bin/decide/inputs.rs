//! Book evidence may survive a read. The socket clock and all admission
//! decisions are read again on each cut, even on an unchanged book.
use super::{BookIndex, Key, MakerTouch};
use std::{collections::HashMap, sync::Arc};

type Book = (String, Key);
type Socket = (u64, u64);
pub(super) type Touches = Arc<HashMap<String, HashMap<Key, MakerTouch>>>;
type Check = Option<Result<usize, String>>;

/// Each mode's check, alone and as one leg of a simultaneous multi-leg take:
/// the joint take holds its legs to their evidence's age, the lone leg does not.
#[derive(Default)]
struct Modes {
    immediate: Check,
    bid: Check,
    ask: Check,
}

struct Native {
    key: Book,
    socket: Option<usize>,
    revision: u64,
    observed: Option<u64>,
    is_obs: bool,
    dirty: bool,
    maker_sides: Option<(bool, bool)>,
    alone: Modes,
    joint: Modes,
}

#[derive(Default)]
pub(super) struct Index {
    rows: Vec<Native>,
    native: HashMap<String, HashMap<Key, usize>>,
    last: Option<usize>,
    touches: Touches,
    revision: u64,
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
    ) -> Touches {
        if delta.parent.is_none() || self.revision.checked_add(1) != Some(delta.revision) {
            self.rows.clear();
            self.native.clear();
            self.last = None;
            self.socket_ids.clear();
            self.socket_obs.clear();
            self.touches = Arc::default();
        }
        // A timed-out solver may still own the last touches. Rebuild lazily
        // rather than cloning its entire snapshot or sharing mutable state.
        let mut touches = std::mem::take(&mut self.touches);
        if Arc::get_mut(&mut touches).is_none() {
            touches = Arc::default();
            for row in &mut self.rows {
                row.maker_sides = None;
            }
        }
        let rows = Arc::get_mut(&mut touches).expect("exclusive touches");
        self.changed = 0;
        self.last = None;
        for &slot in &delta.changed_slots {
            if self.native.is_empty() && rows.is_empty() {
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
            if let Some(by_listing) = rows.get_mut(origin) {
                by_listing.remove(listing);
            }
        }
        self.socket_obs.fill(None);
        self.revision = delta.revision;
        self.reads = 0;
        self.visited = 0;
        self.checked = 0;
        touches
    }

    pub(super) fn finish(&mut self, touches: &Touches) {
        self.touches = Arc::clone(touches);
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
            |observed, _, _| evaluate(observed).map(|slot| (slot, None)),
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
        evaluate: impl FnOnce(Option<u64>, bool, Option<(bool, bool)>) -> Result<(usize, Option<(bool, bool)>), String>,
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
                            observed: None,
                            is_obs: false,
                            dirty: true,
                            maker_sides: None,
                            alone: Modes::default(),
                            joint: Modes::default(),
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
            row.observed = None;
            row.is_obs = false;
            row.maker_sides = None;
            row.alone = Modes::default();
            row.joint = Modes::default();
            row.dirty = false;
        }
        let row = &mut self.rows[row_idx];
        if row.revision != self.revision {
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
            row.is_obs = is_obs();
            row.alone = Modes::default();
            row.joint = Modes::default();
            row.revision = self.revision;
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
        let (out, learned_sides) = match evaluate(observed, row_obs, maker_sides) {
            Ok((slot, sides)) => (Ok(slot), sides),
            Err(why) => (Err(why), None),
        };
        *result = Some(out.clone());
        if let Some(sides) = learned_sides {
            row.maker_sides = Some(sides);
        }
        out
    }
}
