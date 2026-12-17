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
    socket: Option<usize>,
    revision: u64,
    observed: Option<u64>,
    is_obs: bool,
    maker_sides: Option<(bool, bool)>,
    alone: Modes,
    joint: Modes,
}

#[derive(Default)]
pub(super) struct Index {
    native: HashMap<String, HashMap<Key, Native>>,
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
            self.native.clear();
            self.socket_ids.clear();
            self.socket_obs.clear();
            self.touches = Arc::default();
        }
        // A timed-out solver may still own the last touches. Rebuild lazily
        // rather than cloning its entire snapshot or sharing mutable state.
        let mut touches = std::mem::take(&mut self.touches);
        if Arc::get_mut(&mut touches).is_none() {
            touches = Arc::default();
            for by_listing in self.native.values_mut() {
                for row in by_listing.values_mut() {
                    row.maker_sides = None;
                }
            }
        }
        let rows = Arc::get_mut(&mut touches).expect("exclusive touches");
        self.changed = 0;
        for &slot in &delta.changed_slots {
            if self.native.is_empty() && rows.is_empty() {
                break;
            }
            let Some((origin, listing)) = name(slot) else { continue };
            if let Some(by_listing) = self.native.get_mut(origin) {
                self.changed += usize::from(by_listing.remove(listing).is_some());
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
        let by_listing = match self.native.get_mut(origin) {
            Some(map) => map,
            None => self.native.entry(origin.to_owned()).or_default(),
        };
        let row = match by_listing.get_mut(listing) {
            Some(row) => row,
            None => {
                let key = (origin.to_owned(), listing.clone());
                let socket = books.clocks.continuity(&key).map(|sock| {
                    let s_key = (origin.to_owned(), sock);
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
                by_listing.entry(listing.clone()).or_insert_with(|| Native {
                    socket,
                    revision: 0,
                    observed: None,
                    is_obs: false,
                    maker_sides: None,
                    alone: Modes::default(),
                    joint: Modes::default(),
                })
            }
        };
        if row.revision != self.revision {
            let mut read = || {
                self.reads += 1;
                let key = (origin.to_owned(), listing.clone());
                books.observed(&key)
            };
            row.observed = match row.socket {
                Some(sid) => match self.socket_obs[sid] {
                    Some(obs) => obs,
                    None => {
                        let obs = read();
                        self.socket_obs[sid] = Some(obs);
                        obs
                    }
                },
                None => read(),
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
