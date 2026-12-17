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
    socket: Option<Socket>,
    revision: u64,
    observed: Option<u64>,
    alone: Modes,
    joint: Modes,
}

#[derive(Default)]
pub(super) struct Index {
    native: HashMap<String, HashMap<Key, Native>>,
    touches: Touches,
    revision: u64,
    sockets: HashMap<String, HashMap<Socket, Option<u64>>>,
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
            self.touches = Arc::default();
        }
        // A timed-out solver may still own the last touches. Rebuild lazily
        // rather than cloning its entire snapshot or sharing mutable state.
        let mut touches = std::mem::take(&mut self.touches);
        if Arc::get_mut(&mut touches).is_none() {
            touches = Arc::default();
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
        self.sockets.clear();
        self.revision = delta.revision;
        self.reads = 0;
        self.visited = 0;
        self.checked = 0;
        touches
    }

    pub(super) fn finish(&mut self, touches: &Touches) {
        self.touches = Arc::clone(touches);
    }

    pub(super) fn check(
        &mut self,
        (origin, listing): (&str, &Key),
        books: &BookIndex,
        immediate: bool,
        bid: bool,
        joint: bool,
        evaluate: impl FnOnce(Option<u64>) -> Result<usize, String>,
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
                by_listing.entry(listing.clone()).or_insert_with(|| Native {
                    socket: books.clocks.continuity(&key),
                    revision: 0,
                    observed: None,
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
                Some(socket) => {
                    let origin_sockets = match self.sockets.get_mut(origin) {
                        Some(map) => map,
                        None => self.sockets.entry(origin.to_owned()).or_default(),
                    };
                    *origin_sockets.entry(socket).or_insert_with(read)
                }
                None => read(),
            };
            row.alone = Modes::default();
            row.joint = Modes::default();
            row.revision = self.revision;
        }
        let modes = if joint { &mut row.joint } else { &mut row.alone };
        let result = if immediate {
            &mut modes.immediate
        } else if bid {
            &mut modes.bid
        } else {
            &mut modes.ask
        };
        result
            .get_or_insert_with(|| {
                self.checked += 1;
                evaluate(row.observed)
            })
            .clone()
    }
}
