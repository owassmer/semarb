//! Book evidence may survive a read. The socket clock and all admission
//! decisions are read again on each cut, even on an unchanged book.
use super::{BookIndex, Key, MakerTouch};
use std::{collections::HashMap, sync::Arc};

type Book = (String, Key);
type Socket = (u64, u64);
pub(super) type Touches = Arc<HashMap<Book, MakerTouch>>;
type Check = Option<Result<usize, String>>;

struct Native {
    socket: Option<Socket>,
    revision: u64,
    observed: Option<u64>,
    immediate: Check,
    bid: Check,
    ask: Check,
}

#[derive(Default)]
pub(super) struct Index {
    native: HashMap<Book, Native>,
    touches: Touches,
    revision: u64,
    sockets: HashMap<String, HashMap<Socket, Option<u64>>>,
    pub(super) changed: usize,
    pub(super) reads: usize,
    pub(super) visited: usize,
    pub(super) checked: usize,
}

impl Index {
    pub(super) fn begin(
        &mut self,
        market: &view::Market,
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
            let cell = &market.cells()[slot];
            let key = (cell.origin.clone(), view::scoped_key(cell.listing.id()));
            self.changed += usize::from(self.native.remove(&key).is_some());
            rows.remove(&key);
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
        key: &Book,
        books: &BookIndex,
        immediate: bool,
        bid: bool,
        evaluate: impl FnOnce(Option<u64>) -> Result<usize, String>,
    ) -> Result<usize, String> {
        self.visited += 1;
        let row = match self.native.get_mut(key) {
            Some(row) => row,
            None => self.native.entry(key.clone()).or_insert_with(|| Native {
                socket: books.clocks.continuity(key),
                revision: 0,
                observed: None,
                immediate: None,
                bid: None,
                ask: None,
            }),
        };
        if row.revision != self.revision {
            let mut read = || {
                self.reads += 1;
                books.observed(key)
            };
            row.observed = match row.socket {
                Some(socket) => {
                    let origin = self.sockets.entry(key.0.clone()).or_default();
                    *origin.entry(socket).or_insert_with(read)
                }
                None => read(),
            };
            row.immediate = None;
            row.bid = None;
            row.ask = None;
            row.revision = self.revision;
        }
        let result = if immediate {
            &mut row.immediate
        } else if bid {
            &mut row.bid
        } else {
            &mut row.ask
        };
        result
            .get_or_insert_with(|| {
                self.checked += 1;
                evaluate(row.observed)
            })
            .clone()
    }
}
