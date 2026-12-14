//! The market lane: a capture's one market, applied apart from the fold that decides each step.
//!
//! The fold applies every receipt's ledger halves and publishes its step, books and all, as it
//! always has; the lane follows the published steps and applies their market halves
//! ([`view::Lane`]). So no book frame is applied on the fold's thread, and the steps, the chain,
//! the ring and the ops store are what they were. A read of the state that needs the market (an
//! order's admission, a forecast's books, a walk closing the RFQs it did not list) waits until
//! the lane holds every step before the cut it reads at, then borrows the lane's market for the
//! read: it reads the market the fold would have held there, exactly.
use std::collections::HashMap;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock};

use view::encoding::Encoded;
use tape::shm::cells::{CellBook, CellsWriter, NOT_INTEGER, NO_BOOK, NO_SEQUENCE};
use exact::name::Agreement;
use view::{Event, Folded, Lane, Market, Op, Transition, View};

use crate::guards::GuardBook;

/// The lane's market and how far it has applied, shared by the thread that applies it and the
/// fold that borrows it.
pub struct MarketLane {
    held: Mutex<Held>,
    applied: Condvar,
    /// The resting orders' guards, checked against the market after each step it applies.
    guards: OnceLock<Arc<GuardBook>>,
    /// The books' cells in shared memory, published after each step it applies.
    cells: OnceLock<Mutex<Cells>>,
}

/// The cells the lane publishes: the writer, each origin's books it has published (so a
/// retirement or a halt of an origin reaches every one), and buffers reused for every write.
struct Cells {
    writer: CellsWriter,
    by_origin: HashMap<String, Vec<(Agreement, u32)>>,
    published: usize,
    depth: usize,
    bids: Vec<(i64, i64)>,
    asks: Vec<(i64, i64)>,
    refused: bool,
}

impl Cells {
    /// Publish the book of `listing` on `origin` as `market` holds it after the step at `cut`.
    fn book(&mut self, market: &Market, origin: &str, listing: &Agreement, cut: u64, stamp_ns: u64) {
        let id = listing.id();
        let slot = match self.writer.slot(origin, id.registry(), id.code()) {
            Ok(slot) => slot,
            Err(why) => {
                // A book with no cell is read from the fold's ladder; the refusal is said once.
                if !self.refused {
                    eprintln!("capture: book cells: {origin} {:?} has no cell: {why}", String::from_utf8_lossy(id.code()));
                    self.refused = true;
                }
                return;
            }
        };
        if matches!(usize::try_from(slot), Ok(slot) if slot == self.published) {
            self.published += 1;
            self.by_origin.entry(origin.to_owned()).or_default().push((listing.clone(), slot));
        }
        self.bids.clear();
        self.asks.clear();
        let book = market.cell_of(origin, listing).and_then(|cell| cell.book.as_ref());
        // A venue that states no sequence for a book says so in the cell's flags.
        let sequence = |book: &view::SocketBook| match book.last_sequence {
            Some(sequence) => (sequence, 0),
            None => (0, NO_SEQUENCE),
        };
        let (flags, bid_scales, ask_scales, (book_sequence, unsequenced), epoch) = match book {
            None => (NO_BOOK, (0, 0), (0, 0), (0, NO_SEQUENCE), 0),
            Some(book) => match (book.bids.units(), book.asks.units()) {
                (Some((bid_price, bid_qty, bids)), Some((ask_price, ask_qty, asks))) => {
                    // One level past the cell's depth tells the writer the side overflows.
                    self.bids.extend(bids.take(self.depth + 1));
                    self.asks.extend(asks.take(self.depth + 1));
                    (0, (bid_price, bid_qty), (ask_price, ask_qty), sequence(book), book.epoch)
                }
                (None, _) | (_, None) => (NOT_INTEGER, (0, 0), (0, 0), sequence(book), book.epoch),
            },
        };
        self.writer.write(
            slot,
            &CellBook {
                book_sequence,
                receipt: cut,
                epoch,
                stamp_ns,
                bid_scales,
                ask_scales,
                flags: flags | unsequenced,
                bids: &self.bids,
                asks: &self.asks,
            },
        );
    }

    /// Publish every book of `origin` (or of every origin), after a step that retired or halted
    /// them.
    fn origin(&mut self, market: &Market, origin: Option<&str>, cut: u64, stamp_ns: u64) {
        let books: Vec<(String, Agreement)> = self
            .by_origin
            .iter()
            .filter(|(name, _)| origin.is_none_or(|wanted| wanted == name.as_str()))
            .flat_map(|(name, books)| books.iter().map(move |(listing, _)| (name.clone(), listing.clone())))
            .collect();
        for (name, listing) in books {
            self.book(market, &name, &listing, cut, stamp_ns);
        }
    }

    /// Publish what `transition` changed: each book it stated, and every book a retirement or a
    /// halt in it reached.
    fn publish(&mut self, market: &Market, transition: &Transition) {
        let (cut, stamp_ns) = (transition.cut, transition.stamp.wall_ns);
        for op in &transition.ops {
            match op {
                Op::Apply { event, .. } => {
                    if let Event::BookSnapshot { origin, listing, .. } | Event::BookUpdates { origin, listing, .. } = event {
                        self.book(market, origin, listing, cut, stamp_ns);
                    } else if let Event::Maintenance { origin, active: true } = event {
                        self.origin(market, Some(origin.as_str()), cut, stamp_ns);
                    }
                }
                Op::RetireSubscription { origin, listing, .. } => self.book(market, origin, listing, cut, stamp_ns),
                Op::RetireStreamBooks { origin, .. } => self.origin(market, Some(origin.as_str()), cut, stamp_ns),
                Op::RetireSessionBooks => self.origin(market, None, cut, stamp_ns),
                Op::Advance
                | Op::DesignateAccount { .. }
                | Op::Observation(_)
                | Op::DecisionReceipt { .. }
                | Op::OrderEntered { .. }
                | Op::LiquidityReservation { .. }
                | Op::BindEntry { .. }
                | Op::RetireKeeperStream { .. }
                | Op::KeeperDelivery(_)
                | Op::HistoryRevision { .. } => {}
            }
        }
    }
}

struct Held {
    lane: Lane,
    /// One past the last step the lane has applied.
    next: u64,
    /// No further step will reach the lane.
    ended: bool,
}

impl MarketLane {
    /// A lane holding `market`, the market of a fold whose ledger is `view` and which holds every
    /// step before `next`.
    pub fn new(market: Market, view: &View, next: u64) -> MarketLane {
        MarketLane {
            held: Mutex::new(Held {
                lane: Lane::of(market, view),
                next,
                ended: false,
            }),
            applied: Condvar::new(),
            guards: OnceLock::new(),
            cells: OnceLock::new(),
        }
    }

    /// Publish every book this lane changes, from the next step on, into `writer`'s cells of
    /// `depth` levels a side, where the guards, the quoter and decide read them in shared memory.
    /// Set once.
    pub fn publish_cells(&self, writer: CellsWriter, depth: u16) {
        let cells = Cells {
            writer,
            by_origin: HashMap::new(),
            published: 0,
            depth: usize::from(depth),
            bids: Vec::new(),
            asks: Vec::new(),
            refused: false,
        };
        // A second writer is refused; the first stands, and capture gives one.
        let _ = self.cells.set(Mutex::new(cells));
    }

    /// Check `guards` after every step from the next one on ([`GuardBook::check`]). Set once.
    pub fn guard_with(&self, guards: Arc<GuardBook>) {
        // A second book is refused; the first stands, and capture gives one.
        let _ = self.guards.set(guards);
    }

    fn lock(&self) -> MutexGuard<'_, Held> {
        self.held.lock().expect("market lane poisoned")
    }

    /// Apply one published step's market halves. The lane's own thread calls this for every
    /// step, in order.
    pub fn apply(&self, transition: &Transition) {
        let mut held = self.lock();
        held.lane.apply_transition(transition);
        // A guard is checked against the market at this step's cut, before any later step moves
        // it, and on this thread: a breach goes to the boundary with no read of the fold.
        if let Some(guards) = self.guards.get() {
            guards.check(&held.lane.market, transition);
        }
        if let Some(cells) = self.cells.get() {
            cells.lock().expect("book cells poisoned").publish(&held.lane.market, transition);
        }
        if let Some(next) = transition.cut.checked_add(1) {
            held.next = held.next.max(next);
        }
        drop(held);
        self.applied.notify_all();
    }

    /// No further step will reach the lane: a read waiting for one is let go with the market as
    /// it stands.
    pub fn end(&self) {
        self.lock().ended = true;
        self.applied.notify_all();
    }

    /// Run `read` on `folded` with the lane's market in the place of the fold's, once the lane
    /// has applied every step before `through`. The lane applies nothing while `read` runs.
    pub fn lend<R>(&self, through: u64, folded: &mut Folded, read: impl FnOnce(&Folded) -> R) -> R {
        let mut held = self.lock();
        while held.next < through && !held.ended {
            held = self.applied.wait(held).expect("market lane poisoned");
        }
        std::mem::swap(&mut folded.market, &mut held.lane.market);
        let answer = read(folded);
        std::mem::swap(&mut folded.market, &mut held.lane.market);
        answer
    }

    /// The lane's market as it is once the lane has applied every step before `through`,
    /// encoded: the market half of a snapshot there. The lane applies nothing while it encodes.
    /// A lane that ended short of `through` holds another market than that, and says how far it
    /// got instead.
    pub fn encode_through(&self, through: u64) -> Result<Vec<u8>, u64> {
        let mut held = self.lock();
        while held.next < through && !held.ended {
            held = self.applied.wait(held).expect("market lane poisoned");
        }
        if held.next != through {
            return Err(held.next);
        }
        let mut out = Vec::new();
        held.lane.market.encode(&mut out);
        Ok(out)
    }

    /// The lane's market, for a fold that takes it back; the lane is left holding none.
    pub fn take_market(&self) -> Market {
        std::mem::replace(&mut self.lock().lane.market, Market::apart())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::Scoped;
    use exact::num::Q;
    use exact::schema::{BookExtent, BookLevel};
    use tape::shm::cells::{CellRead, CellsReader, OVERFLOW};
    use view::Stamp;

    fn step(cut: u64, ops: Vec<Op>) -> Transition {
        Transition { cut, stamp: Stamp { wall_ns: cut * 1_000, monotonic_ns: cut }, ops }
    }

    fn snapshot(listing: &Agreement, bids: &[(u64, u64)], asks: &[(u64, u64)]) -> Op {
        let level = |(price, qty): &(u64, u64)| BookLevel { price: Q::from_u64(*price), qty: Q::from_u64(*qty) };
        Op::Apply {
            event: Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                stream_id: 1,
                listing: listing.clone(),
                extent: BookExtent::Full,
                bids: bids.iter().map(level).collect(),
                asks: asks.iter().map(level).collect(),
                sequence: Some(41),
            },
            sequenced: false,
            sending_wall_ns: None,
        }
    }

    #[test]
    fn every_book_the_lane_changes_is_in_its_cell_as_the_market_holds_it() {
        let file = std::env::temp_dir().join(format!("semarb-lane-cells-{}", std::process::id()));
        let lane = MarketLane::new(Market::default(), &View::default(), 0);
        lane.publish_cells(CellsWriter::create(&file, 8, 2, 1).expect("cells"), 2);
        let (a, b) = (
            Agreement::of(Scoped::of(b"kalshi market", b"A")),
            Agreement::of(Scoped::of(b"kalshi market", b"B")),
        );
        lane.apply(&step(5, vec![snapshot(&a, &[(40, 10), (39, 5), (38, 1)], &[(45, 7)])]));
        lane.apply(&step(6, vec![snapshot(&b, &[(10, 1)], &[(90, 1)])]));
        let mut reader = CellsReader::open(&file).expect("reader");
        let mut out = CellRead::default();
        let slot = reader.slot("kalshi", b"kalshi market", b"A").expect("A has a cell");
        assert!(reader.read(slot, &mut out));
        assert_eq!(out.bids, vec![(40, 10), (39, 5)], "the best two levels of three");
        assert_eq!(out.asks, vec![(45, 7)]);
        assert_eq!((out.receipt, out.stamp_ns, out.book_sequence), (5, 5_000, 41));
        assert_eq!(out.flags & OVERFLOW, OVERFLOW);
        // A retired session leaves every published book with no book.
        lane.apply(&step(7, vec![Op::RetireSessionBooks]));
        for code in [&b"A"[..], &b"B"[..]] {
            let slot = reader.slot("kalshi", b"kalshi market", code).expect("a cell");
            assert!(reader.read(slot, &mut out));
            assert_eq!((out.flags & NO_BOOK, out.receipt, out.bids.len()), (NO_BOOK, 7, 0));
        }
        let _ = std::fs::remove_file(&file);
    }
}
