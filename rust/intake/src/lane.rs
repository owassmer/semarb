//! The market lane: a capture's one market, applied apart from the fold that decides each step.
//!
//! The fold applies every receipt's ledger halves and publishes its step, books and all, as it
//! always has; the lane follows the published steps and applies their market halves
//! ([`view::Lane`]). So no book frame is applied on the fold's thread, and the steps, the chain,
//! the ring and the ops store are what they were. A read of the state that needs the market (an
//! order's admission, a forecast's books, a walk closing the RFQs it did not list) waits until
//! the lane holds every step before the cut it reads at, then borrows the lane's market for the
//! read: it reads the market the fold would have held there, exactly.
mod ends;
pub use ends::ListingEnds;

use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock};

use view::encoding::Encoded;
use tape::shm::cells::Cells as BookCells;
use tape::shm::changes::{Change, Made};
use view::{Event, Folded, Lane, Market, Op, Transition, View};

use crate::guards::GuardBook;

/// A cell fact at the authority's original receipt, retained across a delayed delivery.
#[derive(serde::Serialize, serde::Deserialize)]
pub enum Mark {
    Origin(String, u64, bool),
    End(view::Key),
}

/// Publish a complete mark batch in delivery order. An ending whose slot is
/// not allocated yet is still terminal, but does not invent a publication.
pub fn publish_marks(books: &BookCells, made: Made, items: Vec<Mark>) -> std::io::Result<()> {
    if made.stream_id != 0 {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "socket cannot issue authority marks"));
    }
    let mut changes = Vec::new();
    for item in items {
        match item {
            Mark::Origin(name, epoch, halted) => {
                let (slot, cell_seq) = books.origin(&name, epoch, halted)?;
                changes.push(Change::Origin { slot, cell_seq, halted });
            }
            Mark::End((registry, code)) => {
                changes.extend(books.end_listing(&registry, &code).into_iter().map(|slot| Change::Ended { slot }));
            }
        }
    }
    if !changes.is_empty() {
        books.changes().publish(made, &changes)?;
    }
    Ok(())
}

/// The lane's market and how far it has applied, shared by the thread that applies it and the
/// fold that borrows it.
pub struct MarketLane {
    held: Mutex<Held>,
    applied: Condvar,
    /// The resting orders' guards, checked against the market after each step it applies.
    guards: OnceLock<Arc<GuardBook>>,
    /// The marks the lane puts beside the cells after each step.
    cells: OnceLock<Mutex<CellMarks>>,
}

/// The two kinds of marks have one writer each. With a dedicated custody fold
/// it owns maintenance and the market lane continues to own listing ends.
pub struct CellMarks {
    origins: bool,
    listings: bool,
    books: Arc<BookCells>,
    /// What the step being published changed, published to the change feed as one run.
    run: Vec<Change>,
}

impl CellMarks {
    /// Publish maintenance from the custody view as each step is admitted.
    pub fn custody(books: Arc<BookCells>) -> Self {
        Self { books, origins: true, listings: false, run: Vec::new() }
    }

    pub fn apply_custody(&mut self, view: &View, transition: &Transition) {
        self.publish(transition, |origin| view.origin_state(origin).epoch);
    }

    fn publish(&mut self, transition: &Transition, epoch: impl Fn(&str) -> u64) {
        let (cut, stamp) = (transition.cut, transition.stamp);
        for op in &transition.ops {
            let Op::Apply { event, .. } = op else { continue };
            if let Event::Maintenance { origin, active } = event {
                if !self.origins {
                    continue;
                }
                match self.books.origin(origin, epoch(origin), *active) {
                    Ok((slot, cell_seq)) => self.run.push(Change::Origin { slot, cell_seq, halted: *active }),
                    Err(why) => {
                        self.books.changes().discontinue(format!("capture: book cells: {origin}'s halt has no mark: {why}"));
                    }
                }
            }
            if !self.listings {
                continue;
            }
            if let Some(listing) = event.ends() {
                let id = listing.id();
                for slot in self.books.end_listing(id.registry(), id.code()) {
                    self.run.push(Change::Ended { slot });
                }
            }
        }
        if self.run.is_empty() {
            return;
        }
        // What this step changed, as one run: no socket read it, so no stream is stated.
        let made = Made { receipt: cut, stream_id: 0, wall_ns: stamp.wall_ns, monotonic_ns: stamp.monotonic_ns };
        if let Err(why) = self.books.changes().publish(made, &self.run) {
            self.books.changes().discontinue(format!("capture: change feed: the changes of step {cut} were not published: {why}"));
        }
        self.run.clear();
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

    /// From the next step on, put each origin's halt and each listing's end beside `books`'
    /// cells, which the sockets write, where the guards, the quoter and decide read them in
    /// shared memory. Set once.
    pub fn publish_cells(&self, books: Arc<BookCells>) {
        self.publish_market_marks(books, true);
    }

    /// A dedicated custody fold publishes origins when the lane publishes only listings.
    pub fn publish_market_marks(&self, books: Arc<BookCells>, origins: bool) {
        let cells = CellMarks { books, origins, listings: true, run: Vec::new() };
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
            cells.lock().expect("book cells poisoned").publish(transition, |origin| held.lane.origin(origin).epoch);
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
    use exact::name::{Agreement, Scoped};
    use tape::shm::cells::{CellBook, CellRead, CellsReader, NO_BOOK};
    use view::Stamp;

    fn step(cut: u64, ops: Vec<Op>) -> Transition {
        Transition { cut, stamp: Stamp { wall_ns: cut * 1_000, monotonic_ns: cut }, ops }
    }

    fn apply(event: Event) -> Op {
        Op::Apply { event, sequenced: false, sending_wall_ns: None }
    }

    #[test]
    fn a_lagging_market_lane_cannot_undo_custodys_latest_epoch() {
        let file = std::env::temp_dir().join(format!("semarb-custody-marks-{}", std::process::id()));
        let books = Arc::new(BookCells::create(&file, 1).expect("cells"));
        let mut custody = Folded::default();
        let mut marks = CellMarks::custody(Arc::clone(&books));
        let lane = MarketLane::new(Market::default(), &custody.view, 0);
        lane.publish_market_marks(Arc::clone(&books), false);
        let slot = books.origin("kalshi", 0, false).expect("origin").0;
        let halt = step(1, vec![apply(Event::Maintenance { origin: "kalshi".to_owned(), active: true })]);
        let resume = step(2, vec![apply(Event::Maintenance { origin: "kalshi".to_owned(), active: false })]);
        custody.apply_transition(&halt);
        marks.apply_custody(&custody.view, &halt);
        assert!(books.origin_state(slot).1);
        custody.apply_transition(&resume);
        marks.apply_custody(&custody.view, &resume);
        assert_eq!(books.origin_state(slot), (1, false));
        lane.apply(&halt);
        assert_eq!(books.origin_state(slot), (1, false));
        let _ = std::fs::remove_file(&file);
        let _ = std::fs::remove_file(file.with_extension("changes"));
    }

    #[test]
    fn the_lane_marks_an_origins_halt_and_a_listings_end_beside_the_books_on_the_change_feed() {
        let file = std::env::temp_dir().join(format!("semarb-lane-cells-{}", std::process::id()));
        let books = Arc::new(BookCells::create(&file, 1).expect("cells"));
        let lane = MarketLane::new(Market::default(), &View::default(), 0);
        lane.publish_cells(Arc::clone(&books));
        // The sockets write the books.
        let book = CellBook { book_sequence: 41, receipt: 5, epoch: 0, wall_ns: 5_000, monotonic_ns: 5, stream_id: 77, bid_scales: (0, 0), ask_scales: (0, 0), flags: 0, bids: &[(40, 10)], asks: &[(45, 7)] };
        let a = books.slot("kalshi", b"kalshi market", b"A").expect("slot");
        let x = books.slot("okx", b"okx instrument", b"X").expect("slot");
        books.write(a, &book).expect("write");
        books.write(x, &book).expect("write");
        let mut reader = CellsReader::open(&file).expect("reader");
        let mut out = CellRead::default();
        let read = |reader: &mut CellsReader, out: &mut CellRead, slot| {
            assert!(reader.read(slot, out));
            (out.flags & NO_BOOK, out.bids.len())
        };
        assert_eq!(read(&mut reader, &mut out, a), (0, 1));
        // Kalshi's maintenance halts its books and no other origin's, until it ends.
        lane.apply(&step(6, vec![apply(Event::Maintenance { origin: "kalshi".to_owned(), active: true })]));
        assert_eq!(read(&mut reader, &mut out, a), (NO_BOOK, 0));
        assert_eq!(read(&mut reader, &mut out, x), (0, 1));
        lane.apply(&step(7, vec![apply(Event::Maintenance { origin: "kalshi".to_owned(), active: false })]));
        assert_eq!(read(&mut reader, &mut out, a), (NO_BOOK, 0));
        let book = CellBook { epoch: 1, ..book };
        books.write(a, &book).expect("snapshot after maintenance");
        assert_eq!(read(&mut reader, &mut out, a), (0, 1));
        // A listing's end is for good, on every origin's book of it and any named later.
        let ended = Agreement::of(Scoped::of(b"kalshi market", b"A"));
        lane.apply(&step(8, vec![apply(Event::SettlementFinalized { listing: ended })]));
        assert_eq!(read(&mut reader, &mut out, a), (NO_BOOK, 0));
        books.write(a, &book).expect("write");
        assert_eq!(read(&mut reader, &mut out, a), (NO_BOOK, 0));
        let later = books.slot("polymarket-us", b"kalshi market", b"A").expect("slot");
        books.write(later, &book).expect("write");
        assert_eq!(read(&mut reader, &mut out, later), (NO_BOOK, 0));
        // Each step's marks are on the change feed as that step's run, with no stream.
        let mut feed = tape::shm::changes::ChangesReader::open_oldest(&file.with_extension("changes")).expect("the change feed");
        let mut out = Vec::new();
        let mut runs = Vec::new();
        while feed.next(&mut out) == Ok(true) {
            runs.push((out[0].made.receipt, out.iter().map(|taken| taken.change).collect::<Vec<_>>()));
            assert!(out.iter().all(|taken| taken.made.stream_id == 0 && taken.made.receipt == out[0].made.receipt));
        }
        let origin = books.origin("kalshi", 0, false).expect("the origin's slot").0;
        assert_eq!(runs.len(), 3, "one run for each step that changed a cell: {runs:?}");
        assert!(matches!(runs[0].1[..], [tape::shm::changes::Change::Origin { slot, halted: true, .. }] if slot == origin) && runs[0].0 == 6, "the halt: {:?}", runs[0]);
        assert!(matches!(runs[1].1[..], [tape::shm::changes::Change::Origin { slot, halted: false, .. }] if slot == origin) && runs[1].0 == 7, "its end: {:?}", runs[1]);
        assert!(matches!(runs[2].1[..], [tape::shm::changes::Change::Ended { slot }] if slot == a) && runs[2].0 == 8, "the listing's end: {:?}", runs[2]);
        let _ = std::fs::remove_file(&file);
        let _ = std::fs::remove_file(file.with_extension("changes"));
        for kind in ['d', 'n', 'l'] {
            let _ = std::fs::remove_file(format!("{}.{kind}0", file.display()));
        }
    }
}
