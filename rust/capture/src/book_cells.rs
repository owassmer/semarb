//! Each socket's books, written to their cells in shared memory by the thread that reads the
//! socket, as it reads each frame.
//!
//! A socket's reader ([`BookReader`]) applies each frame the socket received to that socket's
//! books, by the rules the fold applies the frame by, as integers. The thread then writes every
//! book the frame changed to its cell and checks the guards on it, so a book's cell, and any
//! cancel its guards send, follow the wire with no fold between them. A cell is the socket's own
//! stream applied exactly: the socket's frames, replayed from the tape through the same reader,
//! give the same cell at every receipt. What a socket's frames do not state sits beside the cells
//! as marks with a writer of their own, the market lane: an origin's maintenance, and a
//! listing's end.
//!
//! A book has one writer. The socket that first holds it claims its cell and gives it up when it
//! closes; another socket carrying the same book asks again at its next change, and writes it
//! once the cell is free.

use std::collections::BTreeSet;
use std::sync::Arc;

use codec::message::books::BookReader;
use intake::guards::GuardBook;
use tape::shm::cells::{Cells, NOT_INTEGER};
use tape::shm::changes::{Change, Made};
use view::OriginState;

use crate::AsyncTapeSink;

/// The origin state every frame is read under. A socket's frames state its books, and an
/// origin's maintenance is a mark beside the cells that a reader overlays, so a socket reads its
/// frames under no state of the fold's.
const AS_SENT: OriginState = OriginState { epoch: 0, in_maintenance: false };

/// Whether this socket writes a book's cell.
#[derive(Clone, Copy)]
enum Claim {
    /// Not asked yet.
    Unasked,
    /// This socket writes the slot.
    Writes(u32),
    /// Another socket writes the slot; asked again at the book's next change.
    Held(u32),
    /// The book has no cell.
    NoCell,
}

/// The books one socket holds, and their cells.
pub(crate) struct SocketCells {
    reader: BookReader,
    cells: Arc<Cells>,
    guards: Arc<GuardBook>,
    origin: String,
    stream_id: u64,
    /// By the reader's place of each book.
    claims: Vec<Claim>,
    changed: Vec<usize>,
    bids: Vec<(i64, i64)>,
    asks: Vec<(i64, i64)>,
    /// The receipt the socket last read, and its stamp: where a retirement is stamped.
    last: (u64, tape::clock::Stamp),
    refused: bool,
    /// The cells written for the receipt being read, published to the change feed as one run.
    run: Vec<Change>,
}

impl SocketCells {
    /// The cells of the books a socket `stream_id` of `origin` on `channel` holds: `None` where
    /// the run publishes no cells or the channel states no book.
    pub(crate) fn new(sink: &AsyncTapeSink, origin: &str, channel: &str, account: &str, stream_id: u64) -> Option<Self> {
        let cells = Arc::clone(sink.cells()?);
        let reader = sink.codecs().book_reader(origin, channel, account, stream_id)?;
        Some(Self {
            reader,
            cells,
            guards: Arc::clone(sink.guards()),
            origin: origin.to_owned(),
            stream_id,
            claims: Vec::new(),
            changed: Vec::new(),
            bids: Vec::new(),
            asks: Vec::new(),
            last: (0, tape::clock::Stamp { wall_ns: 0, monotonic_ns: 0 }),
            refused: false,
            run: Vec::new(),
        })
    }

    /// One frame the socket received, sequenced as `receipt` stamped `stamp`: each book it changed,
    /// to its cell. A frame the reader refuses changes no book; the fold reads the same frame and
    /// records the refusal.
    pub(crate) fn frame(&mut self, payload: &[u8], receipt: u64, stamp: tape::clock::Stamp) {
        self.last = (receipt, stamp);
        self.changed.clear();
        match self.reader.read(payload, AS_SENT) {
            Ok(changed) => self.changed.extend_from_slice(changed),
            Err(_) => return,
        }
        let changed = std::mem::take(&mut self.changed);
        for place in &changed {
            self.publish(*place);
        }
        self.changed = changed;
        self.publish_run();
    }

    /// Publish the cells written for the receipt last read, as one run of the change feed.
    fn publish_run(&mut self) {
        let (receipt, stamp) = self.last;
        let made = Made { receipt, stream_id: self.stream_id, wall_ns: stamp.wall_ns, monotonic_ns: stamp.monotonic_ns };
        if let Err(why) = self.cells.changes().publish(made, &self.run) {
            if !self.refused {
                eprintln!("capture: change feed: {}'s changes at {receipt} were not published: {why}", self.origin);
                self.refused = true;
            }
        }
        self.run.clear();
    }

    /// The slot this socket writes the book at `place` in, where it writes it.
    fn claim(&mut self, place: usize) -> Option<u32> {
        if self.claims.len() <= place {
            self.claims.resize(place + 1, Claim::Unasked);
        }
        let claim = match self.claims[place] {
            Claim::Writes(slot) => return Some(slot),
            Claim::NoCell => return None,
            Claim::Held(slot) => {
                if self.cells.claim(slot, self.stream_id) {
                    Claim::Writes(slot)
                } else {
                    Claim::Held(slot)
                }
            }
            Claim::Unasked => {
                let (listing, _) = self.reader.books().get(place)?;
                let id = listing.id();
                match self.cells.slot(&self.origin, id.registry(), id.code()) {
                    Ok(slot) if self.cells.claim(slot, self.stream_id) => Claim::Writes(slot),
                    Ok(slot) => Claim::Held(slot),
                    Err(why) => {
                        if !self.refused {
                            eprintln!("capture: book cells: {} {:?} has no cell: {why}", self.origin, String::from_utf8_lossy(id.code()));
                            self.refused = true;
                        }
                        Claim::NoCell
                    }
                }
            }
        };
        self.claims[place] = claim;
        match claim {
            Claim::Writes(slot) => Some(slot),
            Claim::Held(_) | Claim::NoCell | Claim::Unasked => None,
        }
    }

    /// Write the book at `place` to its cell, where this socket writes it, and check its guards.
    fn publish(&mut self, place: usize) {
        let Some(slot) = self.claim(place) else { return };
        let Some((listing, book)) = self.reader.books().get(place) else { return };
        let (receipt, stamp) = self.last;
        let cell = intake::book_cells::cell_of(book, receipt, stamp, self.stream_id, &mut self.bids, &mut self.asks);
        let (flags, bid_scales, ask_scales) = (cell.flags, cell.bid_scales, cell.ask_scales);
        match self.cells.write(slot, &cell) {
            Ok(cell_seq) => self.run.push(Change::Book { slot, cell_seq }),
            Err(why) => {
                if !self.refused {
                    eprintln!("capture: book cells: {} {:?} was not written: {why}", self.origin, String::from_utf8_lossy(listing.id().code()));
                    self.refused = true;
                }
            }
        }
        // A book whose figures are no 64-bit decimals is checked by the lane on the fold's exact
        // ladder; every other book is checked here, at the receipt that moved it.
        if self.guards.guarded() > 0 && flags & NOT_INTEGER == 0 {
            let id = listing.id();
            let bid = self.bids.first().map(|(price, _)| view::q_at(*price, bid_scales.0));
            let ask = self.asks.first().map(|(price, _)| view::q_at(*price, ask_scales.0));
            self.guards.check_book(&self.origin, id.registry(), id.code(), bid.as_ref(), ask.as_ref(), book.held, receipt);
        }
    }

    /// The socket unsubscribed `symbols`: the books of the listings those codes name are no
    /// longer held, and their cells read as no book. A symbol that names no book of the socket's
    /// retires nothing.
    pub(crate) fn unsubscribed(&mut self, symbols: &BTreeSet<String>) {
        let books = self.reader.books();
        let gone: Vec<usize> = (0..books.len())
            .filter(|place| {
                books.get(*place).is_some_and(|(listing, _)| match std::str::from_utf8(listing.id().code()) {
                    Ok(code) => symbols.contains(code),
                    Err(_) => false,
                })
            })
            .collect();
        for place in gone {
            if let Some(book) = self.reader.books_mut().book_mut(place) {
                book.retire();
            }
            self.publish(place);
        }
        self.publish_run();
    }

    /// The socket closed: it holds none of its books, their cells read as no book, and each
    /// cell is free for another socket to write.
    pub(crate) fn close(&mut self) {
        self.reader.books_mut().retire_all();
        let written: Vec<(usize, u32)> = self
            .claims
            .iter()
            .enumerate()
            .filter_map(|(place, claim)| match claim {
                Claim::Writes(slot) => Some((place, *slot)),
                Claim::Unasked | Claim::Held(_) | Claim::NoCell => None,
            })
            .collect();
        for (place, slot) in written {
            self.publish(place);
            self.cells.release(slot, self.stream_id);
            if let Some(claim) = self.claims.get_mut(place) {
                *claim = Claim::Unasked;
            }
        }
        self.publish_run();
    }
}

impl Drop for SocketCells {
    fn drop(&mut self) {
        self.close();
    }
}
