//! A socket's book as its cell in shared memory states it: the one conversion, used by the
//! thread that reads the socket and by the controls that replay it.

use tape::clock::Stamp;
use tape::shm::cells::{CellBook, NOT_INTEGER, NO_BOOK, NO_SEQUENCE};
use view::StreamBook;

/// `book`, as a socket's reader holds it after the receipt `receipt` stamped `stamp`, as its cell
/// states it: every level of each side as whole numbers of the side's own decimal units, into
/// `bids` and `asks` (cleared first); [`NO_BOOK`] where the socket no longer holds it;
/// [`NOT_INTEGER`] where a figure is no 64-bit decimal; [`NO_SEQUENCE`] where the venue states
/// none.
pub fn cell_of<'a>(book: &StreamBook, receipt: u64, stamp: Stamp, stream_id: u64, bids: &'a mut Vec<(i64, i64)>, asks: &'a mut Vec<(i64, i64)>) -> CellBook<'a> {
    let (book_sequence, unsequenced) = match book.last_sequence {
        Some(sequence) => (sequence, 0),
        None => (0, NO_SEQUENCE),
    };
    bids.clear();
    asks.clear();
    let (flags, bid_scales, ask_scales) = if book.held {
        match (book.bids.units(), book.asks.units()) {
            (Some((bid_price, bid_qty, bid_levels)), Some((ask_price, ask_qty, ask_levels))) => {
                bids.extend(bid_levels);
                asks.extend(ask_levels);
                (0, (bid_price, bid_qty), (ask_price, ask_qty))
            }
            (None, _) | (_, None) => (NOT_INTEGER, (0, 0), (0, 0)),
        }
    } else {
        (NO_BOOK, (0, 0), (0, 0))
    };
    CellBook {
        book_sequence,
        receipt,
        epoch: book.epoch,
        wall_ns: stamp.wall_ns,
        monotonic_ns: stamp.monotonic_ns,
        stream_id,
        bid_scales,
        ask_scales,
        flags: flags | unsequenced,
        bids,
        asks,
    }
}
