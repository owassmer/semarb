//! A socket's books read from its frames straight to integers (`codec::message::books`) are the
//! fold's books of that socket, on every book frame of the recorded excerpt of 14 Dec (Polymarket
//! US's markets socket among them): after each frame, every listing it states a book of is held
//! by both or by neither, at the same sequence and epoch, with each side's units and levels equal.
//! What the fold retires apart from a socket's frames (a subscription, the socket, the run,
//! maintenance, an ended listing) is retired from the reader by the same op.
use std::collections::{BTreeMap, HashMap};

use codec::message::books::BookReader;
use exact::name::{Agreement, Scoped};
use exact::schema::BookExtent;
use intake::Fold;
use tape::record::{Direction, Envelope, Record};
use view::{Event, Op, SocketBook, StreamBook};

use crate::common;

/// One side's levels as (price, size) units.
type Units = Vec<(i64, i64)>;

/// Whether the fold's book of a socket and the reader's state the same book.
fn same(fold: Option<&SocketBook>, reader: Option<&StreamBook>) -> bool {
    match (fold, reader) {
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
        (Some(fold), Some(reader)) => {
            fold.last_sequence == reader.last_sequence
                && fold.epoch == reader.epoch
                && [(fold.bids.units(), reader.bids.units()), (fold.asks.units(), reader.asks.units())].into_iter().all(
                    |pair| match pair {
                        (None, None) => true,
                        (Some((fp, fq, folded)), Some((rp, rq, read))) => {
                            (fp, fq) == (rp, rq) && folded.collect::<Units>() == read.collect::<Units>()
                        }
                        (Some(_), None) | (None, Some(_)) => false,
                    },
                )
        }
    }
}

/// The books compared per origin, and each one that differs or a frame one side alone refused.
fn compare(records: &[Envelope]) -> (BTreeMap<String, usize>, Vec<String>) {
    let mut fold = Fold::declared().expect("checked-in declarations");
    let mut readers: HashMap<(String, u64), Option<BookReader>> = HashMap::new();
    let mut compared: BTreeMap<String, usize> = BTreeMap::new();
    let mut differ = Vec::new();
    for env in records {
        let outcome = fold.take(env);
        for op in &outcome.transition.ops {
            if let Op::RetireSubscription { origin, stream_id, listing, extent: BookExtent::Full } = op {
                if let Some(Some(reader)) = readers.get_mut(&(origin.clone(), *stream_id)) {
                    let id = listing.id();
                    if let Some(book) = reader.books().find(id.registry(), id.code()).and_then(|at| reader.books_mut().book_mut(at)) {
                        book.retire();
                    }
                }
            }
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                if let Some(Some(reader)) = readers.get_mut(&(origin.clone(), *stream_id)) {
                    reader.books_mut().retire_all();
                }
            }
            if let Op::RetireSessionBooks = op {
                for reader in readers.values_mut().flatten() {
                    reader.books_mut().retire_all();
                }
            }
            if let Op::Apply { event: Event::Maintenance { origin, active: true }, .. } = op {
                for ((of, _), reader) in &mut readers {
                    if let (true, Some(reader)) = (of == origin, reader) {
                        reader.books_mut().retire_all();
                    }
                }
            }
        }
        let Record::Frame { stream_id, origin, channel, direction: Direction::In, payload, .. } = &env.record else {
            continue;
        };
        let Some(reader) = readers.entry((origin.clone(), *stream_id)).or_insert_with(|| fold.codecs().book_reader(origin, channel)) else {
            continue;
        };
        let read = reader.read(payload, fold.folded().view.origin_state(origin));
        match (&read, &outcome.decode_error) {
            (Err(why), None) => {
                differ.push(format!("{origin} seq {}: the reader alone refused: {why}", env.seq.0));
                continue;
            }
            (Ok(_), Some(why)) => differ.push(format!("{origin} seq {}: the fold alone refused: {why}", env.seq.0)),
            (Err(_), Some(_)) | (Ok(_), None) => {}
        }
        let stated: Vec<(String, String)> = reader.stated().map(|(registry, code)| (registry.to_owned(), code.to_owned())).collect();
        for (registry, code) in stated {
            let listing = Agreement::of(Scoped::of(registry.as_bytes(), code.as_bytes()));
            let place = reader.books().find(registry.as_bytes(), code.as_bytes());
            if fold.market().is_retired(&listing) {
                if let Some(book) = place.and_then(|at| reader.books_mut().book_mut(at)) {
                    book.retire();
                }
                continue;
            }
            let folded = fold.market().cell_of(origin, &listing).and_then(|cell| {
                cell.book
                    .as_ref()
                    .filter(|book| book.stream_id == *stream_id)
                    .or_else(|| cell.alternates().iter().find(|book| book.stream_id == *stream_id))
            });
            let held = place.and_then(|at| reader.books().get(at)).map(|(_, book)| book).filter(|book| book.held);
            *compared.entry(origin.clone()).or_default() += 1;
            if !same(folded, held) {
                differ.push(format!("{origin} seq {} {code}", env.seq.0));
            }
        }
    }
    (compared, differ)
}

/// Every book frame of the excerpt's declared book channels: the integer books are the fold's.
#[test]
fn a_socket_s_integer_books_are_the_fold_s_books() {
    let (compared, differ) = compare(&common::excerpt());
    assert!(differ.is_empty(), "{} differ, the first {:?}", differ.len(), differ.iter().take(8).collect::<Vec<_>>());
    assert!(compared.get("polymarket-us").is_some_and(|books| *books > 0), "{compared:?}");
}
