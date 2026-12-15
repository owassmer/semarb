//! `book_cells TAPE [ORIGIN]` replays every inbound frame of TAPE on a channel that states books
//! as capture's socket threads read them live: one `codec::BookReader` per socket, read under the
//! origin state a socket reads under (none of the fold's), each book a frame changes written to
//! its cell, with one writer per book as the sockets claim them, and read back in another mapping.
//! It compares each cell, as read, with the socket's book as the reader holds it: every level of
//! each side, the sequence, the epoch, and whether the socket holds it. Beside that it counts the
//! cells whose levels differ from the fold's book of the same socket (the fold reads under the
//! origin's state, and retires a book apart from the socket's frames).
//!
//! It prints, per origin, the frames read, the books written, the deepest side written, the reads
//! that differed from the socket's book (with the first differences) and those that differ from
//! the fold's, and the write's time per book in microseconds (50th and 99th percentile and the
//! most). It exits 1 where any read differed from the socket's book.
use std::collections::{BTreeMap, HashMap};
use std::env;
use std::path::Path;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Instant;

use codec::message::books::BookReader;
use exact::name::{Agreement, Scoped};
use intake::book_cells::cell_of;
use intake::Fold;
use tape::record::{Direction, Record};
use tape::shm::cells::{CellRead, Cells, CellsReader, NO_BOOK};
use tape::store::TapeReader;
use view::{Op, OriginState};

// classified(objective_output): how many differences a run prints in full; it counts them all
const SHOWN: usize = 12;
// classified(wire_fact): parts per thousand, the unit of a percentile here
const PER_MILLE: usize = 1000;
// classified(objective_output): the 50th percentile, in parts per thousand
const MEDIAN: usize = 500;
// classified(objective_output): the 99th percentile, in parts per thousand
const P99: usize = 990;
// classified(wire_fact): nanoseconds in a microsecond
const NS_PER_US: u64 = 1000;
// classified(wire_fact): nanoseconds in a tenth of a microsecond
const NS_PER_TENTH: u64 = 100;

/// The origin state a socket's frames are read under: none of the fold's.
const AS_SENT: OriginState = OriginState { epoch: 0, in_maintenance: false };

#[derive(Default)]
struct Tally {
    frames: usize,
    written: usize,
    deepest: usize,
    differed: usize,
    from_fold: usize,
    ns: Vec<u64>,
}

fn micros(ns: u64) -> String {
    format!("{}.{}", ns / NS_PER_US, ns % NS_PER_US / NS_PER_TENTH)
}

fn percentile(sorted: &[u64], per_mille: usize) -> String {
    let Some(last) = sorted.len().checked_sub(1) else {
        return "-".into();
    };
    match sorted.get(last * per_mille / PER_MILLE) {
        Some(ns) => micros(*ns),
        None => "-".into(),
    }
}

/// One socket: its reader, and the slot each of its books is written to where it writes it.
struct Socket {
    reader: BookReader,
    slots: HashMap<usize, Option<u32>>,
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let Some(dir) = args.next() else {
        eprintln!("usage: book_cells TAPE [ORIGIN]");
        return ExitCode::from(2);
    };
    let only = args.next();
    let mut tape = match TapeReader::open(Path::new(&dir)) {
        Ok(tape) => tape,
        Err(why) => {
            eprintln!("book_cells: {dir}: {why}");
            return ExitCode::from(1);
        }
    };
    let mut fold = match Fold::declared() {
        Ok(fold) => fold,
        Err(why) => {
            eprintln!("book_cells: {why}");
            return ExitCode::from(1);
        }
    };
    let path = env::temp_dir().join(format!("book-cells-control-{}", std::process::id()));
    let cells = match Cells::create(&path, 1) {
        Ok(cells) => Arc::new(cells),
        Err(why) => {
            eprintln!("book_cells: {}: {why}", path.display());
            return ExitCode::from(1);
        }
    };
    let mut read_back = match CellsReader::open(&path) {
        Ok(reader) => reader,
        Err(why) => {
            eprintln!("book_cells: {}: {why}", path.display());
            return ExitCode::from(1);
        }
    };
    let mut sockets: HashMap<(String, u64), Option<Socket>> = HashMap::new();
    let mut tallies: BTreeMap<String, Tally> = BTreeMap::new();
    let mut shown: Vec<String> = Vec::new();
    let (mut bids, mut asks) = (Vec::new(), Vec::new());
    let mut out = CellRead::default();
    loop {
        let env = match tape.read_next() {
            Ok(Some(env)) => env,
            Ok(None) => break,
            Err(why) => {
                eprintln!("book_cells: read ends at {why}");
                break;
            }
        };
        let outcome = fold.take(&env);
        // A closed socket holds no book: its cells go free.
        for op in &outcome.transition.ops {
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                if let Some(Some(socket)) = sockets.get_mut(&(origin.clone(), *stream_id)) {
                    socket.reader.books_mut().retire_all();
                    for (place, slot) in &socket.slots {
                        if let (Some(slot), Some((_, book))) = (slot, socket.reader.books().get(*place)) {
                            let cell = cell_of(book, env.seq.0, env.stamp, *stream_id, &mut bids, &mut asks);
                            if let Err(why) = cells.write(*slot, &cell) {
                                eprintln!("book_cells: write: {why}");
                                return ExitCode::from(1);
                            }
                            cells.release(*slot, *stream_id);
                        }
                    }
                    socket.slots.clear();
                }
            }
        }
        let Record::Frame { stream_id, origin, channel, account, direction: Direction::In, payload, .. } = &env.record else {
            continue;
        };
        if only.as_deref().is_some_and(|wanted| wanted != origin) {
            continue;
        }
        let socket = sockets.entry((origin.clone(), *stream_id)).or_insert_with(|| {
            fold.codecs().book_reader(origin, channel, account, *stream_id).map(|reader| Socket { reader, slots: HashMap::new() })
        });
        let Some(socket) = socket else { continue };
        let tally = tallies.entry(origin.clone()).or_default();
        tally.frames += 1;
        let changed: Vec<usize> = match socket.reader.read(payload, AS_SENT) {
            Ok(changed) => changed.to_vec(),
            Err(_) => continue,
        };
        for place in changed {
            let Some((listing, book)) = socket.reader.books().get(place) else { continue };
            let id = listing.id();
            let slot = match socket.slots.get(&place) {
                Some(slot) => *slot,
                None => {
                    let slot = match cells.slot(origin, id.registry(), id.code()) {
                        Ok(slot) => cells.claim(slot, *stream_id).then_some(slot),
                        Err(why) => {
                            eprintln!("book_cells: slot: {why}");
                            return ExitCode::from(1);
                        }
                    };
                    socket.slots.insert(place, slot);
                    slot
                }
            };
            let Some(slot) = slot else { continue };
            let start = Instant::now();
            let cell = cell_of(book, env.seq.0, env.stamp, *stream_id, &mut bids, &mut asks);
            let wrote = cells.write(slot, &cell);
            let took = start.elapsed();
            if let Err(why) = wrote {
                eprintln!("book_cells: write: {why}");
                return ExitCode::from(1);
            }
            if let Ok(ns) = u64::try_from(took.as_nanos()) {
                tally.ns.push(ns);
            }
            tally.written += 1;
            tally.deepest = tally.deepest.max(bids.len()).max(asks.len());
            let held = book.held;
            let read = read_back.read(slot, &mut out);
            let same = read
                && out.receipt == env.seq.0
                && out.bids == bids
                && out.asks == asks
                && out.epoch == book.epoch
                && (out.flags & NO_BOOK == 0) == held;
            if !same {
                tally.differed += 1;
                if shown.len() < SHOWN {
                    shown.push(format!(
                        "{origin} seq {} {}: the cell reads {} bids {} asks flags {} where the socket holds {} bids {} asks (held {held})",
                        env.seq.0,
                        String::from_utf8_lossy(id.code()),
                        out.bids.len(),
                        out.asks.len(),
                        out.flags,
                        bids.len(),
                        asks.len()
                    ));
                }
            }
            // Beside it: the fold's book of the same socket, as units.
            let listing = Agreement::of(Scoped::of(id.registry(), id.code()));
            let folded = fold.market().cell_of(origin, &listing).and_then(|cell| {
                cell.book
                    .as_ref()
                    .filter(|book| book.stream_id == *stream_id)
                    .or_else(|| cell.alternates().iter().find(|book| book.stream_id == *stream_id))
            });
            let fold_units = folded.and_then(|book| match (book.bids.units(), book.asks.units()) {
                (Some((_, _, b)), Some((_, _, a))) => Some((b.collect::<Vec<_>>(), a.collect::<Vec<_>>())),
                (None, _) | (_, None) => None,
            });
            let agrees = match (&fold_units, held) {
                (Some((b, a)), true) => *b == out.bids && *a == out.asks,
                (None, false) => true,
                (Some(_), false) | (None, true) => false,
            };
            if !agrees {
                tally.from_fold += 1;
            }
        }
    }
    println!("origin frames written deepest differed from_fold | write p50 p99 max (us)");
    let mut clean = true;
    for (origin, tally) in &mut tallies {
        tally.ns.sort_unstable();
        let most = match tally.ns.last() {
            Some(ns) => micros(*ns),
            None => "-".into(),
        };
        println!(
            "{origin} {} {} {} {} {} | {} {} {}",
            tally.frames,
            tally.written,
            tally.deepest,
            tally.differed,
            tally.from_fold,
            percentile(&tally.ns, MEDIAN),
            percentile(&tally.ns, P99),
            most
        );
        clean &= tally.differed == 0;
    }
    for line in &shown {
        println!("  {line}");
    }
    drop(read_back);
    drop(cells);
    let _ = std::fs::remove_file(&path);
    for kind in ['d', 'n', 'l'] {
        let mut index = 0;
        while std::fs::remove_file(format!("{}.{kind}{index}", path.display())).is_ok() {
            index += 1;
        }
    }
    if clean {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
