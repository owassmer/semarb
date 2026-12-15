//! `book_reader TAPE [ORIGIN]` reads every inbound frame of TAPE whose channel the run's
//! declarations bind to a message that states books, twice: by the fold, as capture folds it,
//! and by one `codec::BookReader` per socket, as a connection's own thread would. After each
//! frame it compares, for every listing the frame stated a book of, the socket's book as the
//! fold holds it ([`view::SocketBook`]) with the one the reader holds ([`view::StreamBook`]):
//! whether the socket holds it, its sequence and epoch, and each side's units and levels. What
//! the fold retires apart from the socket's frames (a closed socket, an ended subscription, a run
//! boundary, maintenance, an ended listing) is retired from the reader's books by the same op.
//!
//! It prints, per origin, the frames read, how many books were compared and how many differed
//! (with the first differences), the frames each side refused alone, and the reader's time per
//! frame in microseconds (50th and 99th percentile and the most). It exits 1 where any book
//! differed or a frame was refused by one side alone.
use std::collections::{BTreeMap, HashMap};
use std::env;
use std::path::Path;
use std::process::ExitCode;
use std::time::Instant;

use codec::message::books::BookReader;
use exact::name::{Agreement, Scoped};
use exact::schema::BookExtent;
use intake::Fold;
use tape::record::{Direction, Record};
use tape::store::TapeReader;
use view::{Event, Op, SocketBook, StreamBook};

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

/// One side's levels as (price, size) units.
type Units = Vec<(i64, i64)>;

#[derive(Default)]
struct Tally {
    frames: usize,
    compared: usize,
    differed: usize,
    retired: usize,
    reader_refused: usize,
    fold_refused: usize,
    ns: Vec<u64>,
}

/// Nanoseconds as microseconds to a tenth.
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

/// What differs between the fold's book of a socket and the reader's, where anything does.
fn difference(fold: Option<&SocketBook>, reader: Option<&StreamBook>) -> Option<String> {
    let (fold, reader) = match (fold, reader) {
        (None, None) => return None,
        (Some(_), None) => return Some("the fold holds a book the reader does not".into()),
        (None, Some(_)) => return Some("the reader holds a book the fold does not".into()),
        (Some(fold), Some(reader)) => (fold, reader),
    };
    if fold.last_sequence != reader.last_sequence || fold.epoch != reader.epoch {
        return Some(format!(
            "sequence/epoch fold {:?}/{} reader {:?}/{}",
            fold.last_sequence, fold.epoch, reader.last_sequence, reader.epoch
        ));
    }
    for (name, folded, read) in [("bids", fold.bids.units(), reader.bids.units()), ("asks", fold.asks.units(), reader.asks.units())] {
        match (folded, read) {
            (None, None) => {}
            (Some((fp, fq, flevels)), Some((rp, rq, rlevels))) => {
                let (flevels, rlevels): (Units, Units) = (flevels.collect(), rlevels.collect());
                if (fp, fq) != (rp, rq) || flevels != rlevels {
                    let first = flevels.iter().zip(&rlevels).position(|(f, r)| f != r);
                    return Some(format!(
                        "{name}: fold scales {fp}/{fq} {} levels, reader {rp}/{rq} {} levels, first differing level {first:?}",
                        flevels.len(),
                        rlevels.len()
                    ));
                }
            }
            (Some(_), None) => return Some(format!("{name}: the fold holds integers, the reader holds none")),
            (None, Some(_)) => return Some(format!("{name}: the reader holds integers, the fold holds rationals")),
        }
    }
    None
}

fn main() -> ExitCode {
    let mut args = env::args().skip(1);
    let Some(dir) = args.next() else {
        eprintln!("usage: book_reader TAPE [ORIGIN]");
        return ExitCode::from(2);
    };
    let only = args.next();
    let mut tape = match TapeReader::open(Path::new(&dir)) {
        Ok(tape) => tape,
        Err(why) => {
            eprintln!("book_reader: {dir}: {why}");
            return ExitCode::from(1);
        }
    };
    let mut fold = match Fold::declared() {
        Ok(fold) => fold,
        Err(why) => {
            eprintln!("book_reader: {why}");
            return ExitCode::from(1);
        }
    };
    let mut readers: HashMap<(String, u64), Option<BookReader>> = HashMap::new();
    let mut tallies: BTreeMap<String, Tally> = BTreeMap::new();
    let mut shown: Vec<String> = Vec::new();
    loop {
        let env = match tape.read_next() {
            Ok(Some(env)) => env,
            Ok(None) => break,
            Err(why) => {
                // A tape copied in part ends where its copy does.
                eprintln!("book_reader: read ends at {why}");
                break;
            }
        };
        let outcome = fold.take(&env);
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
        let Record::Frame { stream_id, origin, channel, account, direction: Direction::In, payload, .. } = &env.record else {
            continue;
        };
        if only.as_deref().is_some_and(|wanted| wanted != origin) {
            continue;
        }
        let reader = readers.entry((origin.clone(), *stream_id)).or_insert_with(|| fold.codecs().book_reader(origin, channel, account, *stream_id));
        let Some(reader) = reader else {
            continue;
        };
        let tally = tallies.entry(origin.clone()).or_default();
        tally.frames += 1;
        let at = fold.folded().view.origin_state(origin);
        let start = Instant::now();
        let read = reader.read(payload, at).map(|changed| changed.len());
        let took = start.elapsed();
        if let Ok(ns) = u64::try_from(took.as_nanos()) {
            tally.ns.push(ns);
        }
        match (&read, &outcome.decode_error) {
            (Err(why), None) => {
                tally.reader_refused += 1;
                if shown.len() < SHOWN {
                    shown.push(format!("{origin} seq {}: the reader refused a frame the fold read: {why}", env.seq.0));
                }
                continue;
            }
            (Ok(_), Some(why)) => {
                tally.fold_refused += 1;
                if shown.len() < SHOWN {
                    shown.push(format!("{origin} seq {}: the fold refused a frame the reader read: {why}", env.seq.0));
                }
            }
            (Err(_), Some(_)) | (Ok(_), None) => {}
        }
        let stated: Vec<(String, String)> = reader.stated().map(|(registry, code)| (registry.to_owned(), code.to_owned())).collect();
        for (registry, code) in stated {
            let listing = Agreement::of(Scoped::of(registry.as_bytes(), code.as_bytes()));
            let place = reader.books().find(registry.as_bytes(), code.as_bytes());
            if fold.market().is_retired(&listing) {
                // The fold takes no book of an ended listing; neither does the reader, from here.
                if let Some(book) = place.and_then(|at| reader.books_mut().book_mut(at)) {
                    if book.held {
                        book.retire();
                        tally.retired += 1;
                    }
                }
                continue;
            }
            let folded = fold.market().cell_of(origin, &listing).and_then(|cell| {
                cell.book
                    .as_ref()
                    .filter(|book| book.stream_id == *stream_id)
                    .or_else(|| cell.alternates().iter().find(|book| book.stream_id == *stream_id))
            });
            let read = place.and_then(|at| reader.books().get(at)).map(|(_, book)| book).filter(|book| book.held);
            tally.compared += 1;
            if let Some(why) = difference(folded, read) {
                tally.differed += 1;
                if shown.len() < SHOWN {
                    shown.push(format!("{origin} seq {} {code}: {why}", env.seq.0));
                }
            }
        }
    }
    println!("origin frames compared differed retired reader_refused fold_refused | read p50 p99 max (us)");
    let mut clean = true;
    for (origin, tally) in &mut tallies {
        tally.ns.sort_unstable();
        let most = match tally.ns.last() {
            Some(ns) => micros(*ns),
            None => "-".into(),
        };
        println!(
            "{origin} {} {} {} {} {} {} | {} {} {}",
            tally.frames,
            tally.compared,
            tally.differed,
            tally.retired,
            tally.reader_refused,
            tally.fold_refused,
            percentile(&tally.ns, MEDIAN),
            percentile(&tally.ns, P99),
            most
        );
        clean &= tally.differed == 0 && tally.reader_refused == 0 && tally.fold_refused == 0;
    }
    for line in &shown {
        println!("  {line}");
    }
    if clean {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
