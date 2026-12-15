//! Replay a tape through the production socket writers, exact publisher and
//! market overlay. Compare with the original full fold at the same cut.
//! Usage: cargo run --release -p intake --example split -- TAPE [EXCLUSIVE_CUT]

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use intake::book_cells::Replay;
use intake::bus::Publisher;
use intake::markets::{Markets, Observed};
use intake::Fold;
use tape::blob::BlobStore;
use tape::record::Record;
use tape::shm::cells::Cells;
use tape::store::TapeReader;
use view::encoding::Encoded;
use view::{Event, Market, Op};

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn compare(expected: &Market, actual: &Market) -> Result<(), String> {
    let mut missing = 0;
    let mut different = 0;
    let mut extra = 0;
    let mut examples = BTreeSet::new();
    for cell in expected.cells() {
        let Some(book) = &cell.book else { continue };
        let name = String::from_utf8_lossy(cell.listing.id().code());
        match actual.book(&cell.origin, &cell.listing) {
            Some(seen) if book.bids == seen.bids && book.asks == seen.asks
                && book.cut == seen.cut && book.stream_id == seen.stream_id
                && book.epoch == seen.epoch && book.last_sequence == seen.last_sequence
                && book.updated_at == seen.updated_at => {}
            Some(seen) => {
                different += 1;
                examples.insert(format!("{} {name}: full {}@{} cell {}@{}",
                    cell.origin, book.stream_id, book.cut, seen.stream_id, seen.cut));
            }
            None => {
                missing += 1;
                examples.insert(format!("{} {name}: missing {}@{}", cell.origin, book.stream_id, book.cut));
            }
        }
    }
    for cell in actual.cells() {
        if let Some(book) = &cell.book {
            if expected.book(&cell.origin, &cell.listing).is_none() {
                extra += 1;
                let name = String::from_utf8_lossy(cell.listing.id().code());
                examples.insert(format!("{} {name}: extra {}@{}", cell.origin, book.stream_id, book.cut));
            }
        }
    }
    if !examples.is_empty() {
        for example in examples {
            eprintln!("{example}");
        }
        return Err(format!("{missing} missing, {different} different and {extra} extra books"));
    }
    Ok(())
}

fn replay(dir: &Path, through: Option<u64>) -> Result<(), String> {
    let mut tape = TapeReader::open(dir).map_err(|e| e.to_string())?;
    let codecs = codec::declared().map_err(|e| format!("{e:?}"))?;
    let new_fold = || Fold::with_blob_store(BlobStore::for_tape_dir(dir)).with_codecs(Arc::clone(&codecs));
    let mut whole = new_fold();
    let mut exact = Publisher::new(new_fold().exact());
    let run = tape::clock::now().wall_ns;
    let path = std::env::temp_dir().join(format!("split-{}-{run}", std::process::id()));
    std::fs::create_dir(&path).map_err(|e| e.to_string())?;
    let scratch = Scratch(path);
    let ring = scratch.0.join("publisher.ring");
    let cells = Arc::new(Cells::create(&ring.with_extension("cells"), run).map_err(|e| e.to_string())?);
    let lane = exact.hand_market_to_lane();
    lane.publish_cells(Arc::clone(&cells));
    let mut replay = Replay::new(Arc::clone(&cells), codecs);
    let mut source = Markets::open_oldest(&ring).map_err(|e| e.to_string())?;
    let mut market = Market::default();
    source.overlay(&mut market, |_| {}).map_err(|e| e.to_string())?;
    let mut steps = 0u64;
    let mut changes = 0u64;
    let mut catalog = HashMap::new();
    let mut moved = 0u64;
    let mut retained = 0u64;
    let mut ticks = 0u64;
    let mut series = 0u64;
    let mut next = 0u64;
    while Some(next) != through {
        let Some(env) = tape.read_next().map_err(|e| format!("read at {next}: {e}"))? else {
            if through.is_some() {
                return Err(format!("tape ended at {next} before requested cut"));
            }
            break;
        };
        if env.seq.0 != next {
            return Err(format!("tape gap at {next}, found {}", env.seq.0));
        }
        next += 1;
        let mut full = whole.take(&env);
        if matches!(env.record, Record::Began { .. } | Record::Stopped { .. }) {
            catalog.clear();
        }
        for record in replay.take(&env)? {
            let Record::Frame { payload, .. } = record else { return Err("expected restatement".into()) };
            let stated = intake::lifecycle::decode_payload(&payload)?;
            let Record::Frame { stream_id, .. } = &env.record else { return Err("missing source frame".into()) };
            if stated.stream_id != *stream_id || stated.source != env.seq.0
                || !full.transition.events().any(|seen| seen == &stated.event) {
                return Err(format!("invalid catalog statement at {}", env.seq.0));
            }
            let (listing, terms) = if let Event::AgreementTerms { agreement, .. } = &stated.event {
                (agreement, true)
            } else if let Event::LifecycleSignal { target, .. } = &stated.event {
                (target, false)
            } else {
                return Err(format!("unexpected catalog event at {}", env.seq.0));
            };
            catalog.insert((*stream_id, view::scoped_key(listing.id()), terms), stated.event);
            retained += 1;
        }
        let mut expected = Vec::new();
        for event in full.transition.events() {
            if let Event::StreamTick { party, quantity, stream_label, value, unit, .. } = event {
                ticks += 1;
                expected.push((view::scoped_key(party.id()), view::scoped_key(quantity.id()),
                    stream_label.clone(), unit.quantity(value)));
            }
        }
        let mut retirement = false;
        intake::split::exact_only(&mut full.transition);
        if let Some(step) = exact.take(&env).map_err(|e| e.to_string())? {
            if step.step.transition != full.transition {
                return Err(format!("different exact transition at {}", env.seq.0));
            }
            lane.apply(&step.step.transition);
            steps += 1;
        } else {
            let Record::Frame { stream_id, .. } = &env.record else {
                return Err(format!("skipped non-frame at {}", env.seq.0));
            };
            for op in &full.transition.ops {
                let delivered = if let Op::Apply { event: event @ Event::AgreementTerms { agreement, .. }, .. } = op {
                    catalog.get(&(*stream_id, view::scoped_key(agreement.id()), true)) == Some(event)
                } else if let Op::Apply { event: Event::LifecycleSignal { target, kind, detail, .. }, .. } = op {
                    matches!(catalog.get(&(*stream_id, view::scoped_key(target.id()), false)),
                        Some(Event::LifecycleSignal { kind: prior, detail: name, .. }) if kind == prior && detail == name)
                } else if let Op::RetireStreamBooks { origin, stream_id } = op {
                    // A stream retirement can revoke both private evidence and
                    // market depth. Verify both effects at the failing receipt.
                    retirement = true;
                    matches!(&env.record, Record::Frame { origin: from, stream_id: id, .. }
                        if origin == from && stream_id == id)
                        && whole.view().last_keeper_change() != Some(env.seq.0)
                } else {
                    matches!(op, Op::Advance | Op::Apply { event: Event::StreamTick { .. }, .. })
                };
                if !delivered {
                    if moved == 0 {
                        let mut bytes = Vec::new();
                        op.encode(&mut bytes);
                        eprintln!("{}: skipped exact op and variant {:?}", env.seq.0, bytes.get(..2));
                    }
                    moved += 1;
                }
            }
        }
        let mut expected = expected.into_iter();
        let mut mismatch = false;
        let applied = source.overlay(&mut market, |change| {
            changes += 1;
            if let Observed::Series(tick) = change {
                series += 1;
                mismatch |= tick.made.receipt != env.seq.0 || expected.next().is_none_or(|(party, quantity, label, value)| {
                    tick.name.party != party || tick.name.quantity != quantity
                        || tick.name.label != label.as_bytes() || tick.value != value
                });
            }
        }).map_err(|e| e.to_string())?;
        if mismatch || expected.next().is_some() {
            return Err(format!("different series delivery at {}", env.seq.0));
        }
        if retirement {
            compare(whole.market(), &market).map_err(|why| format!("stream retirement at {}: {why}", env.seq.0))?;
        }
        if applied.reread {
            return Err(format!("change feed discontinuity at {}", env.seq.0));
        }
    }
    if next == 0 || exact.taken() != next {
        return Err(format!("incomplete replay at {next}"));
    }
    let rfqs = whole.folded().view.open_rfqs();
    let replayed = exact.folded().view.open_rfqs();
    println!("receipts {next}, exact steps {steps}, retained catalog statements {retained}, skipped exact ops {moved}, changes {changes}, full/cell books {}/{}, RFQs {}/{}, prints {}/{}, series {ticks}/{series}",
        whole.market().book_count(), market.book_count(), rfqs.len(), replayed.len(),
        whole.market().trade_print_count(), market.trade_print_count());
    compare(whole.market(), &market)?;
    if rfqs.len() != replayed.len() || rfqs.iter().any(|(key, value)| {
        replayed.get(key).is_none_or(|seen| {
            let (mut left, mut right) = (Vec::new(), Vec::new());
            value.encode(&mut left);
            seen.encode(&mut right);
            left != right
        })
    }) {
        return Err("RFQ state differs".into());
    }
    if moved != 0 || whole.market().trade_print_count() != market.trade_print_count() || ticks != series {
        return Err("incomplete delivery".into());
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let dir = args.next().ok_or("expected a tape directory")?;
    let cut = args.next().map(|arg| arg.parse::<u64>()).transpose().map_err(|e| e.to_string())?;
    replay(Path::new(&dir), cut)
}
