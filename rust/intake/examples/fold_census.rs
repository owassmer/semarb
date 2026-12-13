//! Decode census of a tape's permanent ledger: for every origin, channel and direction, how many
//! frames the fold took, how many events it decoded from them, and how many frames it refused,
//! by refusal.
//!
//! The fold's view holds what a custodian's holds: venue terms, account terms, balances,
//! positions, postings, history windows, fills and orders (the events `desk`'s keeper projection
//! keeps). Public listings, books and governing bodies are decoded and counted and not held, so
//! memory stays flat on a tape of any length. A refusal that needs a held public listing is
//! therefore outside what this census can say; one that needs terms or account state is not.
//!
//! Two builds that read a tape the same way print the same census, which is what this is for:
//! `fold_census TAPE_DIR` under the build before a change to how frames are read and under the
//! build after it, compared whole. It compares counts, not the content of each event.
use std::collections::BTreeMap;
use std::path::Path;

use intake::Fold;
use tape::record::{Direction, Record};
use tape::store::TapeReader;
use view::Event;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let dir = args
        .next()
        .ok_or("usage: fold_census TAPE_DIR [records=N] [blobs=DIR]")?;
    // `records=N`: the census of the tape's first N records. `blobs=DIR`: the tape's blob store,
    // where it is kept apart from the ledger files.
    let (mut limit, mut blobs) = (None, None);
    for arg in args {
        match arg.split_once('=') {
            Some(("records", text)) => limit = Some(text.parse::<u64>()?),
            Some(("blobs", path)) => blobs = Some(std::path::PathBuf::from(path)),
            _ => return Err(format!("unread argument {arg:?}").into()),
        }
    }
    let mut reader = TapeReader::open_with_rolling_limit(Path::new(&dir), 0)?;
    if let Some(blobs) = blobs {
        reader.set_blob_dir(blobs);
    }
    let mut fold = Fold::with_blob_store(reader.blob_store());
    // (origin, channel, direction) to (frames, events).
    let mut frames: BTreeMap<(String, String, &'static str), (u64, usize)> = BTreeMap::new();
    // (origin, channel, direction, refusal) to (frames refused, first seq refused).
    let mut refused: BTreeMap<(String, String, &'static str, String), (u64, u64)> = BTreeMap::new();
    let (mut records, mut last) = (0u64, None);
    while limit.is_none_or(|limit| records < limit) {
        let Some(env) = reader.read_next()? else {
            break;
        };
        records += 1;
        last = Some(env.seq.0);
        let out = fold.take_projected(&env, |event| {
            matches!(
                event,
                Event::BalanceAttested { .. }
                    | Event::PositionAttested { .. }
                    | Event::CashPosting { .. }
                    | Event::AccountEvidence { .. }
                    | Event::PositionEvidence { .. }
                    | Event::HistoryWindow { .. }
                    | Event::Fill { .. }
                    | Event::OrderState { .. }
                    | Event::AccountTerms { .. }
                    | Event::AccountLifecycle { .. }
                    | Event::VenueTermDeclared(_)
                    | Event::WordStated { .. }
                    | Event::OrderSubmitted { .. }
                    | Event::OrderDispatched { .. }
                    | Event::Maintenance { .. }
            )
        });
        let (origin, channel, way) = if let Record::Frame {
            origin,
            channel,
            direction,
            ..
        } = &env.record
        {
            let way = match direction {
                Direction::In => "in",
                Direction::Out => "out",
            };
            (origin.clone(), channel.clone(), way)
        } else {
            (String::new(), String::new(), "record")
        };
        let entry = frames
            .entry((origin.clone(), channel.clone(), way))
            .or_insert((0, 0));
        entry.0 += 1;
        entry.1 += out.events.len();
        if let Some(refusal) = out.decode_error {
            let entry = refused
                .entry((origin, channel, way, refusal.detail))
                .or_insert((0, env.seq.0));
            entry.0 += 1;
        }
    }
    for ((origin, channel, way), (n, events)) in &frames {
        println!("frames\t{origin}\t{channel}\t{way}\t{n}\t{events}");
    }
    for ((origin, channel, way, refusal), (n, first)) in &refused {
        println!("refused\t{origin}\t{channel}\t{way}\t{n}\t{first}\t{refusal}");
    }
    match last {
        Some(seq) => println!("records\t{records}\tlast_seq\t{seq}"),
        None => println!("records\t0"),
    }
    Ok(())
}
