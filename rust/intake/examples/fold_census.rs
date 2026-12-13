//! Decode census of a tape's permanent ledger: for every origin, channel and direction, how many
//! frames the fold took, how many events it decoded from them, and how many frames it refused,
//! by refusal. The view keeps none of the events, so memory stays flat on a tape of any length.
//!
//! Two builds that read a tape the same way print the same census, which is what this is for:
//! `fold_census TAPE_DIR` under the build before a change to how frames are read and under the
//! build after it, compared whole. It compares counts, not the content of each event.
use std::collections::BTreeMap;
use std::path::Path;

use intake::Fold;
use tape::record::{Direction, Record};
use tape::store::TapeReader;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::args().nth(1).ok_or("usage: fold_census TAPE_DIR")?;
    let mut reader = TapeReader::open_with_rolling_limit(Path::new(&dir), 0)?;
    let mut fold = Fold::with_blob_store(reader.blob_store());
    // (origin, channel, direction) to (frames, events).
    let mut frames: BTreeMap<(String, String, &'static str), (u64, usize)> = BTreeMap::new();
    // (origin, channel, direction, refusal) to (frames refused, first seq refused).
    let mut refused: BTreeMap<(String, String, &'static str, String), (u64, u64)> = BTreeMap::new();
    let (mut records, mut last) = (0u64, None);
    while let Some(env) = reader.read_next()? {
        records += 1;
        last = Some(env.seq.0);
        let out = fold.take_projected(&env, |_| false);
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
