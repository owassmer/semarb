//! Write a tape from a venue's recorded replies: the venue's declarations as a recorder writes
//! them at the head of a run, then each reply file of a directory as one frame on its channel,
//! in file-name order. For replaying a venue's own served history (its settled-market pages)
//! through the desk's fold and Z*'s training step.
//!
//! `replies_tape <tape> <origin> <channel> <replies dir>` prints the first reply's record and
//! the last record.

use std::path::Path;

use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter};

fn main() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let mut next = |what: &str| args.next().ok_or_else(|| format!("expected {what}"));
    let tape = next("a tape path")?;
    let origin = next("an origin")?.into_string().map_err(|_| "origin")?;
    let channel = next("a channel")?.into_string().map_err(|_| "channel")?;
    let replies = next("a replies directory")?;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("rows/sources");
    let bundle = intake::provenance::load_scoped_bundle(&dir, |o| o == origin)
        .map_err(|e| format!("the declarations: {e}"))?;
    let mut frames: Vec<(String, String, Vec<u8>)> = bundle
        .frames
        .into_iter()
        .map(|f| (f.origin, f.channel, f.payload))
        .collect();
    let first = frames.len();
    let mut files: Vec<_> = std::fs::read_dir(&replies)
        .map_err(|e| e.to_string())?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| e.to_string())?
        .into_iter()
        .map(|e| e.path())
        .collect();
    files.sort();
    for path in files {
        let payload = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        frames.push((origin.clone(), channel.clone(), payload));
    }
    let w = TapeWriter::open(Path::new(&tape), TapeConfig::unbounded()).map_err(|e| e.to_string())?;
    let mut last = 0u64;
    for (i, (origin, channel, payload)) in frames.into_iter().enumerate() {
        let t = u64::try_from(i).map_err(|_| "a record count")? + 1;
        w.append_batch_stamped(vec![(
            Stamp {
                wall_ns: t,
                monotonic_ns: t,
            },
            Record::Frame {
                stream_id: 1,
                origin,
                channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload,
            },
            StorageClass::Permanent,
        )])
        .map_err(|e| e.to_string())?;
        last = t;
    }
    w.close("completed").map_err(|e| e.to_string())?;
    println!("first reply at record {first}, {last} frames written");
    Ok(())
}
