//! Write a tape from a venue's recorded replies: the declarations of every origin the tape carries
//! (the replies' venue and each relayed channel's) as a recorder writes them at the head of a run, then, where a recorded tape is named, every frame that tape holds
//! on the channels named (the series a venue relays, as recorded), then each reply
//! file of a directory as one frame on its channel, in file-name order. For replaying a venue's
//! own served history (its settled-market pages) through the desk's fold and Z*'s training step,
//! with no account record in it.
//!
//! `replies_tape <tape> <origin> <channel> <replies dir> [<recorded tape> <origin>:<channel>[@<hex>]...]`
//! prints the first reply's record and the last record. With a recorded tape and no channel it
//! writes nothing and prints how many frames that tape holds of each origin on each channel. A
//! frame that refers to a body in the recorded tape's blob store (a governing document) is
//! copied as the reference it is: fold the written tape with that store.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter};

fn main() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let mut next = |what: &str| args.next().ok_or_else(|| format!("expected {what}"));
    let tape = next("a tape path")?;
    let origin = next("an origin")?.into_string().map_err(|_| "origin")?;
    let channel = next("a channel")?.into_string().map_err(|_| "channel")?;
    let replies = next("a replies directory")?;
    let recorded = args.next();
    let relayed: Vec<String> = args
        .map(|a| a.into_string().map_err(|_| "a relayed channel".to_owned()))
        .collect::<Result<_, _>>()?;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("rows/sources");
    // The declarations of every origin the tape carries: the replies' own, and each relayed
    // channel's (`<origin>:<channel>`), so every frame written is one its fold can read.
    let mut origins = BTreeSet::from([origin.clone()]);
    for named in &relayed {
        let (from, _) = named
            .split_once(':')
            .ok_or_else(|| format!("{named}: a relayed channel is named <origin>:<channel>"))?;
        origins.insert(from.to_owned());
    }
    let bundle = intake::provenance::load_scoped_bundle(&dir, |o| origins.contains(o))
        .map_err(|e| format!("the declarations: {e}"))?;
    // classified(wire_fact): the frame kind a recorder writes an HTTP reply's body under
    const REPLY: u16 = 200;
    // classified(wire_fact): a byte is two hex digits
    const HEX_PER_BYTE: usize = 2;
    // Each frame: its stream, origin, channel, kind and payload.
    let mut frames: Vec<(u64, String, String, u16, Vec<u8>)> = bundle
        .frames
        .into_iter()
        .map(|f| (1, f.origin, f.channel, REPLY, f.payload))
        .collect();
    let declared = frames.len();
    if let Some(recorded) = &recorded {
        let mut reader = TapeReader::open(Path::new(recorded)).map_err(|e| e.to_string())?;
        let mut held = BTreeMap::<String, u64>::new();
        loop {
            // A recorded tape that ends in a tear is read up to it, and the tear is named.
            let env = match reader.read_next() {
                Ok(Some(env)) => env,
                Ok(None) => break,
                Err(why) => {
                    eprintln!("the recorded tape is read up to: {why}");
                    break;
                }
            };
            let Record::Frame {
                stream_id,
                origin: from,
                channel: on,
                direction: Direction::In,
                kind,
                payload,
                ..
            } = env.record
            else {
                continue;
            };
            *held.entry(format!("{from}:{on}")).or_default() += 1;
            // A channel is named alone, or with the bytes its frames begin with, in hex after
            // an `@`: one message template of a socket that carries many.
            // Each is named `<origin>:<channel>`: a governing document is its issuer's frame,
            // not the venue's.
            let here = format!("{from}:{on}");
            let taken = relayed.iter().any(|named| match named.split_once('@') {
                Some((channel, prefix)) => {
                    channel == here
                        && payload
                            .iter()
                            .map(|b| format!("{b:02x}"))
                            .take(prefix.len().div_ceil(HEX_PER_BYTE))
                            .collect::<String>()
                            == *prefix
                }
                None => *named == here,
            });
            if taken {
                frames.push((stream_id, from, on, kind, payload));
            }
        }
        if relayed.is_empty() {
            println!("{held:?}");
            return Ok(());
        }
    }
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
        frames.push((1, origin.clone(), channel.clone(), REPLY, payload));
    }
    let w = TapeWriter::open(Path::new(&tape), TapeConfig::unbounded()).map_err(|e| e.to_string())?;
    let mut last = 0u64;
    for (i, (stream_id, origin, channel, kind, payload)) in frames.into_iter().enumerate() {
        let t = u64::try_from(i).map_err(|_| "a record count")? + 1;
        w.append_batch_stamped(vec![(
            Stamp {
                wall_ns: t,
                monotonic_ns: t,
            },
            Record::Frame {
                stream_id,
                origin,
                channel,
                account: String::new(),
                direction: Direction::In,
                kind,
                payload,
            },
            StorageClass::Permanent,
        )])
        .map_err(|e| e.to_string())?;
        last = t;
    }
    w.close("completed").map_err(|e| e.to_string())?;
    println!(
        "{declared} declarations, {} relayed frames, first reply at record {first}, {last} frames written",
        first - declared
    );
    Ok(())
}
