//! Extract whole-second publisher `StreamTick` observations from recorded `ledger_*.zst` tape
//! segments into a compact `reading::semantic::observed::Carried` binary for witness building.
//!
//! Usage:
//! `extract_ticks OUT_BIN [--window START_S:END_S]... SEGMENT.zst...`
//!
//! Decodes every inbound frame open-universe through `codec::declared_frame` with zero venue or
//! publisher hardcoding, keeping the first stated value per whole second (matching `Observed`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use exact::num::Q;
use reading::semantic::observed::{whole_second_tick, Carried};
use tape::record::{Direction, Record};
use tape::segment::SegmentReader;
use view::encoding::Encoded as _;

// classified(wire_fact): milliseconds in one second
const MS_PER_S: i64 = 1000;
// classified(wire_fact): nanoseconds in one second
const NS_PER_S: u64 = 1_000_000_000;
// classified(wire_fact): wall-clock slack in seconds around target windows when pre-filtering frames
const RECEIPT_SLACK_S: i64 = 30;
// classified(wire_fact): maximum gap in seconds merged into one dense Carried slice
const MAX_GAP_S: i64 = 300;

fn parse_window(raw: &str) -> Result<(i64, i64), String> {
    let (a, b) = raw
        .split_once(':')
        .ok_or_else(|| format!("invalid --window {raw}: expected START_S:END_S"))?;
    let lo: i64 = a.parse().map_err(|e| format!("invalid window start {a}: {e}"))?;
    let hi: i64 = b.parse().map_err(|e| format!("invalid window end {b}: {e}"))?;
    if hi < lo {
        return Err(format!("inverted window {lo}:{hi}"));
    }
    Ok((lo, hi))
}

fn within(sec: i64, windows: &[(i64, i64)], pad: i64) -> bool {
    windows.is_empty()
        || windows
            .iter()
            .any(|&(lo, hi)| sec >= lo - pad && sec <= hi + pad)
}

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let out_path = PathBuf::from(
        args.next()
            .ok_or("usage: extract_ticks OUT_BIN [--window START_S:END_S]... SEGMENT.zst...")?,
    );
    let mut windows: Vec<(i64, i64)> = Vec::new();
    let mut segments: Vec<PathBuf> = Vec::new();
    while let Some(arg) = args.next() {
        if arg == "--window" {
            let val = args.next().ok_or("missing value after --window")?;
            windows.push(parse_window(&val)?);
        } else {
            segments.push(PathBuf::from(arg));
        }
    }
    if segments.is_empty() {
        return Err("no segment files provided".into());
    }

    let codecs = intake::declared_codecs().map_err(|e| e.to_string())?;
    let mut ticks: BTreeMap<(String, String), BTreeMap<i64, Q>> = BTreeMap::new();
    let mut decoded_frames = 0u64;
    let mut kept_ticks = 0u64;
    let mut failed_frames = 0u64;

    for seg in &segments {
        let mut reader = SegmentReader::open(Path::new(seg))
            .map_err(|e| format!("{}: {e}", seg.display()))?;
        let mut seq = 0u64;
        loop {
            let env = match reader.next_envelope() {
                Ok(Some(e)) => e,
                Ok(None) => break,
                Err(why) => {
                    eprintln!("segment {} stopped at tear: {why}", seg.display());
                    break;
                }
            };
            let Record::Frame {
                origin,
                channel,
                direction: Direction::In,
                payload,
                ..
            } = env.record
            else {
                continue;
            };
            if !windows.is_empty() {
                if let Ok(wall_s) = i64::try_from(env.stamp.wall_ns / NS_PER_S) {
                    if !within(wall_s, &windows, RECEIPT_SLACK_S) {
                        continue;
                    }
                }
            }
            seq += 1;
            let events = match codecs.decode(&origin, &channel, "", seq, &payload) {
                Ok(evs) => evs,
                Err(_) => {
                    failed_frames += 1;
                    continue;
                }
            };
            decoded_frames += 1;
            for event in &events {
                let Some((pub_bytes, id, ms, value)) = whole_second_tick(event) else {
                    continue;
                };
                let Ok(publisher) = std::str::from_utf8(pub_bytes) else {
                    continue;
                };
                let sec = ms.div_euclid(MS_PER_S);
                if !within(sec, &windows, 0) {
                    continue;
                }
                let entry = ticks
                    .entry((publisher.to_owned(), id.to_owned()))
                    .or_default();
                if let std::collections::btree_map::Entry::Vacant(slot) = entry.entry(sec) {
                    slot.insert(value.clone());
                    kept_ticks += 1;
                }
            }
        }
    }

    // Split sparse ranges (> MAX_GAP_S empty seconds) into separate dense Carried slices.
    let mut carried = Carried::new();
    for ((publisher, id), seconds) in ticks {
        let mut run_start: Option<i64> = None;
        let mut run_last: i64 = 0;
        let mut run_vals: Vec<Option<Q>> = Vec::new();
        for (sec, val) in seconds {
            match run_start {
                None => {
                    run_start = Some(sec);
                    run_last = sec;
                    run_vals.push(Some(val));
                }
                Some(first) => {
                    let gap = sec - run_last;
                    if gap > MAX_GAP_S {
                        carried.push((publisher.clone(), id.clone(), first, std::mem::take(&mut run_vals)));
                        run_start = Some(sec);
                        run_last = sec;
                        run_vals.push(Some(val));
                    } else {
                        for _ in 1..gap {
                            run_vals.push(None);
                        }
                        run_vals.push(Some(val));
                        run_last = sec;
                    }
                }
            }
        }
        if let Some(first) = run_start {
            carried.push((publisher, id, first, run_vals));
        }
    }

    let mut bytes = Vec::new();
    carried.encode(&mut bytes);
    std::fs::write(&out_path, &bytes)
        .map_err(|e| format!("{}: {e}", out_path.display()))?;
    println!(
        "wrote {} ({} bytes): {} slices, {} whole-second ticks from {} frames ({} skipped)",
        out_path.display(),
        bytes.len(),
        carried.len(),
        kept_ticks,
        decoded_frames,
        failed_frames
    );
    Ok(())
}
