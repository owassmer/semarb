//! Real-tape codec verification against captured segments in `data/records/`.
//!
//! - `real_live_tape_frames_decode_with_zero_refusals`: fast default check sampling recent closed
//!   segments across distinct recorders/channels and asserting zero refusals.
//! - `exhaustive_all_closed_records_archive_decode_zero_refusals`: `#[ignore]` sweep over 100% of
//!   closed `.jsonl.zst` segments in `data/records/` (every frame, zero cap), reporting exact
//!   per-(origin, channel) tallies and failing on any single refusal.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use serde_json::Value;

use codec::{kalshi_ws_v2, pmus_ws_retail};

fn closed_record_segments() -> Vec<PathBuf> {
    let dir = Path::new("/Users/owenwassmer/dev/semarb/data/records");
    if !dir.is_dir() {
        return Vec::new();
    }
    let now = SystemTime::now();
    let quiet_window = Duration::from_secs(120);
    let mut segs: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(dir).expect("read data/records") {
        let item = entry.expect("dir entry in data/records");
        let path = item.path();
        let is_record = path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.starts_with("records-") && n.ends_with(".jsonl.zst"));
        if !is_record {
            continue;
        }
        let meta = fs::metadata(&path).expect("segment metadata");
        let modified = meta.modified().expect("segment mtime");
        // Skip files written within the quiet window (actively open recorder segments).
        if let Ok(age) = now.duration_since(modified) {
            if age < quiet_window {
                continue;
            }
        }
        segs.push(path);
    }
    segs.sort();
    segs
}

fn scan_segment(
    seg_path: &Path,
    frame_cap: Option<u64>,
    counts: &mut BTreeMap<(String, String), u64>,
    refusals: &mut Vec<String>,
) -> (u64, u64) {
    let file = File::open(seg_path).expect("open segment");
    let dec = zstd::stream::read::Decoder::new(file).expect("zstd decoder");
    let mut reader = BufReader::new(dec);
    let mut line = String::new();
    // Read header line (skip non-array metadata header).
    let _ = reader.read_line(&mut line).expect("read header");
    let mut kalshi_ok = 0u64;
    let mut pmus_ok = 0u64;
    let mut seen = 0u64;

    loop {
        line.clear();
        let n = match reader.read_line(&mut line) {
            Ok(0) => break,
            Ok(n) => n,
            Err(err) => {
                refusals.push(format!(
                    "zstd read error in {} after {seen} frames: {err}",
                    seg_path.display()
                ));
                break;
            }
        };
        if n == 0 || !line.starts_with('[') {
            continue;
        }
        let rec: Value = serde_json::from_str(&line).expect("valid record line");
        let arr = rec.as_array().expect("record is array");
        let origin = arr[2].as_str().expect("origin string");
        let channel = arr[3].as_str().expect("channel string");
        if origin == "desk" {
            continue;
        }
        let Some(frame_text) = arr[4].as_str() else {
            continue;
        };
        match origin {
            "kalshi" => match kalshi_ws_v2::decode(frame_text.as_bytes()) {
                Ok(_) => {
                    kalshi_ok += 1;
                    *counts
                        .entry((origin.to_owned(), channel.to_owned()))
                        .or_insert(0) += 1;
                }
                Err(err) => {
                    if refusals.len() < 30 {
                        let preview: String = frame_text.chars().take(240).collect();
                        refusals.push(format!(
                            "kalshi/{channel} in {}: {err} | {preview}",
                            seg_path.display()
                        ));
                    }
                }
            },
            "polymarket-us" => match pmus_ws_retail::decode(frame_text.as_bytes()) {
                Ok(_) => {
                    pmus_ok += 1;
                    *counts
                        .entry((origin.to_owned(), channel.to_owned()))
                        .or_insert(0) += 1;
                }
                Err(err) => {
                    if refusals.len() < 30 {
                        let preview: String = frame_text.chars().take(240).collect();
                        refusals.push(format!(
                            "polymarket-us/{channel} in {}: {err} | {preview}",
                            seg_path.display()
                        ));
                    }
                }
            },
            other => {
                if refusals.len() < 30 {
                    refusals.push(format!(
                        "unexpected origin `{other}` in {}",
                        seg_path.display()
                    ));
                }
            }
        }
        seen += 1;
        if let Some(cap) = frame_cap {
            if seen >= cap {
                break;
            }
        }
    }
    (kalshi_ok, pmus_ok)
}

#[test]
fn real_live_tape_frames_decode_with_zero_refusals() {
    let segs = closed_record_segments();
    assert!(
        segs.len() >= 4,
        "expected >=4 closed real segments in /Users/owenwassmer/dev/semarb/data/records, found {}",
        segs.len()
    );
    let sample = &segs[segs.len() - 6..];
    let mut kalshi_ok = 0u64;
    let mut pmus_ok = 0u64;
    let mut counts: BTreeMap<(String, String), u64> = BTreeMap::new();
    let mut refusals: Vec<String> = Vec::new();

    for seg in sample {
        let (k, p) = scan_segment(seg, Some(25_000), &mut counts, &mut refusals);
        kalshi_ok += k;
        pmus_ok += p;
    }

    assert!(
        refusals.is_empty(),
        "real live tape refusals ({} shown):\n{}",
        refusals.len(),
        refusals.join("\n")
    );
    assert!(
        kalshi_ok > 10_000,
        "expected >10k real Kalshi frames decoded, got {kalshi_ok}"
    );
    assert!(
        pmus_ok > 10_000,
        "expected >10k real PMUS frames decoded, got {pmus_ok}"
    );
    eprintln!("sample live tape ok: kalshi={kalshi_ok}, pmus={pmus_ok}, channels={counts:?}");
}

#[test]
#[ignore = "full multi-GiB archive sweep; run explicitly with --release -- --ignored --nocapture"]
fn exhaustive_all_closed_records_archive_decode_zero_refusals() {
    let segs = closed_record_segments();
    assert!(
        !segs.is_empty(),
        "expected closed real segments in /Users/owenwassmer/dev/semarb/data/records"
    );
    let mut kalshi_ok = 0u64;
    let mut pmus_ok = 0u64;
    let mut counts: BTreeMap<(String, String), u64> = BTreeMap::new();
    let mut refusals: Vec<String> = Vec::new();

    for seg in &segs {
        let (k, p) = scan_segment(seg, None, &mut counts, &mut refusals);
        kalshi_ok += k;
        pmus_ok += p;
    }

    eprintln!(
        "EXHAUSTIVE archive sweep across {} closed segments: kalshi={kalshi_ok}, pmus={pmus_ok}",
        segs.len()
    );
    for ((origin, ch), n) in &counts {
        eprintln!("  {origin:14} {ch:45} {n}");
    }
    assert!(
        refusals.is_empty(),
        "archive sweep refusals ({} shown):\n{}",
        refusals.len(),
        refusals.join("\n")
    );
}
