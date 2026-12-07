//! Real-tape codec verification via the canonical `tape::jsonl` reader against `data/records/`.
//!
//! Uses `tape::jsonl::open` + `tape::jsonl::begun` (canonical zstd frame & checksum verification —
//! zero mtime heuristics!) and accounts positively for **every** segment and **every** record by
//! origin, channel, frame kind (`Text` vs `Binary`), desk own statements, availability markers,
//! and segment termination (`End::Closed` vs `End::Open` vs `Opened::Empty`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use tape::jsonl::{self, End, Frame, Next, Opened};

use codec::{kalshi_ws_v2, pmus_ws_retail};

#[derive(Default)]
struct ArchiveTally {
    segments_closed: u64,
    segments_open: u64,
    segments_empty: u64,
    segments_capped: u64,
    open_segment_names: Vec<String>,
    availability_markers: u64,
    desk_own_records: u64,
    text_decoded_by_channel: BTreeMap<(String, String), u64>,
    binary_seen_by_channel: BTreeMap<(String, String), u64>,
    kalshi_text_decoded: u64,
    pmus_text_decoded: u64,
    total_records_examined: u64,
}

impl ArchiveTally {
    fn total_binary_seen(&self) -> u64 {
        self.binary_seen_by_channel.values().copied().sum()
    }

    fn total_text_decoded(&self) -> u64 {
        self.text_decoded_by_channel.values().copied().sum()
    }
}

fn discover_record_segments() -> Vec<PathBuf> {
    let dir = Path::new("/Users/owenwassmer/dev/semarb/data/records");
    if !dir.is_dir() {
        return Vec::new();
    }
    let mut segs: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(dir).expect("read data/records") {
        let item = entry.expect("dir entry in data/records");
        let path = item.path();
        if path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|name| jsonl::begun(name).is_some())
        {
            segs.push(path);
        }
    }
    segs.sort();
    segs
}

fn scan_segment(
    seg_path: &Path,
    frame_cap: Option<u64>,
    tally: &mut ArchiveTally,
    refusals: &mut Vec<String>,
) {
    let file_name = seg_path
        .file_name()
        .and_then(|n| n.to_str())
        .expect("segment path has UTF-8 filename")
        .to_owned();
    let mut seg = match jsonl::open(seg_path) {
        Ok(Opened::Empty) => {
            tally.segments_empty += 1;
            tally.open_segment_names.push(file_name);
            return;
        }
        Ok(Opened::Segment(seg)) => seg,
        Err(err) => {
            refusals.push(format!("jsonl::open fault in {file_name}: {err}"));
            return;
        }
    };

    let mut venue_seen = 0u64;
    loop {
        match seg.next_line() {
            Ok(Next::Available(_)) => {
                tally.availability_markers += 1;
            }
            Ok(Next::End(End::Closed)) => {
                tally.segments_closed += 1;
                break;
            }
            Ok(Next::End(End::Open)) => {
                tally.segments_open += 1;
                tally.open_segment_names.push(file_name);
                break;
            }
            Ok(Next::Record(rec)) => {
                tally.total_records_examined += 1;
                if rec.origin == jsonl::OWN {
                    tally.desk_own_records += 1;
                    continue;
                }
                match rec.frame {
                    Frame::Binary(_bytes) => {
                        *tally
                            .binary_seen_by_channel
                            .entry((rec.origin, rec.channel))
                            .or_insert(0) += 1;
                    }
                    Frame::Text(frame_text) => {
                        match rec.origin.as_str() {
                            "kalshi" => match kalshi_ws_v2::decode(frame_text.as_bytes()) {
                                Ok(_) => {
                                    tally.kalshi_text_decoded += 1;
                                    *tally
                                        .text_decoded_by_channel
                                        .entry((rec.origin, rec.channel))
                                        .or_insert(0) += 1;
                                }
                                Err(err) => {
                                    if refusals.len() < 30 {
                                        let preview: String =
                                            frame_text.chars().take(240).collect();
                                        refusals.push(format!(
                                            "kalshi/{} in {file_name}: {err} | {preview}",
                                            rec.channel
                                        ));
                                    }
                                }
                            },
                            "polymarket-us" => {
                                match pmus_ws_retail::decode(frame_text.as_bytes()) {
                                    Ok(_) => {
                                        tally.pmus_text_decoded += 1;
                                        *tally
                                            .text_decoded_by_channel
                                            .entry((rec.origin, rec.channel))
                                            .or_insert(0) += 1;
                                    }
                                    Err(err) => {
                                        if refusals.len() < 30 {
                                            let preview: String =
                                                frame_text.chars().take(240).collect();
                                            refusals.push(format!(
                                            "polymarket-us/{} in {file_name}: {err} | {preview}",
                                            rec.channel
                                        ));
                                        }
                                    }
                                }
                            }
                            other => {
                                if refusals.len() < 30 {
                                    refusals.push(format!(
                                        "unexpected origin `{other}` in {file_name}"
                                    ));
                                }
                            }
                        }
                        venue_seen += 1;
                        if let Some(cap) = frame_cap {
                            if venue_seen >= cap {
                                tally.segments_capped += 1;
                                break;
                            }
                        }
                    }
                }
            }
            Err(err) => {
                refusals.push(format!(
                    "tape::jsonl read fault in {file_name} after {venue_seen} venue frames: {err}"
                ));
                break;
            }
        }
    }
}

#[test]
fn real_live_tape_frames_decode_with_zero_refusals() {
    let segs = discover_record_segments();
    assert!(
        segs.len() >= 9,
        "expected >=9 real segments in /Users/owenwassmer/dev/semarb/data/records, found {}",
        segs.len()
    );
    // Sample 6 recent segments (taking older-than-tail-3 to hit closed segments deterministically
    // while still accounting for any open segment via canonical `tape::jsonl::End`).
    let start = segs.len() - 9;
    let end = segs.len() - 3;
    let sample = &segs[start..end];
    let mut tally = ArchiveTally::default();
    let mut refusals: Vec<String> = Vec::new();

    for seg in sample {
        scan_segment(seg, Some(25_000), &mut tally, &mut refusals);
    }

    assert!(
        refusals.is_empty(),
        "real live tape refusals ({} shown):\n{}",
        refusals.len(),
        refusals.join("\n")
    );
    assert_eq!(
        tally.total_records_examined,
        tally.desk_own_records + tally.total_text_decoded() + tally.total_binary_seen(),
        "every examined record must be positively accounted for by kind"
    );
    assert!(
        tally.kalshi_text_decoded > 10_000,
        "expected >10k real Kalshi frames decoded, got {}",
        tally.kalshi_text_decoded
    );
    assert!(
        tally.pmus_text_decoded > 10_000,
        "expected >10k real PMUS frames decoded, got {}",
        tally.pmus_text_decoded
    );
    eprintln!(
        "canonical tape::jsonl sample ok: examined={}, desk_own={}, kalshi_text={}, pmus_text={}, binary={}, avail_marks={}, closed={}, open={}, capped={}, channels={:?}",
        tally.total_records_examined,
        tally.desk_own_records,
        tally.kalshi_text_decoded,
        tally.pmus_text_decoded,
        tally.total_binary_seen(),
        tally.availability_markers,
        tally.segments_closed,
        tally.segments_open,
        tally.segments_capped,
        tally.text_decoded_by_channel
    );
}

#[test]
#[ignore = "full multi-GiB archive sweep; run explicitly with --release -- --ignored --nocapture"]
fn exhaustive_all_records_archive_decode_zero_refusals() {
    let segs = discover_record_segments();
    assert!(
        !segs.is_empty(),
        "expected real segments in /Users/owenwassmer/dev/semarb/data/records"
    );
    let mut tally = ArchiveTally::default();
    let mut refusals: Vec<String> = Vec::new();

    for seg in &segs {
        scan_segment(seg, None, &mut tally, &mut refusals);
    }

    eprintln!(
        "EXHAUSTIVE canonical tape::jsonl archive sweep across {} segments (closed={}, open={}, empty={}):",
        segs.len(),
        tally.segments_closed,
        tally.segments_open,
        tally.segments_empty
    );
    eprintln!(
        "  total_records_examined={}, desk_own={}, kalshi_text={}, pmus_text={}, binary_frames={}, availability_markers={}",
        tally.total_records_examined,
        tally.desk_own_records,
        tally.kalshi_text_decoded,
        tally.pmus_text_decoded,
        tally.total_binary_seen(),
        tally.availability_markers
    );
    if !tally.open_segment_names.is_empty() {
        eprintln!("  open/empty segments: {:?}", tally.open_segment_names);
    }
    for ((origin, ch), n) in &tally.text_decoded_by_channel {
        eprintln!("  TEXT   {origin:14} {ch:45} {n}");
    }
    for ((origin, ch), n) in &tally.binary_seen_by_channel {
        eprintln!("  BINARY {origin:14} {ch:45} {n}");
    }
    assert!(
        refusals.is_empty(),
        "archive sweep refusals ({} shown):\n{}",
        refusals.len(),
        refusals.join("\n")
    );
    assert_eq!(
        tally.total_records_examined,
        tally.desk_own_records + tally.total_text_decoded() + tally.total_binary_seen(),
        "100% of examined archive records must reconcile by grammar & kind"
    );
}
