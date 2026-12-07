//! Real segments, cut by `.agents/tools/record_tape_head.py`, which printed the counts and
//! digests below from Python's own reading of the same lines.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use tape::jsonl::{self, End, Error, Header, Next, Opened, Record, RecordsDigest};

/// A segment the recorder closed.
const CLOSED: &str = "closed.jsonl.zst";
/// A segment as it is while its writer is in the middle of a line: a flushed block, half of a
/// further line, and no end of frame.
const OPEN: &str = "open.jsonl.zst";

fn fixture(name: &str) -> Vec<u8> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name);
    fs::read(path).expect("the fixture is there")
}

/// What a segment's bytes gave, up to their end or the first error after the header.
struct Seen {
    header: Header,
    records: Vec<Record>,
    markers: u64,
    end: Result<End, Error>,
}

/// Read a segment's bytes through. None when they hold no whole line.
fn read(bytes: &[u8]) -> Result<Option<Seen>, Error> {
    let mut segment = match jsonl::read(bytes)? {
        Opened::Empty => return Ok(None),
        Opened::Segment(segment) => segment,
    };
    let mut records = Vec::new();
    let mut markers = 0;
    let end = loop {
        match segment.next_line() {
            Ok(Next::Record(record)) => records.push(record),
            Ok(Next::Available(_)) => markers += 1,
            Ok(Next::End(end)) => break Ok(end),
            Err(error) => break Err(error),
        }
    };
    Ok(Some(Seen {
        header: segment.header().clone(),
        records,
        markers,
        end,
    }))
}

fn whole(bytes: &[u8]) -> Seen {
    read(bytes)
        .expect("the header reads")
        .expect("the segment has a first line")
}

fn by_channel(records: &[Record]) -> BTreeMap<String, u64> {
    let mut counts = BTreeMap::new();
    for record in records {
        *counts
            .entry(format!("{}/{}", record.origin, record.channel))
            .or_insert(0) += 1;
    }
    counts
}

fn sha256(records: &[Record]) -> String {
    let mut digest = RecordsDigest::default();
    for record in records {
        digest.record(record);
    }
    digest.hex()
}

fn counts(pairs: &[(&str, u64)]) -> BTreeMap<String, u64> {
    pairs
        .iter()
        .map(|(key, count)| (key.to_string(), *count))
        .collect()
}

#[test]
fn a_closed_segment_reads_to_its_frame_end() {
    let seen = whole(&fixture(CLOSED));
    assert_eq!(seen.header.host_pid, 28803);
    assert!(seen.header.keeps.is_empty());
    assert_eq!(seen.records.len(), 399);
    assert_eq!(seen.markers, 0);
    assert_eq!(
        by_channel(&seen.records),
        counts(&[
            ("desk/ws/markets:trades:connected", 1),
            ("desk/ws/markets:trades:sent", 1),
            ("desk/ws/private:rfq:connected", 1),
            ("desk/ws/private:rfq:sent", 1),
            ("desk/ws/v2:ticker:connected", 1),
            ("desk/ws/v2:ticker:sent", 1),
            ("desk/ws/v2:trade:connected", 1),
            ("desk/ws/v2:trade:sent", 1),
            ("kalshi/ws/v2:ticker", 1),
            ("kalshi/ws/v2:trade", 137),
            ("polymarket-us/ws/markets:trades", 146),
            ("polymarket-us/ws/private:rfq", 107),
        ])
    );
    assert_eq!(
        sha256(&seen.records),
        "6f0dd0bdec7cf64b19bf715bd8eaeff26ad001930c7d1c90d9c27822dd32bb71"
    );
    assert!(matches!(seen.end, Ok(End::Closed)), "{:?}", seen.end);
}

#[test]
fn a_segment_still_being_written_reads_to_its_last_whole_line_and_says_it_is_open() {
    let seen = whole(&fixture(OPEN));
    assert_eq!(seen.header.host_pid, 32558);
    assert_eq!(
        seen.header.keeps.keys().collect::<Vec<_>>(),
        ["polymarket-us/ws/private:rfq"]
    );
    assert!(seen.header.keeps["polymarket-us/ws/private:rfq"].contains("\"one_in\": 20"));
    assert_eq!(seen.records.len(), 2998);
    assert_eq!(seen.markers, 1);
    assert_eq!(
        by_channel(&seen.records),
        counts(&[
            ("desk/ws/private:rfq:counts", 1),
            ("kalshi/ws/v2:market_lifecycle_v2", 27),
            ("kalshi/ws/v2:trade", 1789),
            ("polymarket-us/ws/markets:trades", 489),
            ("polymarket-us/ws/private:rfq", 692),
        ])
    );
    assert_eq!(
        sha256(&seen.records),
        "4056fba08f7e50b0a2f2f207a528e0de9308c5e114ce7bacb4a5e795b1dce80f"
    );
    assert!(matches!(seen.end, Ok(End::Open)), "{:?}", seen.end);
}

#[test]
fn every_cut_of_a_segment_reads_as_the_first_of_its_records_and_says_it_is_open() {
    let bytes = fixture(CLOSED);
    let all = whole(&bytes);
    let mut cuts: Vec<usize> = (0..64).map(|step| bytes.len() * step / 64).collect();
    cuts.extend([1, 9, bytes.len() - 5, bytes.len() - 4, bytes.len() - 1]);
    let mut with_no_line = 0;
    let mut with_lines = 0;
    for cut in cuts {
        match read(&bytes[..cut]).expect("a cut is not a fault") {
            None => with_no_line += 1,
            Some(seen) => {
                with_lines += 1;
                assert!(
                    matches!(seen.end, Ok(End::Open)),
                    "cut at {cut}: {:?}",
                    seen.end
                );
                assert_eq!(seen.header, all.header, "cut at {cut}");
                assert!(seen.records.len() <= all.records.len(), "cut at {cut}");
                assert_eq!(
                    seen.records[..],
                    all.records[..seen.records.len()],
                    "cut at {cut}"
                );
            }
        }
    }
    assert!(
        with_no_line > 0 && with_lines > 0,
        "{with_no_line} {with_lines}"
    );
    // A segment missing only the last byte of its checksum gives every record, and is open.
    let short = whole(&bytes[..bytes.len() - 1]);
    assert_eq!(short.records, all.records);
    assert!(matches!(short.end, Ok(End::Open)), "{:?}", short.end);
}

#[test]
fn a_frame_whose_checksum_does_not_match_is_an_error_and_never_a_closed_segment() {
    // The last four bytes of a frame are its checksum. The decoder gives the error in place of
    // the bytes of its last read, so the error comes at or before the frame's end: for a frame
    // this small, in place of the header.
    let mut bytes = fixture(CLOSED);
    let all = whole(&bytes);
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    match read(&bytes) {
        Err(Error::Io(_)) => {}
        Err(error) => panic!("{error:?}"),
        Ok(None) => panic!("read as a segment with no line yet"),
        Ok(Some(seen)) => {
            assert!(matches!(seen.end, Err(Error::Io(_))), "{:?}", seen.end);
            assert!(seen.records.len() <= all.records.len());
            assert_eq!(seen.records[..], all.records[..seen.records.len()]);
        }
    }
}

#[test]
fn a_segment_is_one_frame_and_bytes_after_its_end_are_an_error() {
    let one = fixture(CLOSED);
    let all = whole(&one);
    let two = [one.clone(), one].concat();
    let seen = whole(&two);
    assert!(matches!(seen.end, Err(Error::AfterFrame)), "{:?}", seen.end);
    assert_eq!(seen.records, all.records);
}

#[test]
fn a_damaged_segment_never_reads_as_closed() {
    let bytes = fixture(CLOSED);
    for at in [
        bytes.len() / 3,
        bytes.len() / 2,
        bytes.len() * 2 / 3,
        bytes.len() - 9,
    ] {
        for flip in [0x01, 0x55, 0x80] {
            let mut damaged = bytes.clone();
            damaged[at] ^= flip;
            if let Ok(Some(seen)) = read(&damaged) {
                assert!(
                    !matches!(seen.end, Ok(End::Closed)),
                    "damage of {flip:#04x} at {at} read as a closed segment"
                );
            }
        }
    }
}
