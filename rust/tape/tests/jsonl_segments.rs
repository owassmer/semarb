//! Real segments, cut by `.agents/tools/record_tape_head.py`, which printed the counts below
//! from Python's own reading of the same lines. The digests pin this reader's reading of the
//! two files, by the definition at `jsonl::SegmentDigest`.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::PathBuf;

use tape::jsonl::{self, End, Error, Fault, Header, Next, Opened, Record, SegmentDigest};

/// A segment the recorder closed.
const CLOSED: &str = "closed.jsonl.zst";
/// A segment as it is while its writer is in the middle of a line: a flushed block, half of a
/// further line, and no end of frame.
const OPEN: &str = "open.jsonl.zst";

/// The digest of each fixture.
const CLOSED_DIGEST: &str = "fc1e5fd3b5bdf38ab17791188a7384bda67ffde5ef7923275821fe6312cd8622";
const OPEN_DIGEST: &str = "4a9f309a6a850783edeaa6ad39cd983da107664776e645cfda6e24824ff1e5eb";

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
    /// The digest of everything read: the header, and each record and marker in order.
    digest: String,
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
    let mut digest = SegmentDigest::of(segment.header());
    let end = loop {
        // A segment's reader is asked here as any caller asks it.
        match segment.next_line() {
            Ok(Next::Record(record)) => {
                digest.record(&record);
                records.push(record);
            }
            Ok(Next::Available(available)) => {
                digest.available(&available);
                markers += 1;
            }
            Ok(Next::End(end)) => break Ok(end),
            Err(error) => {
                // An error is given again, and nothing after it.
                assert_eq!(segment.next_line(), Err(error.clone()));
                break Err(error);
            }
        }
    };
    Ok(Some(Seen {
        header: segment.header().clone(),
        records,
        markers,
        digest: digest.so_far().to_string(),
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
    assert_eq!(seen.digest, CLOSED_DIGEST);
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
    // The recorder wrote the rule as a JSON object, and it is read as one.
    let rule: serde_json::Value =
        serde_json::from_str(&seen.header.keeps["polymarket-us/ws/private:rfq"])
            .expect("the keep rule is JSON");
    assert_eq!(rule["one_in"], 20);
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
    assert_eq!(seen.digest, OPEN_DIGEST);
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
        Err(Error::Decode { .. }) => {}
        Err(error) => panic!("{error:?}"),
        Ok(None) => panic!("read as a segment with no line yet"),
        Ok(Some(seen)) => {
            assert!(
                matches!(seen.end, Err(Error::Decode { .. })),
                "{:?}",
                seen.end
            );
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

/// A closed segment of the given lines after a header as the recorder writes it.
fn segment_of(lines: &[&str]) -> Vec<u8> {
    let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 3).unwrap();
    encoder.include_checksum(true).unwrap();
    let header = serde_json::json!({
        "record_tape": 1,
        "fields": jsonl::FIELDS,
        "host_pid": 7,
        "wall_clock": jsonl::WALL_CLOCK,
        "monotonic_clock": jsonl::MONOTONIC_CLOCK,
    });
    writeln!(encoder, "{header}").unwrap();
    for line in lines {
        writeln!(encoder, "{line}").unwrap();
    }
    encoder.finish().unwrap()
}

#[test]
fn after_a_line_that_is_not_one_nothing_more_is_read() {
    let valid = r#"[1, 2, "kalshi", "ws/v2:trade", "{}"]"#;
    let seen = whole(&segment_of(&[valid, "NOT_JSON", valid]));
    assert_eq!(seen.records.len(), 1);
    assert_eq!(
        seen.end,
        Err(Error::Line {
            number: 3,
            fault: Fault::NotJson
        })
    );
    // Without the line that is not one, the segment reads to its end.
    let seen = whole(&segment_of(&[valid, valid]));
    assert_eq!(seen.records.len(), 2);
    assert_eq!(seen.end, Ok(End::Closed));
}

#[test]
fn bytes_that_do_not_begin_as_a_frame_are_an_error_however_few() {
    let bytes = fixture(CLOSED);
    // The beginning of a frame's first four bytes is a segment with no line yet.
    for length in 0..4 {
        assert!(
            matches!(read(&bytes[..length]), Ok(None)),
            "{length} bytes of a frame"
        );
    }
    // Anything else is not a segment.
    for other in [
        &b"X"[..],
        b"\x28X",
        b"\x28\xb5\x2fX",
        b"XXXX",
        b"NOT A FRAME AT ALL",
    ] {
        assert!(matches!(read(other), Err(Error::NotAFrame)), "{other:?}");
    }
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
