//! Segments of JSON lines imported onto the tape: two recorder processes at once, a segment
//! still open, an import killed and gone on with, many connections under one channel, a host
//! that sleeps and boots again.

use std::cell::Cell;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::json;
use tape::directory::{Appender, Next, Reader};
use tape::import::{self, AVAILABLE, BINARY, IMPORTED, IMPORTING, TEXT, TRANSPORT};
use tape::jsonl;
use tape::record::{Digest, Frame, Identity, Opened, Record, Run, RunId, Stamp, StreamId, What};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-import-{}-{name}", std::process::id()));
    if directory.exists() {
        fs::remove_dir_all(&directory).unwrap();
    }
    fs::create_dir_all(&directory).unwrap();
    directory
}

/// A wall clock this far ahead of the monotonic one.
const AHEAD: u64 = 1_800_000_000_000_000_000;

enum Line {
    /// A frame from an origin on a channel, at a monotonic instant.
    Frame(u64, &'static str, &'static str, &'static str),
    /// A record of the recorder's own.
    Note(u64, &'static str, &'static str),
    Marker(u64),
}

/// Write a segment as the recorder does, closed or with its frame left open. `wall` gives the
/// wall instant of a monotonic one.
fn segment_at(
    directory: &Path,
    name: &str,
    process: u64,
    lines: &[Line],
    closed: bool,
    wall: &dyn Fn(u64) -> u64,
) {
    let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 3).unwrap();
    encoder.include_checksum(true).unwrap();
    let header = json!({
        "record_tape": 1,
        "fields": jsonl::FIELDS,
        "host_pid": process,
        "wall_clock": jsonl::WALL_CLOCK,
        "monotonic_clock": jsonl::MONOTONIC_CLOCK,
        "keeps": {"polymarket-us/ws/b": "one in 20"},
    });
    writeln!(encoder, "{header}").unwrap();
    for line in lines {
        let value = match line {
            Line::Frame(at, origin, channel, text) => json!([wall(*at), at, origin, channel, text]),
            Line::Note(at, channel, text) => json!([wall(*at), at, "desk", channel, text]),
            Line::Marker(at) => {
                json!({"available_wall_ns": wall(*at), "available_monotonic_ns": at})
            }
        };
        writeln!(encoder, "{value}").unwrap();
    }
    let bytes = if closed {
        encoder.finish().unwrap()
    } else {
        encoder.flush().unwrap();
        encoder.get_ref().clone()
    };
    fs::write(directory.join(name), bytes).unwrap();
}

fn segment(directory: &Path, name: &str, process: u64, lines: &[Line], closed: bool) {
    segment_at(directory, name, process, lines, closed, &|at| AHEAD + at);
}

fn importer() -> Run {
    Run {
        process: 1,
        monotonic_clock: "a test's count".to_owned(),
        identity: Identity::AtReceipt {
            host: "test".to_owned(),
            boot: "test".to_owned(),
            binary: Digest::of(b"test"),
        },
    }
}

fn try_import(source: &Path, tape: &Path) -> Result<import::Report, import::Error> {
    let count = Cell::new(0u64);
    let now = || {
        count.set(count.get() + 1);
        Stamp {
            wall_ns: AHEAD + 1_000_000 + count.get(),
            monotonic_ns: 1_000_000 + count.get(),
        }
    };
    import::import(source, tape, importer(), 3, 1 << 20, &now)
}

fn run_import(source: &Path, tape: &Path) -> import::Report {
    try_import(source, tape).unwrap()
}

fn records(tape: &Path) -> Vec<Record> {
    let mut reader = Reader::open(tape);
    let mut records = Vec::new();
    loop {
        match reader.next_item().unwrap() {
            Next::Record(record) => records.push(record),
            Next::Marked { .. } => {}
            Next::End(_) => return records,
        }
    }
}

fn first_line(bytes: &[u8]) -> String {
    let first = bytes.split(|byte| *byte == b'\n').next().unwrap();
    String::from_utf8_lossy(first).into_owned()
}

/// A record in a few words, for comparing a tape with what is expected of it.
fn brief(record: &Record) -> String {
    let at = record.at.monotonic_ns;
    match &record.what {
        What::Began(run) => format!("began {}", run.process),
        What::Stopped { run, by } if run == by => "stopped".to_owned(),
        What::Stopped { .. } => "found stopped".to_owned(),
        What::Opened(opened) => format!("{at} opened {} {}", opened.origin, opened.channel),
        What::Received { frame, .. } => {
            format!("{at} received {}", String::from_utf8_lossy(&frame.bytes))
        }
        What::Sent { .. } => format!("{at} sent"),
        What::Ended { .. } => format!("{at} ended"),
        What::Stated { channel, bytes, .. } if channel == IMPORTING => {
            format!("importing {}", first_line(bytes))
        }
        What::Stated { channel, bytes, .. } if channel == IMPORTED => {
            format!("imported {}", first_line(bytes))
        }
        What::Stated { channel, .. } if channel == AVAILABLE => format!("{at} available"),
        What::Stated { channel, bytes, .. } => {
            format!("{at} stated {channel} {}", String::from_utf8_lossy(bytes))
        }
    }
}

fn briefs(tape: &Path) -> Vec<String> {
    records(tape).iter().map(brief).collect()
}

/// Every imported file's lines as rebuilt from the tape, each held to what was stated of it.
fn all_hold(tape: &Path, files: usize) -> Vec<import::Lines> {
    let checked = import::verify(tape).unwrap();
    assert_eq!(checked.len(), files);
    checked
        .into_iter()
        .map(|file| {
            assert!(file.holds(), "{file:?}");
            file.rebuilt.unwrap()
        })
        .collect()
}

const FIRST_OF_100: &str = "records-0000000010.jsonl.zst";
const FIRST_OF_200: &str = "records-0000000015.jsonl.zst";
const SECOND_OF_100: &str = "records-0000000080.jsonl.zst";

fn first_of_100() -> Vec<Line> {
    vec![
        Line::Note(10, "ws/a:connected", "wss://a"),
        Line::Note(11, "ws/a:sent", "subscribe a"),
        Line::Frame(20, "kalshi", "ws/a", "a1"),
        Line::Frame(30, "kalshi", "ws/a", "a2"),
        Line::Frame(40, "kalshi", "ws/a", "a3"),
        Line::Marker(45),
        Line::Note(50, "ws/a:keeps", "one in 20"),
        Line::Frame(60, "kalshi", "ws/a", "a4"),
    ]
}

fn first_of_200() -> Vec<Line> {
    vec![
        Line::Note(15, "ws/b:connected", "wss://b"),
        Line::Frame(25, "polymarket-us", "ws/b", "b1"),
        Line::Frame(35, "polymarket-us", "ws/b", "b2"),
        Line::Note(36, "ws/b:stopped", "wss://b"),
        Line::Note(37, "ws/b:closed", "wss://b"),
        Line::Note(55, "ws/b:connected", "wss://b"),
        Line::Frame(58, "polymarket-us", "ws/b", "b3"),
        Line::Note(59, "ws/b:disconnected", "ConnectionClosed: gone"),
        Line::Note(70, "ws/c:connected", "wss://c"),
    ]
}

fn second_of_100() -> Vec<Line> {
    vec![
        Line::Frame(80, "kalshi", "ws/a", "a5"),
        Line::Note(90, "ws/a:closed", "a sample's summary"),
    ]
}

#[test]
fn two_recorders_at_once_are_one_tape_in_the_order_of_the_receipt_clock() {
    let source = scratch("two-source");
    let tape = scratch("two-tape");
    segment(&source, FIRST_OF_100, 100, &first_of_100(), true);
    segment(&source, FIRST_OF_200, 200, &first_of_200(), true);
    segment(&source, SECOND_OF_100, 100, &second_of_100(), true);
    let report = run_import(&source, &tape);
    assert!(report.left.is_empty(), "{:?}", report.left);
    let names: Vec<&str> = report
        .imported
        .iter()
        .map(|file| file.name.as_str())
        .collect();
    assert_eq!(names, [FIRST_OF_100, FIRST_OF_200, SECOND_OF_100]);

    // One line is one record, in the order of the monotonic clock, each as what the line
    // states: a frame received on its channel's stream, and a record of the recorder's own as
    // its statement, whatever it says of a connection.
    let expected = [
        "began 1",
        "importing records-0000000010.jsonl.zst",
        "began 100",
        "10 stated ws/a:connected wss://a",
        "11 stated ws/a:sent subscribe a",
        "importing records-0000000015.jsonl.zst",
        "began 200",
        "15 stated ws/b:connected wss://b",
        "20 opened kalshi ws/a",
        "20 received a1",
        "25 opened polymarket-us ws/b",
        "25 received b1",
        "30 received a2",
        "35 received b2",
        "36 stated ws/b:stopped wss://b",
        "37 stated ws/b:closed wss://b",
        "40 received a3",
        "45 available",
        "50 stated ws/a:keeps one in 20",
        "55 stated ws/b:connected wss://b",
        "58 received b3",
        "59 stated ws/b:disconnected ConnectionClosed: gone",
        "60 received a4",
        "imported records-0000000010.jsonl.zst",
        "70 stated ws/c:connected wss://c",
        "imported records-0000000015.jsonl.zst",
        "importing records-0000000080.jsonl.zst",
        "80 received a5",
        "90 stated ws/a:closed a sample's summary",
        "imported records-0000000080.jsonl.zst",
        "stopped",
    ];
    assert_eq!(briefs(&tape), expected);
    assert_eq!(report.appended, 31);

    // A stream is the recorder's channel: no endpoint, the import's transport, text frames.
    for record in records(&tape) {
        match record.what {
            What::Opened(opened) => {
                assert_eq!(opened.transport, TRANSPORT);
                assert_eq!(opened.endpoint, "");
            }
            What::Received { frame, .. } => assert_eq!(frame.kind, TEXT),
            What::Began(_)
            | What::Stopped { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => {}
        }
    }

    // Every line is rebuilt from the tape, file by file, its header and its markers included.
    let checked = all_hold(&tape, 3);
    assert_eq!((checked[0].records, checked[0].markers), (7, 1));
    assert_eq!((checked[1].records, checked[1].markers), (9, 0));

    // An import that runs again finds nothing to do, and the tape is as it was.
    let again = run_import(&source, &tape);
    assert!(again.imported.is_empty() && again.left.is_empty());
    assert_eq!(again.appended, 0);
    assert_eq!(records(&tape).len(), expected.len());
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn a_segment_still_open_holds_back_what_it_could_precede_and_a_later_import_goes_on() {
    let source = scratch("open-source");
    let tape = scratch("open-tape");
    segment(&source, FIRST_OF_100, 100, &first_of_100(), true);
    segment(&source, FIRST_OF_200, 200, &first_of_200(), false);
    let report = run_import(&source, &tape);
    assert!(report.imported.is_empty());
    assert_eq!(
        report.left,
        [
            (
                FIRST_OF_100.to_owned(),
                "a segment still open could yet precede its lines"
            ),
            (FIRST_OF_200.to_owned(), "it is still open"),
        ]
    );
    assert!(records(&tape).is_empty());

    // The open segment closes: both are imported.
    segment(&source, FIRST_OF_200, 200, &first_of_200(), true);
    let report = run_import(&source, &tape);
    assert_eq!(report.imported.len(), 2);
    let before = records(&tape).len();

    // A later import goes on: the recorder's stream, open since the first, takes the frame.
    segment(&source, SECOND_OF_100, 100, &second_of_100(), true);
    let report = run_import(&source, &tape);
    assert_eq!(report.imported.len(), 1);
    let later: Vec<String> = records(&tape)[before..].iter().map(brief).collect();
    assert_eq!(
        later,
        [
            "began 1",
            "importing records-0000000080.jsonl.zst",
            "80 received a5",
            "90 stated ws/a:closed a sample's summary",
            "imported records-0000000080.jsonl.zst",
            "stopped",
        ]
    );
    all_hold(&tape, 3);

    // A segment with no line yet states nothing but the instant in its name, and holds back
    // what is at or after it.
    segment(
        &source,
        "records-1800000000000000100.jsonl.zst",
        300,
        &[],
        true,
    );
    fs::write(source.join("records-1800000000000000050.jsonl.zst"), b"").unwrap();
    let lines = [Line::Frame(120, "kalshi", "ws/a", "a6")];
    segment(
        &source,
        "records-1800000000000000120.jsonl.zst",
        100,
        &lines,
        true,
    );
    let report = run_import(&source, &tape);
    let imported: Vec<&str> = report.imported.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(imported, ["records-1800000000000000100.jsonl.zst"]);
    assert_eq!(
        report.left,
        [
            (
                "records-1800000000000000050.jsonl.zst".to_owned(),
                "its writer has flushed no line"
            ),
            (
                "records-1800000000000000120.jsonl.zst".to_owned(),
                "a segment still open could yet precede its lines"
            ),
        ]
    );
    all_hold(&tape, 4);
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn many_connections_under_one_channel_are_one_stream_and_the_recorder_s_own_words() {
    let source = scratch("many-source");
    let tape = scratch("many-tape");
    // A sample as the recorder takes one of books: connections opened one after another under
    // one channel name, their frames mixed, and one note at the end for them all.
    let lines = [
        Line::Note(10, "ws/books:connected", "wss://books"),
        Line::Note(11, "ws/books:sent", "subscribe 1"),
        Line::Frame(12, "polymarket-us", "ws/books", "first of 1"),
        Line::Note(13, "ws/books:connected", "wss://books"),
        Line::Note(14, "ws/books:sent", "subscribe 2"),
        Line::Frame(15, "polymarket-us", "ws/books", "second of 1"),
        Line::Frame(16, "polymarket-us", "ws/books", "first of 2"),
        Line::Note(17, "ws/books:connected", "wss://books"),
        Line::Frame(18, "polymarket-us", "ws/books", "third of 1"),
        Line::Frame(19, "polymarket-us", "ws/books", "first of 3"),
        Line::Note(20, "ws/books:closed", "a sample's summary"),
    ];
    segment(&source, FIRST_OF_100, 100, &lines, true);
    run_import(&source, &tape);
    let all = records(&tape);
    let streams: Vec<StreamId> = all
        .iter()
        .filter(|record| matches!(record.what, What::Opened(_)))
        .map(|record| StreamId(record.seq))
        .collect();
    assert_eq!(streams.len(), 1);
    let mut frames = 0;
    for record in &all {
        match &record.what {
            // Every frame is received on that stream, which no record ends.
            What::Received { stream, .. } => {
                assert_eq!(*stream, streams[0]);
                frames += 1;
            }
            What::Sent { .. } | What::Ended { .. } => panic!("{:?}", record.what),
            What::Began(_) | What::Stopped { .. } | What::Opened(_) | What::Stated { .. } => {}
        }
    }
    assert_eq!(frames, 5);
    let notes: Vec<String> = all
        .iter()
        .map(brief)
        .filter(|brief| brief.contains(" stated "))
        .collect();
    assert_eq!(
        notes,
        [
            "10 stated ws/books:connected wss://books",
            "11 stated ws/books:sent subscribe 1",
            "13 stated ws/books:connected wss://books",
            "14 stated ws/books:sent subscribe 2",
            "17 stated ws/books:connected wss://books",
            "20 stated ws/books:closed a sample's summary",
        ]
    );
    all_hold(&tape, 1);
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn a_host_that_sleeps_and_boots_again_keeps_its_order() {
    let source = scratch("boots-source");
    let tape = scratch("boots-tape");
    // The host slept between monotonic 1025 and 1026, for an hour: its monotonic clock stood
    // still and its wall clock did not.
    const HOUR: u64 = 3_600_000_000_000;
    let slept = |at: u64| {
        if at > 1025 {
            AHEAD + HOUR + at
        } else {
            AHEAD + at
        }
    };
    // Two processes that ran across the sleep, and one that began after it.
    let of_100 = [
        Line::Frame(1000, "kalshi", "ws/a", "a1"),
        Line::Frame(1020, "kalshi", "ws/a", "a2"),
        Line::Frame(1040, "kalshi", "ws/a", "a3"),
    ];
    let of_200 = [
        Line::Frame(1010, "kalshi", "ws/b", "b1"),
        Line::Frame(1030, "kalshi", "ws/b", "b2"),
    ];
    let of_300 = [Line::Frame(1035, "kalshi", "ws/c", "c1")];
    segment_at(&source, "records-1.jsonl.zst", 100, &of_100, true, &slept);
    segment_at(&source, "records-2.jsonl.zst", 200, &of_200, true, &slept);
    segment_at(&source, "records-3.jsonl.zst", 300, &of_300, true, &slept);
    // The host booted again, and a process took the number 100: its monotonic clock reads less
    // than the first had reached.
    let again = |at: u64| AHEAD + 2 * HOUR + at;
    let of_100_again = [
        Line::Frame(5, "kalshi", "ws/a", "a4"),
        Line::Frame(6, "kalshi", "ws/a", "a5"),
    ];
    segment_at(
        &source,
        "records-4.jsonl.zst",
        100,
        &of_100_again,
        true,
        &again,
    );
    run_import(&source, &tape);
    let frames: Vec<String> = briefs(&tape)
        .into_iter()
        .filter(|brief| !brief.contains("import") && brief != "stopped" && brief != "began 1")
        .collect();
    assert_eq!(
        frames,
        [
            "began 100",
            "1000 opened kalshi ws/a",
            "1000 received a1",
            "began 200",
            "1010 opened kalshi ws/b",
            "1010 received b1",
            "1020 received a2",
            "1030 received b2",
            "began 300",
            "1035 opened kalshi ws/c",
            "1035 received c1",
            "1040 received a3",
            // Another writer of the same number, with a stream of its own.
            "began 100",
            "5 opened kalshi ws/a",
            "5 received a4",
            "6 received a5",
        ]
    );
    all_hold(&tape, 4);
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn what_the_tape_could_not_state_is_refused_before_anything_is_appended() {
    let source = scratch("own-source");
    let tape = scratch("own-tape");
    segment(&source, FIRST_OF_200, 200, &first_of_200(), true);
    run_import(&source, &tape);
    let before = records(&tape);
    // A record of the recorder's own on the channel the import states availability on.
    let lines = [
        Line::Frame(100, "kalshi", "ws/a", "a1"),
        Line::Note(110, AVAILABLE, ""),
    ];
    segment(&source, "records-0000000100.jsonl.zst", 100, &lines, true);
    let fault = try_import(&source, &tape).unwrap_err();
    assert!(
        matches!(
            &fault,
            import::Error::Own { name, line: 2, why: import::Unstatable::Channel }
                if name == "records-0000000100.jsonl.zst"
        ),
        "{fault}"
    );
    assert_eq!(records(&tape), before);
    all_hold(&tape, 1);
    // A file not named as the recorder names a segment is not one, whatever it holds.
    fs::remove_file(source.join("records-0000000100.jsonl.zst")).unwrap();
    fs::write(source.join("notes.jsonl.zst"), b"not a segment").unwrap();
    let report = run_import(&source, &tape);
    assert!(report.imported.is_empty() && report.left.is_empty());
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn the_check_of_an_import_fails_where_the_tape_holds_another_line() {
    // A tape as an import writes it, by hand: one file of one frame, stated with the digest of
    // the frame "a1".
    let header = json!({
        "record_tape": 1,
        "fields": jsonl::FIELDS,
        "host_pid": 100,
        "wall_clock": jsonl::WALL_CLOCK,
        "monotonic_clock": jsonl::MONOTONIC_CLOCK,
    })
    .to_string();
    let parsed = jsonl::header_of(header.as_bytes()).unwrap();
    let line = |text: &str| jsonl::Record {
        received_wall_ns: 7,
        received_monotonic_ns: 7,
        origin: "kalshi".to_owned(),
        channel: "ws/a".to_owned(),
        frame: jsonl::Frame::Text(text.to_owned()),
    };
    let mut digest = jsonl::SegmentDigest::of(&parsed);
    digest.record(&line("a1"));
    let digest = digest.hex();
    let at = Stamp {
        wall_ns: 7,
        monotonic_ns: 7,
    };
    let write = |name: &str, text: &str, kind: u8| {
        let tape = scratch(name);
        let mut appender = Appender::open(&tape, 3, 1 << 20).unwrap();
        let me = RunId(appender.append(at, &What::Began(importer())).unwrap());
        let state = |channel: &str, bytes: String| What::Stated {
            run: me,
            channel: channel.to_owned(),
            bytes: bytes.into_bytes(),
        };
        appender
            .append(at, &state(IMPORTING, format!("file\n100\n{header}")))
            .unwrap();
        let recorder = Run {
            process: 100,
            monotonic_clock: jsonl::MONOTONIC_CLOCK.to_owned(),
            identity: Identity::Imported,
        };
        let run = RunId(appender.append(at, &What::Began(recorder)).unwrap());
        let opened = What::Opened(Opened {
            run,
            origin: "kalshi".to_owned(),
            channel: "ws/a".to_owned(),
            transport: TRANSPORT.to_owned(),
            endpoint: String::new(),
        });
        let stream = StreamId(appender.append(at, &opened).unwrap());
        let frame = Frame {
            kind,
            bytes: text.as_bytes().to_vec(),
        };
        appender
            .append(at, &What::Received { stream, frame })
            .unwrap();
        appender
            .append(at, &state(IMPORTED, format!("file\n100\n1\n0\n{digest}")))
            .unwrap();
        appender.close(at).unwrap();
        let checked = import::verify(&tape).unwrap();
        fs::remove_dir_all(&tape).unwrap();
        assert_eq!(checked.len(), 1);
        checked[0].holds()
    };
    assert!(write("check-same", "a1", TEXT));
    // Another byte, the same bytes as a binary frame, and a kind no import writes.
    assert!(!write("check-other", "a2", TEXT));
    assert!(!write("check-binary", "a1", BINARY));
    assert!(!write("check-kind", "a1", 9));

    // And a statement that a file's lines are all on the tape, of a file none was begun of, is
    // not an importer's.
    let tape = scratch("check-unbegun");
    let mut appender = Appender::open(&tape, 3, 1 << 20).unwrap();
    let me = RunId(appender.append(at, &What::Began(importer())).unwrap());
    let imported = What::Stated {
        run: me,
        channel: IMPORTED.to_owned(),
        bytes: format!("file\n100\n1\n0\n{digest}").into_bytes(),
    };
    appender.append(at, &imported).unwrap();
    appender.close(at).unwrap();
    let fault = import::verify(&tape).unwrap_err();
    assert!(
        matches!(
            fault,
            import::Error::Statement {
                fault: import::NotAStatement::NotUnderWay,
                ..
            }
        ),
        "{fault}"
    );
    fs::remove_dir_all(&tape).unwrap();
}

/// The child of the test below: an import of the source and onto the tape that test names. It
/// does nothing unless that test started it.
#[test]
fn killed_import_child() {
    let (Some(source), Some(tape)) = (
        std::env::var_os("SEMARB_TAPE_KILLED_IMPORT_SOURCE"),
        std::env::var_os("SEMARB_TAPE_KILLED_IMPORT_TAPE"),
    ) else {
        return;
    };
    run_import(Path::new(&source), Path::new(&tape));
}

fn tape_bytes(tape: &Path) -> u64 {
    fs::read_dir(tape)
        .unwrap()
        .map(|entry| entry.unwrap().metadata().unwrap().len())
        .sum()
}

#[test]
fn a_file_stated_as_begun_with_no_line_on_the_tape_is_gone_on_with_and_not_begun_again() {
    let source = scratch("begun-source");
    let tape = scratch("begun-tape");
    segment(&source, FIRST_OF_100, 100, &first_of_100(), true);
    // The tape as an importer leaves it that is killed once its word that the file's lines
    // follow is with the drive, and none of the lines is.
    let jsonl::Opened::Segment(file) = jsonl::open(&source.join(FIRST_OF_100)).unwrap() else {
        panic!("the file has a header");
    };
    let mut statement = format!("{FIRST_OF_100}\n100\n").into_bytes();
    statement.extend_from_slice(file.header_line());
    let at = Stamp {
        wall_ns: AHEAD,
        monotonic_ns: 0,
    };
    let mut appender = Appender::open(&tape, 3, 1 << 20).unwrap();
    let killed = RunId(appender.append(at, &What::Began(importer())).unwrap());
    let importing = What::Stated {
        run: killed,
        channel: IMPORTING.to_owned(),
        bytes: statement,
    };
    appender.append(at, &importing).unwrap();
    appender.mark(at).unwrap();
    drop(appender);

    let report = run_import(&source, &tape);
    assert_eq!(report.imported.len(), 1);
    let all = briefs(&tape);
    let stated = all
        .iter()
        .filter(|brief| brief.starts_with("importing"))
        .count();
    assert_eq!(stated, 1, "{all:?}");
    assert_eq!(
        all[..4],
        [
            "began 1",
            "importing records-0000000010.jsonl.zst",
            "began 1",
            "found stopped"
        ]
    );
    all_hold(&tape, 1);
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn an_import_that_is_killed_is_gone_on_with_and_every_file_holds() {
    let source = scratch("killed-source");
    let tape = scratch("killed-tape");
    // Three files of two processes, of lines that do not compress to nothing, so that marks
    // fall inside each.
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut noise = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        format!(
            "{state:016x}{:016x}{:016x}",
            state.rotate_left(17),
            state.rotate_left(41)
        )
    };
    let mut lines = 0u64;
    for (name, process, from) in [
        ("records-1.jsonl.zst", 100u64, 0u64),
        ("records-2.jsonl.zst", 200, 5),
        ("records-3.jsonl.zst", 100, 2_000_000),
    ] {
        let mut encoder = zstd::stream::write::Encoder::new(Vec::new(), 3).unwrap();
        let header = json!({
            "record_tape": 1,
            "fields": jsonl::FIELDS,
            "host_pid": process,
            "wall_clock": jsonl::WALL_CLOCK,
            "monotonic_clock": jsonl::MONOTONIC_CLOCK,
        });
        writeln!(encoder, "{header}").unwrap();
        for n in 0..12_000u64 {
            let at = from + n * 10;
            let text: String = (0..6).map(|_| noise()).collect();
            let line = json!([AHEAD + at, at, "kalshi", format!("ws/{}", n % 3), text]);
            writeln!(encoder, "{line}").unwrap();
            lines += 1;
        }
        fs::write(source.join(name), encoder.finish().unwrap()).unwrap();
    }

    // Start the import and kill it once the tape has grown, wherever it then is, until an
    // import finishes by itself.
    let mut kills = 0;
    for _ in 0..200 {
        let before = tape_bytes(&tape);
        let mut child = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "killed_import_child", "--test-threads=1"])
            .env("SEMARB_TAPE_KILLED_IMPORT_SOURCE", &source)
            .env("SEMARB_TAPE_KILLED_IMPORT_TAPE", &tape)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let began = Instant::now();
        let finished = loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert!(status.success(), "an import failed: {status}");
                break true;
            }
            if tape_bytes(&tape) > before + 600_000 {
                break false;
            }
            assert!(
                began.elapsed() < Duration::from_secs(120),
                "an import hangs"
            );
            thread::sleep(Duration::from_millis(1));
        };
        if finished {
            break;
        }
        child.kill().unwrap();
        child.wait().unwrap();
        kills += 1;
        // Killed wherever it was, the tape reads, and each file wholly on it holds.
        for file in import::verify(&tape).unwrap() {
            assert!(file.holds(), "after {kills} kills: {file:?}");
        }
    }
    assert!(kills >= 2, "the import was killed {kills} times");
    let report = run_import(&source, &tape);
    assert!(report.imported.is_empty() && report.left.is_empty());

    // Every line is on the tape once: each file holds to its digest, and the lines are as many
    // as were written.
    let checked = all_hold(&tape, 3);
    assert_eq!(checked.iter().map(|file| file.records).sum::<u64>(), lines);
    let all = records(&tape);
    let received = all
        .iter()
        .filter(|record| matches!(record.what, What::Received { .. }))
        .count();
    assert_eq!(u64::try_from(received).unwrap(), lines);
    // Each killed importer was found stopped by the one after it, and some file's lines were
    // appended by more than one of them.
    let found = all
        .iter()
        .filter(|record| matches!(&record.what, What::Stopped { run, by } if run != by))
        .count();
    assert!(found >= 1 && found <= kills, "{found} of {kills}");
    let mut began: std::collections::BTreeMap<String, RunId> = std::collections::BTreeMap::new();
    let mut across = 0;
    for record in &all {
        if let What::Stated {
            run,
            channel,
            bytes,
        } = &record.what
        {
            if channel == IMPORTING {
                began.insert(first_line(bytes), *run);
            } else if channel == IMPORTED && began.get(&first_line(bytes)) != Some(run) {
                across += 1;
            }
        }
    }
    assert!(across >= 1, "no file was gone on with by a later import");
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}
