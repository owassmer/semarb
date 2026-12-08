//! Segments of JSON lines imported onto the tape: two recorder processes at once, a segment
//! still open, a file begun and gone on with, a file that changed, many connections under one
//! channel, a host that sleeps and boots again.

use std::cell::Cell;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use serde_json::json;
use tape::directory::{Appender, Next, Reader};
use tape::import::{
    self, Imported, Importing, Left, StatedLines, AVAILABLE, BINARY, IMPORTED, IMPORTING, TEXT,
};
use tape::jsonl::{self, SegmentDigest};
use tape::record::{
    Carried, Digest, Frame, Identity, Opened, Record, Run, RunId, Stamp, StreamId, What,
};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-import-{}-{name}", std::process::id()));
    if directory.try_exists().unwrap() {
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
    /// A line as it stands.
    Raw(&'static str),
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
            Line::Raw(line) => {
                writeln!(encoder, "{line}").unwrap();
                continue;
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

fn recorder(process: u64) -> Run {
    Run {
        process,
        monotonic_clock: jsonl::MONOTONIC_CLOCK.to_owned(),
        identity: Identity::Imported {
            format: jsonl::FORMAT.to_owned(),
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
            format!("importing {}", Importing::of(bytes).unwrap().name)
        }
        What::Stated { channel, bytes, .. } if channel == IMPORTED => {
            format!("imported {}", Imported::of(bytes).unwrap().name)
        }
        What::Stated { channel, .. } if channel == AVAILABLE => format!("{at} available"),
        What::Stated { channel, bytes, .. } => {
            format!("{at} stated {channel} {}", String::from_utf8_lossy(bytes))
        }
    }
}

/// Whether a record is a statement on one of the import's own two channels.
fn is_of_the_import(record: &Record) -> bool {
    matches!(&record.what, What::Stated { channel, .. } if channel == IMPORTING || channel == IMPORTED)
}

/// Whether a record is a statement the imported writer made of its own: one on a channel that
/// is neither the import's nor the availability markers'.
fn is_a_note(record: &Record) -> bool {
    matches!(
        &record.what,
        What::Stated { channel, .. }
            if channel != IMPORTING && channel != IMPORTED && channel != AVAILABLE
    )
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

/// What an importer states of a source file with lines, before its first: read from the file.
fn statement_of(path: &Path, writer: RunId, boot: &str) -> Importing {
    let jsonl::Opened::Segment(mut file) = jsonl::open(path).unwrap() else {
        panic!("the file has a header");
    };
    let mut digest = SegmentDigest::of(file.header());
    let (mut records, mut markers) = (0, 0);
    loop {
        match file.next_line().unwrap() {
            jsonl::Next::Record(record) => {
                digest.record(&record);
                records += 1;
            }
            jsonl::Next::Available(available) => {
                digest.available(&available);
                markers += 1;
            }
            jsonl::Next::End(_) => break,
        }
    }
    Importing {
        name: path.file_name().unwrap().to_str().unwrap().to_owned(),
        digest: digest.so_far(),
        lines: Some(StatedLines {
            records,
            markers,
            writer,
            boot: boot.to_owned(),
        }),
        header: file.header_line().to_vec(),
    }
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
    // its statement, whatever it says of a connection. A writer begins at its first line, and
    // each file's lines stand between the importer's two statements of it.
    let expected = [
        "began 1",
        "began 100",
        "importing records-0000000010.jsonl.zst",
        "10 stated ws/a:connected wss://a",
        "11 stated ws/a:sent subscribe a",
        "began 200",
        "importing records-0000000015.jsonl.zst",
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
    assert_eq!(usize::try_from(report.appended).unwrap(), expected.len());

    // A stream is the recorder's channel, its carriage unstated, and its frames text. Every
    // file of the two recorders is stated as of one boot, named by the first segment of it.
    for record in records(&tape) {
        match record.what {
            What::Opened(opened) => assert_eq!(opened.carried, Carried::Unstated),
            What::Received { frame, .. } => assert_eq!(frame.kind, TEXT),
            What::Stated { channel, bytes, .. } if channel == IMPORTING => {
                let lines = Importing::of(&bytes).unwrap().lines.unwrap();
                assert_eq!(lines.boot, FIRST_OF_100);
            }
            What::Began(_)
            | What::Stopped { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => {}
        }
    }

    // Every line is rebuilt from the tape, file by file, its header and its markers included.
    let rebuilt = all_hold(&tape, 3);
    assert_eq!((rebuilt[0].records, rebuilt[0].markers), (7, 1));
    assert_eq!((rebuilt[1].records, rebuilt[1].markers), (9, 0));

    // An import that runs again reads every file again, finds each to be what the tape states,
    // and appends nothing.
    let again = run_import(&source, &tape);
    assert!(again.imported.is_empty() && again.left.is_empty());
    assert_eq!(again.held, [FIRST_OF_100, FIRST_OF_200, SECOND_OF_100]);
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
            (FIRST_OF_100.to_owned(), Left::CouldBePreceded),
            (FIRST_OF_200.to_owned(), Left::Open),
        ]
    );
    assert!(records(&tape).is_empty());

    // The open segment closes: both are imported.
    segment(&source, FIRST_OF_200, 200, &first_of_200(), true);
    let report = run_import(&source, &tape);
    assert_eq!(report.imported.len(), 2);
    let before = records(&tape).len();

    // A later import goes on: the recorder, on the tape since the first, takes the frame on
    // the stream it opened then.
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

    // A file with a header and no line is stated and has no writer. A file with nothing yet
    // states only the instant in its name, and holds back what is at or after it.
    let silent = "records-1800000000000000100.jsonl.zst";
    let nothing_yet = "records-1800000000000000050.jsonl.zst";
    let after = "records-1800000000000000120.jsonl.zst";
    segment(&source, silent, 300, &[], true);
    fs::write(source.join(nothing_yet), b"").unwrap();
    segment(
        &source,
        after,
        100,
        &[Line::Frame(120, "kalshi", "ws/a", "a6")],
        true,
    );
    let report = run_import(&source, &tape);
    let imported: Vec<&str> = report.imported.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(imported, [silent]);
    assert_eq!(
        report.left,
        [
            (nothing_yet.to_owned(), Left::NoLine),
            (after.to_owned(), Left::CouldBePreceded),
        ]
    );
    let rebuilt = all_hold(&tape, 4);
    assert_eq!((rebuilt[3].records, rebuilt[3].markers), (0, 0));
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
        .filter(|record| is_a_note(record))
        .map(brief)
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
fn a_host_that_sleeps_and_boots_again_keeps_its_order_and_its_boots_are_stated() {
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
    let all = records(&tape);
    let frames: Vec<String> = all
        .iter()
        .filter(|record| !is_of_the_import(record))
        .map(brief)
        .filter(|brief| brief != "stopped" && brief != "began 1")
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
    // The importer states the boot it took each file to be of.
    let mut boots = Vec::new();
    for record in &all {
        if let What::Stated { channel, bytes, .. } = &record.what {
            if channel == IMPORTING {
                let stated = Importing::of(bytes).unwrap();
                boots.push((stated.name, stated.lines.unwrap().boot));
            }
        }
    }
    let first = "records-1.jsonl.zst".to_owned();
    let second = "records-4.jsonl.zst".to_owned();
    assert_eq!(
        boots,
        [
            (first.clone(), first.clone()),
            ("records-2.jsonl.zst".to_owned(), first.clone()),
            ("records-3.jsonl.zst".to_owned(), first),
            (second.clone(), second),
        ]
    );
    all_hold(&tape, 4);
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn what_cannot_be_imported_is_refused_before_anything_is_appended() {
    let source = scratch("refused-source");
    let tape = scratch("refused-tape");
    segment(&source, FIRST_OF_200, 200, &first_of_200(), true);
    run_import(&source, &tape);
    let before = records(&tape);
    let bad = "records-0000000100.jsonl.zst";

    // A record of the recorder's own on the channel the import states availability on.
    let lines = [
        Line::Frame(100, "kalshi", "ws/a", "a1"),
        Line::Note(110, AVAILABLE, ""),
    ];
    segment(&source, bad, 100, &lines, true);
    let fault = try_import(&source, &tape).unwrap_err();
    assert!(
        matches!(
            &fault,
            import::Error::Own { name, line: 2, why: import::Unstatable::Channel } if name == bad
        ),
        "{fault}"
    );
    assert_eq!(records(&tape), before);

    // A line that states a key twice.
    let lines = [
        Line::Frame(100, "kalshi", "ws/a", "a1"),
        Line::Raw(
            r#"{"available_wall_ns": 1, "available_monotonic_ns": 2, "available_wall_ns": 3}"#,
        ),
    ];
    segment(&source, bad, 100, &lines, true);
    let fault = try_import(&source, &tape).unwrap_err();
    assert!(
        matches!(
            &fault,
            import::Error::Source {
                name,
                error: jsonl::Error::Line { number: 3, fault: jsonl::Fault::Duplicate },
            } if name == bad
        ),
        "{fault}"
    );
    assert_eq!(records(&tape), before);
    all_hold(&tape, 1);

    // A file not named as the recorder names a segment is not one, whatever it holds.
    fs::remove_file(source.join(bad)).unwrap();
    fs::write(source.join("notes.jsonl.zst"), b"not a segment").unwrap();
    let report = run_import(&source, &tape);
    assert!(report.imported.is_empty() && report.left.is_empty());
    assert_eq!(report.held, [FIRST_OF_200]);

    // A file the tape holds, gone from the source, or there with other lines.
    fs::rename(source.join(FIRST_OF_200), source.join("elsewhere")).unwrap();
    let fault = try_import(&source, &tape).unwrap_err();
    assert!(
        matches!(&fault, import::Error::Missing { name } if name == FIRST_OF_200),
        "{fault}"
    );
    let mut other = first_of_200();
    other.push(Line::Frame(75, "polymarket-us", "ws/b", "b4"));
    segment(&source, FIRST_OF_200, 200, &other, true);
    let fault = try_import(&source, &tape).unwrap_err();
    assert!(
        matches!(&fault, import::Error::Changed { name } if name == FIRST_OF_200),
        "{fault}"
    );
    assert_eq!(records(&tape), before);
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn a_file_whose_first_line_the_tape_s_lines_come_after_is_left() {
    let source = scratch("precedes-source");
    let tape = scratch("precedes-tape");
    let held = "records-1800000000000001000.jsonl.zst";
    let lines = [
        Line::Frame(1000, "kalshi", "ws/a", "a1"),
        Line::Frame(1040, "kalshi", "ws/a", "a2"),
    ];
    segment(&source, held, 100, &lines, true);
    run_import(&source, &tape);
    // A segment of the same boot found afterwards, of lines from before those.
    let older = "records-1800000000000000500.jsonl.zst";
    let lines = [
        Line::Frame(500, "kalshi", "ws/b", "b1"),
        Line::Frame(600, "kalshi", "ws/b", "b2"),
    ];
    segment(&source, older, 200, &lines, true);
    let report = run_import(&source, &tape);
    assert!(report.imported.is_empty());
    assert_eq!(report.left, [(older.to_owned(), Left::Precedes)]);
    assert_eq!(report.held, [held]);
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

/// A tape as an importer leaves it that is killed once its word that a file's lines follow is
/// with the drive, and none of the lines is. The importer and the writer it began.
fn begun_and_killed(source: &Path, tape: &Path) -> (RunId, RunId) {
    let at = Stamp {
        wall_ns: AHEAD + 10,
        monotonic_ns: 10,
    };
    let mut appender = Appender::open(tape, 3, 1 << 20).unwrap();
    let killed = RunId(appender.append(at, &What::Began(importer())).unwrap());
    let writer = RunId(appender.append(at, &What::Began(recorder(100))).unwrap());
    let stated = statement_of(&source.join(FIRST_OF_100), writer, FIRST_OF_100);
    let importing = What::Stated {
        run: killed,
        channel: IMPORTING.to_owned(),
        bytes: stated.statement(),
    };
    appender.append(at, &importing).unwrap();
    appender.mark(at).unwrap();
    (killed, writer)
}

#[test]
fn a_file_stated_as_begun_is_gone_on_with_and_not_begun_again() {
    let source = scratch("begun-source");
    let tape = scratch("begun-tape");
    segment(&source, FIRST_OF_100, 100, &first_of_100(), true);
    let (killed, writer) = begun_and_killed(&source, &tape);

    let report = run_import(&source, &tape);
    assert_eq!(report.imported.len(), 1);
    let all = records(&tape);
    let said: Vec<String> = all.iter().map(brief).collect();
    assert_eq!(
        said[..6],
        [
            "began 1",
            "began 100",
            "importing records-0000000010.jsonl.zst",
            "began 1",
            "found stopped",
            "10 stated ws/a:connected wss://a",
        ]
    );
    let stated = all.iter().filter(
        |record| matches!(&record.what, What::Stated { channel, .. } if channel == IMPORTING),
    );
    assert_eq!(stated.count(), 1, "{said:?}");
    // The lines are the writer's that the statement named, and the importer found stopped is
    // the one that was killed.
    assert_eq!(
        all[4].what,
        What::Stopped {
            run: killed,
            by: RunId(all[3].seq)
        }
    );
    assert!(matches!(&all[5].what, What::Stated { run, .. } if *run == writer));
    all_hold(&tape, 1);
    for directory in [source, tape] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn a_file_that_changed_after_it_was_begun_is_not_gone_on_with() {
    let source = scratch("changed-source");
    let tape = scratch("changed-tape");
    segment(&source, FIRST_OF_100, 100, &first_of_100(), true);
    begun_and_killed(&source, &tape);
    let before = records(&tape);
    // The file of that name now holds one line more.
    let mut other = first_of_100();
    other.push(Line::Frame(65, "kalshi", "ws/a", "a5"));
    segment(&source, FIRST_OF_100, 100, &other, true);
    let fault = try_import(&source, &tape).unwrap_err();
    assert!(
        matches!(&fault, import::Error::Changed { name } if name == FIRST_OF_100),
        "{fault}"
    );
    assert_eq!(records(&tape), before);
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
    let mut digest = SegmentDigest::of(&jsonl::header_of(header.as_bytes()).unwrap());
    digest.record(&jsonl::Record {
        received_wall_ns: 7,
        received_monotonic_ns: 7,
        origin: "kalshi".to_owned(),
        channel: "ws/a".to_owned(),
        frame: jsonl::Frame::Text("a1".to_owned()),
    });
    let digest = digest.so_far();
    let at = Stamp {
        wall_ns: 7,
        monotonic_ns: 7,
    };
    let state = |run: RunId, channel: &str, bytes: Vec<u8>| What::Stated {
        run,
        channel: channel.to_owned(),
        bytes,
    };
    let imported = Imported {
        name: "file".to_owned(),
        digest,
    };
    let write = |name: &str, text: &str, kind: u8| {
        let tape = scratch(name);
        let mut appender = Appender::open(&tape, 3, 1 << 20).unwrap();
        let me = RunId(appender.append(at, &What::Began(importer())).unwrap());
        let run = RunId(appender.append(at, &What::Began(recorder(100))).unwrap());
        let importing = Importing {
            name: "file".to_owned(),
            digest,
            lines: Some(StatedLines {
                records: 1,
                markers: 0,
                writer: run,
                boot: "file".to_owned(),
            }),
            header: header.clone().into_bytes(),
        };
        appender
            .append(at, &state(me, IMPORTING, importing.statement()))
            .unwrap();
        let opened = What::Opened(Opened {
            run,
            origin: "kalshi".to_owned(),
            channel: "ws/a".to_owned(),
            carried: Carried::Unstated,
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
            .append(at, &state(me, IMPORTED, imported.statement()))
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

    // A statement that a file's lines are all on the tape, of a file none was begun of, is not
    // an importer's; and a line of an imported writer outside every file is in none.
    let tape = scratch("check-unbegun");
    let mut appender = Appender::open(&tape, 3, 1 << 20).unwrap();
    let me = RunId(appender.append(at, &What::Began(importer())).unwrap());
    appender
        .append(at, &state(me, IMPORTED, imported.statement()))
        .unwrap();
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
    let tape = scratch("check-unfiled");
    let mut appender = Appender::open(&tape, 3, 1 << 20).unwrap();
    let run = RunId(appender.append(at, &What::Began(recorder(100))).unwrap());
    appender
        .append(at, &state(run, "ws/a:connected", b"wss://a".to_vec()))
        .unwrap();
    appender.close(at).unwrap();
    let fault = import::verify(&tape).unwrap_err();
    assert!(matches!(fault, import::Error::Unfiled { .. }), "{fault}");
    fs::remove_dir_all(&tape).unwrap();
}
