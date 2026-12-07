//! The tape as a directory: appended across segments, taken up again after its writer stopped,
//! and read as one chain.

use std::fs;
use std::path::{Path, PathBuf};

use tape::directory::{Appender, End, Error, Next, Reader};
use tape::record::ConnectionId;
use tape::record::{Cut, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, What, Why};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!("semarb-tape-{}-{name}", std::process::id()));
    if directory.exists() {
        fs::remove_dir_all(&directory).unwrap();
    }
    directory
}

fn stamp(n: u64) -> Stamp {
    Stamp {
        wall_ns: 1_800_000_000_000_000_000 + n * 1_000,
        monotonic_ns: 5_000_000 + n * 1_000,
    }
}

fn run() -> Run {
    Run {
        process: 4242,
        monotonic_clock: "a test's clock".to_owned(),
        identity: Identity::JsonLines,
    }
}

/// A frame that does not compress, so a segment reaches its size.
fn frame(n: u64) -> Frame {
    let mut state = n.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let bytes = (0..2_000)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.to_le_bytes()[0]
        })
        .collect();
    Frame::Binary(bytes)
}

/// Everything a reader of the directory is given, and where the tape stops.
fn read(directory: &Path) -> (Vec<Record>, Vec<Cut>, End) {
    let mut reader = Reader::open(directory).unwrap();
    let mut records = Vec::new();
    let mut marks = Vec::new();
    loop {
        match reader.next_item().unwrap() {
            Next::Record(record) => records.push(record),
            Next::Marked { cut, .. } => marks.push(cut),
            Next::End(end) => return (records, marks, end),
        }
    }
}

fn segment_files(directory: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .filter(|name| name.ends_with(".tape"))
        .collect();
    names.sort();
    names
}

#[test]
fn records_appended_across_segments_read_back_as_one_tape() {
    let directory = scratch("across");
    // Segments of about 64 KiB, so that 300 frames of 2 KiB take several.
    let mut appender = Appender::open(&directory, 3, 64 << 10).unwrap();
    let mut written = Vec::new();
    let mut append = |appender: &mut Appender, n: u64, what: What| {
        let seq = appender.append(stamp(n), &what).unwrap();
        written.push(Record {
            seq,
            at: stamp(n),
            what,
        });
        seq
    };
    let began = RunId(append(&mut appender, 0, What::Began(run())));
    assert_eq!(began, RunId(Seq(0)));
    let opened = Opened {
        run: began,
        origin: "kalshi".to_owned(),
        channel: "ws/v2".to_owned(),
        endpoint: "wss://example".to_owned(),
    };
    let connection = ConnectionId(append(&mut appender, 1, What::Opened(opened.clone())));
    for n in 2..300 {
        append(
            &mut appender,
            n,
            What::Received {
                connection,
                frame: frame(n),
            },
        );
        if n % 10 == 0 {
            appender.mark(stamp(n)).unwrap();
        }
    }
    append(
        &mut appender,
        300,
        What::Ended {
            connection,
            why: Why::Desk,
        },
    );
    let closed = appender.close(stamp(301)).unwrap();
    assert_eq!(closed.next, Seq(301));

    let names = segment_files(&directory);
    assert!(names.len() > 3, "{names:?}");
    assert_eq!(names[0], "00000000000000000000.tape");

    let (records, marks, end) = read(&directory);
    assert_eq!(records, written);
    assert_eq!(end, End::Closed(closed));
    assert_eq!(marks.last(), Some(&closed));

    // Each later segment restates the writer and the connection that were live at its start.
    for name in &names[1..] {
        let file = fs::File::open(directory.join(name)).unwrap();
        let tape::segment::Opening::Segment(reader) = tape::segment::read(file).unwrap() else {
            panic!("{name} has a header");
        };
        assert_eq!(reader.header().runs, vec![(began, run())], "{name}");
        assert_eq!(
            reader.header().connections,
            vec![(connection, opened.clone())],
            "{name}"
        );
    }

    // A second writer continues from where the first closed, in a segment named for it.
    let mut appender = Appender::open(&directory, 3, 64 << 10).unwrap();
    assert_eq!(appender.next(), Seq(301));
    let seq = appender.append(stamp(400), &What::Began(run())).unwrap();
    assert_eq!(seq, Seq(301));
    let closed = appender.close(stamp(401)).unwrap();
    assert!(segment_files(&directory).contains(&"00000000000000000301.tape".to_owned()));
    let (records, _, end) = read(&directory);
    assert_eq!(records.len(), 302);
    assert_eq!(end, End::Closed(closed));
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_reader_begins_at_any_record_and_knows_what_is_open_there() {
    let directory = scratch("from");
    let mut appender = Appender::open(&directory, 3, 64 << 10).unwrap();
    let began = RunId(appender.append(stamp(0), &What::Began(run())).unwrap());
    let opened = Opened {
        run: began,
        origin: "kalshi".to_owned(),
        channel: "ws/v2".to_owned(),
        endpoint: "wss://example".to_owned(),
    };
    let connection = ConnectionId(
        appender
            .append(stamp(1), &What::Opened(opened.clone()))
            .unwrap(),
    );
    for n in 2..200 {
        let received = What::Received {
            connection,
            frame: frame(n),
        };
        appender.append(stamp(n), &received).unwrap();
        if n % 10 == 0 {
            appender.mark(stamp(n)).unwrap();
        }
    }
    appender.close(stamp(200)).unwrap();
    assert!(segment_files(&directory).len() > 2);
    let (all, _, end) = read(&directory);

    // From a record in a later segment: the same records from there on, and the connection
    // opened long before is known, from what the segment restates.
    for from in [0u64, 1, 2, 57, 150, 199] {
        let mut reader = Reader::from(&directory, Seq(from)).unwrap();
        let mut records = Vec::new();
        let stopped = loop {
            match reader.next_item().unwrap() {
                Next::Record(record) => {
                    if let What::Received { connection, .. } = &record.what {
                        assert_eq!(reader.connection(*connection), Some(&opened));
                    }
                    records.push(record);
                }
                Next::Marked { cut, .. } => assert!(cut.next > Seq(from)),
                Next::End(end) => break end,
            }
        };
        assert_eq!(
            records[..],
            all[usize::try_from(from).unwrap()..],
            "from {from}"
        );
        assert_eq!(stopped, end);
        assert_eq!(reader.run(began), Some(&run()));
    }
    // From beyond its end the tape gives nothing, yet.
    let mut reader = Reader::from(&directory, Seq(500)).unwrap();
    assert_eq!(reader.next_item().unwrap(), Next::End(end));
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_reader_follows_the_tape_as_it_is_written_and_from_one_writer_to_the_next() {
    let directory = scratch("follow");
    fs::create_dir_all(&directory).unwrap();
    let mut reader = Reader::open(&directory).unwrap();
    // Nothing is written.
    assert_eq!(
        reader.next_item().unwrap(),
        Next::End(End::Closed(Cut::empty()))
    );

    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let began = RunId(appender.append(stamp(0), &What::Began(run())).unwrap());
    let stated = |n: u64| What::Stated {
        run: began,
        channel: "clock".to_owned(),
        bytes: n.to_le_bytes().to_vec(),
    };
    appender.append(stamp(1), &stated(1)).unwrap();
    // Appended and not marked: a reader is given nothing.
    let mut given = Vec::new();
    let mut take = |reader: &mut Reader| loop {
        match reader.next_item().unwrap() {
            Next::Record(record) => given.push(record.seq.0),
            Next::Marked { .. } => {}
            Next::End(end) => break (end, given.clone()),
        }
    };
    let (end, seen) = take(&mut reader);
    assert!(
        matches!(end, End::Open(cut) if cut == Cut::empty()),
        "{end:?}"
    );
    assert!(seen.is_empty());
    let first = appender.mark(stamp(2)).unwrap();
    let (end, seen) = take(&mut reader);
    assert_eq!(end, End::Open(first));
    assert_eq!(seen, [0, 1]);
    appender.append(stamp(3), &stated(3)).unwrap();
    let closed = appender.close(stamp(4)).unwrap();
    let (end, seen) = take(&mut reader);
    assert_eq!(end, End::Closed(closed));
    assert_eq!(seen, [0, 1, 2]);

    // Another writer takes the tape up; the same reader goes on into its segment.
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    appender.append(stamp(5), &What::Began(run())).unwrap();
    let second = appender.mark(stamp(6)).unwrap();
    let (end, seen) = take(&mut reader);
    assert_eq!(end, End::Open(second));
    assert_eq!(seen, [0, 1, 2, 3]);
    appender.close(stamp(7)).unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_frame_on_a_connection_that_is_not_open_is_a_fault() {
    let directory = scratch("dangling");
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let began = RunId(appender.append(stamp(0), &What::Began(run())).unwrap());
    let opened = What::Opened(Opened {
        run: began,
        origin: "kalshi".to_owned(),
        channel: "ws/v2".to_owned(),
        endpoint: String::new(),
    });
    let connection = ConnectionId(appender.append(stamp(1), &opened).unwrap());
    let received = What::Received {
        connection,
        frame: frame(2),
    };
    appender.append(stamp(2), &received).unwrap();
    let ended = What::Ended {
        connection,
        why: Why::Origin,
    };
    appender.append(stamp(3), &ended).unwrap();
    appender.append(stamp(4), &received).unwrap();
    appender.close(stamp(5)).unwrap();
    let mut reader = Reader::open(&directory).unwrap();
    let fault = loop {
        match reader.next_item() {
            Ok(Next::End(end)) => panic!("read to {end:?}"),
            Ok(_) => {}
            Err(error) => break error,
        }
    };
    assert!(matches!(fault, Error::Dangling { seq: Seq(4) }), "{fault}");
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn one_process_appends_at_a_time() {
    let directory = scratch("lock");
    let first = Appender::open(&directory, 3, 1 << 20).unwrap();
    assert!(matches!(
        Appender::open(&directory, 3, 1 << 20),
        Err(Error::Locked)
    ));
    first.close(stamp(0)).unwrap();
    // Nothing was appended, so nothing was written.
    assert!(segment_files(&directory).is_empty());
    Appender::open(&directory, 3, 1 << 20).unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_writer_that_stopped_without_closing_is_continued_from_its_last_mark() {
    let directory = scratch("stopped");
    let image = scratch("stopped-image");
    fs::create_dir_all(&image).unwrap();
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let began = RunId(appender.append(stamp(0), &What::Began(run())).unwrap());
    let stated = |n: u64| What::Stated {
        run: began,
        channel: "clock".to_owned(),
        bytes: frame(n).bytes().to_vec(),
    };
    for n in 1..40 {
        appender.append(stamp(n), &stated(n)).unwrap();
    }
    let first_mark = appender.mark(stamp(40)).unwrap();
    let name = "00000000000000000000.tape";
    let length_at_first = fs::metadata(directory.join(name)).unwrap().len();
    for n in 40..80 {
        appender.append(stamp(n), &stated(n)).unwrap();
    }
    appender.mark(stamp(80)).unwrap();
    let length_at_second = fs::metadata(directory.join(name)).unwrap().len();

    // The directory as it would be had the writer stopped between its two marks: the file cut
    // part of the way through what the second mark flushed.
    let bytes = fs::read(directory.join(name)).unwrap();
    let cut = usize::try_from((length_at_first + length_at_second) / 2).unwrap();
    fs::write(image.join(name), &bytes[..cut]).unwrap();
    appender.close(stamp(81)).unwrap();

    let (records, _, end) = read(&image);
    assert_eq!(records.len(), 40);
    assert_eq!(end, End::Open(first_mark));

    // The next writer continues from that mark in a new segment, and the old file is as it was.
    let mut appender = Appender::open(&image, 3, 1 << 30).unwrap();
    assert_eq!(appender.next(), Seq(40));
    appender.append(stamp(100), &What::Began(run())).unwrap();
    let closed = appender.close(stamp(101)).unwrap();
    assert_eq!(fs::read(image.join(name)).unwrap(), bytes[..cut]);
    assert_eq!(segment_files(&image), [name, "00000000000000000040.tape"]);
    let (records, _, end) = read(&image);
    assert_eq!(records.len(), 41);
    assert_eq!(records[40].seq, Seq(40));
    assert_eq!(end, End::Closed(closed));

    // A writer that stopped before any mark covered a record left a file that gives nothing:
    // the next writer's first segment takes its name.
    let none = scratch("stopped-none");
    fs::create_dir_all(&none).unwrap();
    fs::write(
        none.join(name),
        &bytes[..200.min(usize::try_from(length_at_first).unwrap() - 1)],
    )
    .unwrap();
    let (records, _, _) = read(&none);
    assert!(records.is_empty());
    let mut appender = Appender::open(&none, 3, 1 << 30).unwrap();
    assert_eq!(
        appender.append(stamp(0), &What::Began(run())).unwrap(),
        Seq(0)
    );
    appender.close(stamp(1)).unwrap();
    let (records, _, end) = read(&none);
    assert_eq!(records.len(), 1);
    assert!(matches!(end, End::Closed(_)));

    for directory in [directory, image, none] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn a_segment_that_does_not_continue_the_one_before_it_is_a_fault() {
    let directory = scratch("chain");
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    appender.append(stamp(0), &What::Began(run())).unwrap();
    appender.close(stamp(1)).unwrap();
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    appender.append(stamp(2), &What::Began(run())).unwrap();
    appender.close(stamp(3)).unwrap();
    assert_eq!(read(&directory).0.len(), 2);
    // Put another first segment in the place of the first: the same length of tape, other
    // records. The second segment's header no longer names the cut before it.
    let other = scratch("chain-other");
    let mut appender = Appender::open(&other, 3, 1 << 30).unwrap();
    appender.append(stamp(9), &What::Began(run())).unwrap();
    appender.close(stamp(9)).unwrap();
    let name = "00000000000000000000.tape";
    fs::copy(other.join(name), directory.join(name)).unwrap();
    let mut reader = Reader::open(&directory).unwrap();
    let fault = loop {
        match reader.next_item() {
            Ok(Next::End(end)) => panic!("read to {end:?}"),
            Ok(_) => {}
            Err(error) => break error,
        }
    };
    assert!(matches!(fault, Error::Chain { .. }), "{fault}");
    for directory in [directory, other] {
        fs::remove_dir_all(directory).unwrap();
    }
}
