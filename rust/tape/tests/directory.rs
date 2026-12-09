//! The tape as a directory: appended across segments, kept lawful, taken up again after its
//! writer stopped, and read as one chain.

use std::fs;
use std::path::{Path, PathBuf};

use tape::directory::{Appender, Delivery, End, Error, Grade, Next, Reader};
use tape::record::{
    Cut, Digest, Frame, Live, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What, Why,
};
use tape::segment::{self, First};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!("semarb-tape-{}-{name}", std::process::id()));
    if directory.try_exists().unwrap() {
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

/// A writer at receipt, of a process number.
fn run(process: u64) -> Run {
    Run {
        process,
        monotonic_clock: "a test's clock".to_owned(),
        host: "host".to_owned(),
        boot: "boot".to_owned(),
        binary: Digest::of(b"a test"),
    }
}

fn opened(run: RunId) -> Opened {
    Opened {
        run,
        origin: "kalshi".to_owned(),
        channel: "ws/v2".to_owned(),
        transport: "a test's transport".to_owned(),
        endpoint: "wss://example".to_owned(),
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
    Frame { kind: 2, bytes }
}

fn stated(run: RunId, n: u64) -> What {
    What::Stated {
        run,
        channel: "clock".to_owned(),
        bytes: frame(n).bytes,
    }
}

/// Take the tape as a writer does: append its beginning and what it says of those before it.
fn begin(appender: &mut Appender, process: u64, at: Stamp) -> RunId {
    let name = RunId(appender.next());
    for what in appender.beginning(run(process)) {
        appender.append(at, &what).unwrap();
    }
    name
}

/// Everything a reader of the directory is given, and where the tape stops.
fn read(directory: &Path) -> (Vec<Record>, Vec<Cut>, End) {
    let mut reader = Reader::open(directory);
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

/// The fault a reader of the directory comes to.
fn fault(directory: &Path) -> Error {
    let mut reader = Reader::open(directory);
    loop {
        match reader.next_item() {
            Ok(Next::End(end)) => panic!("read to {end:?}"),
            Ok(Next::Record(_) | Next::Marked { .. }) => {}
            Err(error) => {
                // After a fault a reader reads no further.
                assert!(matches!(reader.next_item(), Err(Error::AfterFault)));
                return error;
            }
        }
    }
}

fn segment_files(directory: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .filter(|name| {
            Path::new(name)
                .extension()
                .is_some_and(|extension| extension == "tape")
        })
        .collect();
    names.sort();
    names
}

/// The header of a segment's file, which its reader gives once a mark has matched.
fn header(path: &Path) -> segment::Header {
    let segment::Opening::Segment(unmarked) = segment::read(fs::File::open(path).unwrap()).unwrap()
    else {
        panic!("{} has no header", path.display());
    };
    match unmarked.first_mark().unwrap() {
        First::Marked(header, _) => header,
        First::NotYet(_) => panic!("{}: no mark has covered its header", path.display()),
    }
}

/// The chain of a tape's records, from the records alone.
fn chain(records: &[Record]) -> Cut {
    records.iter().fold(Cut::empty(), |cut, record| {
        cut.after(record.at, &record.what).unwrap()
    })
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
    let began = RunId(append(&mut appender, 0, What::Began(run(1))));
    assert_eq!(began, RunId(Seq(0)));
    let stream = StreamId(append(&mut appender, 1, What::Opened(opened(began))));
    for n in 2..300 {
        append(
            &mut appender,
            n,
            What::Received {
                stream,
                frame: frame(n),
            },
        );
        if n % 10 == 0 {
            appender.mark(stamp(n), Grade::Process).unwrap();
        }
    }
    assert_eq!(appender.live().streams.get(&stream), Some(&opened(began)));
    let closed = appender.close(stamp(301)).unwrap();
    assert_eq!(closed.next, Seq(300));

    let names = segment_files(&directory);
    assert!(names.len() > 3, "{names:?}");
    assert_eq!(names[0], "00000000000000000000.tape");

    let (records, marks, end) = read(&directory);
    assert_eq!(records, written);
    // The writer closed its last segment without saying it stopped, so it is live where the tape
    // stops, and the tape is open there: the second writer below says the first one stopped.
    assert_eq!(end, End::Open(Some(closed)));
    assert_eq!(marks.last(), Some(&closed));
    // The cut the tape stops at is the chain of its records, in however many files they lie.
    assert_eq!(closed, chain(&records));

    // Each later segment restates the writer live and the stream open at its start.
    for name in &names[1..] {
        let header = header(&directory.join(name));
        assert_eq!(
            header.live.runs.into_iter().collect::<Vec<_>>(),
            vec![(began, run(1))],
            "{name}"
        );
        assert_eq!(
            header.live.streams.into_iter().collect::<Vec<_>>(),
            vec![(stream, opened(began))],
            "{name}"
        );
    }

    // A second writer takes the tape from where the first left it, in a segment named for it,
    // and says of the first, which did not say it stopped, that it has. Its stream goes with it.
    let mut appender = Appender::open(&directory, 3, 64 << 10).unwrap();
    assert_eq!(appender.next(), Seq(300));
    assert_eq!(appender.cut(), closed);
    assert_eq!(
        appender.beginning(run(2)),
        vec![
            What::Began(run(2)),
            What::Stopped {
                run: began,
                by: RunId(Seq(300))
            }
        ]
    );
    let second = begin(&mut appender, 2, stamp(400));
    assert_eq!(second, RunId(Seq(300)));
    assert_eq!(appender.live().runs.keys().collect::<Vec<_>>(), [&second]);
    assert!(appender.live().streams.is_empty());
    // The second says it stops, and a third finds nobody to speak for.
    let stopped = What::Stopped {
        run: second,
        by: second,
    };
    appender.append(stamp(401), &stopped).unwrap();
    let closed = appender.close(stamp(402)).unwrap();
    assert!(segment_files(&directory).contains(&"00000000000000000300.tape".to_owned()));
    let (records, _, end) = read(&directory);
    assert_eq!(records.len(), 303);
    assert_eq!(end, End::Closed(closed));
    let appender = Appender::open(&directory, 3, 64 << 10).unwrap();
    assert_eq!(appender.beginning(run(3)), vec![What::Began(run(3))]);
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_reader_begins_at_any_record_and_knows_what_is_open_there() {
    let directory = scratch("from");
    let mut appender = Appender::open(&directory, 3, 64 << 10).unwrap();
    let began = begin(&mut appender, 1, stamp(0));
    let stream = StreamId(
        appender
            .append(stamp(1), &What::Opened(opened(began)))
            .unwrap(),
    );
    for n in 2..200 {
        let received = What::Received {
            stream,
            frame: frame(n),
        };
        appender.append(stamp(n), &received).unwrap();
        if n % 10 == 0 {
            appender.mark(stamp(n), Grade::Process).unwrap();
        }
    }
    appender.close(stamp(200)).unwrap();
    assert!(segment_files(&directory).len() > 2);
    let (all, _, end) = read(&directory);

    // From a record in a later segment: the same records from there on, and the stream opened
    // long before is known, from what the segment restates.
    for from in [0u64, 1, 2, 57, 150, 199] {
        let mut reader = Reader::from(&directory, Seq(from));
        let mut records = Vec::new();
        let stopped = loop {
            match reader.next_item().unwrap() {
                Next::Record(record) => {
                    if let What::Received { stream, .. } = &record.what {
                        assert_eq!(reader.stream(*stream), Some(&opened(began)));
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
        assert_eq!(reader.run(began), Some(&run(1)));
    }
    // From beyond its end the tape gives nothing, yet.
    let mut reader = Reader::from(&directory, Seq(500));
    assert_eq!(reader.next_item().unwrap(), Next::End(end));
    fs::remove_dir_all(&directory).unwrap();
}

/// A reader delivers each record beside the stream it is on, as that stream was open at the
/// record's place: a frame's, an end's (whose stream the end takes away), and the one an
/// opening opens. A writer's beginning, its statements and its stop are on none. The records are
/// the ones `next_item` gives.
#[test]
fn a_record_is_delivered_with_the_stream_it_is_on_where_it_stands() {
    let directory = scratch("delivered");
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let began = begin(&mut appender, 1, stamp(0));
    let stream = StreamId(
        appender
            .append(stamp(1), &What::Opened(opened(began)))
            .unwrap(),
    );
    let received = What::Received {
        stream,
        frame: frame(2),
    };
    appender.append(stamp(2), &received).unwrap();
    appender.append(stamp(3), &stated(began, 3)).unwrap();
    let ended = What::Ended {
        stream,
        why: Why::Origin,
    };
    appender.append(stamp(4), &ended).unwrap();
    // The writer says it stopped, and closes the tape.
    let stopped = What::Stopped {
        run: began,
        by: began,
    };
    appender.append(stamp(5), &stopped).unwrap();
    let closed = appender.close(stamp(6)).unwrap();
    let mut reader = Reader::open(&directory);
    let mut delivered = Vec::new();
    let end = loop {
        match reader.next_delivered().unwrap() {
            Delivery::Record(given) => delivered.push(given),
            Delivery::Marked { .. } => {}
            Delivery::End(end) => break end,
        }
    };
    assert_eq!(end, End::Closed(closed));
    let (records, _, _) = read(&directory);
    assert_eq!(
        delivered
            .iter()
            .map(|given| given.record.clone())
            .collect::<Vec<_>>(),
        records
    );
    let streams: Vec<_> = delivered.iter().map(|given| given.stream.clone()).collect();
    let on = Some(opened(began));
    assert_eq!(streams, [None, on.clone(), on.clone(), None, on, None]);
    fs::remove_dir_all(&directory).unwrap();
}

/// A reader delivers each record with the writer whose clocks stamped it, by its name (the place
/// of the record that began it) and as it began: a beginning's own writer, named by the
/// beginning's place; a stop's sayer, which is the next writer where the one before did not say
/// it stopped, and a writer itself where it does; and otherwise the writer the record names or
/// that holds the stream it is on.
#[test]
fn a_record_is_delivered_with_the_writer_whose_clocks_stamped_it() {
    let directory = scratch("writers");
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let first = begin(&mut appender, 1, stamp(0));
    let stream = StreamId(
        appender
            .append(stamp(1), &What::Opened(opened(first)))
            .unwrap(),
    );
    let received = What::Received {
        stream,
        frame: frame(2),
    };
    appender.append(stamp(2), &received).unwrap();
    appender.append(stamp(3), &stated(first, 3)).unwrap();
    // The first writer closes its segment without saying it stopped.
    appender.close(stamp(4)).unwrap();
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let second = begin(&mut appender, 2, stamp(5));
    appender.append(stamp(6), &stated(second, 6)).unwrap();
    let stopped = What::Stopped {
        run: second,
        by: second,
    };
    appender.append(stamp(7), &stopped).unwrap();
    appender.close(stamp(8)).unwrap();
    let mut reader = Reader::open(&directory);
    let mut writers = Vec::new();
    loop {
        match reader.next_delivered().unwrap() {
            Delivery::Record(given) => writers.push((given.run, given.writer.process)),
            Delivery::Marked { .. } => {}
            Delivery::End(_) => break,
        }
    }
    // The first writer's beginning, opening, frame and statement; the second's beginning, its
    // word that the first stopped, its statement and its own stop.
    assert_eq!(first, RunId(Seq(0)));
    assert_eq!(second, RunId(Seq(4)));
    let (one, two) = ((first, 1), (second, 2));
    assert_eq!(writers, [one, one, one, one, two, two, two, two]);
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_reader_follows_the_tape_as_it_is_written_and_from_one_writer_to_the_next() {
    let directory = scratch("follow");
    fs::create_dir_all(&directory).unwrap();
    let mut reader = Reader::open(&directory);
    // Nothing is written.
    assert_eq!(
        reader.next_item().unwrap(),
        Next::End(End::Closed(Cut::empty()))
    );

    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let began = begin(&mut appender, 1, stamp(0));
    appender.append(stamp(1), &stated(began, 1)).unwrap();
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
    assert_eq!(end, End::Open(Some(Cut::empty())));
    assert!(seen.is_empty());
    let first = appender.mark(stamp(2), Grade::Process).unwrap();
    let (end, seen) = take(&mut reader);
    assert_eq!(end, End::Open(Some(first)));
    assert_eq!(seen, [0, 1]);
    appender.append(stamp(3), &stated(began, 3)).unwrap();
    let closed = appender.close(stamp(4)).unwrap();
    let (end, seen) = take(&mut reader);
    // The writer closed its segment without saying it stopped, so it is live where the tape
    // stops, and the tape is open there: the next writer to take it says the first one stopped.
    assert_eq!(end, End::Open(Some(closed)));
    assert_eq!(seen, [0, 1, 2]);

    // Another writer takes the tape up; the same reader goes on into its segment.
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    begin(&mut appender, 2, stamp(5));
    let second = appender.mark(stamp(6), Grade::Process).unwrap();
    let (end, seen) = take(&mut reader);
    assert_eq!(end, End::Open(Some(second)));
    // The second writer's beginning, and its word that the first has stopped.
    assert_eq!(seen, [0, 1, 2, 3, 4]);
    appender.close(stamp(7)).unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn the_tape_is_lawful() {
    let directory = scratch("lawful");
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let nobody = RunId(Seq(7));
    let nothing = StreamId(Seq(8));
    let received = |stream| What::Received {
        stream,
        frame: frame(2),
    };
    // Before any writer has begun, nothing but a beginning may stand.
    for what in [
        What::Opened(opened(nobody)),
        received(nothing),
        stated(nobody, 1),
        What::Stopped {
            run: nobody,
            by: nobody,
        },
    ] {
        assert!(matches!(
            appender.append(stamp(0), &what),
            Err(Error::Unlawful { seq: Seq(0) })
        ));
    }
    let began = begin(&mut appender, 1, stamp(0));
    let stream = StreamId(
        appender
            .append(stamp(1), &What::Opened(opened(began)))
            .unwrap(),
    );
    appender.append(stamp(2), &received(stream)).unwrap();
    let ended = What::Ended {
        stream,
        why: Why::Origin,
    };
    appender.append(stamp(3), &ended).unwrap();
    // A frame, a frame sent and a second end on a stream that has ended are refused, and the
    // tape is as it was.
    let sent = What::Sent {
        stream,
        frame: frame(4),
    };
    for what in [received(stream), sent, ended.clone()] {
        assert!(matches!(
            appender.append(stamp(4), &what),
            Err(Error::Unlawful { seq: Seq(4) })
        ));
    }
    assert_eq!(appender.next(), Seq(4));
    // The writer stops, and states nothing after.
    let stopped = What::Stopped {
        run: began,
        by: began,
    };
    appender.append(stamp(4), &stopped).unwrap();
    assert!(matches!(
        appender.append(stamp(5), &stated(began, 5)),
        Err(Error::Unlawful { seq: Seq(5) })
    ));
    appender.close(stamp(6)).unwrap();
    assert_eq!(read(&directory).0.len(), 5);

    // A reader that meets a record no lawful tape holds says so. Here a segment written
    // without the appender holds a frame on a stream nobody opened.
    let unlawful = scratch("unlawful");
    fs::create_dir_all(&unlawful).unwrap();
    let file = fs::File::create(unlawful.join("00000000000000000000.tape")).unwrap();
    let first = segment::Header {
        start: Cut::empty(),
        live: Live::default(),
    };
    let mut writer = segment::Writer::create(file, &first, 3).unwrap();
    writer.append(stamp(0), &What::Began(run(1))).unwrap();
    writer.append(stamp(1), &received(nothing)).unwrap();
    writer.close(stamp(2)).unwrap();
    let found = fault(&unlawful);
    assert!(matches!(found, Error::Unlawful { seq: Seq(1) }), "{found}");
    // And no writer takes such a tape up.
    assert!(matches!(
        Appender::open(&unlawful, 3, 1 << 30),
        Err(Error::Unlawful { seq: Seq(1) })
    ));
    for directory in [directory, unlawful] {
        fs::remove_dir_all(directory).unwrap();
    }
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
    let began = begin(&mut appender, 1, stamp(0));
    let stream = StreamId(
        appender
            .append(stamp(1), &What::Opened(opened(began)))
            .unwrap(),
    );
    for n in 2..40 {
        appender.append(stamp(n), &stated(began, n)).unwrap();
    }
    let first_mark = appender.mark(stamp(40), Grade::Process).unwrap();
    let name = "00000000000000000000.tape";
    let length_at_first = fs::metadata(directory.join(name)).unwrap().len();
    for n in 40..80 {
        appender.append(stamp(n), &stated(began, n)).unwrap();
    }
    appender.mark(stamp(80), Grade::Process).unwrap();
    let length_at_second = fs::metadata(directory.join(name)).unwrap().len();

    // The directory as it would be had the writer stopped between its two marks: the file cut
    // part of the way through what the second mark flushed.
    let bytes = fs::read(directory.join(name)).unwrap();
    let cut = usize::try_from((length_at_first + length_at_second) / 2).unwrap();
    fs::write(image.join(name), &bytes[..cut]).unwrap();
    appender.close(stamp(81)).unwrap();

    let (records, _, end) = read(&image);
    assert_eq!(records.len(), 40);
    assert_eq!(end, End::Open(Some(first_mark)));

    // The next writer continues from that mark in a new segment, with what was live there, and
    // the old file is as it was. It says of the first that it has stopped, and the stream the
    // first held is open no more.
    let mut appender = Appender::open(&image, 3, 1 << 30).unwrap();
    assert_eq!(appender.next(), Seq(40));
    assert_eq!(appender.live().streams.get(&stream), Some(&opened(began)));
    let second = begin(&mut appender, 2, stamp(100));
    let closed = appender.close(stamp(101)).unwrap();
    assert_eq!(fs::read(image.join(name)).unwrap(), bytes[..cut]);
    assert_eq!(segment_files(&image), [name, "00000000000000000040.tape"]);
    let restated = header(&image.join("00000000000000000040.tape"));
    assert_eq!(restated.start, first_mark);
    assert!(restated.live.streams.contains_key(&stream));
    let (records, _, end) = read(&image);
    assert_eq!(records.len(), 42);
    assert_eq!(records[40].seq, Seq(40));
    assert_eq!(
        records[41].what,
        What::Stopped {
            run: began,
            by: second
        }
    );
    // The second writer closed its segment without saying it stopped, so it is live where the
    // tape stops, and the tape is open there.
    assert_eq!(end, End::Open(Some(closed)));
    assert_eq!(closed, chain(&records));
    let mut reader = Reader::open(&image);
    while !matches!(reader.next_item().unwrap(), Next::End(_)) {}
    assert!(reader.live().streams.is_empty());
    assert_eq!(reader.live().runs.keys().collect::<Vec<_>>(), [&second]);

    // A writer that stopped before any mark covered a record left a file that gives nothing:
    // the next writer's first segment takes its name.
    let none = scratch("stopped-none");
    fs::create_dir_all(&none).unwrap();
    fs::write(
        none.join(name),
        &bytes[..200.min(usize::try_from(length_at_first).unwrap() - 1)],
    )
    .unwrap();
    let (records, _, end) = read(&none);
    assert!(records.is_empty());
    assert_eq!(end, End::Open(Some(Cut::empty())));
    let mut appender = Appender::open(&none, 3, 1 << 30).unwrap();
    assert_eq!(begin(&mut appender, 3, stamp(0)), RunId(Seq(0)));
    appender.close(stamp(1)).unwrap();
    let (records, _, end) = read(&none);
    assert_eq!(records.len(), 1);
    // Its writer closed the segment without saying it stopped, so the tape is open where it stops.
    assert!(matches!(end, End::Open(Some(_))));

    for directory in [directory, image, none] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn a_last_segment_that_is_faulty_is_not_continued_from() {
    let directory = scratch("faulty");
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    let began = begin(&mut appender, 1, stamp(0));
    for n in 1..60 {
        appender.append(stamp(n), &stated(began, n)).unwrap();
        if n % 20 == 0 {
            appender.mark(stamp(n), Grade::Process).unwrap();
        }
    }
    appender.close(stamp(60)).unwrap();
    // A byte of the file changed after its first mark. Its later marks covered records that
    // were with the drive, so a writer continuing from the first would lose them.
    let path = directory.join("00000000000000000000.tape");
    let mut bytes = fs::read(&path).unwrap();
    let at = bytes.len() * 2 / 3;
    bytes[at] ^= 0x40;
    fs::write(&path, &bytes).unwrap();
    let (mut given, mut reader) = (0, Reader::open(&directory));
    let found = loop {
        match reader.next_item() {
            Ok(Next::Record(_)) => given += 1,
            Ok(Next::Marked { .. }) => {}
            Ok(Next::End(end)) => panic!("read to {end:?}"),
            Err(error) => break error,
        }
    };
    assert!(matches!(found, Error::Segment { .. }), "{found}");
    assert!(given < 60);
    assert!(matches!(
        Appender::open(&directory, 3, 1 << 30),
        Err(Error::Segment { .. })
    ));
    assert_eq!(fs::read(&path).unwrap(), bytes);
    fs::remove_dir_all(&directory).unwrap();
}

/// A tape of three segments, each one writer's, and their names.
fn three_segments(name: &str) -> (PathBuf, Vec<String>) {
    let directory = scratch(name);
    for process in 1..4 {
        let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
        let me = begin(&mut appender, process, stamp(process * 10));
        appender
            .append(stamp(process * 10 + 1), &stated(me, process))
            .unwrap();
        appender.close(stamp(process * 10 + 2)).unwrap();
    }
    let names = segment_files(&directory);
    assert_eq!(names.len(), 3);
    (directory, names)
}

#[test]
fn a_segment_that_does_not_continue_the_one_before_it_is_a_fault() {
    let (directory, names) = three_segments("chain");
    assert_eq!(read(&directory).0.len(), 8);
    // Put another first segment in the place of the first: the same length of tape, other
    // records. The second segment's header no longer names the cut before it.
    let other = scratch("chain-other");
    let mut appender = Appender::open(&other, 3, 1 << 30).unwrap();
    let me = begin(&mut appender, 9, stamp(9));
    appender.append(stamp(9), &stated(me, 9)).unwrap();
    appender.close(stamp(9)).unwrap();
    fs::copy(other.join(&names[0]), directory.join(&names[0])).unwrap();
    let found = fault(&directory);
    assert!(
        matches!(&found, Error::Chain { name } if *name == names[1]),
        "{found}"
    );
    for directory in [directory, other] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn a_tape_with_a_segment_missing_is_a_fault() {
    let (directory, names) = three_segments("gap");
    fs::remove_file(directory.join(&names[1])).unwrap();
    let found = fault(&directory);
    assert!(matches!(found, Error::Gap { at: Seq(2) }), "{found}");
    // With its first segment missing, the tape does not hold its first record.
    let (directory_two, names) = three_segments("gap-first");
    fs::remove_file(directory_two.join(&names[0])).unwrap();
    let found = fault(&directory_two);
    assert!(matches!(found, Error::Before { first: Seq(2) }), "{found}");
    // A reader that begins in the second segment reads on from there.
    let mut reader = Reader::from(&directory_two, Seq(3));
    let mut given = 0;
    while let Next::Record(_) | Next::Marked { .. } = reader.next_item().unwrap() {
        given += 1;
    }
    assert!(given > 0);
    for directory in [directory, directory_two] {
        fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn a_segment_that_restates_what_the_records_do_not_make_is_a_fault() {
    let directory = scratch("restated");
    let mut appender = Appender::open(&directory, 3, 1 << 30).unwrap();
    begin(&mut appender, 1, stamp(0));
    let closed = appender.close(stamp(1)).unwrap();
    // A second segment that continues from the right cut and restates nobody, where the
    // records before it leave a writer live.
    let file = fs::File::create(directory.join("00000000000000000001.tape")).unwrap();
    let header = segment::Header {
        start: closed,
        live: Live::default(),
    };
    let mut writer = segment::Writer::create(file, &header, 3).unwrap();
    writer.append(stamp(2), &What::Began(run(2))).unwrap();
    writer.close(stamp(3)).unwrap();
    let found = fault(&directory);
    assert!(matches!(found, Error::Restated { .. }), "{found}");
    // Read from that segment on, what it restates is taken as given.
    let mut reader = Reader::from(&directory, Seq(1));
    assert!(matches!(reader.next_item().unwrap(), Next::Record(_)));
    fs::remove_dir_all(&directory).unwrap();
}
