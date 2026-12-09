//! Receipt: many threads handing records over, consumers fed, a sync, a hold, and what a
//! consumer finds when it asks without waiting. A writer killed in the middle of its work is
//! `killed_writer`.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use tape::directory::{Appender, Delivered, Delivery, End, Grade, Next, Reader};
use tape::receipt::{self, Clock, Held, Polled, Settings, Shut, Synced, HELD};
use tape::record::{Digest, Frame, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What, Why};

/// A directory of this test's own, empty.
fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("semarb-receipt-{}-{name}", std::process::id()));
    if directory.try_exists().unwrap() {
        fs::remove_dir_all(&directory).unwrap();
    }
    directory
}

fn clock() -> Clock {
    let began = Instant::now();
    Arc::new(move || Stamp {
        wall_ns: u64::try_from(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos(),
        )
        .unwrap(),
        monotonic_ns: u64::try_from(began.elapsed().as_nanos()).unwrap(),
    })
}

fn run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "std::time::Instant, nanoseconds since the test began".to_owned(),
        host: "host".to_owned(),
        boot: "boot".to_owned(),
        binary: Digest::of(b"a test"),
    }
}

fn text(words: String) -> Frame {
    Frame {
        kind: 1,
        bytes: words.into_bytes(),
    }
}

fn settings(feeds: usize) -> Settings {
    Settings {
        level: 3,
        segment_bytes: 256 << 10,
        mark_every: Duration::from_millis(20),
        hold_bytes: 64 << 20,
        feeds,
    }
}

/// Everything a reader of the directory is given, and where the tape stops.
fn read(directory: &Path) -> (Vec<Record>, End) {
    let mut reader = Reader::open(directory);
    let mut records = Vec::new();
    loop {
        match reader.next_item().unwrap() {
            Next::Record(record) => records.push(record),
            Next::Marked { .. } => {}
            Next::End(end) => return (records, end),
        }
    }
}

#[test]
fn every_consumer_is_fed_the_tape_and_each_thread_s_order_is_kept() {
    let directory = scratch("fed");
    let clock = clock();
    let (tape, feeds) = receipt::open(&directory, &settings(2), run(), clock.clone()).unwrap();
    let consumers: Vec<_> = feeds
        .into_iter()
        .map(|feed| {
            thread::spawn(move || feed.map(|delivered| delivered.record).collect::<Vec<_>>())
        })
        .collect();
    let producers: Vec<_> = (0..6u64)
        .map(|thread_number| {
            let receipt = tape.receipt();
            let clock = clock.clone();
            thread::spawn(move || {
                let origin = format!("origin-{thread_number}");
                let stream = receipt
                    .open(
                        &origin,
                        "ws",
                        "a test's transport",
                        "wss://example",
                        clock(),
                    )
                    .unwrap();
                for n in 0..2_000u64 {
                    let frame = text(format!("{thread_number}:{n}"));
                    if n % 97 == 0 {
                        stream.sent(frame, clock()).unwrap();
                    } else {
                        stream.received(frame, clock()).unwrap();
                    }
                }
                stream.end(Why::Desk, clock()).unwrap();
            })
        })
        .collect();
    for producer in producers {
        producer.join().unwrap();
    }
    let closed = tape.close().unwrap();
    let fed: Vec<Vec<Record>> = consumers
        .into_iter()
        .map(|consumer| consumer.join().unwrap())
        .collect();

    let (records, end) = read(&directory);
    assert_eq!(end, End::Closed(closed));
    // The writer's beginning, for each of six threads an opening, 2,000 frames and an end, and
    // the writer's word that it stopped.
    assert_eq!(records.len(), 1 + 6 * 2_002 + 1);
    assert!(matches!(records[0].what, What::Began(_)));
    let me = RunId(Seq(0));
    assert_eq!(
        records.last().map(|record| &record.what),
        Some(&What::Stopped { run: me, by: me })
    );
    for (place, record) in records.iter().enumerate() {
        assert_eq!(record.seq, Seq(u64::try_from(place).unwrap()));
    }
    assert_eq!(fed[0], records);
    assert_eq!(fed[1], records);
    // Each thread's frames are on the tape in the order the thread handed them over, on a
    // stream that names the transport and the endpoint it was opened with.
    let mut last = [None::<u64>; 6];
    for record in &records {
        match &record.what {
            What::Opened(opened) => assert_eq!(
                (opened.transport.as_str(), opened.endpoint.as_str()),
                ("a test's transport", "wss://example")
            ),
            What::Received { frame, .. } | What::Sent { frame, .. } => {
                let text = std::str::from_utf8(&frame.bytes).unwrap();
                let (thread_number, n) = text.split_once(':').unwrap();
                let slot = &mut last[thread_number.parse::<usize>().unwrap()];
                let n: u64 = n.parse().unwrap();
                assert!(
                    slot.is_none_or(|before| before + 1 == n),
                    "{text} after {slot:?}"
                );
                *slot = Some(n);
            }
            What::Began(_) | What::Stopped { .. } | What::Ended { .. } | What::Stated { .. } => {}
        }
    }
    assert_eq!(last, [Some(1_999); 6]);
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_sync_returns_when_what_was_handed_over_is_on_the_tape() {
    let directory = scratch("sync");
    let clock = clock();
    // Left to itself this writer would mark an hour from now.
    let slow = Settings {
        mark_every: Duration::from_secs(3_600),
        ..settings(0)
    };
    let (tape, _) = receipt::open(&directory, &slow, run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    for n in 0..50u64 {
        receipt
            .state("clock", n.to_le_bytes().to_vec(), clock())
            .unwrap();
    }
    thread::sleep(Duration::from_millis(50));
    // Nothing is marked, so a reader is given nothing.
    assert_eq!(read(&directory).0.len(), 0);
    let synced = receipt.sync().unwrap();
    assert_eq!(synced, Seq(51));
    let (records, end) = read(&directory);
    assert_eq!(records.len(), 51);
    assert!(matches!(end, End::Open(Some(cut)) if cut.next == Seq(51)));
    // Closing appends the writer's word that it stopped.
    let closed = tape.close().unwrap();
    assert_eq!(closed.next, Seq(52));
    // A closed tape takes nothing more, and says that it is closed.
    assert!(matches!(
        receipt.state("clock", Vec::new(), clock()),
        Err(Shut::Closed)
    ));
    assert!(matches!(receipt.sync(), Err(Shut::Closed)));
    fs::remove_dir_all(&directory).unwrap();
}

/// A record with no place in a segment ends the thread that handed it over, before it takes a
/// place: no consumer is fed it and the writer never meets it, so the tape takes the records
/// after it and writes what its consumers were fed.
#[test]
fn a_record_with_no_place_ends_the_thread_that_handed_it_over_and_the_tape_goes_on() {
    let directory = scratch("no-place");
    let clock = clock();
    let (tape, mut feeds) = receipt::open(&directory, &settings(1), run(), clock.clone()).unwrap();
    let feed = feeds.pop().unwrap();
    let consumer =
        thread::spawn(move || feed.map(|delivered| delivered.record).collect::<Vec<_>>());
    let receipt = tape.receipt();
    let stream = receipt
        .open(
            "origin",
            "ws",
            "a test's transport",
            "wss://example",
            clock(),
        )
        .unwrap();
    // A frame whose bytes alone fill an item. They are counted and never touched.
    let handed = {
        let clock = clock.clone();
        thread::spawn(move || {
            let whole = Frame {
                kind: 4,
                bytes: vec![0; tape::segment::ITEM_BYTES],
            };
            stream.received(whole, clock()).unwrap();
        })
    };
    assert!(
        handed.join().is_err(),
        "the thread that handed over a record with no place went on"
    );
    receipt
        .state("after", b"still taken".to_vec(), clock())
        .unwrap();
    receipt.sync().unwrap();
    let closed = tape.close().unwrap();
    let fed = consumer.join().unwrap();
    let (records, end) = read(&directory);
    assert_eq!(end, End::Closed(closed));
    assert_eq!(fed, records);
    // The writer's beginning, the stream's opening, its end as its thread gave it up, the
    // statement after, and the writer's stop. No frame.
    assert_eq!(records.len(), 5);
    assert!(matches!(records[0].what, What::Began(_)));
    assert!(matches!(records[1].what, What::Opened(_)));
    assert!(matches!(
        &records[2].what,
        What::Ended {
            why: Why::Failed(_),
            ..
        }
    ));
    assert!(matches!(&records[3].what, What::Stated { channel, .. } if channel == "after"));
    assert!(matches!(records[4].what, What::Stopped { .. }));
    fs::remove_dir_all(&directory).unwrap();
}

/// The witness that a record is with the drive is linear: it is neither `Copy` nor `Clone`. Were
/// it either, one of the two calls below would name two methods and not compile.
#[test]
fn the_witness_that_a_record_is_with_the_drive_is_neither_copied_nor_cloned() {
    trait AmbiguousIfCopy<A> {
        fn some_item() {}
    }
    impl<T: ?Sized> AmbiguousIfCopy<()> for T {}
    impl<T: Copy> AmbiguousIfCopy<u8> for T {}
    trait AmbiguousIfClone<A> {
        fn some_item() {}
    }
    impl<T: ?Sized> AmbiguousIfClone<()> for T {}
    impl<T: Clone> AmbiguousIfClone<u8> for T {}
    <Synced as AmbiguousIfCopy<_>>::some_item();
    <Synced as AmbiguousIfClone<_>>::some_item();
}

/// A statement stated synced is with the drive when the call returns: a reader is given it,
/// though the writer would not mark for an hour, and the witness names its record.
#[test]
fn a_statement_stated_synced_is_on_the_tape_when_the_call_returns() {
    let directory = scratch("state-synced");
    let clock = clock();
    let slow = Settings {
        mark_every: Duration::from_secs(3_600),
        ..settings(0)
    };
    let (tape, _) = receipt::open(&directory, &slow, run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    receipt.state("before", Vec::new(), clock()).unwrap();
    let synced = receipt.state_synced("tie", b"a tie".to_vec()).unwrap();
    assert_eq!(synced.record(), Seq(2));
    let (records, _) = read(&directory);
    assert_eq!(records.len(), 3);
    assert!(matches!(&records[2].what, What::Stated { channel, .. } if channel == "tie"));
    // It is the witness of that record of this tape, and of no other record or tape.
    assert!(synced.witnesses(&receipt, Seq(2)));
    assert!(!synced.witnesses(&receipt, Seq(1)));
    let elsewhere = scratch("state-synced-elsewhere");
    let (other, _) = receipt::open(&elsewhere, &slow, run(), clock.clone()).unwrap();
    other
        .receipt()
        .state("before", Vec::new(), clock())
        .unwrap();
    assert!(!synced.witnesses(&other.receipt(), Seq(2)));
    other.close().unwrap();
    tape.close().unwrap();
    for directory in [directory, elsewhere] {
        fs::remove_dir_all(directory).unwrap();
    }
}

/// A write entered on a stream holds its run's stop until it is left: once the stop has begun,
/// no other write is entered; the stop waits for the one held; and the run says it stopped only
/// after the write's frame, handed over while the entry was held.
#[test]
fn a_write_entered_holds_the_run_s_stop_until_it_is_left() {
    let directory = scratch("entered");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(0), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let stream = receipt
        .open("origin", "channel", "transport", "endpoint", clock())
        .unwrap();
    let entered = stream.enter().unwrap();
    let (stopped, stops) = mpsc::channel();
    let stopping = thread::spawn(move || stopped.send(tape.close()).unwrap());
    assert!(
        stops.recv_timeout(Duration::from_millis(200)).is_err(),
        "the run stopped with a write entered"
    );
    assert!(
        stream.enter().is_err(),
        "a write entered after the stop began"
    );
    stream
        .sent(
            Frame {
                kind: 1,
                bytes: b"an act".to_vec(),
            },
            entered.read().stamp(),
        )
        .unwrap();
    drop(entered);
    stops
        .recv_timeout(Duration::from_secs(10))
        .unwrap()
        .unwrap();
    stopping.join().unwrap();
    let (records, _) = read(&directory);
    let at = |sought: fn(&What) -> bool| records.iter().position(|record| sought(&record.what));
    let sent = at(|what| matches!(what, What::Sent { .. })).unwrap();
    let ended = at(|what| matches!(what, What::Stopped { .. })).unwrap();
    assert!(sent < ended);
    fs::remove_dir_all(&directory).unwrap();
}

/// A stop never waits on itself: with a consumer that has stopped taking and the hold full, a write
/// entered still hands over its frame once the run has begun to stop, since the hold then waits
/// on the appender alone; the stop returns, the write's frame before the run's stop.
#[test]
fn a_stop_with_a_write_entered_and_the_hold_full_returns() {
    let directory = scratch("entered-held");
    let clock = clock();
    let tight = Settings {
        hold_bytes: 8,
        ..settings(1)
    };
    let (tape, mut feeds) = receipt::open(&directory, &tight, run(), clock.clone()).unwrap();
    let mut consumer = feeds.pop().unwrap();
    // Every record outweighs this hold. The consumer takes the run's beginning, so the stream's
    // opening can be handed over; that opening may first wait for the writer to append the
    // beginning, and a hold's statement then comes before it. So the consumer takes every record
    // through the opening itself, and the sync puts every one with the drive: the hold is empty
    // when the statement fills it, and the consumer takes nothing more.
    take_through(&mut consumer, |what| matches!(what, What::Began(_)));
    let receipt = tape.receipt();
    let stream = receipt
        .open("origin", "channel", "transport", "endpoint", clock())
        .unwrap();
    take_through(&mut consumer, |what| matches!(what, What::Opened(_)));
    receipt.sync().unwrap();
    let entered = stream.enter().unwrap();
    // The consumer takes nothing more, so this fills the hold.
    receipt.state("before", vec![0; 16], clock()).unwrap();
    let (stopped, stops) = mpsc::channel();
    let stopping = thread::spawn(move || stopped.send(tape.close()).unwrap());
    assert!(stops.recv_timeout(Duration::from_millis(200)).is_err());
    let writing = thread::spawn(move || {
        let at = entered.read().stamp();
        stream
            .sent(
                Frame {
                    kind: 1,
                    bytes: vec![1; 16],
                },
                at,
            )
            .unwrap();
        drop(entered);
    });
    stops
        .recv_timeout(Duration::from_secs(10))
        .expect("the stop waited on its own consumer")
        .unwrap();
    writing.join().unwrap();
    stopping.join().unwrap();
    let (records, _) = read(&directory);
    let at = |sought: fn(&What) -> bool| records.iter().position(|record| sought(&record.what));
    let sent = at(|what| matches!(what, What::Sent { .. })).unwrap();
    let ended = at(|what| matches!(what, What::Stopped { .. })).unwrap();
    assert!(sent < ended);
    fs::remove_dir_all(&directory).unwrap();
}

/// Take a consumer's records through the first that is what is sought.
fn take_through(feed: &mut receipt::Feed, sought: fn(&What) -> bool) {
    while !sought(&feed.next().unwrap().record.what) {}
}

/// The cut of each mark a reader of the directory passes: how many records stand before it.
fn mark_cuts(directory: &Path) -> Vec<u64> {
    let mut reader = Reader::open(directory);
    let mut cuts = Vec::new();
    loop {
        match reader.next_item().unwrap() {
            Next::Record(_) => {}
            Next::Marked { cut, .. } => cuts.push(cut.next.0),
            Next::End(_) => return cuts,
        }
    }
}

/// Statements stated synced together make one trip to the drive: each is handed over in its
/// order, one sync covers them all, and each has the witness of its own record. No mark falls
/// between them, where a sync for each would set one after every statement.
#[test]
fn statements_stated_synced_together_share_one_sync_and_each_has_its_witness() {
    let directory = scratch("state-synced-each");
    let clock = clock();
    let slow = Settings {
        mark_every: Duration::from_secs(3_600),
        ..settings(0)
    };
    let (tape, _) = receipt::open(&directory, &slow, run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let ties: Vec<Vec<u8>> = (0..5u8).map(|tie| vec![tie]).collect();
    let witnesses = receipt
        .state_synced_each("tie", ties, Grade::Process)
        .unwrap();
    let places: Vec<Seq> = witnesses.iter().map(|witness| witness.record()).collect();
    assert_eq!(places, (1..6).map(Seq).collect::<Vec<_>>());
    assert!(witnesses
        .iter()
        .all(|witness| witness.witnesses(&receipt, witness.record())));
    tape.close().unwrap();
    let cuts = mark_cuts(&directory);
    assert!(cuts.iter().all(|next| *next <= 1 || *next >= 6), "{cuts:?}");
    fs::remove_dir_all(&directory).unwrap();
}

/// A witness states the grade its record is with the drive at: a statement stated at the drive's
/// grade is witnessed so, one stated at the process's grade so; and a sync at the drive's grade
/// reaches past records a mark at the process's grade already covered.
#[test]
fn a_witness_states_the_grade_its_record_is_with_the_drive_at() {
    let directory = scratch("graded");
    let (tape, _) = receipt::open(&directory, &settings(0), run(), clock()).unwrap();
    let receipt = tape.receipt();
    let process = receipt
        .state_synced_each("tie", vec![vec![1], vec![2]], Grade::Process)
        .unwrap();
    assert!(process
        .iter()
        .all(|witness| witness.grade() == Grade::Process));
    let drive = receipt
        .state_synced_each("tie", vec![vec![3]], Grade::Drive)
        .unwrap();
    assert!(drive.iter().all(|witness| witness.grade() == Grade::Drive));
    let process_reached = receipt.sync().unwrap();
    let drive_reached = receipt.sync_at(Grade::Drive).unwrap();
    assert!(drive_reached >= Seq(drive[0].record().0 + 1));
    assert!(process_reached >= drive_reached);
    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// A statement stated synced that waits for room is stamped when it takes its place, after the
/// wait the tape states, and not when its caller asked.
#[test]
fn a_synced_statement_is_stamped_when_it_takes_its_place() {
    let directory = scratch("synced-placed");
    let clock = clock();
    let tight = Settings {
        hold_bytes: 20_000,
        ..settings(1)
    };
    let (tape, mut feeds) = receipt::open(&directory, &tight, run(), clock.clone()).unwrap();
    let feed = feeds.pop().unwrap();
    // A consumer that takes nothing for a quarter of a second, so the tie waits for room.
    let consumer = thread::spawn(move || {
        thread::sleep(Duration::from_millis(250));
        feed.count()
    });
    let receipt = tape.receipt();
    for _ in 0..4 {
        receipt.state("load", vec![7; 4_000], clock()).unwrap();
    }
    let asked = clock();
    let synced = receipt.state_synced("tie", vec![7; 8_000]).unwrap();
    tape.close().unwrap();
    consumer.join().unwrap();
    let (records, _) = read(&directory);
    let tie = records
        .iter()
        .find(|record| record.seq == synced.record())
        .expect("the witnessed record is on the tape");
    assert!(matches!(&tie.what, What::Stated { channel, .. } if channel == "tie"));
    let held = records
        .iter()
        .rev()
        .find_map(|record| {
            if let What::Stated { channel, bytes, .. } = &record.what {
                if channel == HELD {
                    // The monotonic instant at which the wait ended.
                    return Some(Held::of(bytes).unwrap().to.monotonic_ns);
                }
            }
            None
        })
        .expect("the tie waited for room, and the tape says so");
    assert!(held > asked.monotonic_ns);
    assert!(
        tie.at.monotonic_ns >= held,
        "the tie is stamped before the wait it waited"
    );
    fs::remove_dir_all(&directory).unwrap();
}

/// A hold's statement is its four instants, and bytes of any other length are no hold.
#[test]
fn a_hold_is_its_four_instants_and_nothing_else() {
    let held = Held {
        from: Stamp {
            wall_ns: 1,
            monotonic_ns: 2,
        },
        to: Stamp {
            wall_ns: u64::MAX,
            monotonic_ns: 4,
        },
    };
    let bytes = held.bytes();
    assert_eq!(bytes.len(), 32);
    assert_eq!(Held::of(&bytes), Ok(held));
    assert_eq!(Held::of(&bytes[..31]), Err(tape::encoding::Fault::Short));
    let mut longer = bytes.clone();
    longer.push(0);
    assert_eq!(Held::of(&longer), Err(tape::encoding::Fault::Long));
    assert_eq!(held.waited_ns(), 2);
    // A hold that went on, by the monotonic clock, before it began is no hold. The wall clock
    // may run back during a wait, and a hold that waited no time at all is one.
    let backward = Held {
        from: held.to,
        to: held.from,
    };
    assert_eq!(
        Held::of(&backward.bytes()),
        Err(tape::encoding::Fault::Order)
    );
    let instant = Held {
        from: held.from,
        to: held.from,
    };
    assert_eq!(Held::of(&instant.bytes()), Ok(instant));
    assert_eq!(instant.waited_ns(), 0);
    let wall_set_back = Held {
        from: Stamp {
            wall_ns: 9,
            monotonic_ns: 2,
        },
        to: Stamp {
            wall_ns: 1,
            monotonic_ns: 4,
        },
    };
    assert_eq!(Held::of(&wall_set_back.bytes()), Ok(wall_set_back));
}

#[test]
fn a_tape_that_cannot_be_taken_says_why() {
    let directory = scratch("taken");
    let (tape, _) = receipt::open(&directory, &settings(0), run(), clock()).unwrap();
    // Another writer holds it.
    let second = receipt::open(&directory, &settings(0), run(), clock());
    let Err(Shut::Failed(error)) = second.map(|_| ()) else {
        panic!("a second writer took a tape that is held");
    };
    assert!(matches!(*error, tape::directory::Error::Locked), "{error}");
    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_consumer_that_asks_without_waiting_is_told_which_of_three_things_holds() {
    let directory = scratch("polled");
    let clock = clock();
    let (tape, mut feeds) = receipt::open(&directory, &settings(1), run(), clock.clone()).unwrap();
    let mut feed = feeds.pop().unwrap();
    // The writer's beginning has been handed over, and nothing after it.
    assert!(matches!(feed.poll(), Polled::Record(delivered) if delivered.record.seq == Seq(0)));
    assert!(matches!(feed.poll(), Polled::Nothing));
    tape.receipt().state("clock", Vec::new(), clock()).unwrap();
    assert!(matches!(feed.poll(), Polled::Record(delivered) if delivered.record.seq == Seq(1)));
    tape.close().unwrap();
    // The writer's stop, and then the tape is closed.
    assert!(matches!(
        feed.poll(),
        Polled::Record(delivered) if matches!(delivered.record.what, What::Stopped { .. })
    ));
    assert!(matches!(feed.poll(), Polled::Closed));
    fs::remove_dir_all(&directory).unwrap();
}

/// A writer's feed delivers each record it hands over as a reader of its tape delivers it: the
/// same record, the stream it is on, and the writer whose clocks stamped it, by its name and as
/// it began. That holds of the writer's beginning and of its word that the writer before it
/// stopped without saying so, of a stream's opening, frames and end, of a statement, and of the
/// writer's own stop. So a writer that reads its own records from its feed stands, record by
/// record, where a reader of its tape will, without waiting for any mark.
#[test]
fn a_writer_s_feed_delivers_each_record_as_a_reader_of_its_tape_delivers_it() {
    let directory = scratch("feed-delivers");
    let clock = clock();
    // A writer before it, which opened a stream, took a frame on it, and stopped after its last
    // mark without saying so.
    {
        let mut appender = Appender::open(&directory, 3, 256 << 10).unwrap();
        let first = RunId(appender.next());
        for what in appender.beginning(run()) {
            appender.append(clock(), &what).unwrap();
        }
        let opened = What::Opened(Opened {
            run: first,
            origin: "origin".to_owned(),
            channel: "ws".to_owned(),
            transport: "a test's transport".to_owned(),
            endpoint: "wss://example".to_owned(),
        });
        let stream = StreamId(appender.append(clock(), &opened).unwrap());
        let before = What::Received {
            stream,
            frame: text("before".to_owned()),
        };
        appender.append(clock(), &before).unwrap();
        appender.mark(clock(), Grade::Process).unwrap();
    }
    let (tape, mut feeds) = receipt::open(&directory, &settings(1), run(), clock.clone()).unwrap();
    let feed = feeds.pop().unwrap();
    let consumer = thread::spawn(move || feed.collect::<Vec<Delivered>>());
    let receipt = tape.receipt();
    let name = receipt.run();
    let stream = receipt
        .open(
            "origin",
            "ws",
            "a test's transport",
            "wss://example",
            clock(),
        )
        .unwrap();
    stream.received(text("one".to_owned()), clock()).unwrap();
    stream.sent(text("two".to_owned()), clock()).unwrap();
    receipt
        .state("clock", b"a statement".to_vec(), clock())
        .unwrap();
    stream.end(Why::Origin, clock()).unwrap();
    tape.close().unwrap();
    let fed = consumer.join().unwrap();

    let mut reader = Reader::open(&directory);
    let mut read = Vec::new();
    loop {
        match reader.next_delivered().unwrap() {
            Delivery::Record(delivered) => read.push(delivered),
            Delivery::Marked { .. } => {}
            Delivery::End(_) => break,
        }
    }
    // The writer before it holds the tape's first three records, and this writer's are the rest,
    // fed exactly as they are read.
    assert_eq!(name, RunId(Seq(3)));
    assert_eq!(read.len(), 3 + fed.len());
    assert_eq!(fed.as_slice(), &read[3..]);
    // Its beginning, its word that the writer before it stopped, its stream's opening, two
    // frames, its statement, the stream's end and its own stop, every one on its own clocks.
    assert_eq!(fed.len(), 8);
    assert!(fed.iter().all(|delivered| delivered.run == name));
    assert!(matches!(
        fed[1].record.what,
        What::Stopped { run, by } if run == RunId(Seq(0)) && by == name
    ));
    // The opening, the two frames and the end are on the stream, and nothing else is.
    let on_the_stream = fed
        .iter()
        .filter(|delivered| {
            delivered
                .stream
                .as_ref()
                .is_some_and(|opened| opened.run == name)
        })
        .count();
    assert_eq!(on_the_stream, 4);
    fs::remove_dir_all(&directory).unwrap();
}

/// Everything a reader has not yet been given, to where the tape stops for now.
fn read_on(reader: &mut Reader, given: &mut Vec<Record>) -> End {
    loop {
        match reader.next_item().unwrap() {
            Next::Record(record) => given.push(record),
            Next::Marked { .. } => {}
            Next::End(end) => return end,
        }
    }
}

/// A segment its writer closed because it was full ends with that writer live, so a reader that
/// reaches its end is told the tape is open there, and asked again is given what the writer wrote
/// next. Only the writer's word that it stopped closes the tape. (Kilo found the reader calling a
/// full segment's end a closed tape, which `desk follow` took for the writer's stop.)
#[test]
fn a_segment_closed_full_leaves_the_tape_open_until_its_writer_stops() {
    let directory = scratch("full-segment");
    let clock = clock();
    // Every mark closes the segment it ends, and the writer's next record begins the next one.
    let full = Settings {
        segment_bytes: 1,
        mark_every: Duration::from_secs(3_600),
        ..settings(0)
    };
    let (tape, _) = receipt::open(&directory, &full, run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    receipt.state("first", Vec::new(), clock()).unwrap();
    let synced = receipt.sync().unwrap();
    let mut reader = Reader::open(&directory);
    let mut given = Vec::new();
    // The writer's beginning and its statement, and the tape open at the full segment's end.
    let end = read_on(&mut reader, &mut given);
    assert_eq!(given.len(), 2);
    assert!(
        matches!(end, End::Open(Some(cut)) if cut.next == synced),
        "{end:?}"
    );
    // The writer waits between two segments, then writes on: its next record begins the next
    // segment, and the reader, asked again, is given it.
    thread::sleep(Duration::from_millis(50));
    assert!(matches!(read_on(&mut reader, &mut given), End::Open(_)));
    receipt.state("second", Vec::new(), clock()).unwrap();
    receipt.sync().unwrap();
    let end = read_on(&mut reader, &mut given);
    assert_eq!(given.len(), 3);
    assert!(matches!(end, End::Open(Some(_))), "{end:?}");
    // The writer's word that it stopped closes the tape, and the reader has been given all of it.
    let closed = tape.close().unwrap();
    assert_eq!(read_on(&mut reader, &mut given), End::Closed(closed));
    assert_eq!(given, read(&directory).0);
    fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn a_hand_over_that_waits_says_for_how_long_and_goes_on_when_room_is_made() {
    let directory = scratch("hold");
    let clock = clock();
    // Room for a few frames beyond what a consumer has taken.
    let tight = Settings {
        hold_bytes: 20_000,
        ..settings(1)
    };
    let (tape, mut feeds) = receipt::open(&directory, &tight, run(), clock.clone()).unwrap();
    let feed = feeds.pop().unwrap();
    // A consumer that takes nothing for a quarter of a second.
    let consumer = thread::spawn(move || {
        thread::sleep(Duration::from_millis(250));
        feed.count()
    });
    let receipt = tape.receipt();
    let began = Instant::now();
    for _ in 0..40 {
        receipt.state("load", vec![7; 4_000], clock()).unwrap();
    }
    assert!(
        began.elapsed() >= Duration::from_millis(200),
        "40 frames of 4 kB went past a bound of 20 kB in {:?}",
        began.elapsed()
    );
    tape.close().unwrap();
    let (records, _) = read(&directory);
    assert_eq!(consumer.join().unwrap(), records.len());
    let mut holds = 0;
    let mut waited = 0;
    for record in &records {
        match &record.what {
            What::Stated { channel, bytes, .. } if channel == HELD => {
                // A hold's bytes are one hold's form whole, written the one way.
                let held = Held::of(bytes).unwrap();
                assert_eq!(held.bytes(), *bytes);
                assert!(held.to.wall_ns >= held.from.wall_ns);
                assert!(held.to.monotonic_ns >= held.from.monotonic_ns);
                // The hold is stamped when it ended.
                assert_eq!(record.at, held.to);
                holds += 1;
                waited += held.to.monotonic_ns - held.from.monotonic_ns;
            }
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => {}
        }
    }
    assert!(holds > 0);
    // Every frame handed over is there, with the holds among them, between the writer's
    // beginning and its stop.
    assert_eq!(records.len(), 1 + 40 + holds + 1);
    assert!(
        waited >= 200_000_000,
        "the holds state {waited} ns of waiting"
    );

    // A consumer that goes away is waited for no longer: the hand-over that waited on it goes
    // on, and the tape closes.
    let gone = scratch("hold-gone");
    let (tape, mut feeds) = receipt::open(&gone, &tight, run(), clock.clone()).unwrap();
    let feed = feeds.pop().unwrap();
    let leaves = thread::spawn(move || {
        thread::sleep(Duration::from_millis(100));
        drop(feed);
    });
    let receipt = tape.receipt();
    for _ in 0..40 {
        receipt.state("load", vec![7; 4_000], clock()).unwrap();
    }
    leaves.join().unwrap();
    tape.close().unwrap();
    // Every frame is on the tape, with the holds that waited on the consumer while it was
    // there.
    let (records, _) = read(&gone);
    let loads = records
        .iter()
        .filter(|record| matches!(&record.what, What::Stated { channel, .. } if channel == "load"))
        .count();
    let holds = records
        .iter()
        .filter(|record| matches!(&record.what, What::Stated { channel, .. } if channel == HELD))
        .count();
    assert_eq!(loads, 40);
    assert!(holds > 0);
    assert_eq!(records.len(), 1 + loads + holds + 1);
    for directory in [directory, gone] {
        fs::remove_dir_all(directory).unwrap();
    }
}

/// A run that cannot attest its stop abandons the tape: everything it handed over is kept, nothing
/// is taken after, and nothing says it stopped, so a reader finds the run live at the tape's end,
/// as after a crash, and the writer that takes the tape next says it stopped. Control: closing
/// writes the run's word that it stopped, which an abandoned tape never holds.
#[test]
fn a_run_abandoned_keeps_what_it_handed_over_and_says_nothing_of_its_stop() {
    let directory = scratch("abandoned");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(0), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let first = receipt.run();
    receipt
        .state("kept", b"a statement".to_vec(), clock())
        .unwrap();
    let stream = receipt
        .open(
            "origin",
            "channel",
            "a test's transport",
            "endpoint",
            clock(),
        )
        .unwrap();
    let cut = tape.abandon().unwrap();
    // Nothing is taken after the abandon, as nothing is after a crash.
    assert!(receipt.state("late", Vec::new(), clock()).is_err());
    assert!(stream.enter().is_err());
    drop(stream);
    let (records, end) = read(&directory);
    assert!(matches!(end, End::Open(Some(at)) if at == cut), "{end:?}");
    assert!(records.iter().any(|record| matches!(
        &record.what,
        What::Stated { channel, bytes, .. } if channel == "kept" && bytes == b"a statement"
    )));
    assert!(!records
        .iter()
        .any(|record| matches!(record.what, What::Stopped { .. })));
    // The writer that takes the tape next says the abandoned run stopped.
    let (next, _) = receipt::open(&directory, &settings(0), run(), clock.clone()).unwrap();
    let second = next.receipt().run();
    next.close().unwrap();
    let (records, _) = read(&directory);
    assert!(records.iter().any(|record| record.what
        == What::Stopped {
            run: first,
            by: second
        }));
    fs::remove_dir_all(&directory).unwrap();
}
