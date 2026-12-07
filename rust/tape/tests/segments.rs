//! Segments written and read back, cut, followed, damaged, and stored in more ways than one.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use tape::jsonl;
use tape::record::{
    Carried, Cut, Digest, Frame, Identity, Live, Opened, Record, Run, RunId, Seq, Stamp, StreamId,
    What, Why,
};
use tape::segment::{self, Error, First, Header, Next, Opening, Refusal, WriteError, Writer};

/// A sequence of numbers fixed by its seed (xorshift64*), so a failure names the seed that made it.
struct Dice(u64);

impl Dice {
    fn new(seed: u64) -> Self {
        Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    fn roll(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.roll() % bound
    }

    fn length(&mut self) -> usize {
        // Mostly short, sometimes empty, sometimes longer than a zstd block.
        let bound = match self.below(20) {
            0 => 1,
            1 => 300_000,
            2..=5 => 4_000,
            _ => 200,
        };
        usize::try_from(self.below(bound)).unwrap()
    }

    fn bytes(&mut self) -> Vec<u8> {
        let length = self.length();
        // Half the time bytes that compress, as frames of one channel do.
        let narrow = self.below(2) == 0;
        (0..length)
            .map(|_| {
                let byte = if narrow {
                    self.below(4) + 97
                } else {
                    self.below(256)
                };
                u8::try_from(byte).unwrap()
            })
            .collect()
    }

    fn text(&mut self) -> String {
        let length = self.length().min(2_000);
        (0..length)
            .map(|_| match self.below(8) {
                0 => '\u{e9}',
                1 => '\u{4e16}',
                2 => '\u{1f600}',
                3 => '\n',
                4 => '"',
                _ => char::from(u8::try_from(self.below(26) + 97).unwrap()),
            })
            .collect()
    }

    fn frame(&mut self) -> Frame {
        Frame {
            kind: u8::try_from(self.below(256)).unwrap(),
            bytes: self.bytes(),
        }
    }

    /// An instant near another, before or after it, or anywhere at all.
    fn instant(&mut self, near: u64) -> u64 {
        match self.below(10) {
            0 => self.roll(),
            1 => near.wrapping_sub(self.below(5_000_000)),
            2 => [0, u64::MAX, u64::MAX / 2][usize::try_from(self.below(3)).unwrap()],
            _ => near.wrapping_add(self.below(2_000_000)),
        }
    }

    fn stamp(&mut self) -> Stamp {
        Stamp {
            wall_ns: self.roll(),
            monotonic_ns: self.roll(),
        }
    }

    fn digest(&mut self) -> Digest {
        let mut bytes = [0u8; 32];
        for byte in &mut bytes {
            *byte = u8::try_from(self.below(256)).unwrap();
        }
        Digest(bytes)
    }

    fn run(&mut self) -> Run {
        Run {
            process: self.below(100_000),
            monotonic_clock: self.text(),
            identity: if self.below(2) == 0 {
                Identity::Imported {
                    format: self.text(),
                }
            } else {
                Identity::AtReceipt {
                    host: self.text(),
                    boot: self.text(),
                    binary: self.digest(),
                }
            },
        }
    }

    fn opened(&mut self, run: RunId) -> Opened {
        Opened {
            run,
            origin: self.text(),
            channel: self.text(),
            carried: if self.below(3) == 0 {
                Carried::Unstated
            } else {
                Carried::Connection {
                    transport: self.text(),
                    endpoint: self.text(),
                }
            },
        }
    }

    /// Any record. A segment holds what it is given: that a tape is lawful is its directory's
    /// to keep.
    fn what(&mut self) -> What {
        let run = RunId(Seq(self.below(9)));
        let stream = StreamId(Seq(self.below(50)));
        match self.below(14) {
            0 => What::Began(self.run()),
            1 => What::Opened(self.opened(run)),
            2 => What::Sent {
                stream,
                frame: self.frame(),
            },
            3 => What::Ended {
                stream,
                why: match self.below(3) {
                    0 => Why::Desk,
                    1 => Why::Origin,
                    _ => Why::Failed(self.text()),
                },
            },
            4 => What::Stated {
                run,
                channel: self.text(),
                bytes: self.bytes(),
            },
            5 => What::Stopped {
                run,
                by: RunId(Seq(self.below(9))),
            },
            _ => What::Received {
                stream,
                frame: self.frame(),
            },
        }
    }

    /// A header: the first of a tape, or one that continues from some record with writers
    /// live and streams open.
    fn header(&mut self) -> Header {
        let mut live = Live::default();
        if self.below(3) == 0 {
            return Header {
                start: Cut::empty(),
                live,
            };
        }
        let start = Cut {
            next: Seq(10 + self.below(1 << 50)),
            digest: self.digest(),
        };
        for place in 0..self.below(3) {
            let name = RunId(Seq(place * 3 + self.below(3)));
            live.runs.insert(name, self.run());
        }
        let runs: Vec<RunId> = live.runs.keys().copied().collect();
        if !runs.is_empty() {
            for place in 0..self.below(4) {
                let name = StreamId(Seq(place * 2 + self.below(2)));
                let run =
                    runs[usize::try_from(self.below(u64::try_from(runs.len()).unwrap())).unwrap()];
                live.streams.insert(name, self.opened(run));
            }
        }
        Header { start, live }
    }
}

/// A segment as it was written: its bytes, and what a reader must find in them.
struct Written {
    bytes: Vec<u8>,
    header: Header,
    records: Vec<Record>,
    /// Each mark but the closing one: the length of the bytes once it was written, its cut, and
    /// its stamp. The last of them is after the last record.
    marks: Vec<(usize, Cut, Stamp)>,
    /// The closing mark, which is in the bytes somewhere after the last of `marks`.
    closing: (Cut, Stamp),
    /// The length of what comes before the body.
    before_body: usize,
}

impl Written {
    /// The cut of the last mark whose bytes are all within a length. The closing mark's bytes
    /// end somewhere after the mark before it, and its cut is that mark's.
    fn reached(&self, length: usize) -> Option<Cut> {
        self.marks
            .iter()
            .rev()
            .find(|mark| mark.0 <= length)
            .map(|mark| mark.1)
    }
}

fn write_as(header: Header, records: &[(Stamp, What)], dice: &mut Dice, level: i32) -> Written {
    let mut writer = Writer::create(Vec::new(), &header, level).expect("a segment begins");
    let before_body = writer.sink().len();
    let mut written = Vec::new();
    let mut marks = Vec::new();
    for (at, what) in records {
        let seq = writer.append(*at, what).expect("a record is appended");
        written.push(Record {
            seq,
            at: *at,
            what: what.clone(),
        });
        if dice.below(7) == 0 {
            let stamp = dice.stamp();
            let cut = writer.mark(stamp).expect("a mark is written");
            marks.push((writer.sink().len(), cut, stamp));
        }
    }
    let stamp = dice.stamp();
    let cut = writer.mark(stamp).expect("a mark is written");
    marks.push((writer.sink().len(), cut, stamp));
    let stamp = dice.stamp();
    let (bytes, closed) = writer.close(stamp).expect("the segment closes");
    Written {
        bytes,
        header,
        records: written,
        marks,
        closing: (closed, stamp),
        before_body,
    }
}

fn records(dice: &mut Dice, count: u64) -> Vec<(Stamp, What)> {
    let mut at = dice.stamp();
    (0..count)
        .map(|_| {
            at = Stamp {
                wall_ns: dice.instant(at.wall_ns),
                monotonic_ns: dice.instant(at.monotonic_ns),
            };
            (at, dice.what())
        })
        .collect()
}

fn write(seed: u64, count: u64) -> Written {
    let mut dice = Dice::new(seed);
    let header = dice.header();
    let records = records(&mut dice, count);
    write_as(header, &records, &mut dice, 3)
}

/// How some bytes stopped: closed at a cut, or run out after the last mark that matched, if
/// one had.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum End {
    Closed(Cut),
    Open(Option<Cut>),
}

/// What a reader gave of some bytes.
struct Seen {
    /// The header, if a mark matched.
    header: Option<Header>,
    records: Vec<Record>,
    marks: Vec<(Cut, Stamp)>,
    end: Result<End, Error>,
}

/// None when the bytes hold no whole header.
fn read(bytes: &[u8]) -> Result<Option<Seen>, Error> {
    let unmarked = match segment::read(bytes)? {
        Opening::Unwritten => return Ok(None),
        Opening::Segment(unmarked) => unmarked,
    };
    let mut seen = Seen {
        header: None,
        records: Vec::new(),
        marks: Vec::new(),
        end: Ok(End::Open(None)),
    };
    let (start, mut reader) = match unmarked.first_mark() {
        Ok(First::NotYet(_)) => return Ok(Some(seen)),
        Ok(First::Marked(header, reader)) => {
            let start = header.start.next.0;
            seen.header = Some(header);
            (start, reader)
        }
        Err(error) => {
            seen.end = Err(error);
            return Ok(Some(seen));
        }
    };
    loop {
        match reader.next_item() {
            Ok(Next::Record(record)) => seen.records.push(record),
            Ok(Next::Marked { cut, written }) => {
                // A mark is given after every record before its cut, and before any after.
                assert_eq!(
                    cut.next.0,
                    start + u64::try_from(seen.records.len()).unwrap()
                );
                seen.marks.push((cut, written));
            }
            Ok(Next::End(segment::End::Closed(cut))) => {
                seen.end = Ok(End::Closed(cut));
                return Ok(Some(seen));
            }
            Ok(Next::End(segment::End::Open(cut))) => {
                seen.end = Ok(End::Open(Some(cut)));
                return Ok(Some(seen));
            }
            Err(error) => {
                // A fault is given again, and nothing after it.
                assert_eq!(reader.next_item(), Err(error.clone()));
                seen.end = Err(error);
                return Ok(Some(seen));
            }
        }
    }
}

#[test]
fn what_is_written_is_what_is_read() {
    for seed in 0..120 {
        let written = write(seed, 1 + seed % 60);
        let seen = read(&written.bytes)
            .expect("the header reads")
            .expect("a header is there");
        assert_eq!(seen.header.as_ref(), Some(&written.header), "seed {seed}");
        assert_eq!(seen.records, written.records, "seed {seed}");
        let mut marks: Vec<(Cut, Stamp)> =
            written.marks.iter().map(|mark| (mark.1, mark.2)).collect();
        marks.push(written.closing);
        assert_eq!(seen.marks, marks, "seed {seed}");
        assert_eq!(seen.end, Ok(End::Closed(written.closing.0)), "seed {seed}");
        for (index, record) in seen.records.iter().enumerate() {
            assert_eq!(
                record.seq.0,
                written.header.start.next.0 + u64::try_from(index).unwrap()
            );
        }
    }
}

#[test]
fn every_cut_of_a_segment_gives_the_records_through_its_last_mark_and_says_it_is_open() {
    for seed in [3, 17, 40] {
        let written = write(seed, 90);
        let length = written.bytes.len();
        // Every length near the start and the end, and a spread between.
        let mut cuts: Vec<usize> = (0..length.min(400)).collect();
        cuts.extend((0..600).map(|step| length * step / 600));
        cuts.extend(length - 40..length);
        for cut in cuts {
            let seen = read(&written.bytes[..cut]).expect("a cut is not a fault");
            if cut < written.before_body {
                assert!(
                    seen.is_none(),
                    "seed {seed}, cut at {cut}: a header from part of one"
                );
                continue;
            }
            let seen = seen.expect("everything before the body is there");
            let Ok(End::Open(reached)) = seen.end else {
                panic!("seed {seed}, cut at {cut}: {:?}", seen.end);
            };
            assert_eq!(reached, written.reached(cut), "seed {seed}, cut at {cut}");
            match reached {
                // Before a mark has matched nothing is given, the header included.
                None => {
                    assert!(seen.header.is_none() && seen.records.is_empty());
                }
                Some(reached) => {
                    assert_eq!(seen.header.as_ref(), Some(&written.header));
                    let given =
                        usize::try_from(reached.next.0 - written.header.start.next.0).unwrap();
                    assert_eq!(
                        seen.records[..],
                        written.records[..given],
                        "seed {seed}, cut at {cut}"
                    );
                }
            }
        }
        let whole = read(&written.bytes).unwrap().unwrap();
        assert_eq!(whole.end, Ok(End::Closed(written.closing.0)));
    }
}

/// A segment's bytes as they arrive: a reader is shown as many as `shown` says.
struct Arriving {
    bytes: Arc<Vec<u8>>,
    read: usize,
    shown: Arc<AtomicUsize>,
}

impl std::io::Read for Arriving {
    fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
        let shown = self.shown.load(Ordering::Relaxed);
        let count = buffer.len().min(shown - self.read);
        buffer[..count].copy_from_slice(&self.bytes[self.read..self.read + count]);
        self.read += count;
        Ok(count)
    }
}

#[test]
fn a_segment_being_written_is_followed_by_asking_again() {
    for seed in [8, 31, 77] {
        let written = write(seed, 80);
        let length = written.bytes.len();
        let shown = Arc::new(AtomicUsize::new(written.before_body));
        let source = Arriving {
            bytes: Arc::new(written.bytes.clone()),
            read: 0,
            shown: shown.clone(),
        };
        let Opening::Segment(mut unmarked) = segment::read(source).unwrap() else {
            panic!("seed {seed}: everything before the body is shown");
        };
        let mut dice = Dice::new(seed + 1_000);
        // More bytes arrive: sometimes one, sometimes thousands.
        let mut show_more = |visible: usize| {
            let most = 1 + dice.below(5_000);
            let more = usize::try_from(1 + dice.below(most)).unwrap();
            shown.store((visible + more).min(length), Ordering::Relaxed);
        };
        // Until the first mark's bytes are all shown, nothing is given.
        let (header, mut reader) = loop {
            let visible = shown.load(Ordering::Relaxed);
            match unmarked.first_mark().unwrap() {
                First::Marked(header, reader) => {
                    assert!(written.reached(visible).is_some(), "seed {seed}");
                    break (header, reader);
                }
                First::NotYet(again) => {
                    assert_eq!(written.reached(visible), None, "seed {seed}");
                    unmarked = again;
                    show_more(visible);
                }
            }
        };
        assert_eq!(header, written.header, "seed {seed}");
        let mut records = Vec::new();
        loop {
            // Read everything the bytes shown so far give.
            let end = loop {
                match reader.next_item().unwrap() {
                    Next::Record(record) => records.push(record),
                    Next::Marked { .. } => {}
                    Next::End(end) => break end,
                }
            };
            let visible = shown.load(Ordering::Relaxed);
            let reached = match end {
                segment::End::Closed(cut) => {
                    assert_eq!(
                        visible, length,
                        "seed {seed}: closed before its end was shown"
                    );
                    assert_eq!(cut, written.closing.0);
                    break;
                }
                segment::End::Open(reached) => reached,
            };
            assert!(visible < length, "seed {seed}: open with every byte shown");
            // What has been given is what the last mark whose bytes are shown covers.
            assert_eq!(
                Some(reached),
                written.reached(visible),
                "seed {seed}, {visible} bytes shown"
            );
            let given = usize::try_from(reached.next.0 - written.header.start.next.0).unwrap();
            assert_eq!(records.len(), given, "seed {seed}, {visible} bytes shown");
            show_more(visible);
        }
        assert_eq!(records, written.records, "seed {seed}");
    }
}

#[test]
fn damage_gives_nothing_that_was_not_written() {
    for seed in [5, 23] {
        let written = write(seed, 60);
        let length = written.bytes.len();
        let step = (length / 700).max(1);
        let mut marks: Vec<(Cut, Stamp)> =
            written.marks.iter().map(|mark| (mark.1, mark.2)).collect();
        marks.push(written.closing);
        for at in (0..length).step_by(step) {
            for flip in [0x01, 0x10, 0x80] {
                let mut damaged = written.bytes.clone();
                damaged[at] ^= flip;
                let Ok(Some(seen)) = read(&damaged) else {
                    continue;
                };
                assert!(
                    seen.records.len() <= written.records.len(),
                    "seed {seed}, {flip:#04x} at {at}"
                );
                assert_eq!(
                    seen.records[..],
                    written.records[..seen.records.len()],
                    "seed {seed}, {flip:#04x} at {at}"
                );
                // A header that is given is the header that was written, and each mark given
                // has the stamp it was written with.
                if let Some(header) = &seen.header {
                    assert_eq!(header, &written.header, "seed {seed}, {flip:#04x} at {at}");
                }
                assert_eq!(
                    seen.marks[..],
                    marks[..seen.marks.len()],
                    "seed {seed}, {flip:#04x} at {at}"
                );
                // Read as closed, it is the segment that was written, whole.
                if let Ok(End::Closed(cut)) = seen.end {
                    assert_eq!(cut, written.closing.0, "seed {seed}, {flip:#04x} at {at}");
                    assert_eq!(seen.records.len(), written.records.len());
                }
            }
        }
    }
}

#[test]
fn a_header_changed_alone_gives_nothing() {
    // A segment that restates a writer, with one byte of that writer's process changed. The
    // records and the marks are as they were written, and the first mark's seal is of another
    // header.
    let mut dice = Dice::new(9);
    let mut header = Header {
        start: Cut {
            next: Seq(40),
            digest: dice.digest(),
        },
        live: Live::default(),
    };
    header.live.runs.insert(
        RunId(Seq(3)),
        Run {
            process: 77,
            monotonic_clock: "a clock".to_owned(),
            identity: Identity::Imported {
                format: "a format".to_owned(),
            },
        },
    );
    let records = records(&mut dice, 30);
    let written = write_as(header, &records, &mut dice, 3);
    let at = written.bytes[..written.before_body]
        .iter()
        .rposition(|byte| *byte == 77)
        .expect("the process is in the header");
    let mut changed = written.bytes.clone();
    changed[at] = 78;
    let seen = read(&changed).unwrap().unwrap();
    assert!(seen.header.is_none() && seen.records.is_empty() && seen.marks.is_empty());
    assert_eq!(seen.end, Err(Error::Mark { after: Seq(40) }));
    // Cut before its first mark, the changed header is not given either.
    let first_mark = written.marks[0].0;
    let seen = read(&changed[..first_mark - 1]).unwrap().unwrap();
    assert!(seen.header.is_none() && seen.records.is_empty());
    assert_eq!(seen.end, Ok(End::Open(None)));
}

#[test]
fn a_cut_s_digest_is_of_its_records_however_they_are_stored() {
    for seed in [2, 11, 64] {
        let mut dice = Dice::new(seed);
        let records = records(&mut dice, 70);
        // The chain, from the records alone.
        let mut chain = vec![Cut::empty()];
        for (at, what) in &records {
            let last = *chain.last().unwrap();
            chain.push(last.after(*at, what).unwrap());
        }
        let first = Header {
            start: Cut::empty(),
            live: Live::default(),
        };
        // One segment, and the same records in three, with other marks and another level.
        let one = write_as(first.clone(), &records, &mut dice, 3);
        let mut three = Vec::new();
        let mut start = Cut::empty();
        for part in [&records[..20], &records[20..21], &records[21..]] {
            let header = Header {
                start,
                live: Live::default(),
            };
            let written = write_as(header, part, &mut dice, 9);
            start = written.closing.0;
            three.push(written);
        }
        assert_eq!(one.closing.0, chain[70], "seed {seed}");
        assert_eq!(start, chain[70], "seed {seed}");
        // The two are stored differently: other bytes, other marks.
        let stored: usize = three.iter().map(|written| written.bytes.len()).sum();
        let marks: usize = three.iter().map(|written| written.marks.len() + 1).sum();
        assert!(
            stored != one.bytes.len() || marks != one.marks.len() + 1,
            "seed {seed}: the two were stored alike"
        );
        // Every mark of either states the chain's cut at its place.
        for written in three.iter().chain([&one]) {
            let seen = read(&written.bytes).unwrap().unwrap();
            assert!(matches!(seen.end, Ok(End::Closed(_))), "seed {seed}");
            for (cut, _) in seen.marks {
                assert_eq!(
                    cut,
                    chain[usize::try_from(cut.next.0).unwrap()],
                    "seed {seed}"
                );
            }
        }
        // And the name is of these records: with one instant of one record changed, every cut
        // from that record on has another.
        let mut other = records.clone();
        other[30].0.monotonic_ns ^= 1;
        let changed = write_as(first.clone(), &other, &mut dice, 3);
        assert_ne!(changed.closing.0.digest, chain[70].digest, "seed {seed}");
        let seen = read(&changed.bytes).unwrap().unwrap();
        for (cut, _) in seen.marks {
            let place = usize::try_from(cut.next.0).unwrap();
            assert_eq!(
                cut == chain[place],
                place <= 30,
                "seed {seed}, record {place}"
            );
        }
    }
}

#[test]
fn a_segment_continues_from_the_cut_the_one_before_it_closed_at() {
    let first = write(1, 30);
    let closed = first.closing.0;
    let at = Stamp {
        wall_ns: 9,
        monotonic_ns: 9,
    };
    let what = What::Stated {
        run: RunId(Seq(0)),
        channel: "clock".to_owned(),
        bytes: Vec::new(),
    };
    let after = |start: Cut, records: usize| {
        let header = Header {
            start,
            live: Live::default(),
        };
        let mut writer = Writer::create(Vec::new(), &header, 3).unwrap();
        for _ in 0..records {
            writer.append(at, &what).unwrap();
        }
        writer.close(at).unwrap()
    };
    let (bytes, next) = after(closed, 1);
    assert_eq!(next, closed.after(at, &what).unwrap());
    let seen = read(&bytes).unwrap().unwrap();
    assert_eq!(seen.header.map(|header| header.start), Some(closed));
    // The same record after another tape of the same length closes at another digest.
    let (_, elsewhere) = after(
        Cut {
            next: closed.next,
            digest: Digest([9; 32]),
        },
        1,
    );
    assert_ne!(next.digest, elsewhere.digest);

    // A segment with no record closes at the cut it continues from, the first of a tape
    // included, and a reader takes both it and the segment that continues from it.
    for start in [Cut::empty(), closed] {
        let (bytes, stopped) = after(start, 0);
        assert_eq!(stopped, start);
        let seen = read(&bytes).unwrap().unwrap();
        assert_eq!(seen.end, Ok(End::Closed(start)));
        assert!(seen.records.is_empty());
        let (bytes, _) = after(stopped, 2);
        let seen = read(&bytes).unwrap().unwrap();
        assert_eq!(seen.records.len(), 2);
        assert_eq!(seen.header.map(|header| header.start), Some(start));
    }

    // A tape holds at most 2^64 - 1 records, and a writer says so where a reader would.
    let last = Cut {
        next: Seq(u64::MAX - 1),
        digest: Digest([1; 32]),
    };
    let header = Header {
        start: last,
        live: Live::default(),
    };
    let mut writer = Writer::create(Vec::new(), &header, 3).unwrap();
    assert_eq!(writer.append(at, &what).unwrap(), Seq(u64::MAX - 1));
    assert!(matches!(
        writer.append(at, &what),
        Err(WriteError::Refused(Refusal::Full))
    ));
    let (bytes, stopped) = writer.close(at).unwrap();
    assert_eq!(stopped.next, Seq(u64::MAX));
    assert_eq!(read(&bytes).unwrap().unwrap().records.len(), 1);
}

/// The bytes of a fixture of the JSON-lines reader's tests.
fn fixture(name: &str) -> Vec<u8> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name);
    fs::read(path).expect("the fixture is there")
}

const TEXT: u8 = 1;
const BINARY: u8 = 2;

/// A segment of JSON lines written as a segment of the tape: a stream for each origin and
/// channel, each frame received on its stream at its own instants, and a mark at each
/// availability marker. With it, the records the lines hold.
fn from_json_lines(bytes: &[u8]) -> (Vec<u8>, Vec<jsonl::Record>) {
    let jsonl::Opened::Segment(mut source) = jsonl::read(bytes).expect("the header reads") else {
        panic!("the fixture has a header");
    };
    let header = Header {
        start: Cut::empty(),
        live: Live::default(),
    };
    let mut writer = Writer::create(Vec::new(), &header, 3).unwrap();
    let mut streams: BTreeMap<(String, String), StreamId> = BTreeMap::new();
    let mut lines = Vec::new();
    let mut last = Stamp {
        wall_ns: 0,
        monotonic_ns: 0,
    };
    loop {
        match source.next_line().expect("every line reads") {
            jsonl::Next::Record(record) => {
                let at = Stamp {
                    wall_ns: record.received_wall_ns,
                    monotonic_ns: record.received_monotonic_ns,
                };
                let key = (record.origin.clone(), record.channel.clone());
                let stream = match streams.get(&key) {
                    Some(stream) => *stream,
                    None => {
                        let opened = What::Opened(Opened {
                            run: RunId(Seq(0)),
                            origin: record.origin.clone(),
                            channel: record.channel.clone(),
                            carried: Carried::Unstated,
                        });
                        // A stream's name is the place of the record that opened it.
                        let stream = StreamId(writer.append(at, &opened).unwrap());
                        streams.insert(key, stream);
                        stream
                    }
                };
                let frame = match &record.frame {
                    jsonl::Frame::Text(text) => Frame {
                        kind: TEXT,
                        bytes: text.clone().into_bytes(),
                    },
                    jsonl::Frame::Binary(bytes) => Frame {
                        kind: BINARY,
                        bytes: bytes.clone(),
                    },
                };
                writer
                    .append(at, &What::Received { stream, frame })
                    .unwrap();
                last = at;
                lines.push(record);
            }
            jsonl::Next::Available(available) => {
                let written = Stamp {
                    wall_ns: available.wall_ns,
                    monotonic_ns: available.monotonic_ns,
                };
                writer.mark(written).unwrap();
            }
            jsonl::Next::End(_) => break,
        }
    }
    let (segment, _) = writer.close(last).unwrap();
    (segment, lines)
}

#[test]
fn real_frames_come_back_byte_for_byte_in_no_more_room() {
    for name in ["closed.jsonl.zst", "open.jsonl.zst"] {
        let lines = fixture(name);
        let (segment, written) = from_json_lines(&lines);
        let seen = read(&segment).unwrap().unwrap();
        assert!(
            matches!(seen.end, Ok(End::Closed(_))),
            "{name}: {:?}",
            seen.end
        );
        // Rebuild each line's record from the tape's records.
        let mut opened: BTreeMap<StreamId, (String, String)> = BTreeMap::new();
        let mut back = Vec::new();
        for record in seen.records {
            match record.what {
                What::Opened(stream) => {
                    opened.insert(StreamId(record.seq), (stream.origin, stream.channel));
                }
                What::Received { stream, frame } => {
                    let (origin, channel) = opened[&stream].clone();
                    back.push(jsonl::Record {
                        received_wall_ns: record.at.wall_ns,
                        received_monotonic_ns: record.at.monotonic_ns,
                        origin,
                        channel,
                        frame: match frame.kind {
                            TEXT => jsonl::Frame::Text(String::from_utf8(frame.bytes).unwrap()),
                            BINARY => jsonl::Frame::Binary(frame.bytes),
                            other => panic!("{name}: a frame of kind {other}"),
                        },
                    });
                }
                What::Began(_)
                | What::Stopped { .. }
                | What::Sent { .. }
                | What::Ended { .. }
                | What::Stated { .. } => panic!("{name}: a record that was not written"),
            }
        }
        assert!(back == written, "{name}: the records came back otherwise");
        // The same frames at the same zstd level take no more room than as JSON lines.
        assert!(
            segment.len() <= lines.len(),
            "{name}: {} bytes as a segment, {} as JSON lines",
            segment.len(),
            lines.len()
        );
        println!(
            "{name}: {} records, {} bytes as JSON lines, {} as a segment",
            written.len(),
            lines.len(),
            segment.len()
        );
    }
}
