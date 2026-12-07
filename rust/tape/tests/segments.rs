//! Segments written and read back, cut, and damaged.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use tape::jsonl;
use tape::record::{
    ConnectionId, Cut, Digest, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, What, Why,
};
use tape::segment::{self, End, Error, Header, Next, Opening, Writer};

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
        if self.below(2) == 0 {
            Frame::Text(self.text())
        } else {
            Frame::Binary(self.bytes())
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
                Identity::JsonLines
            } else {
                Identity::Desk {
                    host: self.text(),
                    boot: self.text(),
                    binary: self.digest(),
                }
            },
        }
    }

    fn opened(&mut self) -> Opened {
        Opened {
            run: RunId(Seq(self.below(9))),
            origin: self.text(),
            channel: self.text(),
            endpoint: self.text(),
        }
    }

    fn what(&mut self) -> What {
        match self.below(12) {
            0 => What::Began(self.run()),
            1 => What::Opened(self.opened()),
            2 => What::Sent {
                connection: ConnectionId(Seq(self.below(50))),
                frame: self.frame(),
            },
            3 => What::Ended {
                connection: ConnectionId(Seq(self.below(50))),
                why: match self.below(3) {
                    0 => Why::Desk,
                    1 => Why::Origin,
                    _ => Why::Failed(self.text()),
                },
            },
            4 => What::Stated {
                run: RunId(Seq(self.below(9))),
                channel: self.text(),
                bytes: self.bytes(),
            },
            _ => What::Received {
                connection: ConnectionId(Seq(self.below(50))),
                frame: self.frame(),
            },
        }
    }

    fn header(&mut self) -> Header {
        let start = if self.below(3) == 0 {
            Cut::empty()
        } else {
            Cut {
                next: Seq(1 + self.below(1 << 50)),
                digest: self.digest(),
            }
        };
        Header {
            start,
            runs: (0..self.below(3))
                .map(|_| (RunId(Seq(self.roll())), self.run()))
                .collect(),
            connections: (0..self.below(4))
                .map(|_| (ConnectionId(Seq(self.roll())), self.opened()))
                .collect(),
        }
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
    /// The length of what comes before the frame.
    before_frame: usize,
}

fn write(seed: u64, records: u64) -> Written {
    let mut dice = Dice::new(seed);
    let header = dice.header();
    let mut writer = Writer::create(Vec::new(), &header, 3).expect("a segment begins");
    let before_frame = writer.sink().len();
    let mut written = Vec::new();
    let mut marks = Vec::new();
    let mut at = dice.stamp();
    for _ in 0..records {
        at = Stamp {
            wall_ns: dice.instant(at.wall_ns),
            monotonic_ns: dice.instant(at.monotonic_ns),
        };
        let what = dice.what();
        let seq = writer.append(at, &what).expect("a record is appended");
        written.push(Record { seq, at, what });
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
        before_frame,
    }
}

/// What a reader gave of some bytes.
struct Seen {
    header: Header,
    records: Vec<Record>,
    marks: Vec<(Cut, Stamp)>,
    end: Result<End, Error>,
}

/// None when the bytes hold no whole header.
fn read(bytes: &[u8]) -> Result<Option<Seen>, Error> {
    let mut reader = match segment::read(bytes)? {
        Opening::Unwritten => return Ok(None),
        Opening::Segment(reader) => reader,
    };
    let mut records = Vec::new();
    let mut marks = Vec::new();
    let end = loop {
        match reader.next_item() {
            Ok(Next::Record(record)) => records.push(record),
            Ok(Next::Marked { cut, written }) => {
                // A mark is given after every record before its cut, and before any after.
                assert_eq!(
                    cut.next.0,
                    reader.header().start.next.0 + u64::try_from(records.len()).unwrap()
                );
                marks.push((cut, written));
            }
            Ok(Next::End(end)) => break Ok(end),
            Err(error) => break Err(error),
        }
    };
    Ok(Some(Seen {
        header: reader.header().clone(),
        records,
        marks,
        end,
    }))
}

#[test]
fn what_is_written_is_what_is_read() {
    for seed in 0..120 {
        let written = write(seed, 1 + seed % 60);
        let seen = read(&written.bytes)
            .expect("the header reads")
            .expect("a header is there");
        assert_eq!(seen.header, written.header, "seed {seed}");
        assert_eq!(seen.records, written.records, "seed {seed}");
        let mut marks: Vec<(Cut, Stamp)> =
            written.marks.iter().map(|mark| (mark.1, mark.2)).collect();
        marks.push(written.closing);
        assert_eq!(seen.marks, marks, "seed {seed}");
        assert!(
            matches!(seen.end, Ok(End::Closed(cut)) if cut == written.closing.0),
            "seed {seed}: {:?}",
            seen.end
        );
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
        let last_mark = written.marks.last().expect("a mark after the last record");
        // Every length near the start and the end, and a spread between.
        let mut cuts: Vec<usize> = (0..length.min(400)).collect();
        cuts.extend((0..600).map(|step| length * step / 600));
        cuts.extend(length.saturating_sub(40)..length);
        for cut in cuts {
            let seen = read(&written.bytes[..cut]).expect("a cut is not a fault");
            if cut < written.before_frame {
                assert!(
                    seen.is_none(),
                    "seed {seed}, cut at {cut}: a header from part of one"
                );
                continue;
            }
            let seen = seen.expect("the whole header is there");
            let Ok(End::Open(reached)) = seen.end else {
                panic!("seed {seed}, cut at {cut}: {:?}", seen.end);
            };
            let given = usize::try_from(reached.next.0 - written.header.start.next.0).unwrap();
            assert_eq!(
                seen.records[..],
                written.records[..given],
                "seed {seed}, cut at {cut}"
            );
            // The cut reached is the last mark whose bytes are all there. The closing mark's
            // bytes end somewhere after the mark before it.
            let expected = written
                .marks
                .iter()
                .rev()
                .find(|mark| mark.0 <= cut)
                .map_or(written.header.start, |mark| mark.1);
            if reached != expected {
                assert_eq!(reached, written.closing.0, "seed {seed}, cut at {cut}");
                assert!(cut > last_mark.0, "seed {seed}, cut at {cut}");
            }
        }
        let whole = read(&written.bytes).unwrap().unwrap();
        assert!(matches!(whole.end, Ok(End::Closed(cut)) if cut == written.closing.0));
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
        let shown = Arc::new(AtomicUsize::new(written.before_frame));
        let source = Arriving {
            bytes: Arc::new(written.bytes.clone()),
            read: 0,
            shown: shown.clone(),
        };
        let Opening::Segment(mut reader) = segment::read(source).unwrap() else {
            panic!("seed {seed}: the whole header is shown");
        };
        let mut dice = Dice::new(seed + 1_000);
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
                End::Closed(cut) => {
                    assert_eq!(
                        visible, length,
                        "seed {seed}: closed before its end was shown"
                    );
                    assert_eq!(cut, written.closing.0);
                    break;
                }
                End::Open(cut) => cut,
            };
            assert!(visible < length, "seed {seed}: open with every byte shown");
            // What has been given is what the last mark whose bytes are shown covers.
            let given = usize::try_from(reached.next.0 - written.header.start.next.0).unwrap();
            assert_eq!(records.len(), given, "seed {seed}, {visible} bytes shown");
            let expected = written
                .marks
                .iter()
                .rev()
                .find(|mark| mark.0 <= visible)
                .map_or(written.header.start, |mark| mark.1);
            if reached != expected {
                assert_eq!(
                    reached, written.closing.0,
                    "seed {seed}, {visible} bytes shown"
                );
            }
            // More bytes arrive: sometimes one, sometimes thousands.
            let most = 1 + dice.below(5_000);
            let more = usize::try_from(1 + dice.below(most)).unwrap();
            shown.store((visible + more).min(length), Ordering::Relaxed);
        }
        assert_eq!(records, written.records, "seed {seed}");
    }
}

#[test]
fn damage_gives_no_record_that_was_not_written() {
    for seed in [5, 23] {
        let written = write(seed, 60);
        let length = written.bytes.len();
        let step = (length / 700).max(1);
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
                // Read as closed, it is the segment that was written, whole.
                if let Ok(End::Closed(cut)) = seen.end {
                    assert_eq!(cut, written.closing.0, "seed {seed}, {flip:#04x} at {at}");
                    assert_eq!(seen.records.len(), written.records.len());
                    assert_eq!(seen.header, written.header);
                }
            }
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
    let after = |start: Cut| {
        let header = Header {
            start,
            runs: Vec::new(),
            connections: Vec::new(),
        };
        let mut writer = Writer::create(Vec::new(), &header, 3).unwrap();
        let seq = writer.append(at, &what).unwrap();
        assert_eq!(seq, start.next);
        writer.close(at).unwrap()
    };
    let (bytes, next) = after(closed);
    assert_eq!(next.next.0, closed.next.0 + 1);
    assert_eq!(read(&bytes).unwrap().unwrap().header.start, closed);
    // The same record after another tape of the same length closes at another digest.
    let (_, elsewhere) = after(Cut {
        next: closed.next,
        digest: Digest([0; 32]),
    });
    assert_ne!(next.digest, elsewhere.digest);
}

/// The bytes of a fixture of the JSON-lines reader's tests.
fn fixture(name: &str) -> Vec<u8> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name);
    fs::read(path).expect("the fixture is there")
}

/// A segment of JSON lines written as a segment of the tape: a connection for each origin and
/// channel, each frame received on its connection at its own instants, and a mark at each
/// availability marker. With it, the number of frames.
fn from_json_lines(bytes: &[u8]) -> (Vec<u8>, usize) {
    let jsonl::Opened::Segment(mut source) = jsonl::read(bytes).expect("the header reads") else {
        panic!("the fixture has a header");
    };
    let header = Header {
        start: Cut::empty(),
        runs: Vec::new(),
        connections: Vec::new(),
    };
    let mut writer = Writer::create(Vec::new(), &header, 3).unwrap();
    let mut connections: BTreeMap<(String, String), ConnectionId> = BTreeMap::new();
    let mut frames = 0;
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
                let connection = match connections.get(&key) {
                    Some(connection) => *connection,
                    None => {
                        let opened = What::Opened(Opened {
                            run: RunId(Seq(0)),
                            origin: record.origin,
                            channel: record.channel,
                            endpoint: String::new(),
                        });
                        // A connection's name is the place of the record that opened it.
                        let connection = ConnectionId(writer.append(at, &opened).unwrap());
                        connections.insert(key, connection);
                        connection
                    }
                };
                let received = What::Received {
                    connection,
                    frame: record.frame,
                };
                writer.append(at, &received).unwrap();
                last = at;
                frames += 1;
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
    (segment, frames)
}

#[test]
fn real_frames_come_back_byte_for_byte_in_no_more_room() {
    // The digests are those Python printed of the same fixtures (tests/jsonl_segments.rs).
    for (name, digest) in [
        (
            "closed.jsonl.zst",
            "6f0dd0bdec7cf64b19bf715bd8eaeff26ad001930c7d1c90d9c27822dd32bb71",
        ),
        (
            "open.jsonl.zst",
            "4056fba08f7e50b0a2f2f207a528e0de9308c5e114ce7bacb4a5e795b1dce80f",
        ),
    ] {
        let lines = fixture(name);
        let (segment, frames) = from_json_lines(&lines);
        let seen = read(&segment).unwrap().unwrap();
        assert!(
            matches!(seen.end, Ok(End::Closed(_))),
            "{name}: {:?}",
            seen.end
        );
        // Rebuild each JSON-lines record from the tape's records, and digest them as the
        // readers of JSON lines do.
        let mut opened: BTreeMap<ConnectionId, (String, String)> = BTreeMap::new();
        let mut back = jsonl::RecordsDigest::default();
        let mut received = 0;
        for record in seen.records {
            match record.what {
                What::Opened(connection) => {
                    opened.insert(
                        ConnectionId(record.seq),
                        (connection.origin, connection.channel),
                    );
                }
                What::Received { connection, frame } => {
                    let (origin, channel) = opened[&connection].clone();
                    back.record(&jsonl::Record {
                        received_wall_ns: record.at.wall_ns,
                        received_monotonic_ns: record.at.monotonic_ns,
                        origin,
                        channel,
                        frame,
                    });
                    received += 1;
                }
                What::Began(_) | What::Sent { .. } | What::Ended { .. } | What::Stated { .. } => {
                    panic!("{name}: a record that was not written")
                }
            }
        }
        assert_eq!(received, frames, "{name}");
        assert_eq!(back.hex(), digest, "{name}");
        // The same frames at the same zstd level take no more room than as JSON lines.
        assert!(
            segment.len() <= lines.len(),
            "{name}: {} bytes as a segment, {} as JSON lines",
            segment.len(),
            lines.len()
        );
        println!(
            "{name}: {} bytes as JSON lines, {} as a segment",
            lines.len(),
            segment.len()
        );
    }
}
