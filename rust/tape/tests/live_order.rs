//! Every live receipt equals its cold tape envelope. The benchmark uses the
//! complete public packed <6QI> export (sequence, both raw clocks, both
//! prefix clocks, native stream id, payload length, then SBE bytes). The
//! projected tape receives new dense sequence numbers, never new stamps.
use std::{
    env, fs, io,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};
use tape::{
    clock::Stamp,
    live::{Tap, Taken},
    record::{Direction, Envelope, Record, Seq},
    retention::StorageClass,
    store::{TapeConfig, TapeReader, TapeWriter},
};

struct Directory(PathBuf);
impl Directory {
    fn new(label: &str) -> io::Result<Self> {
        let path = env::temp_dir().join(format!("live-{}-{label}", std::process::id()));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
}
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn frame(id: u64, payload: &[u8]) -> Record {
    ws_frame(id, payload, 1)
}

fn ws_frame(id: u64, payload: &[u8], kind: u16) -> Record {
    Record::Frame {
        stream_id: id,
        origin: "kalshi".to_owned(),
        channel: "ws/v2".to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind,
        payload: payload.to_vec(),
    }
}

#[test]
fn a_tap_holds_every_receipt_from_its_first_in_order_however_far_behind() -> io::Result<()> {
    let dir = Directory::new("tap")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let body = include_bytes!("../../../rows/evidence/fixtures/kalshi/sbe_orderbook_delta.json");
    let stamp = Stamp {
        wall_ns: 100,
        monotonic_ns: 10,
    };
    // Two receipts are on the tape before the tap exists: it starts after them.
    writer.ingest(stamp, frame(1, body), StorageClass::Rolling)?;
    writer.ingest(stamp, frame(1, body), StorageClass::Permanent)?;
    let mut tap = writer.tap(usize::MAX)?;
    assert_eq!(tap.first(), Seq(2));
    assert!(tap.try_take().is_none());
    assert_eq!(tap.behind(), 0);
    // Two feeds sequence concurrently and nothing takes from the tap meanwhile. It is not a
    // bounded queue: all of it is there afterwards, contiguous, in the sequencer's order.
    let each = 5_000u64;
    thread::scope(|scope| -> io::Result<()> {
        let feeds: Vec<_> = (2..4u64)
            .map(|stream| {
                let writer = &writer;
                scope.spawn(move || -> io::Result<()> {
                    for _ in 0..each {
                        writer.ingest(stamp, frame(stream, body), StorageClass::Rolling)?;
                    }
                    Ok(())
                })
            })
            .collect();
        for feed in feeds {
            feed.join().expect("feed thread")?;
        }
        Ok(())
    })?;
    assert_eq!(u64::try_from(tap.behind()).expect("a count"), 2 * each);
    // A nudge from another thread is seen before the receipts that are waiting, once.
    let nudge = tap.nudger();
    thread::spawn(move || nudge.nudge()).join().expect("nudging thread");
    assert!(matches!(tap.take(), Taken::Nudged));
    let mut per_stream = [0u64; 2];
    for expected in 2..2 + 2 * each {
        let Some(Taken::Receipt(receipt)) = tap.try_take() else {
            panic!("no receipt at {expected} though the tap was behind");
        };
        assert_eq!(receipt.seq, Seq(expected));
        let Record::Frame { stream_id, .. } = &receipt.record else {
            panic!("a record no feed sent: {:?}", receipt.record);
        };
        match stream_id {
            2 => per_stream[0] += 1,
            3 => per_stream[1] += 1,
            other => panic!("a stream no feed sent on: {other}"),
        }
    }
    assert_eq!(per_stream, [each, each]);
    assert!(tap.try_take().is_none());
    assert_eq!(tap.behind(), 0);
    // And the sequencer published exactly that many.
    assert_eq!(writer.published_cut()?, Seq(2 + 2 * each));
    // Closing the tape is the last receipt, and after it the end: a holder waiting on the tap
    // is released, not left asleep.
    let closed = writer.close("sealed")?;
    let Taken::Receipt(last) = tap.take() else {
        panic!("the tape's closing record did not reach the tap");
    };
    assert_eq!(last.seq, closed);
    assert!(matches!(last.record, Record::Stopped { .. }));
    assert!(matches!(tap.take(), Taken::Ended));
    Ok(())
}

fn receipt(tap: &mut Tap) -> Envelope {
    match tap.take() {
        Taken::Receipt(receipt) => (*receipt).clone(),
        Taken::Nudged => panic!("nobody nudged"),
        Taken::Ended => panic!("the sequencer is still open"),
        Taken::Spilled(at) => panic!("a tap with no window to speak of spilled at {at:?}"),
    }
}

#[test]
fn a_tap_joins_the_sequenced_prefix_exactly_once() -> io::Result<()> {
    let dir = Directory::new("prefix")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let body = include_bytes!("../../../rows/evidence/fixtures/kalshi/sbe_orderbook_delta.json");
    // Opaque fixture body; repeated clocks must not cause coalescing.
    let stamp = Stamp {
        wall_ns: 100,
        monotonic_ns: 10,
    };
    writer.ingest(stamp, frame(1, body), StorageClass::Rolling)?;
    let mut a = writer.tap(usize::MAX)?;
    assert_eq!(a.first(), Seq(1));
    assert_eq!(writer.published_cut()?, Seq(1));
    let mut reader = TapeReader::open(&dir.0)?;
    let original = reader.read_next()?.expect("visible prefix");
    assert_eq!(
        original,
        Envelope {
            seq: Seq(0),
            stamp,
            record: frame(1, body)
        }
    );
    assert!(a.try_take().is_none());
    writer.ingest(stamp, frame(2, body), StorageClass::Permanent)?;
    let mut b = writer.tap(usize::MAX)?;
    assert_eq!(b.first(), Seq(2));
    writer.ingest(stamp, frame(3, body), StorageClass::Rolling)?;
    assert_eq!(writer.published_cut()?, Seq(3));
    let mut cold = TapeReader::open(&dir.0)?;
    assert_eq!(cold.read_next()?, Some(original));
    let first = receipt(&mut a);
    assert_eq!(
        first,
        Envelope {
            seq: Seq(1),
            stamp,
            record: frame(2, body)
        }
    );
    assert_eq!(cold.read_next()?, Some(first));
    let second = receipt(&mut a);
    assert_eq!(
        second,
        Envelope {
            seq: Seq(2),
            stamp,
            record: frame(3, body)
        }
    );
    assert_eq!(receipt(&mut b), second);
    assert_eq!(cold.read_next()?, Some(second));
    assert!(a.try_take().is_none() && b.try_take().is_none());
    drop((a, b));
    writer.close("verified")?;
    Ok(())
}

#[test]
fn a_stalled_tap_loses_nothing_and_costs_the_tap_beside_it_nothing() -> io::Result<()> {
    let dir = Directory::new("stalled")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let mut stalled = writer.tap(usize::MAX)?;
    let mut current = writer.tap(usize::MAX)?;
    let body = include_bytes!("../../../rows/evidence/fixtures/kalshi/sbe_orderbook_delta.json");
    // More than the bounded per-consumer queue this replaced ever held (131,072): one holder
    // takes nothing until the end, the other keeps pace, and neither sees a hole.
    let n = 163_840u64;
    let stamp = |i| Stamp {
        wall_ns: n - i,
        monotonic_ns: i / 7,
    };
    for base in (0..n).step_by(4096) {
        for i in base..base + 4096 {
            writer.ingest(stamp(i), frame(9, body), StorageClass::Rolling)?;
        }
        for i in base..base + 4096 {
            let got = receipt(&mut current);
            assert!(got.seq == Seq(i) && got.stamp == stamp(i) && got.record == frame(9, body));
        }
    }
    assert!(current.try_take().is_none());
    assert_eq!(writer.published_cut()?, Seq(n));
    assert_eq!(stalled.behind(), usize::try_from(n).expect("a count"));
    for i in 0..n {
        let got = receipt(&mut stalled);
        assert!(got.seq == Seq(i) && got.stamp == stamp(i) && got.record == frame(9, body));
    }
    writer.ingest(stamp(n), frame(10, body), StorageClass::Permanent)?;
    assert_eq!(receipt(&mut stalled), receipt(&mut current));
    drop((stalled, current));
    writer.close("tested")?;
    Ok(())
}

#[test]
fn a_tap_past_its_window_holds_no_more_and_its_holder_reads_the_rest_from_the_tape() -> io::Result<()> {
    let dir = Directory::new("window")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let body = include_bytes!("../../../rows/evidence/fixtures/kalshi/sbe_orderbook_delta.json");
    let stamp = |i: u64| Stamp {
        wall_ns: 1_000 + i,
        monotonic_ns: i,
    };
    // What one of these receipts weighs in a tap, read off a tap that holds it.
    let weight = {
        let probe = writer.tap(usize::MAX)?;
        writer.ingest(stamp(0), frame(3, body), StorageClass::Rolling)?;
        probe.behind_bytes()
    };
    assert!(weight > body.len());
    // A window of three such receipts: the tap holds three and no fourth.
    let mut tap = writer.tap(3 * weight)?;
    assert_eq!(tap.first(), Seq(1));
    for i in 1..=50 {
        writer.ingest(stamp(i), frame(3, body), StorageClass::Rolling)?;
    }
    assert_eq!((tap.behind(), tap.behind_bytes()), (3, 3 * weight));
    for i in 1..=3 {
        assert_eq!(receipt(&mut tap).seq, Seq(i));
    }
    // Past its window it holds nothing, however much more is sequenced, and says where its
    // holder reads from.
    assert!(matches!(tap.take(), Taken::Spilled(Seq(4))));
    for i in 51..=60 {
        writer.ingest(stamp(i), frame(3, body), StorageClass::Rolling)?;
    }
    assert_eq!((tap.behind(), tap.behind_bytes()), (0, 0));
    assert!(matches!(tap.try_take(), Some(Taken::Spilled(Seq(4)))));
    // The holder rejoins at the sequencer's next and reads everything before it from the tape,
    // each receipt as the sequencer published it.
    assert_eq!(tap.rejoin(), Seq(61));
    // Opened once the archive has written the first receipt it reads, as the fold's stage does.
    assert_eq!(tap.wait_archived(Seq(61)).unwrap_err().kind(), io::ErrorKind::InvalidInput);
    assert_eq!(tap.wait_archived(Seq(0)).unwrap_err().kind(), io::ErrorKind::InvalidInput);
    tap.wait_archived(Seq(4))?;
    let mut tape = TapeReader::open_at(&dir.0, Seq(4))?;
    for i in 4..=60 {
        tap.wait_archived(Seq(i))?;
        let read = tape.read_next()?.expect("published spill receipt");
        assert!(read.seq == Seq(i) && read.stamp == stamp(i) && read.record == frame(3, body));
    }
    assert!(tap.try_take().is_none());
    for i in 61..=63 {
        writer.ingest(stamp(i), frame(4, body), StorageClass::Permanent)?;
    }
    for i in 61..=63 {
        let got = receipt(&mut tap);
        assert!(got.seq == Seq(i) && got.record == frame(4, body));
    }
    writer.close("windowed")?;
    let Taken::Receipt(stopped) = tap.take() else {
        panic!("the tape's close is the tap's last receipt");
    };
    assert!(matches!(stopped.record, Record::Stopped { .. }));
    tap.wait_archived(stopped.seq)?;
    assert!(matches!(tap.take(), Taken::Ended));
    Ok(())
}

struct Public {
    raw: Vec<u8>,
    offsets: Vec<usize>,
}
impl Public {
    fn load(path: &Path) -> io::Result<Self> {
        let raw = zstd::stream::decode_all(fs::File::open(path)?)?;
        let mut offsets = vec![];
        let mut i = 0;
        let mut prior = None;
        while i < raw.len() {
            let head = &raw[i..i + 52];
            let cut = u64::from_le_bytes(head[..8].try_into().unwrap());
            assert!(prior.is_none_or(|c| cut > c));
            prior = Some(cut);
            let n = usize::try_from(u32::from_le_bytes(head[48..52].try_into().unwrap())).unwrap();
            let body = &raw[i + 52..i + 52 + n];
            assert!(matches!(
                u16::from_le_bytes(body[2..4].try_into().unwrap()),
                1 | 2 | 4
            ));
            offsets.push(i);
            i += 52 + n;
        }
        assert!(!offsets.is_empty());
        offsets.push(i);
        Ok(Self { raw, offsets })
    }
    fn get(&self, i: usize) -> (Stamp, u64, &[u8]) {
        let h = &self.raw[self.offsets[i]..self.offsets[i + 1]];
        let number = |k: usize| u64::from_le_bytes(h[k..k + 8].try_into().unwrap());
        (
            Stamp {
                wall_ns: number(8),
                monotonic_ns: number(16),
            },
            number(40),
            &h[52..],
        )
    }
    fn check(&self, i: usize, e: &Envelope) {
        let (stamp, id, body) = self.get(i);
        assert_eq!(e.seq, Seq(u64::try_from(i).unwrap()));
        assert_eq!(e.stamp, stamp);
        let Record::Frame {
            stream_id,
            origin,
            channel,
            account,
            direction,
            kind,
            payload,
        } = &e.record
        else {
            panic!("non-frame at {i}")
        };
        assert!(
            *stream_id == id
                && origin == "kalshi"
                && channel == "ws/v2"
                && account.is_empty()
                && *direction == Direction::In
                && *kind == 2
                && payload == body,
            "changed frame {i}"
        );
    }
}

#[test]
#[ignore = "requires the recorded public SBE projection in SEMARB_L2_PACKED"]
fn live_recorded_throughput() -> io::Result<()> {
    let input = Public::load(Path::new(
        &env::var_os("SEMARB_L2_PACKED").expect("public projection"),
    ))?;
    let n = input.offsets.len() - 1;
    // Explicit burst size, not an inferred sustainable feed rate.
    let window = env::var("SEMARB_TEST_WINDOW")
        .expect("frames per burst")
        .parse::<usize>()
        .unwrap();
    assert!(window > 0);
    let dir = Directory::new("throughput")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let mut tap = writer.tap(usize::MAX)?;
    assert_eq!(tap.first(), Seq(0));
    let received = AtomicU64::new(0);
    let (tx, rx) = mpsc::channel();
    let start = Instant::now();
    thread::scope(|scope| -> io::Result<()> {
        let source = &input;
        let count = &received;
        let reader = scope.spawn(move || -> io::Result<Duration> {
            for i in 0..n {
                let env = receipt(&mut tap);
                source.check(i, &env);
                count.store(env.seq.next().0, Ordering::Release);
                if (i + 1) % window == 0 {
                    tx.send(()).unwrap();
                }
            }
            Ok(start.elapsed())
        });
        let mut ns = Vec::with_capacity(n);
        let mut max_lag = 0;
        for i in 0..n {
            let (stamp, id, body) = input.get(i);
            let record = ws_frame(id, body, 2);
            let t = Instant::now();
            writer
                .ingest(stamp, record, StorageClass::Rolling)
                .inspect_err(|e| {
                    eprintln!(
                        "ingest {i}/{n}, seen {}: {e}",
                        received.load(Ordering::Acquire)
                    )
                })?;
            ns.push(t.elapsed().as_nanos());
            let submitted = u64::try_from(i + 1).unwrap();
            max_lag = max_lag.max(submitted - received.load(Ordering::Acquire));
            if (i + 1) % window == 0 {
                rx.recv_timeout(Duration::from_secs(30))
                    .expect("client did not advance");
            }
        }
        let ingest = start.elapsed();
        let cut = writer.published_cut()?;
        let barrier = start.elapsed();
        assert_eq!(cut, Seq(u64::try_from(n).unwrap()));
        let live = reader.join().expect("reader panic")?;
        ns.sort_unstable();
        eprintln!("count={n} window={window} max_outstanding={max_lag} ingest={ingest:?} live={live:?} disk_visible={barrier:?} ingest_ns[p50,p99,p999,max]={:?}",[500,990,999,1000].map(|p|ns[(p*n-1)/1000]));
        Ok(())
    })?;
    writer.close("end")?;
    let mut cold = TapeReader::open(&dir.0)?;
    for i in 0..n {
        input.check(i, &cold.read_next()?.expect("missing cold frame"));
    }
    let end = cold.read_next()?.expect("missing stop");
    assert!(matches!(end.record, Record::Stopped { .. }));
    assert_eq!(end.seq, Seq(u64::try_from(n).unwrap()));
    assert!(cold.read_next()?.is_none());
    eprintln!("confirmed all {n} live and cold identities");
    Ok(())
}


#[test]
#[ignore = "requires the recorded public SBE projection in SEMARB_L2_PACKED"]
fn recorded_spill_rejoins_at_the_first_unsequenced_receipt() -> io::Result<()> {
    let input = Public::load(Path::new(
        &env::var_os("SEMARB_L2_PACKED").expect("public projection"),
    ))?;
    let n = input.offsets.len() - 1;
    assert!(n > 2);
    let dir = Directory::new("recorded-spill")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let mut stalled = writer.tap(1)?;
    let mut current = writer.tap(usize::MAX)?;
    let mut submit = |i| -> io::Result<()> {
        let (stamp, stream, body) = input.get(i);
        writer.ingest(stamp, ws_frame(stream, body, 2), StorageClass::Rolling)?;
        input.check(i, &receipt(&mut current));
        Ok(())
    };
    // Every receipt but the first exceeds the stalled tap's held window.
    for i in 0..n - 1 {
        submit(i)?;
    }
    input.check(0, &receipt(&mut stalled));
    assert!(matches!(stalled.take(), Taken::Spilled(Seq(1))));
    let until = stalled.rejoin();
    assert_eq!(until, Seq(u64::try_from(n - 1).unwrap()));
    submit(n - 1)?;
    stalled.wait_archived(Seq(1))?;
    let mut reader = TapeReader::open_at(&dir.0, Seq(1))?;
    for i in 1..n - 1 {
        let at = reader.next_seq();
        let env = match reader.read_next()? {
            Some(env) => env,
            None => {
                stalled.wait_archived(at)?;
                reader.read_next()?.expect("published spill")
            }
        };
        input.check(i, &env);
    }
    assert_eq!(reader.next_seq(), until);
    input.check(n - 1, &receipt(&mut stalled));
    assert!(stalled.try_take().is_none());
    writer.close("rejoined")?;
    eprintln!("verified {n} public frames on both readers with {} recovered from disk", n - 2);
    Ok(())
}
