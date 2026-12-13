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
    live::{Client, Taken},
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
    Record::Frame {
        stream_id: id,
        origin: "kalshi".to_owned(),
        channel: "ws/v2".to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: 1,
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
    let mut tap = writer.tap()?;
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

#[test]
fn live_attachment_joins_the_visible_prefix_exactly_once() -> io::Result<()> {
    let dir = Directory::new("prefix")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let body = include_bytes!("../../../rows/evidence/fixtures/kalshi/sbe_orderbook_delta.json");
    // Opaque fixture body; repeated clocks must not cause coalescing.
    let stamp = Stamp {
        wall_ns: 100,
        monotonic_ns: 10,
    };
    writer.ingest(stamp, frame(1, body), StorageClass::Rolling)?;
    let mut a = Client::connect(&dir.0)?;
    assert_eq!(a.cut(), 1);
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
    assert!(a.try_recv()?.is_none());
    writer.ingest(stamp, frame(2, body), StorageClass::Permanent)?;
    let mut b = Client::connect(&dir.0)?;
    assert_eq!(b.cut(), 2);
    writer.ingest(stamp, frame(3, body), StorageClass::Rolling)?;
    assert_eq!(writer.published_cut()?, Seq(3));
    let mut cold = TapeReader::open(&dir.0)?;
    assert_eq!(cold.read_next()?, Some(original));
    let first = a.recv()?;
    assert_eq!(
        first,
        Envelope {
            seq: Seq(1),
            stamp,
            record: frame(2, body)
        }
    );
    assert_eq!(cold.read_next()?, Some(first));
    let second = a.recv()?;
    assert_eq!(
        second,
        Envelope {
            seq: Seq(2),
            stamp,
            record: frame(3, body)
        }
    );
    assert_eq!(b.recv()?, second);
    assert_eq!(cold.read_next()?, Some(second));
    assert!(a.try_recv()?.is_none() && b.try_recv()?.is_none());
    drop((a, b));
    writer.close("verified")?;
    Ok(())
}

#[test]
fn overrun_revokes_only_the_slow_consumer_and_requires_a_new_cut() -> io::Result<()> {
    let dir = Directory::new("overrun")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let mut stalled = Client::connect(&dir.0)?;
    let mut current = Client::connect(&dir.0)?;
    let body = include_bytes!("../../../rows/evidence/fixtures/kalshi/sbe_orderbook_delta.json");
    // Exceed the subscriber buffer, not the archive. No sleeps, retries or
    // skipped frames. The other subscriber must retain the exact prefix.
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
            let got = current.recv()?;
            assert!(got.seq == Seq(i) && got.stamp == stamp(i) && got.record == frame(9, body));
        }
    }
    assert_eq!(current.cut(), n);
    assert_eq!(writer.published_cut()?, Seq(n));
    while let Ok(e) = stalled.recv() {
        assert!(e.seq.0 < n && e.stamp == stamp(e.seq.0));
    }
    assert!(stalled.cut() < n && stalled.try_recv().is_err());
    let mut resumed = Client::connect(&dir.0)?;
    assert_eq!(resumed.cut(), n);
    writer.ingest(stamp(n), frame(10, body), StorageClass::Permanent)?;
    assert_eq!(resumed.recv()?, current.recv()?);
    assert_eq!(resumed.cut(), n + 1);
    drop((stalled, resumed, current));
    writer.close("tested disconnect")?;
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
                && *kind == 1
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
    // Explicit burst size, not an inferred sustainable feed rate. An
    // unconstrained replay can legitimately trigger overload revocation.
    let window = env::var("SEMARB_TEST_WINDOW")
        .expect("frames per burst")
        .parse::<usize>()
        .unwrap();
    assert!(window > 0);
    let dir = Directory::new("throughput")?;
    let writer = TapeWriter::open_live(&dir.0, TapeConfig::unbounded())?;
    let mut client = Client::connect(&dir.0)?;
    assert_eq!(client.cut(), 0);
    let received = AtomicU64::new(0);
    let (tx, rx) = mpsc::channel();
    let start = Instant::now();
    thread::scope(|scope| -> io::Result<()> {
        let source = &input;
        let count = &received;
        let reader = scope.spawn(move || -> io::Result<Duration> {
            for i in 0..n {
                let env = client
                    .recv()
                    .inspect_err(|e| eprintln!("live receive {i}/{n}: {e}"))?;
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
            let record = frame(id, body);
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
