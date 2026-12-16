//! Public SBE projection from an immutable recorded tape. The prompt and
//! stalled readers compare the exact entries and selected ladders, including
//! receipts that leave the eventual price unchanged.
use super::{book_digest, LadderHashes};
use crate::{book_cells::SocketCells, guards::GuardBook};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::PathBuf,
    sync::{mpsc, Arc},
    time::Instant,
};
use tape::{
    record::{Direction, Record},
    sha256::Sha256,
    shm::{
        cells::Cells,
        changes::{Change, ChangesReader, Journal, Ordered},
    },
    store::TapeReader,
};

struct Directory(PathBuf);
impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn commitment(batch: &Ordered, memo: &mut LadderHashes) -> [u8; 32] {
    let mut hash = Sha256::new();
    let mut books = batch.books().iter();
    let mut values = batch.values().iter();
    for item in &batch.entries {
        let made = item.made;
        for value in [
            item.position,
            made.receipt,
            made.stream_id,
            made.wall_ns,
            made.monotonic_ns,
        ] {
            hash.update(&value.to_le_bytes());
        }
        item.change.commit_payload(&mut hash);
        if item.change.has_value() {
            hash.update(values.next().expect("complete referenced value"));
        }
        let slot = match item.change {
            Change::Book { slot, .. } => {
                hash.update(&book_digest(
                    books.next().expect("one ladder per publication"),
                    memo,
                ));
                slot
            }
            Change::Print { slot, .. }
            | Change::Series { slot, .. }
            | Change::Ended { slot }
            | Change::Origin { slot, .. }
            | Change::Lifecycle { slot, .. } => slot,
        };
        hash.update(&slot.to_le_bytes());
    }
    assert!(books.next().is_none() && values.next().is_none());
    hash.finalize()
}

#[test]
#[ignore = "requires an immutable recorded public SBE interval in SEMARB_MARKET_TAPE"]
fn recorded_market_history_rejoins_the_live_reader_at_every_receipt() {
    let root = PathBuf::from(env::var_os("SEMARB_MARKET_TAPE").expect("input tape"));
    let through: u64 = env::var("SEMARB_MARKET_THROUGH").unwrap().parse().unwrap();
    let entries: usize = env::var("SEMARB_MARKET_ENTRIES").unwrap().parse().unwrap();
    let mut input = TapeReader::open(&root).unwrap();
    let scratch = Directory(env::temp_dir().join(format!(
        "semarb-market-check-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    )));
    fs::create_dir(&scratch.0).unwrap();
    // Use the checked-in decoder on the unmodified public snapshot, delta
    // and trade frames. Pair only their subscription controls and acknowledgements.
    let mut frames = Vec::new();
    let mut administrative = Vec::new();
    let mut streams = BTreeSet::new();
    while input.next_seq().0 < through {
        let env = input
            .read_next()
            .unwrap()
            .expect("recorded interval missing");
        let Record::Frame {
            origin,
            channel,
            stream_id,
            direction,
            kind,
            payload,
            ..
        } = env.record
        else {
            continue;
        };
        if origin != "kalshi" || channel != "ws/v2" {
            continue;
        }
        if direction == Direction::In
            && kind == 2
            && matches!(payload.get(2..8), Some([1 | 2 | 4, 0, 1, 0, 1, 0]))
        {
            streams.insert(stream_id);
            frames.push((env.seq.0, env.stamp, stream_id, direction, payload));
        } else if kind == 1 && payload.first() == Some(&b'{') {
            let Ok(wire) = serde_json::from_slice::<serde_json::Value>(&payload) else {
                continue;
            };
            let subscription = match direction {
                Direction::In => matches!(
                    wire["type"].as_str(),
                    Some("subscribed" | "ok" | "unsubscribed" | "error")
                ),
                Direction::Out => matches!(
                    wire["cmd"].as_str(),
                    Some("subscribe" | "update_subscription" | "unsubscribe")
                ),
            };
            if subscription {
                administrative.push((env.seq.0, env.stamp, stream_id, direction, payload));
            }
        }
    }
    drop(input);
    let public = frames.len();
    if env::var_os("SEMARB_MARKET_PROJECTED").is_none() {
        frames.extend(
            administrative
                .into_iter()
                .filter(|entry| streams.contains(&entry.2)),
        );
        frames.sort_unstable_by_key(|entry| entry.0);
    }
    let path = scratch.0.join("run.cells");
    let feed = path.with_extension("changes");
    let cells = Arc::new(Cells::with_change_capacity(&path, 41, entries).unwrap());
    let (failed, errors) = mpsc::channel();
    cells
        .changes()
        .record(&scratch.0, move |e| {
            failed.send(e).unwrap();
        })
        .unwrap();
    let (guards, _) = GuardBook::new();
    let codecs = codec::declared().unwrap();
    let mut sockets = BTreeMap::new();
    let mut fast = ChangesReader::open(&feed).unwrap();
    let mut prompt = ChangesReader::open(&feed).unwrap();
    let mut late = ChangesReader::open(&feed).unwrap();
    let mut log = Journal::at(&scratch.0, late.run());
    let mut control = Vec::new();
    let mut memo = LadderHashes::default();
    let mut batch = Ordered::default();
    let (mut books, mut trades, mut withdrawals) = (0, 0, 0);
    let mut held = BTreeSet::new();
    let (mut repeated, mut unsupported, mut closure) = (0, 0, 0);
    let mut cost = Vec::with_capacity(frames.len());
    let mut timings = BTreeMap::<_, Vec<(u128, u64, usize)>>::new();
    let mut drain = |closed: bool| {
        while fast
            .visit(|item, _| {
                match item.change {
                    Change::Book { slot, top, .. } if top.held => {
                        books += 1;
                        held.insert(slot);
                    }
                    Change::Book { slot, .. } | Change::Ended { slot } => {
                        withdrawals += 1;
                        repeated += usize::from(!held.remove(&slot));
                        closure += usize::from(closed);
                    }
                    Change::Print { .. } => trades += 1,
                    Change::Series { .. } | Change::Origin { .. } | Change::Lifecycle { .. } => {}
                }
                Ok::<_, ()>(())
            })
            .unwrap()
        {
            assert!(batch.next(&mut prompt, None).unwrap());
            assert_eq!(prompt.position(), fast.position());
            unsupported += batch
                .books()
                .iter()
                .filter(|b| b.flags & tape::shm::cells::NOT_INTEGER != 0)
                .count();
            control.push((prompt.position(), commitment(&batch, &mut memo)));
        }
        if let Ok(failure) = errors.try_recv() {
            panic!("recorder failed before close={closed}: {failure}");
        }
    };
    let started = Instant::now();
    for (receipt, stamp, stream, direction, payload) in &frames {
        let socket = sockets.entry(*stream).or_insert_with(|| {
            SocketCells::of(
                cells.clone(),
                codecs.clone(),
                guards.clone(),
                "kalshi",
                "ws/v2",
                "",
                *stream,
            )
            .unwrap()
        });
        let then = Instant::now();
        match direction {
            Direction::In => socket.frame(payload, *receipt, *stamp),
            Direction::Out => socket.outbound(payload, *receipt, *stamp),
        }
        let ns = then.elapsed().as_nanos();
        let kind = if *direction == Direction::Out {
            "subscription"
        } else if payload.first() == Some(&b'{') {
            "acknowledgment"
        } else {
            // Kalshi public SBE schema 1, version 1.
            match payload[2] {
                1 => "snapshot",
                2 => "delta",
                4 => "trade",
                other => panic!("unselected public template {other}"),
            }
        };
        timings
            .entry(kind)
            .or_default()
            .push((ns, *receipt, payload.len()));
        cost.push(ns);
        drain(false);
    }
    for (_, mut socket) in sockets {
        socket.close();
        drain(true);
    }
    let elapsed = started.elapsed();
    let recorded = cells.changes().checkpoint_history().unwrap();
    assert_eq!(recorded, prompt.position());
    drop(cells);
    assert!(errors.try_recv().is_err());
    let mut recovered = 0;
    let mut replay_memo = LadderHashes::default();
    let started = Instant::now();
    log.seek(&mut late, 0).unwrap();
    for (end, digest) in &control {
        assert!(batch.next(&mut late, Some(&mut log)).unwrap());
        if batch.repaired {
            recovered += batch.entries.len();
        }
        assert_eq!(late.position(), *end);
        assert_eq!(
            commitment(&batch, &mut replay_memo),
            *digest,
            "publication through {end}"
        );
    }
    assert!(!batch.next(&mut late, Some(&mut log)).unwrap());
    assert_eq!(late.position(), prompt.position());
    let replay = started.elapsed();
    let data = scratch
        .0
        .join("market-publications")
        .join(format!("{:016x}", late.run()))
        .join("data");
    let n = frames.len();
    assert!(n > 0);
    cost.sort_unstable();
    let times = [500, 990, 999, 1000].map(|q| cost[(n * q - 1) / 1000]);
    eprintln!("public={public} administrative={} repeated={repeated} unsupported={unsupported} close={closure} held={} streams={}", n-public,held.len(),streams.len());
    eprintln!("frames={n} entries={entries} receipts={} changes={recorded} books={books} prints={trades} withdrawals={withdrawals} repaired={recovered} data_bytes={} measured={elapsed:?} replay={replay:?} frame_ns[p50,p99,p999,max]={times:?}",
        control.len(), data.metadata().unwrap().len());
    for (kind, mut samples) in timings {
        samples.sort_unstable();
        let n = samples.len();
        let times = [500, 990, 999, 1000].map(|q| samples[(n * q - 1) / 1000]);
        eprintln!("{kind} frames={n} (ns,seq,bytes)[p50,p99,p999,max]={times:?}");
    }
    assert_eq!(repeated, 0);
    assert!(held.is_empty());
    assert!(books > 0 && trades > 0 && withdrawals > 0 && recovered > 0);
    // An opt-in paired desk run reads these very same cells and journal.
    // Only the selected public projection is exported. Never reuse a run.
    if let Some(destination) = env::var_os("SEMARB_MARKET_EXPORT").map(PathBuf::from) {
        fs::create_dir(&destination).expect("new market export directory");
        fs::rename(&scratch.0, destination.join("recording"))
            .expect("retain public cells and journal");
    }
}
