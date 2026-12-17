use super::*;
use tape::shm::changes::Change;
use crate::{latency::LatencyRegistry, AsyncTapeSink};
use exact::name::{Agreement, Scoped};
use intake::lane::{CellMarks, MarketLane};
use std::sync::mpsc;
use std::time::Duration;
use tape::clock;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::shm::{
    cells::{CellRead, CellsReader, NO_BOOK},
    changes::{ChangesReader, Taken},
};
use tape::store::{TapeConfig, TapeReader};
use view::{Folded, Market, Stamp};

// classified(estimated_band): fail a stalled interleaving on a loaded test machine.
const HANDOFF_TIMEOUT: Duration = Duration::from_secs(30);
const SNAP: &[u8] =
    include_bytes!("../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");

fn mark(cut: u64, event: Event) -> Transition {
    Transition {
        cut,
        stamp: Stamp {
            wall_ns: cut * 1_000,
            monotonic_ns: cut,
        },
        ops: vec![Op::Apply {
            event,
            sequenced: false,
            sending_wall_ns: None,
        }],
    }
}

fn end(cut: u64, code: &[u8]) -> Transition {
    mark(
        cut,
        Event::SettlementFinalized {
            listing: Agreement::of(Scoped::of(b"coinbase product", code)),
        },
    )
}

fn halt(cut: u64, active: bool) -> Transition {
    mark(
        cut,
        Event::Maintenance {
            origin: "coinbase".into(),
            active,
        },
    )
}

fn history(path: &std::path::Path) -> Vec<Taken> {
    let mut reader = ChangesReader::open_oldest(&path.with_extension("changes")).unwrap();
    let mut run = Vec::new();
    let mut all = Vec::new();
    while reader.next(&mut run).unwrap() {
        all.append(&mut run);
    }
    all
}

fn send(
    writer: &TapeWriter,
    stream_id: u64,
    payload: &[u8],
    direction: Direction,
) -> Arc<Envelope> {
    let frame = Record::Frame {
        stream_id,
        origin: "coinbase".into(),
        channel: "ws/advanced".into(),
        account: String::new(),
        payload: payload.to_vec(),
        direction,
        kind: 1,
    };
    writer
        .ingest(clock::now(), frame, StorageClass::Rolling)
        .unwrap()
}

struct Pair(Socket, SocketCells);
impl Pair {
    fn open(sink: &AsyncTapeSink, mirror: &Arc<Cells>, stream: u64) -> Self {
        Self(
            sink.socket_cells("coinbase", "ws/advanced", "", stream)
                .unwrap(),
            SocketCells::of(
                Arc::clone(mirror),
                Arc::clone(sink.codecs()),
                Arc::clone(sink.guards()),
                "coinbase",
                "ws/advanced",
                "",
                stream,
            )
            .unwrap(),
        )
    }

    fn deliver(&mut self, env: &Arc<Envelope>) {
        assert!(self.0.deliver(env).is_empty());
        let Record::Frame {
            payload, direction, ..
        } = &env.record
        else {
            unreachable!()
        };
        match direction {
            Direction::In => self.1.frame(payload, env.seq.0, env.stamp),
            Direction::Out => self.1.outbound(payload, env.seq.0, env.stamp),
        }
        assert!(self.1.take_stated().is_empty());
    }

    fn unsubscribe(&mut self) {
        let gone = BTreeSet::from(["BTC-USD".into()]);
        self.0.unsubscribed(&gone);
        self.1.unsubscribed(&gone);
    }
}

fn interleave(window: usize, catalog_first: bool) {
    let dir = std::env::temp_dir().join(format!(
        "capture-handoff-{}-{}",
        std::process::id(),
        clock::now().monotonic_ns
    ));
    let path = dir.join("market");
    let reference = dir.join("reference");
    let began = |run_id| Record::Began {
        run_id,
        monotonic_clock: clock::MONOTONIC_CLOCK.into(),
        binary_sha256: [0; 32],
    };
    {
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
        writer.append(began(1)).unwrap();
        writer.close("old writer").unwrap();
    }
    let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).unwrap());
    let cells = Arc::new(Cells::create(&path, 2).unwrap());
    let mirror = Arc::new(Cells::create(&reference, 2).unwrap());
    let (guards, _breaches) = GuardBook::new();
    let stop = StopSignal::new();
    let mut run = Recovery::new(&writer, Arc::clone(&cells), Arc::clone(&guards), &stop).unwrap();
    Arc::get_mut(&mut run).unwrap().window = window;
    let (draining, taken) = mpsc::channel();
    let (resume, released) = mpsc::channel();
    *run.during_drain.lock().unwrap() = Some(Box::new(move || {
        draining.send(()).unwrap();
        released.recv_timeout(HANDOFF_TIMEOUT).unwrap();
    }));
    writer.append_durable(began(2)).unwrap();
    let mut sink = AsyncTapeSink::attach(
        Arc::clone(&writer),
        Arc::new(LatencyRegistry::new()),
        Some(Arc::clone(&cells)),
        guards,
        codec::declared().unwrap(),
        stop.clone(),
    )
    .unwrap();
    Arc::get_mut(&mut sink).unwrap().recovery = Some(Arc::clone(&run));

    let mut catalog = Folded::default();
    catalog.view.follow_catalog();
    catalog.apply_transition(&end(1, b"ETH-USD"));
    assert_eq!(catalog.view.ended_listings().count(), 1);
    let mut custody = Folded::default();
    custody.apply_transition(&halt(2, true));
    mirror.seed_ended(catalog.view.ended_listings()).unwrap();
    for (origin, state) in custody.view.origin_states() {
        mirror
            .origin(&origin, state.epoch, state.in_maintenance)
            .unwrap();
    }
    let mut origins = CellMarks::custody(Arc::clone(&mirror));
    let lane = MarketLane::new(Market::default(), &catalog.view, 0);
    lane.publish_market_marks(Arc::clone(&mirror), false);
    if catalog_first {
        run.catalog(&catalog.view).unwrap();
    } else {
        run.custody(&custody.view).unwrap();
    }
    let mut first = Pair::open(&sink, &mirror, 11);
    let mut second = Pair::open(&sink, &mirror, 12);
    first.deliver(&send(
        &writer,
        11,
        br#"{"type":"subscribe","channel":"level2","product_ids":["BTC-USD"]}"#,
        Direction::Out,
    ));
    let earlier = send(&writer, 11, SNAP, Direction::In);
    second.deliver(&send(&writer, 12, SNAP, Direction::In));
    first.deliver(&earlier);
    assert!(!run.ready());
    assert_eq!(CellsReader::open(&path).unwrap().named(), 0);
    assert!(history(&path).is_empty());
    if catalog_first {
        run.custody(&custody.view).unwrap();
    } else {
        run.catalog(&catalog.view).unwrap();
    }
    taken.recv_timeout(HANDOFF_TIMEOUT).unwrap();
    assert!(!run.ready());
    // The drain owns the previous batch. None of these operations may
    // publish early, disappear, or create a second socket at handoff.
    let resume_origin = halt(6, false);
    custody.apply_transition(&resume_origin);
    origins.apply_custody(&custody.view, &resume_origin);
    assert!(run.defer_marks(&resume_origin, Some(&custody.view)));
    first.deliver(&send(&writer, 11, SNAP, Direction::In));
    second.deliver(&send(&writer, 12, SNAP, Direction::In));
    drop(second);
    first.unsubscribe();
    first.deliver(&send(&writer, 11, SNAP, Direction::In));
    let trades: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/coinbase/ws_market_trades_update.json"
    ))
    .unwrap();
    let payload = serde_json::to_vec(&trades["payload"]).unwrap();
    first.deliver(&send(&writer, 11, &payload, Direction::In));
    let finality = end(12, b"BTC-USD");
    lane.apply(&finality);
    assert!(run.defer_marks(&finality, None));
    let mut silent = Pair::open(&sink, &mirror, 13);
    silent.deliver(&send(&writer, 13, SNAP, Direction::In));
    assert!(history(&path).is_empty());
    assert!(!run.ready());
    resume.send(()).unwrap();
    run.finish().unwrap();
    assert!(!stop.is_stopped(), "{:?}", stop.reason());
    assert!(run.ready());
    assert_eq!(history(&path), history(&reference));
    drop(silent);
    // A new snapshot cannot reopen a terminal listing. A surviving
    // socket continues to use its own session decoder.
    first.deliver(&send(&writer, 11, SNAP, Direction::In));
    first.unsubscribe();
    drop(first);
    assert!(run.state.lock().unwrap().handoff.is_empty());
    let output = history(&path);
    assert_eq!(output, history(&reference));
    assert_eq!(
        output
            .iter()
            .filter(|t| matches!(t.change, Change::Origin { .. }))
            .count(),
        1
    );
    assert!(output
        .iter()
        .any(|t| matches!(t.change, Change::Ended { .. })));
    assert_eq!(
        output
            .iter()
            .filter(|t| matches!(t.change, Change::Print { .. }))
            .count(),
        trades["payload"]["events"][0]["trades"]
            .as_array()
            .unwrap()
            .len()
    );
    let mut reader = CellsReader::open(&path).unwrap();
    let mut state = CellRead::default();
    let slot = reader
        .slot("coinbase", b"coinbase product", b"BTC-USD")
        .unwrap();
    assert!(reader.read(slot, &mut state));
    assert_ne!(state.flags & NO_BOOK, 0);
    let through = writer.next_seq().0;
    writer.close("market recovered").unwrap();
    let mut tape = TapeReader::open(&dir).unwrap();
    for seq in 0..through {
        assert_eq!(tape.read_next().unwrap().unwrap().seq.0, seq);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn handoff_preserves_each_delivery_when_either_seed_arrives_first() {
    interleave(spool::WINDOW, true);
    interleave(0, false);
}

#[test]
fn drain_exits_promptly_when_stop_signal_fires() {
    let dir = std::env::temp_dir().join(format!(
        "semarb-recovery-stop-{}-{}",
        std::process::id(),
        clock::now().monotonic_ns
    ));
    let path = dir.join("market");
    let began = |run_id| Record::Began {
        run_id,
        monotonic_clock: clock::MONOTONIC_CLOCK.into(),
        binary_sha256: [0; 32],
    };
    {
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
        writer.append(began(1)).unwrap();
        writer.close("old writer").unwrap();
    }
    let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).unwrap());
    let cells = Arc::new(Cells::create(&path, 8).unwrap());
    let (guards, _breaches) = GuardBook::new();
    let stop = StopSignal::new();
    let mut run = Recovery::new(&writer, Arc::clone(&cells), Arc::clone(&guards), &stop).unwrap();
    // Force every staged delivery to spill to the archive queue (`window = 0`).
    Arc::get_mut(&mut run).unwrap().window = 0;
    let (entered_tx, entered_rx) = mpsc::channel();
    let (resume_tx, resume_rx) = mpsc::channel();
    *run.during_drain.lock().unwrap() = Some(Box::new(move || {
        entered_tx.send(()).unwrap();
        resume_rx.recv_timeout(HANDOFF_TIMEOUT).unwrap();
    }));
    writer.append_durable(began(2)).unwrap();
    let mut sink = AsyncTapeSink::attach(
        Arc::clone(&writer),
        Arc::new(LatencyRegistry::new()),
        Some(Arc::clone(&cells)),
        guards,
        codec::declared().unwrap(),
        stop.clone(),
    )
    .unwrap();
    Arc::get_mut(&mut sink).unwrap().recovery = Some(Arc::clone(&run));
    let mut socket = sink.socket_cells("coinbase", "ws/advanced", "", 11).unwrap();
    for _ in 0..8 {
        let env = send(&writer, 11, SNAP, Direction::In);
        assert!(socket.deliver(&env).is_empty());
    }
    let view = View::new();
    run.custody(&view).unwrap();
    run.catalog(&view).unwrap();
    entered_rx.recv_timeout(HANDOFF_TIMEOUT).unwrap();
    // Trigger shutdown while recovery is paused mid-drain; finish must exit promptly without error
    // and without completing handoff into a shutting-down SHM ring.
    stop.trigger("unit test shutdown");
    resume_tx.send(()).unwrap();
    let started = std::time::Instant::now();
    run.finish().unwrap();
    assert!(
        started.elapsed() < Duration::from_secs(5),
        "recovery.finish() hung after stop: {:?}",
        started.elapsed()
    );
    assert!(!run.ready(), "aborted drain must not publish handoff");
    assert!(history(&path).is_empty(), "aborted drain must skip remaining queued deliveries");
    drop(socket);
    drop(sink);
    writer.close("stopped").unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
}
