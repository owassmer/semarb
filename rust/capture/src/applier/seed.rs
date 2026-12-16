//! Cold, checkpoint and post-checkpoint restart at a real exchange-status boundary.
use super::*;
use std::time::Instant;
use tape::{
    record::Direction,
    shm::{
        cells::CellsReader,
        changes::{Change, ChangesReader},
    },
    store::TapeConfig,
};

fn began(run_id: u64) -> Record {
    Record::Began {
        run_id,
        monotonic_clock: clock::MONOTONIC_CLOCK.into(),
        binary_sha256: [0; 32],
    }
}

fn frame(origin: &str, channel: &str, kind: u16, payload: &[u8]) -> Record {
    Record::Frame {
        stream_id: 1,
        origin: origin.into(),
        channel: channel.into(),
        account: "control".into(),
        direction: Direction::In,
        kind,
        payload: payload.to_vec(),
    }
}

// 20261215T0735Z #259 and 20261215T194523Z #1302 have the same
// 46-byte status reply. The control changes only trading_active.
fn margin(halt: bool) -> Record {
    frame(
        "kalshi-margin",
        "rest/margin_exchange_status",
        200,
        if halt {
            br#"{"exchange_active":true,"trading_active":false}"#
        } else {
            br#"{"exchange_active":true,"trading_active":true}"#
        },
    )
}

// TWS ErrorMessage 204, connectivity lost (1100) or restored (1102).
fn ibkr(halt: bool) -> Record {
    frame(
        "ibkr",
        "tws/v228",
        228,
        if halt {
            b"\0\0\0\xcc\x08\x01\x18\xcc\x08\x22\x04lost"
        } else {
            b"\0\0\0\xcc\x08\x01\x18\xce\x08\x22\x08restored"
        },
    )
}

fn declarations(writer: &TapeWriter) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for f in codec::provenance::load_source_bundle(&root).unwrap().frames {
        writer
            .append(Record::Frame {
                stream_id: 0,
                origin: f.origin,
                channel: f.channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: f.payload,
            })
            .unwrap();
    }
}

fn book() -> Record {
    frame(
        "coinbase",
        "ws/advanced",
        1,
        include_bytes!("../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json"),
    )
}

fn prefix(dir: &Path, run: u64, halt: bool) {
    let w = TapeWriter::open(dir, TapeConfig::unbounded()).unwrap();
    w.append(began(run)).unwrap();
    declarations(&w);
    // Deliberately opposite to the order of allocation in the new writer.
    w.append(margin(halt)).unwrap();
    w.append(ibkr(!halt)).unwrap();
    // This tail advances custody coverage without a custody step or a Stopped.
    w.append(book()).unwrap();
    w.flush().unwrap();
}

fn restart(dir: &Path, run: u64, restored: bool, states: [(u64, bool); 2]) {
    let writer = Arc::new(TapeWriter::open_live(dir, TapeConfig::unbounded()).unwrap());
    let ops = Ops {
        forms: ops::identity(),
        carry_every: NonZeroU64::new(16).unwrap(),
    };
    let stop = StopSignal::new();
    let start = Instant::now();
    let running = spawn_run(
        &writer,
        None,
        Some(&ops),
        run,
        &Arc::new(LatencyRegistry::new()),
        &stop,
    )
    .unwrap();
    let (thread, ledger) = running.custody;
    let first = writer.append_durable(began(run)).unwrap().seq;
    declarations(&writer);
    let wait = Instant::now();
    assert!(ledger.recovery.is_some());
    while !ledger.market_ready() {
        assert!(!stop.is_stopped(), "{:?}", stop.reason());
        assert!(wait.elapsed() < std::time::Duration::from_secs(60));
        std::thread::yield_now();
    }
    eprintln!(
        "origin_seed restored={restored} first={} elapsed={:?} wait={:?}",
        first.0,
        start.elapsed(),
        wait.elapsed()
    );
    assert_eq!(ledger.restart().is_some(), restored);
    let cells = ledger.cells().unwrap();
    let path = cells_path(dir, None);
    let mut visible = CellsReader::open(&path).unwrap();
    let mut changes = ChangesReader::open_oldest(&path.with_extension("changes")).unwrap();
    assert_eq!(
        cells.changes().checkpoint_history().unwrap(),
        0,
        "old origin changes escaped into the new run"
    );
    assert_eq!(visible.named(), 2);
    for ((slot, name), state) in [(0, "ibkr"), (1, "kalshi-margin")].into_iter().zip(states) {
        assert_eq!(cells.origin_slot(name).unwrap(), slot);
        assert_eq!(cells.origin_state(slot), state);
    }
    // A never-touched origin starts without a fabricated maintenance event.
    assert_eq!(cells.origin_slot("coinbase").unwrap(), 2);
    assert_eq!(cells.origin_state(2), (0, false));
    let live = writer.append(margin(false)).unwrap();
    ledger.now(|_| ()).unwrap();
    let mut entries = Vec::new();
    assert!(changes.next(&mut entries).unwrap());
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].made.receipt, live.seq.0);
    assert_eq!(
        entries[0].change,
        Change::Origin {
            slot: 1,
            cell_seq: 4,
            halted: false
        }
    );
    assert_eq!(cells.origin_state(1), (states[1].0, false));
    assert_eq!(cells.origin_state(0), states[0]);
    writer.close("checkpoint the boundary").unwrap();
    drop(ledger);
    drop(running.catalog.1);
    thread.join().unwrap();
    running.catalog.0.join().unwrap();
    assert!(!stop.is_stopped());
}

#[test]
fn origin_seed_matches_on_cold_restore_and_after_a_sparse_tail() {
    let dir = std::env::temp_dir().join(format!(
        "capture-origin-{}-{}",
        std::process::id(),
        clock::now().monotonic_ns
    ));
    prefix(&dir, 1, false);
    restart(&dir, 2, false, [(1, true), (0, false)]);
    let checkpoints = crate::checkpoint(
        &dir,
        Some(codec::Plane::Custody),
        None,
        NonZeroU64::MIN,
        ops::Keep::Newest,
        &mut |_| {},
    )
    .unwrap();
    assert!(!checkpoints.is_empty());
    restart(&dir, 3, true, [(1, true), (0, false)]);
    prefix(&dir, 4, true);
    restart(&dir, 5, true, [(1, false), (1, true)]);
    std::fs::remove_dir_all(dir).unwrap();
}
