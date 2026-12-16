//! Capture folds its tape once and publishes what each receipt did. A follower of the ring, which
//! never decodes a frame, holds the state a decoding fold of the same tape holds.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use capture::applier::{self, Bus, Ended, STAMP_TO_VIEW};
use capture::latency::LatencyRegistry;
use capture::{run, CaptureConfig, StopSignal};
use codec::Plane;
use intake::bus::{Applied, Followed, Follower, Publisher, Receipt, Replica};
use intake::{Fold, LatencyRow, Route};
use tape::clock;
use tape::record::{Direction, Record, Seq};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter};
use wire::credentials::Credentials;
use wire::tls::TrustStore;

fn scratch(label: &str) -> PathBuf {
    PathBuf::from("/tmp").join(format!(
        "sa-cap-bus-{label}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns % 1_000_000
    ))
}

/// One run of capture with no feeds: it records the run's beginning, the declared sources, the
/// accounts it keeps and its end, and stops at once because its stop file already exists.
fn run_once(dir: &Path, ring: &Path, stop_file: &Path) -> String {
    let config = CaptureConfig {
        directory: dir.to_owned(),
        public_origins: Vec::new(),
        credentials: Arc::new(Credentials::new()),
        host_overrides: BTreeMap::new(),
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: Some(stop_file.to_owned()),
        disk_floor_bytes: 1_024,
        blob_dir: None,
        sources_dir: None,
        word_path: None,
        bus: Some(Bus {
            ring: ring.to_owned(),
            bytes: 256 << 20,
        }),
        ops: None,
        trust: Arc::new(TrustStore::webpki_mozilla()),
        enable_feeds: false,
    };
    run(config, StopSignal::new()).expect("capture runs and stops")
}

/// Everything the ring holds past what `follower` has, applied, in order.
fn drain(follower: &mut Follower) -> Vec<Applied> {
    let mut taken = Vec::new();
    loop {
        match follower.poll() {
            Ok(Followed::Step(applied)) => {
                assert!(
                    applied.outcome.decode_error.is_none(),
                    "step {}: {:?}",
                    applied.outcome.cut,
                    applied.outcome.decode_error
                );
                taken.push(*applied);
            }
            Ok(Followed::Level) => return taken,
            Ok(Followed::Gap { from, to }) => panic!("gap {from}..{to}"),
            Err(stopped) => panic!("follower stopped: {stopped:?}"),
        }
    }
}

fn count(steps: &[Applied]) -> u64 {
    u64::try_from(steps.len()).expect("a count")
}

/// A fold of the whole recording that takes every record as capture's fold of `plane` does (the
/// split's rule, [`Publisher::take`]: a frame of the market alone has no step, and no step keeps a
/// market op; a frame of another plane only advances the cut), as an offline reader of that plane
/// makes one, and how many records it took.
fn decoded(dir: &Path, plane: Plane) -> (Publisher, u64) {
    let mut reader = TapeReader::open(dir).expect("open the tape");
    let fold = match plane {
        Plane::Custody => Fold::custody_with_blob_store(reader.blob_store()).for_plane(Plane::Custody),
        Plane::Catalog | Plane::Market => Fold::exact_with_blob_store(reader.blob_store()).for_plane(plane),
    };
    let mut publisher = Publisher::new(fold);
    let mut records = 0;
    while let Some(env) = reader.read_next().expect("read the tape") {
        let Some(published) = publisher.take(&env).expect("fold") else {
            continue;
        };
        assert!(
            published.step.decode_error.is_none(),
            "{:?}",
            published.step.decode_error
        );
        records += 1;
    }
    (publisher, records)
}

/// [`decoded`] for a fold of the exact state's two planes together, as [`applier::spawn`] runs one.
fn decoded_whole(dir: &Path) -> (Publisher, u64) {
    let mut reader = TapeReader::open(dir).expect("open the tape");
    let mut publisher = Publisher::new(Fold::exact_with_blob_store(reader.blob_store()));
    let mut records = 0;
    while let Some(env) = reader.read_next().expect("read the tape") {
        let Some(published) = publisher.take(&env).expect("fold") else {
            continue;
        };
        assert!(published.step.decode_error.is_none(), "{:?}", published.step.decode_error);
        records += 1;
    }
    (publisher, records)
}

fn same_state(follower: &Follower, cold: &Publisher) {
    let (followed, decoded) = (follower.view(), cold.view());
    assert_eq!(followed.cut_u64(), decoded.cut_u64());
    assert!(
        followed.venue_terms() == decoded.venue_terms(),
        "the follower's declared venue terms differ from a decoding fold's"
    );
    assert!(!decoded.venue_terms().is_empty(), "the control folded no declared term");
    assert_eq!(followed.listings().len(), decoded.listings().len());
    assert!(followed.accounts().keys().eq(decoded.accounts().keys()));
    assert!(followed.word().is_some() == decoded.word().is_some());
    assert_eq!(followed.is_custody_only(), decoded.is_custody_only());
}

#[test]
fn a_follower_of_each_planes_ring_holds_the_state_a_decoding_fold_of_that_plane_holds() {
    let dir = scratch("tape");
    let ring = scratch("ring");
    let stop_file = scratch("stop");
    fs::write(&stop_file, b"").expect("stop file");

    // First run, on an empty tape. Each follower attaches after capture has gone: its plane's ring
    // is read from the oldest step it holds, which here is the run's first.
    run_once(&dir, &ring, &stop_file);
    // Capture folds the two planes apart and publishes each on its own ring: nothing publishes a
    // fold of the two together at the run's bus ring, so a reader of it finds nothing to read
    // rather than one plane's steps under another's name.
    assert!(!ring.exists(), "no fold of both planes publishes at {}", ring.display());
    let blobs = TapeReader::open(&dir).expect("open the tape").blob_store();
    let mut held = Vec::new();
    for plane in [Plane::Catalog, Plane::Custody] {
        let path = intake::ops::plane_ring(&ring, plane);
        let mut follower = Follower::attach(&path, Replica::new_for(Some(plane), Some(blobs.clone())))
            .expect("attach to the plane's ring");
        assert_eq!(follower.plane(), Some(plane), "the ring says which plane it publishes");
        let steps = drain(&mut follower);
        let first_run = count(&steps);
        let (cold, records) = decoded(&dir, plane);
        assert_eq!(first_run, records, "one step for each record of the run the plane reads");
        assert!(first_run >= 3, "a run is at least its beginning, a declared source and its end");
        same_state(&follower, &cold);
        // The follower is told what each record was: the run's fences are facts of its steps.
        assert!(matches!(
            steps.first().map(|step| &step.receipt),
            Some(Receipt::Began { .. })
        ));
        assert!(matches!(
            steps.last().map(|step| &step.receipt),
            Some(Receipt::Stopped { reason }) if reason == "stop_file"
        ));
        // And which input it has seen: its chain through the last step is the chain an offline
        // fold of the plane has there.
        assert_eq!(steps.last().map(|step| step.chain), Some(cold.chain()));
        let after_first = follower.published();
        assert_eq!(after_first, cold.view().cut_u64());
        held.push((plane, path, follower.folded().clone(), after_first, first_run));
    }
    // The custody ring's steps are the custody fold's, which keeps only what custody keeps: a
    // replica of a whole state would reach another state from them, so it is refused.
    let custody_ring = intake::ops::plane_ring(&ring, Plane::Custody);
    assert!(matches!(
        Follower::attach(&custody_ring, Replica::new(Some(blobs.clone()))),
        Err(refused) if refused.kind() == std::io::ErrorKind::InvalidInput
    ));
    // And a custody replica is refused the catalog's ring.
    let catalog_ring = intake::ops::plane_ring(&ring, Plane::Catalog);
    assert!(matches!(
        Follower::attach(&catalog_ring, Replica::new_for(Some(Plane::Custody), Some(blobs.clone()))),
        Err(refused) if refused.kind() == std::io::ErrorKind::InvalidInput
    ));

    // Second run, on the same tape. Each plane's fold reads the first run back from the tape and
    // puts only the second on a new ring. A follower that holds the first run's state continues
    // from the new ring's first step with nothing missing between them.
    run_once(&dir, &ring, &stop_file);
    for (plane, path, state, after_first, first_run) in held {
        let mut follower = Follower::attach(&path, Replica::of(state, Some(blobs.clone()), after_first))
            .expect("attach to the second run's ring");
        assert_eq!(follower.resumes_at(), after_first);
        let steps = drain(&mut follower);
        let (cold, records) = decoded(&dir, plane);
        assert_eq!(first_run + count(&steps), records);
        same_state(&follower, &cold);
        // The chain runs from the tape's first record, across the two runs.
        assert_eq!(steps.last().map(|step| step.chain), Some(cold.chain()), "{plane:?} chain across two runs");

        // A follower with nothing, attached to the second run's ring, is told what it lacks and
        // is not handed a step to apply on top of a state it does not have.
        let mut empty = Follower::attach(&path, Replica::new_for(Some(plane), Some(blobs.clone()))).expect("attach");
        assert!(matches!(
            empty.poll(),
            Ok(Followed::Gap { from: 0, to }) if to == after_first
        ));
        assert!(matches!(
            empty.poll(),
            Err(intake::bus::Stopped::Gapped { from: 0, to }) if to == after_first
        ));
        let _ = fs::remove_file(&path);
    }

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_file(&stop_file);
}

/// A frame capture itself writes and the fold reads without a venue: its latency report.
fn report(payload: Vec<u8>) -> Record {
    Record::Frame {
        stream_id: 0,
        origin: "capture".to_owned(),
        channel: "runtime/latency".to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: 1,
        payload,
    }
}

#[test]
fn a_fold_that_falls_its_window_behind_reads_the_tape_and_publishes_every_step_once_in_order() {
    let dir = scratch("window");
    let ring = scratch("window-ring");
    let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
    // A window of nothing: the tap holds one receipt the fold has not taken, and any after it is
    // read back from the tape.
    let tap = writer.tap(0).expect("tap");
    let bus = Bus {
        ring: ring.clone(),
        bytes: 64 << 20,
    };
    let (fold, ledger) = applier::spawn(
        Arc::clone(&writer),
        tap,
        Some(&bus),
        None,
        7,
        Arc::new(LatencyRegistry::new()),
        StopSignal::new(),
    )
    .expect("spawn");
    writer
        .append_durable(Record::Began {
            run_id: 7,
            monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: [0; 32],
        })
        .expect("began");
    writer
        .append_durable(intake::declarations::readers("capture"))
        .expect("declaration");
    // A read that holds the fold at cut 2 while the sequencer runs on: the receipts it leaves
    // untaken go past the tap's window, so the fold reads them from the tape.
    let (started, running) = std::sync::mpsc::channel();
    let (release, held) = std::sync::mpsc::channel::<()>();
    let holding = ledger
        .ask(Seq(2), move |view| {
            started.send(()).expect("say the fold is held");
            held.recv().expect("the fold's release");
            view.cut_u64()
        })
        .expect("ask");
    running.recv().expect("the fold is held");
    let reports = 20_000u64;
    for _ in 0..reports {
        writer
            .ingest(
                clock::now(),
                report(br#"{"schema":1,"series":[]}"#.to_vec()),
                StorageClass::Permanent,
            )
            .expect("ingest");
    }
    release.send(()).expect("release the fold");
    assert_eq!(holding.wait(), Ok(2));
    // The fold reaches the tape's head through the tape and the tap together.
    assert_eq!(ledger.now(|view| view.cut_u64()), Ok(reports + 2));
    let last = writer.close("sealed").expect("close");
    fold.join().expect("the fold's thread");

    // Every record was published once and in order, and the chain through the last is the
    // chain a decoding fold of the tape has there.
    let mut follower =
        Follower::attach(&ring, Replica::new(Some(writer.blob_store()))).expect("attach");
    let steps = drain(&mut follower);
    let (cold, records) = decoded_whole(&dir);
    assert_eq!(records, last.0 + 1);
    assert_eq!(count(&steps), records);
    assert!(steps
        .windows(2)
        .all(|pair| pair[1].outcome.cut == pair[0].outcome.cut + 1));
    assert_eq!(steps.last().map(|step| step.chain), Some(cold.chain()));
    assert_eq!(follower.view().cut_u64(), cold.view().cut_u64());

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_file(&ring);
}

/// A frame the declarations place on the market alone (Coinbase's market socket): its socket
/// reads it, and the fold passes it unread.
fn market(payload: Vec<u8>) -> Record {
    Record::Frame {
        stream_id: 1,
        origin: "coinbase".to_owned(),
        channel: "ws/market".to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: 1,
        payload,
    }
}

/// A fold that has fallen its window behind reads the tape, and most of a tape is the market's
/// alone. It passes those receipts as fast as the tape gives them: it waits only for a receipt
/// the archive has yet to write. A fold that waited after every turn of market frames read the
/// tape at one turn (the decoders' width in receipts) a millisecond, slower than its sequencer
/// records, and never came level again (probe-2, 15 Dec: the fold 1,812 s behind on 170508Z).
#[test]
fn a_fold_behind_passes_a_tape_of_market_frames_without_waiting_between_turns() {
    let dir = scratch("market-window");
    let ring = scratch("market-window-ring");
    let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
    let tap = writer.tap(0).expect("tap");
    let bus = Bus {
        ring: ring.clone(),
        bytes: 64 << 20,
    };
    let (fold, ledger) = applier::spawn(
        Arc::clone(&writer),
        tap,
        Some(&bus),
        None,
        7,
        Arc::new(LatencyRegistry::new()),
        StopSignal::new(),
    )
    .expect("spawn");
    writer
        .append_durable(Record::Began {
            run_id: 7,
            monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: [0; 32],
        })
        .expect("began");
    for origin in ["capture", "coinbase"] {
        writer.append_durable(intake::declarations::readers(origin)).expect("declaration");
    }
    // Hold the fold at cut 3 while the sequencer records market frames past the tap's window.
    let (started, running) = std::sync::mpsc::channel();
    let (release, held) = std::sync::mpsc::channel::<()>();
    let holding = ledger
        .ask(Seq(3), move |view| {
            started.send(()).expect("say the fold is held");
            held.recv().expect("the fold's release");
            view.cut_u64()
        })
        .expect("ask");
    running.recv().expect("the fold is held");
    // One turn reads at most the decoders' width in receipts. At a millisecond's wait a turn,
    // these frames take the fold twenty seconds and more.
    let width = u64::try_from(std::thread::available_parallelism().expect("the decoders' width").get())
        .expect("a width");
    let frames = 20_000 * width;
    for _ in 0..frames {
        writer
            .ingest(clock::now(), market(br#"{"channel":"l2_data"}"#.to_vec()), StorageClass::Permanent)
            .expect("ingest");
    }
    // The fold reads one more receipt of its own after them.
    writer
        .ingest(clock::now(), report(br#"{"schema":1,"series":[]}"#.to_vec()), StorageClass::Permanent)
        .expect("ingest");
    let released = std::time::Instant::now();
    release.send(()).expect("release the fold");
    assert_eq!(holding.wait(), Ok(3));
    ledger.now(|view| view.cut_u64()).expect("the fold reaches the tape's head");
    let took = released.elapsed();
    assert!(
        took < std::time::Duration::from_secs(10),
        "the fold took {took:?} to pass {frames} market frames: it waits between turns"
    );
    let last = writer.close("sealed").expect("close");
    fold.join().expect("the fold's thread");

    // What it published is what a fold of the tape by the split's rule holds: a step for each
    // receipt it reads and none for a market frame, and the same chain through the last.
    let mut follower =
        Follower::attach(&ring, Replica::new(Some(writer.blob_store()))).expect("attach");
    let steps = drain(&mut follower);
    let (cold, records) = decoded_whole(&dir);
    // The run's `Began`, the two declarations, the frames, the report and the `Stopped`.
    assert_eq!(last.0 + 1, frames + 5);
    assert_eq!(count(&steps), records);
    assert_eq!(steps.last().map(|step| step.chain), Some(cold.chain()));

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_file(&ring);
}

#[test]
fn a_read_of_the_one_state_runs_when_the_fold_has_reached_its_cut_and_not_before() {
    let dir = scratch("ledger");
    let ring = scratch("ledger-ring");
    let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
    let tap = writer.tap(usize::MAX).expect("tap");
    let measured = Arc::new(LatencyRegistry::new());
    let bus = Bus {
        ring: ring.clone(),
        bytes: 16 << 20,
    };
    let (fold, ledger) = applier::spawn(
        Arc::clone(&writer),
        tap,
        Some(&bus),
        None,
        7,
        Arc::clone(&measured),
        StopSignal::new(),
    )
    .expect("spawn");
    writer
        .append_durable(Record::Began {
            run_id: 7,
            monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: [0; 32],
        })
        .expect("began");
    // The run declares how its own records are read before it writes one, as capture does.
    writer
        .append_durable(intake::declarations::readers("capture"))
        .expect("declaration");

    // Everything sequenced so far is two records: a read of now sees exactly them.
    assert_eq!(ledger.now(|view| view.cut_u64()), Ok(2));

    // A read at a cut the fold has not reached is held. The read of now asked after it is
    // answered at cut 2 while it waits, which it could not be had the first been run on asking.
    let later = ledger.ask(Seq(4), |view| view.cut_u64()).expect("ask");
    let beyond = ledger.ask(Seq(1_000), |view| view.cut_u64()).expect("ask");
    assert_eq!(ledger.now(|view| view.cut_u64()), Ok(2));
    // Two of capture's own latency reports, the second with one series of one sample, in the
    // bytes capture's registry writes.
    let reported = Arc::new(LatencyRegistry::new());
    assert!(reported.drain_report_json().is_none());
    writer
        .ingest(
            clock::now(),
            report(br#"{"schema":1,"series":[]}"#.to_vec()),
            StorageClass::Permanent,
        )
        .expect("ingest");
    reported.record_ns("kalshi", "stamp_to_sequence", 1_234);
    // And one connection it holds: a loopback pair that has exchanged bytes, watched the way
    // capture watches a feed's socket.
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind");
    let mut near = std::net::TcpStream::connect(listener.local_addr().expect("addr")).expect("connect");
    let (mut far, _) = listener.accept().expect("accept");
    for _ in 0..4 {
        use std::io::{Read, Write};
        let mut byte = [0u8; 1];
        near.write_all(b"x").expect("send");
        far.read_exact(&mut byte).expect("receive");
        far.write_all(b"y").expect("reply");
        near.read_exact(&mut byte).expect("receive the reply");
    }
    let watch = reported.watch(
        "kalshi",
        "loopback.test",
        Some(9),
        false,
        wire::tls::ShutdownHandle::of(&near).expect("a handle"),
    );
    writer
        .ingest(
            clock::now(),
            report(reported.drain_report_json().expect("a report")),
            StorageClass::Permanent,
        )
        .expect("ingest");
    // A connection no longer watched is in no later report.
    drop(watch);
    assert!(reported.drain_report_json().is_none());
    // It runs once the receipts before its cut are folded, and it saw them.
    assert_eq!(later.wait(), Ok(4));
    assert_eq!(ledger.at(Seq(4), |view| view.cut_u64()), Ok(4));

    // The tape closes at its fifth record. A read at a cut the tape never reached is told the
    // fold ended, whether it was asked before the close or after; it is not run on a state
    // short of what it asked for.
    assert_eq!(writer.close("sealed").expect("close"), Seq(4));
    fold.join().expect("the fold's thread");
    assert_eq!(beyond.wait(), Err(Ended));
    assert_eq!(ledger.at(Seq(1_000), |view| view.cut_u64()), Err(Ended));
    assert_eq!(ledger.now(|view| view.cut_u64()), Err(Ended));

    // What a follower of that run was handed, with nothing decoded on its side: what each
    // record was, and the report's rows as values.
    let mut follower =
        Follower::attach(&ring, Replica::new(Some(writer.blob_store()))).expect("attach");
    let steps = drain(&mut follower);
    let frame = Receipt::Frame {
        stream_id: 0,
        origin: "capture".to_owned(),
        channel: "runtime/latency".to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: 1,
    };
    let receipts: Vec<&Receipt> = steps.iter().map(|step| &step.receipt).collect();
    assert_eq!(
        receipts,
        [
            &Receipt::Began {
                run_id: 7,
                monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            },
            &Receipt::Frame {
                stream_id: 0,
                origin: "capture".to_owned(),
                channel: codec::DECLARATIONS.to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
            },
            &frame,
            &frame,
            &Receipt::Stopped {
                reason: "sealed".to_owned(),
            },
        ]
    );
    let rows: Vec<&[LatencyRow]> = steps
        .iter()
        .map(|step| step.outcome.latency.as_slice())
        .collect();
    let one = LatencyRow {
        origin: "kalshi".to_owned(),
        path: "stamp_to_sequence".to_owned(),
        count: 1,
        p50_ns: 1_234,
        p99_ns: 1_234,
        p999_ns: 1_234,
        max_ns: 1_234,
    };
    assert_eq!(
        rows,
        [&[][..], &[][..], &[][..], std::slice::from_ref(&one), &[][..]]
    );
    // The watched connection's round trip reached the follower as a value, with the names it
    // was watched under. (On a host whose kernel states none, the report has no route row.)
    let routes: Vec<&Route> = steps.iter().flat_map(|step| &step.outcome.routes).collect();
    if cfg!(target_os = "linux") {
        let [Route::TcpRoundTrip {
            origin,
            endpoint,
            stream_id,
            kernel_stamps: false,
            sampled_ns,
            smoothed_ns,
            ..
        }] = routes.as_slice()
        else {
            panic!("one watched connection is one route row, found {}", routes.len());
        };
        assert_eq!((origin.as_str(), endpoint.as_str(), *stream_id), ("kalshi", "loopback.test", Some(9)));
        assert!(*sampled_ns > 0 && *smoothed_ns > 0);
    } else {
        assert!(routes.is_empty());
    }

    // The fold measured, on each of the five live receipts, how long after its stamp the state
    // held it: that series is in the registry capture reports from.
    let lag = measured
        .series("capture", STAMP_TO_VIEW)
        .take_summary()
        .expect("the fold measured its receipts");
    assert_eq!(lag.count, 5);
    assert!(lag.max_ns > 0 && lag.p50_ns <= lag.p999_ns && lag.p999_ns <= lag.max_ns);
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_file(&ring);
}
