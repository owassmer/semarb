//! Local submission through the real boundary without an authorization, a venue or a key.
//! Times connect → explicit refusal; no WAL, network or execution is part of this sample.
use capture::{governor::RateGovernor, orders::serve_order_boundary, StopSignal};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};
use tape::record::Record;
use tape::store::{TapeConfig, TapeWriter};
use tape::submission::{Submissions, Submitter};
use wire::credentials::Credentials;
use wire::tls::TrustStore;

fn boundary(test: impl FnOnce(&Submitter, &TapeWriter, &StopSignal)) {
    let run_id = tape::clock::now().wall_ns;
    let dir = std::env::temp_dir().join(format!("order-ipc-{}-{run_id}", std::process::id()));
    let writer = Arc::new(TapeWriter::open(&dir, TapeConfig::unbounded()).expect("writer"));
    writer
        .append_durable(Record::Began {
            run_id,
            monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: [0; 32],
        })
        .expect("begin");
    intake::fixture::declare(&writer, &["kalshi"]);
    let server = Submissions::bind(&dir).expect("bind");
    let stop = StopSignal::new();
    let signal = stop.clone();
    let tape = Arc::clone(&writer);
    let worker = thread::spawn(move || {
        serve_order_boundary(
            server,
            tape,
            Arc::new(Credentials::new()),
            Arc::new(TrustStore::webpki_mozilla()),
            BTreeMap::new(),
            None,
            Arc::new(RateGovernor::new()),
            signal,
            run_id,
        )
    });
    let client = Submitter::new(&dir);
    refuse(&client);
    test(&client, &writer, &stop);
    stop.trigger("test_stop");
    worker.join().expect("worker");
    writer.close("test").expect("close");
    std::fs::remove_dir_all(dir).expect("cleanup");
}

fn refuse(client: &Submitter) {
    let err = client.send(b"{}").expect_err("missing order identity");
    assert_eq!(
        err.to_string(),
        "submission refused: missing_client_order_id"
    );
}

#[test]
fn idle_submission_roundtrip() {
    boundary(|client, _, _| {
        let mut samples = Vec::new();
        for i in 0..2048 {
            thread::sleep(Duration::from_micros(1 + (i * 137) % 1000));
            let start = Instant::now();
            refuse(client);
            samples.push(start.elapsed().as_nanos());
        }
        samples.sort_unstable();
        println!(
            "local refusal roundtrip ns n={} p50={} p99={} p99.9={} max={}",
            samples.len(),
            samples[1023],
            samples[2027],
            samples[2045],
            samples[2047]
        );
    });
}

#[test]
fn complete_prefix_before_admission_without_waiting_for_a_future_flush() {
    use tape::record::Direction;
    use tape::retention::StorageClass;

    boundary(|client, writer, stop| {
        let doc: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
        ))
        .expect("archived book");
        let book = Record::Frame {
            stream_id: 1,
            origin: "kalshi".into(),
            channel: "ws/v2".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: serde_json::to_vec(&doc["payload"]).expect("snapshot"),
        };
        let marker = Record::Frame {
            stream_id: 0,
            origin: "capture".into(),
            channel: "runtime/latency".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: br#"{"schema":1,"series":[]}"#.to_vec(),
        };
        writer
            .append_batch_stamped(vec![
                (tape::clock::now(), book, StorageClass::Rolling),
                (tape::clock::now(), marker, StorageClass::Permanent),
            ])
            .expect("mixed batch");
        refuse(client);
        assert!(!stop.is_stopped());

        let invalid = Record::Frame {
            stream_id: 1,
            origin: "kalshi".into(),
            channel: "ws/v2".into(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: b"{".to_vec(),
        };
        writer
            .append_batch_stamped(vec![(tape::clock::now(), invalid, StorageClass::Rolling)])
            .expect("rolling tail");
        // The prior implementation could see EOF and process the request anyway.
        let err = client.send(b"{}").expect_err("must not process");
        assert_ne!(
            err.to_string(),
            "submission refused: missing_client_order_id"
        );
        assert_eq!(
            stop.reason().as_deref(),
            Some("order_boundary_replay_failed")
        );
    });
}

#[test]
fn incomplete_local_frames_neither_block_nor_exchange_bytes() {
    use std::io::{Read, Write};
    use std::os::unix::net::UnixStream;
    boundary(|client, writer, stop| {
        let path = writer.dir().join(tape::submission::SOCKET_NAME);
        let mut header = UnixStream::connect(&path).expect("header client");
        header.write_all(&[2, 0]).expect("partial length");
        let mut body = UnixStream::connect(&path).expect("body client");
        body.write_all(&[4, 0, 0, 0, b'n'])
            .expect("partial payload");
        let mut bad = UnixStream::connect(&path).expect("oversized client");
        bad.write_all(&u32::MAX.to_le_bytes()).expect("oversized");
        drop(bad);
        let mut truncated = UnixStream::connect(&path).expect("truncated client");
        truncated.write_all(&[1]).expect("length byte");
        drop(truncated);
        // Neither earlier client will complete until this third reply is received.
        refuse(client);
        body.write_all(b"ope").expect("body suffix");
        header
            .write_all(&[0, 0, b'{', b'}'])
            .expect("header suffix");
        for (mut peer, expected) in [(header, "missing_client_order_id"), (body, "invalid_json")] {
            peer.set_read_timeout(Some(Duration::from_secs(2)))
                .expect("timeout");
            let mut prefix = [0; 5];
            peer.read_exact(&mut prefix).expect("header");
            assert_eq!(prefix[0], 0);
            let size = u32::from_le_bytes(prefix[1..].try_into().expect("len"));
            assert_eq!(usize::try_from(size).expect("length"), expected.len());
            let mut reply = vec![0; expected.len()];
            peer.read_exact(&mut reply).expect("payload");
            assert_eq!(reply, expected.as_bytes());
        }
        assert!(!stop.is_stopped());
        let _stalled = UnixStream::connect(&path).expect("quiet client");
        refuse(client);
        stop.trigger("test_stop");
    });
}

#[test]
fn idle_replay_fault_stops_without_another_submission() {
    boundary(|_, writer, stop| {
        writer
            .append_durable(Record::Frame {
                stream_id: 0,
                origin: "capture".into(),
                channel: intake::transport::CHANNEL.into(),
                account: "test-account".into(),
                direction: tape::record::Direction::In,
                kind: 1,
                payload: b"{}".to_vec(),
            })
            .expect("append malformed receipt");
        let end = Instant::now() + Duration::from_secs(2);
        while !stop.is_stopped() && Instant::now() < end {
            thread::sleep(Duration::from_millis(1));
        }
        assert_eq!(
            stop.reason().as_deref(),
            Some("order_boundary_replay_failed")
        );
    });
}
