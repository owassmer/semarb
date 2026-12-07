use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use tape::blob::{self, BlobCustody, BlobStore, BLOB_CUSTODY};
use tape::directory;
use tape::receipt::{self, Settings};
use tape::record::{Digest, Frame, Identity, Run, Stamp, What, Why};

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock after epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "semarb-tape-{tag}-{}-{nanos}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn test_run() -> Run {
    Run {
        process: u64::from(std::process::id()),
        monotonic_clock: "test-monotonic".to_owned(),
        identity: Identity::AtReceipt {
            host: "test-host".to_owned(),
            boot: "test-boot".to_owned(),
            binary: Digest::of(b"test-binary"),
        },
    }
}

fn test_settings(feeds: usize) -> Settings {
    Settings {
        level: 1,
        segment_bytes: 1 << 20,
        mark_every: Duration::from_millis(50),
        hold_bytes: 1 << 20,
        feeds,
    }
}

#[test]
fn blob_store_round_trip_and_collision_and_corruption_controls() {
    let dir = temp_dir("blob-controls");
    let store = BlobStore::open(&dir).expect("open blob store");
    let payload = b"Rule 5.3(n)(vii): governing text bytes";
    let digest = store.put(payload).expect("put payload");
    // Re-putting identical bytes succeeds idempotently.
    assert_eq!(store.put(payload).expect("idempotent put"), digest);
    assert_eq!(
        store.get(digest).expect("get payload").as_deref(),
        Some(&payload[..])
    );
    assert_eq!(store.get(Digest::of(b"absent")).expect("get absent"), None);

    // Control: overwrite stored file with distinct bytes -> put detects DigestCollision, get detects Corrupt.
    let path = dir.join(format!("{digest}.blob"));
    fs::write(&path, b"tampered bytes").expect("tamper blob");
    match store.put(payload) {
        Err(blob::Error::DigestCollision { digest: d }) => assert_eq!(d, digest),
        other => panic!("expected DigestCollision, got {other:?}"),
    }
    match store.get(digest) {
        Err(blob::Error::Corrupt { expected, actual }) => {
            assert_eq!(expected, digest);
            assert_eq!(actual, Digest::of(b"tampered bytes"));
        }
        other => panic!("expected Corrupt, got {other:?}"),
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn blob_cut_custody_separates_bindings_with_identical_bytes() {
    let tape_dir = temp_dir("blob-custody");
    let blob_dir = tape_dir.join("blobs");
    let store = BlobStore::open(&blob_dir).expect("open blob dir");
    let clock = Arc::new(|| Stamp {
        wall_ns: 1_000,
        monotonic_ns: 100,
    });
    let (tape, mut feeds) =
        receipt::open(&tape_dir, &test_settings(1), test_run(), clock).expect("open tape");
    let receipt = tape.receipt();
    let feed = feeds.pop().expect("one feed");

    let shared_bytes = b"identical governing appendix text";
    let (d1, s1) = store
        .admit_to_receipt(
            &receipt,
            "kalshi_rules",
            "RULEBOOK_A",
            "2026-07-07",
            shared_bytes,
            None,
            Stamp {
                wall_ns: 1_100,
                monotonic_ns: 200,
            },
        )
        .expect("admit binding 1");
    let (d2, s2) = store
        .admit_to_receipt(
            &receipt,
            "pmus_rules",
            "RULEBOOK_B",
            "2026-07-22",
            shared_bytes,
            Some(Digest::of(b"pdf-extraction-v1")),
            Stamp {
                wall_ns: 1_200,
                monotonic_ns: 300,
            },
        )
        .expect("admit binding 2");

    assert_eq!(d1, d2);
    assert_ne!(s1, s2);
    tape.close().expect("close tape");

    let records: Vec<_> = feed.collect();
    let custodies: Vec<BlobCustody> = records
        .iter()
        .filter_map(|rec| match &rec.what {
            What::Stated { channel, bytes, .. } if channel == BLOB_CUSTODY => {
                Some(BlobCustody::decode(bytes).expect("decode custody"))
            }
            What::Began(_)
            | What::Stopped { .. }
            | What::Opened(_)
            | What::Received { .. }
            | What::Sent { .. }
            | What::Ended { .. }
            | What::Stated { .. } => None,
        })
        .collect();
    assert_eq!(custodies.len(), 2);
    assert_eq!(custodies[0].source_registry, "kalshi_rules");
    assert_eq!(custodies[0].payload_digest, d1);
    assert_eq!(custodies[0].extraction_ref, None);
    assert_eq!(custodies[1].source_registry, "pmus_rules");
    assert_eq!(custodies[1].payload_digest, d2);
    assert_eq!(
        custodies[1].extraction_ref,
        Some(Digest::of(b"pdf-extraction-v1"))
    );

    // Ensure blobs/ subdirectory did not disturb directory::Reader.
    let mut reader = directory::Reader::open(&tape_dir);
    let mut disk_count = 0usize;
    loop {
        match reader.next_item().expect("read disk") {
            directory::Next::Record(_) => disk_count += 1,
            directory::Next::Marked { .. } => {}
            directory::Next::End(_) => break,
        }
    }
    assert_eq!(disk_count, records.len());
    let _ = fs::remove_dir_all(&tape_dir);
}

#[test]
fn imported_writer_handover_through_receipt_feeds_live_and_disk_identically() {
    let tape_dir = temp_dir("imported-handover");
    let clock = Arc::new(|| Stamp {
        wall_ns: 2_000,
        monotonic_ns: 200,
    });
    let (tape, mut feeds) =
        receipt::open(&tape_dir, &test_settings(1), test_run(), clock).expect("open tape");
    let receipt = tape.receipt();
    let feed = feeds.pop().expect("one feed");

    let imported = receipt
        .begin_imported(
            99_001,
            "imported-monotonic",
            "record_tape 1",
            Stamp {
                wall_ns: 2_010,
                monotonic_ns: 210,
            },
        )
        .expect("begin imported");
    let stream = imported
        .open_unstated(
            "kalshi",
            "ws/v2:trade",
            Stamp {
                wall_ns: 2_020,
                monotonic_ns: 220,
            },
        )
        .expect("open unstated");
    stream
        .received(
            Frame {
                kind: 1,
                bytes: b"{\"type\":\"trade\"}".to_vec(),
            },
            Stamp {
                wall_ns: 2_030,
                monotonic_ns: 230,
            },
        )
        .expect("received");
    imported
        .state(
            "jsonl/available",
            Vec::new(),
            Stamp {
                wall_ns: 2_040,
                monotonic_ns: 240,
            },
        )
        .expect("state available");
    stream
        .end(
            Why::Origin,
            Stamp {
                wall_ns: 2_050,
                monotonic_ns: 250,
            },
        )
        .expect("end stream");
    imported
        .stop(Stamp {
            wall_ns: 2_060,
            monotonic_ns: 260,
        })
        .expect("stop imported");
    tape.close().expect("close tape");

    let live: Vec<_> = feed.collect();
    let mut reader = directory::Reader::open(&tape_dir);
    let mut on_disk = Vec::new();
    loop {
        match reader.next_item().expect("read next") {
            directory::Next::Record(rec) => on_disk.push(rec),
            directory::Next::Marked { .. } => {}
            directory::Next::End(_) => break,
        }
    }
    assert_eq!(live.len(), on_disk.len());
    for (a, b) in live.iter().zip(on_disk.iter()) {
        assert_eq!(a.as_ref(), b);
    }
    // Native began, imported began, opened, received, stated, ended, imported stopped, native stopped = 8 records.
    assert_eq!(on_disk.len(), 8);
    let _ = fs::remove_dir_all(&tape_dir);
}
