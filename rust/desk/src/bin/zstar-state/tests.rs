use super::{replay, Options};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::{Path, PathBuf},
};
use tape::{
    clock::Stamp,
    record::{Direction, Record},
    retention::StorageClass,
    store::{TapeConfig, TapeWriter},
};

// Consecutive publisher listings, each with the subsequent independent notice.
// No synthesized payout, market price, price path or synthetic clock ordering.
fn recording(path: &Path) -> Result<(), Box<dyn std::error::Error>> {
    let w = TapeWriter::open(path, TapeConfig::unbounded())?;
    intake::fixture::declare(&w, &["kalshi"]);
    let rows: Vec<Value> = serde_json::from_str(include_str!("../zstar/btc_pair.json"))?;
    for row in rows {
        let receipt = &row["receipt"];
        let wall_ns = receipt["recorded"].as_u64().unwrap();
        let payload = row["body"].as_str().unwrap().as_bytes().to_vec();
        assert_eq!(
            format!("{:x}", Sha256::digest(&payload)),
            receipt["sha256"].as_str().unwrap()
        );
        w.append_batch_stamped(vec![(
            Stamp {
                wall_ns,
                monotonic_ns: wall_ns,
            },
            Record::Frame {
                stream_id: 1,
                origin: "kalshi".into(),
                channel: "rest/markets".into(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload,
            },
            StorageClass::Rolling,
        )])?;
    }
    w.close("completed")?;
    Ok(())
}
fn options(root: &Path, reader: &Path, run: &str) -> Options {
    Options {
        architecture: latent::world::Architecture::default(),
        horizons: vec![1_000_000_000],
        tape: root.join("tape"),
        reader: reader.into(),
        checkpoint: root.join("world.pack"),
        report: root.join(format!("{run}.json")),
        reads: Some(root.join(format!("{run}.reads"))),
        device: "flex".into(),
        through: (run == "train").then_some(1),
        end: 3,
        batch: 2,
        rate: 0.00001,
        resume: None,
    }
}
#[test]
fn chronology_and_launcher() {
    let args = |through: &str, end: &str| {
        Options::parse(
            [
                "train",
                "--tape",
                "p",
                "--reader",
                "r",
                "--report",
                "x",
                "--checkpoint",
                "s",
                "--train-through",
                through,
                "--score-through",
                end,
            ]
            .map(String::from)
            .into_iter(),
        )
    };
    assert!(args("2", "2").is_err());
    assert!(args("2", "1").is_err());
    assert!(args("2", "3").is_ok());
}
#[test]
#[ignore = "needs the original GLiNER checkpoint and several GiB to train it"]
fn train_reader_and_replay_held_out_notice() -> Result<(), Box<dyn std::error::Error>> {
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let root = std::env::temp_dir().join(format!("state-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    recording(&root.join("tape"))?;
    let train = options(&root, &reader, "train");
    replay::run(train)?;
    let report: Value = serde_json::from_slice(&fs::read(root.join("train.json"))?)?;
    assert_eq!(report["reader_steps"], 1);
    assert_eq!(report["training_examples"], 1);
    assert_eq!(report["decode_errors"], 0);
    assert_eq!(report["test"]["kalshi:listing_fix:0"]["observed"], 1);
    let original = fs::read(root.join("train.reads"))?;
    assert!(!original.is_empty());
    let read: Value = serde_json::from_slice(&original[8..])?;
    assert_eq!(read["trained_through"], 1);
    assert_eq!(read["evidence"], 2);
    assert!(!read["lineage"].as_array().unwrap().is_empty());
    replay::run(options(&root, &reader, "serve"))?;
    assert_eq!(original, fs::read(root.join("serve.reads"))?);
    let wrong = options(&root, &reader, "corrupt");
    fs::OpenOptions::new()
        .write(true)
        .open(&wrong.checkpoint)?
        .set_len(30)?;
    assert!(replay::run(wrong).is_err());
    fs::remove_dir_all(root)?;
    Ok(())
}
