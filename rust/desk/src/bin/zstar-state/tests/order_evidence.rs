//! Recorded declarations, price ladder and settlements. The depth path is
//! a counterfactual intervention on each declared ticker, never an own fill.
use super::*;
use desk::outcome::forecast::{
    reader::{Reader, Replay},
    Basis, Publication,
};
use std::io::Read;

type Test<T> = Result<T, Box<dyn std::error::Error>>;

fn with_orders(root: &Path) -> Test<(u64, u64)> {
    let source = root.join("published");
    let offset = recording(&source, true)?;
    let mut input = TapeReader::open(&source)?;
    let tape = root.join("tape");
    let writer = TapeWriter::open(&tape, TapeConfig::unbounded())?;
    let book: Value = serde_json::from_slice(include_bytes!(
        "../../../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    ))?;
    let change: Value = serde_json::from_slice(include_bytes!(
        "../../../../../../rows/evidence/fixtures/kalshi/orderbook_delta.json"
    ))?;
    let mut through = 0;
    let mut end = 0;
    while let Some(receipt) = input.read_next()? {
        if matches!(receipt.record, Record::Stopped { .. }) {
            break;
        }
        let seq = receipt.seq.0;
        writer.append_batch_stamped(vec![(
            receipt.stamp,
            receipt.record.clone(),
            StorageClass::Permanent,
        )])?;
        if seq == offset || seq == offset + 2 {
            let Record::Frame { payload, .. } = receipt.record else {
                return Err("expected a declaration".into());
            };
            let declaration: Value = serde_json::from_slice(&payload)?;
            // First span a complete horizon, then reset the epoch while
            // the next trials are still open. Only the first set can score.
            for (frame, sequence, delay) in [
                (&book, 1, 1),
                (&change, 2, 1_000_000_002),
                (&book, 3, 1_000_000_003),
            ] {
                let mut message = frame["payload"].clone();
                message["msg"]["market_ticker"] = declaration["markets"][0]["ticker"].clone();
                message["msg"]
                    .as_object_mut()
                    .ok_or("book")?
                    .remove("market_id");
                message["seq"] = Value::from(sequence);
                writer.append_batch_stamped(vec![(
                    Stamp {
                        wall_ns: receipt.stamp.wall_ns + delay,
                        monotonic_ns: receipt.stamp.monotonic_ns + delay,
                    },
                    Record::Frame {
                        stream_id: seq + 10,
                        origin: "kalshi".into(),
                        channel: "ws/v2".into(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 1,
                        payload: serde_json::to_vec(&message)?,
                    },
                    StorageClass::Rolling,
                )])?;
            }
        }
        if seq == offset + 1 {
            through = writer.next_seq().0 - 1;
        }
        end = writer.next_seq().0 - 1;
    }
    writer.close("complete")?;
    stored(&tape)?;
    Ok((through, end))
}

fn publications(bytes: &[u8]) -> Test<Vec<Publication>> {
    let mut input = bytes;
    let mut result = Vec::new();
    while !input.is_empty() {
        let mut word = [0; 8];
        input.read_exact(&mut word)?;
        let (frame, rest) = input
            .split_at_checked(usize::try_from(u64::from_le_bytes(word))?)
            .ok_or("short forecast")?;
        input = rest;
        let value: Value = serde_json::from_slice(frame)?;
        if value["kind"]
            .as_str()
            .is_some_and(|k| k.split('.').next() == Some("whole_paid"))
        {
            result.push(serde_json::from_slice(frame)?);
        }
    }
    Ok(result)
}

/// Consume the actual mixed scalar and joint spool through the reader
/// used by decide. The comparison is against each exclusive decision
/// frontier, including those with an outcome and no new question.
fn consume(tape: &Path, spool: PathBuf, rows: &[Publication]) -> Test<()> {
    let mut reader = Reader::open(tape, spool, None)?;
    let mut replay = Replay::open(tape)?;
    let first = rows.first().ok_or("no issues")?.evidence();
    assert!(reader.poll(first)?.citation.is_none());
    let mut counts = [0u64; 4];
    for (i, row) in rows.iter().enumerate() {
        let k = match row {
            Publication::Issue(_) => 0,
            Publication::Outcome { .. } => 1,
            Publication::Censored { .. } => 2,
            Publication::Retract { .. } => 3,
        };
        counts[k] += 1;
        if rows
            .get(i + 1)
            .is_some_and(|next| next.evidence() == row.evidence())
        {
            continue;
        }
        let cut = row.evidence() + 1;
        let cited = reader.poll(cut)?.citation.ok_or("no decision citation")?;
        let history = serde_json::to_value(cited)?;
        for (field, n) in ["questions", "outcomes", "censored", "withdrawals"]
            .into_iter()
            .zip(counts)
        {
            assert_eq!(history[field], n, "{field} count at {cut}");
        }
        let record = serde_json::json!({"zstar":{"history":history}});
        assert!(replay.restore(&record, cut - 1).is_err());
        assert!(
            replay
                .restore(&record, cut)?
                .ok_or("missing restored history")?
                .citation
                == Some(cited)
        );
    }
    Ok(())
}

#[test]
fn joined_order_forecasts_equal_offline_through_repair() -> Test<()> {
    let root =
        std::env::temp_dir().join(format!("order-reads-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let (through, end) = with_orders(&root)?;
    let tape = root.join("tape");
    let mut fit = options(&root, &reader, "train", 0);
    fit.end = Some(through);
    fit.through = Some(through);
    fit.reads = None;
    replay::run(fit)?;
    let mut serve = options(&root, &reader, "serve", 0);
    serve.end = Some(end);
    replay::run(serve)?;
    let baseline = publications(&fs::read(root.join("serve.reads"))?)?;
    assert!(
        baseline.iter().any(|r| matches!(r, Publication::Issue(_))),
        "no prospective joint order reads"
    );
    assert!(
        baseline
            .iter()
            .any(|r| matches!(r, Publication::Outcome { .. })),
        "no paired execution and payment evidence"
    );
    assert!(
        baseline
            .iter()
            .any(|r| matches!(r, Publication::Censored { .. })),
        "book reset must censor pending observations"
    );
    consume(&tape, root.join("serve.reads"), &baseline)?;
    let capacity = ring_holding(&tape)?;
    fs::remove_dir_all(tape.join(intake::ops::DIR))?;
    split_stores(&tape, end, end)?;
    let timely = root.join("timely.ring");
    let late = root.join("late.ring");
    let mut raw = TapeReader::open(&tape)?;
    let mut live = intake::bus::join::Publishers::new(raw.blob_store());
    let mut repaired = intake::bus::join::Publishers::new(raw.blob_store());
    live.ring(&timely, capacity, 1, 0)?;
    while let Some(env) = raw.read_next()? {
        if env.seq.0 == end {
            repaired.ring(&late, capacity, 1, end)?;
        }
        live.take(&env)?;
        repaired.take(&env)?;
    }
    for (ring, name) in [(timely, "timely"), (late, "repaired")] {
        follow::run(follow::FollowOptions {
            ring,
            tape: tape.clone(),
            reader: reader.clone(),
            checkpoint: root.join("world.pack"),
            reads: root.join(format!("{name}.reads")),
            report: root.join(format!("{name}.json")),
            device: "flex".into(),
            prior: None,
            until: Some(end),
            horizons: vec![1_000_000_000],
        })?;
    }
    let arrived = fs::read(root.join("timely.reads"))?;
    assert!(
        arrived == fs::read(root.join("repaired.reads"))?,
        "repair changed a forecast"
    );
    let live = publications(&arrived)?;
    for name in ["timely.reads", "repaired.reads"] {
        consume(&tape, root.join(name), &live)?;
    }
    assert_eq!(baseline.len(), live.len());
    for (mut a, b) in baseline.into_iter().zip(live) {
        if let (Publication::Issue(full), Publication::Issue(split)) = (&mut a, &b) {
            assert!(split.evidence > through);
            assert_eq!(split.model.trained_through, through);
            assert_eq!(split.cells.len(), 4);
            assert!(split.orders.iter().all(|o| o.basis != Basis::Venue));
            split.read(exact::num::Q::one())?;
            assert_ne!(split.chain, [0; 32]);
            // An archive step and the pair of exact heads plus market
            // evidence have different commitments to the same observations.
            full.chain = split.chain;
        }
        assert!(
            serde_json::to_vec(&a)? == serde_json::to_vec(&b)?,
            "reader disagreement at {}",
            b.evidence()
        );
    }
    fs::remove_dir_all(root)?;
    Ok(())
}
