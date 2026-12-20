//! Recorded declarations, price ladder and settlements. The depth path is
//! a counterfactual intervention on each declared ticker, never an own fill.
use super::*;
use desk::outcome::forecast::{
    reader::{Reader, Replay},
    Basis, Publication,
};
use std::io::Read;

type Test<T> = Result<T, Box<dyn std::error::Error>>;

pub(crate) fn with_orders(root: &Path) -> Test<(u64, u64)> {
    order_path(root, None)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Conflict {
    Training,
    HeldOut,
}

fn order_path(root: &Path, dispute: Option<Conflict>) -> Test<(u64, u64)> {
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
            let Record::Frame { payload, .. } = &receipt.record else {
                return Err("expected a declaration".into());
            };
            let declaration: Value = serde_json::from_slice(payload)?;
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
        if (dispute == Some(Conflict::HeldOut) && seq == offset + 3)
            || (dispute == Some(Conflict::Training) && seq == offset + 1)
        {
            let Record::Frame {
                origin,
                channel,
                payload,
                ..
            } = &receipt.record
            else {
                return Err("expected a market determination".into());
            };
            let mut disputed: Value = serde_json::from_slice(payload)?;
            assert_eq!(disputed["market"]["result"], "yes");
            disputed["market"]["result"] = Value::from("no");
            disputed["market"]["settlement_value_dollars"] = Value::from("0.0000");
            for (delay, bytes) in [
                (1, payload.clone()),
                (2, serde_json::to_vec(&disputed)?),
                (3, payload.clone()),
            ] {
                writer.append_batch_stamped(vec![(
                    Stamp {
                        wall_ns: receipt.stamp.wall_ns + delay,
                        monotonic_ns: receipt.stamp.monotonic_ns + delay,
                    },
                    Record::Frame {
                        stream_id: 1,
                        origin: origin.clone(),
                        channel: channel.clone(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: bytes,
                    },
                    StorageClass::Permanent,
                )])?;
            }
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
            Publication::Invalidate { .. } | Publication::Retract { .. } => 3,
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
    compare_order_paths(None)
}

#[test]
fn a_disputed_out_of_sample_payment_retracts_once_on_live_and_repaired_paths() -> Test<()> {
    compare_order_paths(Some(Conflict::HeldOut))
}

#[test]
fn withdrawal_from_a_frozen_training_prefix_ends_serving_before_the_next_book() -> Test<()> {
    compare_order_paths(Some(Conflict::Training))
}

fn compare_order_paths(dispute: Option<Conflict>) -> Test<()> {
    let root =
        std::env::temp_dir().join(format!("order-reads-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let (through, end) = order_path(&root, dispute)?;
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
    if dispute == Some(Conflict::Training) {
        let [Publication::Invalidate {
            model,
            evidence,
            first,
            ..
        }] = baseline.as_slice()
        else {
            return Err("the original checkpoint issued after losing training support".into());
        };
        assert_eq!(model.trained_through, through);
        assert_eq!(through, *first);
        assert_eq!(*evidence, through + 2);
        let report: Value = serde_json::from_slice(&fs::read(root.join("serve.json"))?)?;
        assert_eq!(report["predictions"], 0);
        assert_eq!(report["model_invalidated_at"], *evidence);
    } else {
        assert!(!baseline
            .iter()
            .any(|r| matches!(r, Publication::Invalidate { .. })));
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
    }
    let revoked: Vec<_> = baseline
        .iter()
        .filter_map(|row| {
            if let Publication::Retract { settlement, .. } = row {
                Some(*settlement)
            } else {
                None
            }
        })
        .collect();
    assert_eq!(
        revoked.len(),
        usize::from(dispute == Some(Conflict::HeldOut))
    );
    if dispute == Some(Conflict::HeldOut) {
        assert!(baseline.iter().any(|row| matches!(row, Publication::Outcome { settlement, .. } if settlement == &revoked[0])));
        let report: Value = serde_json::from_slice(&fs::read(root.join("serve.json"))?)?;
        assert_eq!(report["withdrawn_claims"], 1);
        assert_eq!(report["joint_orders"]["determinations"], 0);
        assert_eq!(report["joint_orders"]["by_question"], serde_json::json!({}));
        assert!(report["test"]
            .as_object()
            .ok_or("test results")?
            .values()
            .any(|score| score.get("fill").is_some()));
    }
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
            readings: None,
            blobs: None,
            scalars: true,
            live_only: false,
            sample: None,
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

#[test]
fn native_score_uses_the_whole_mask_once() -> Test<()> {
    let mut score = super::super::score::NativeScore::default();
    let p = [0.125, 0.25, 0.5, 0.125];
    score.observe(&p, &[false, true, true, false], 3)?;
    assert_eq!(score.observations, 1);
    assert_eq!(score.weight, 3);
    assert_eq!(score.identified_weight, 0);
    assert_eq!(score.finite_nll, -3.0 * 0.75_f64.ln());
    assert_eq!(score.uniform_nll, 3.0 * 2.0_f64.ln());
    score.observe(&p, &[false, false, true, false], 2)?;
    assert_eq!(
        score.brier_sum,
        2.0 * (0.125_f64.powi(2) * 2.0 + 0.25_f64.powi(2) + 0.5_f64.powi(2))
    );
    assert_eq!(score.identified_weight, 2);
    assert_eq!(score.uniform_brier_sum, 1.5);
    score.observe(&[0.0, 1.0], &[true, false], 1)?;
    assert_eq!(score.zero_mass, 1);
    assert!(score.finite_nll.is_finite());
    assert!(score.observe(&p, &[false; 4], 1).is_err());
    assert!(score.observe(&p, &[true; 3], 1).is_err());
    assert!(score.observe(&p, &[true; 4], 0).is_err());
    assert_eq!(score.observations, 3);
    Ok(())
}

#[test]
fn held_out_repeats_the_joint_scoring_population() -> Test<()> {
    held_out_orders(None)
}

#[test]
fn held_out_stops_new_issues_when_the_training_award_is_withdrawn() -> Test<()> {
    held_out_orders(Some(Conflict::Training))
}

fn held_out_orders(dispute: Option<Conflict>) -> Test<()> {
    use super::super::fit::{self, FitOptions, Split};
    use latent::world::{dataset, device, Target, Trainer};

    let root = std::env::temp_dir().join(format!("order-fit-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let (through, end) = order_path(&root, dispute)?;
    let mut write = options(&root, &reader, "rows", 0);
    write.end = Some(end);
    write.reads = None;
    let rows = root.join("set");
    write.rows = Some((rows.clone(), 1));
    let architecture = write.architecture;
    let rates = write.rates;
    replay::run(write)?;
    let set = dataset::Reader::open(&rows)?;
    let mut split = None;
    let mut observations = 0;
    let mut after_dispute = 0;
    let mut weight = 0u64;
    let mut held_out = Vec::new();
    for index in 0..set.extent().segments {
        if set.boundary(index)?.through == through {
            split = Some(index + 1);
        }
        for row in set.segment(index)? {
            if row.example.target.cut()? >= through + 2 {
                after_dispute += 1;
            }
            if let Target::Native { domain, compatible } = row.example.target {
                if domain.cut()? <= through {
                    continue;
                }
                assert_eq!(domain.outcomes.len(), 4);
                assert_eq!(compatible.iter().filter(|&&hit| hit).count(), 1);
                observations += 1;
                weight += domain.scope[0].one_in;
                held_out.push(domain);
            }
        }
    }
    assert!(observations > 0);
    let checkpoint = root.join("trained.pack");
    let report = root.join("score.json");
    fit::run(FitOptions {
        rows: vec![rows],
        reader: reader.clone(),
        checkpoint: checkpoint.clone(),
        report: report.clone(),
        device: "flex".into(),
        reader_dtype: latent::world::FloatDType::F32,
        train: Split::Segments(split.ok_or("no training boundary")?),
        readings: None,
        epochs: 1,
        batch: 1024,
        rates,
        resume: None,
        architecture,
    })?;
    let scores: Value = serde_json::from_slice(&fs::read(report)?)?;
    let native = &scores["native"];
    assert_eq!(scores["trained_through"], through);
    if dispute == Some(Conflict::Training) {
        // These questions are still present in the historical population.
        // Their observation cuts are outside this model's supported life.
        assert!(after_dispute >= observations);
        assert_eq!(scores["model_invalidated_at"], through + 2);
        assert_eq!(scores["withheld_after_withdrawal"], after_dispute);
        assert_eq!(native["observations"], 0);
        fs::remove_dir_all(root)?;
        return Ok(());
    }
    assert!(scores["model_invalidated_at"].is_null());
    assert_eq!(scores["withheld_after_withdrawal"], 0);
    assert_eq!(native["observations"], observations);
    assert_eq!(native["identified_weight"], weight);
    assert_eq!(native["weight"], weight);
    assert_eq!(scores["targets"]["native"], observations);
    // Same allocation permits reuse across siblings. A new observation
    // with identical contents forces a cold read at the same evidence cut.
    let (model, _) = Trainer::resume(&reader, device("flex")?, &checkpoint)?;
    for domain in held_out {
        let initial = model.distribution(&domain)?;
        let warm = model.distribution(&domain)?;
        assert_eq!(initial, warm);
        let mut independent = domain.clone();
        independent.scope[0] = std::sync::Arc::new((*domain.scope[0]).clone());
        assert_eq!(warm, model.distribution(&independent)?);
        let mut stale = domain;
        std::sync::Arc::make_mut(&mut stale.scope[0]).cut = through;
        assert!(model.distribution(&stale).is_err());
    }
    fs::remove_dir_all(root)?;
    Ok(())
}
