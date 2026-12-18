//! An actual multi-market receipt and an intervention on exactly one
//! market's final award. Repeating the page neither re-teaches a lesson
//! nor clears the dispute flagged by the authoritative fold.
use super::*;
use latent::world::{dataset, record_seq, Target};
use reading::semantic::live::SystemOne;
use std::collections::{BTreeMap, BTreeSet};
use view::Key;

type Test<T> = Result<T, Box<dyn std::error::Error>>;

fn markets(tape: &Path) -> Test<(u64, String)> {
    let writer = TapeWriter::open(tape, TapeConfig::unbounded())?;
    let mut frames = lesson_terms("kalshi")?;
    let original = include_bytes!("../kxhighny_one_event.json");
    let mut altered: Value = serde_json::from_slice(original)?;
    // Change an interior bracket where the venue texts distinguish payment rules.
    let claim = &mut altered["markets"][4];
    let ticker = claim["ticker"].as_str().ok_or("no ticker")?.to_owned();
    assert_eq!(claim["result"], "no");
    claim["result"] = Value::from("yes");
    claim["settlement_value_dollars"] = Value::from("1.0000");
    let first = u64::try_from(frames.len())?;
    // The settled page itself states the listings, so its lessons first train
    // one receipt later. A second repeat leaves a cut between that and the
    // dispute, where a checkpoint can stop before the correction.
    for page in [
        original.to_vec(),
        original.to_vec(),
        original.to_vec(),
        serde_json::to_vec(&altered)?,
        original.to_vec(),
    ] {
        frames.push(("kalshi".into(), "rest/markets".into(), page));
    }
    for (i, (origin, channel, payload)) in frames.into_iter().enumerate() {
        let at = 1_797_134_400_000_000_000u64 + u64::try_from(i)?;
        writer.append_batch_stamped(vec![(
            Stamp {
                wall_ns: at,
                monotonic_ns: at,
            },
            Record::Frame {
                stream_id: 1,
                origin,
                channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload,
            },
            StorageClass::Permanent,
        )])?;
    }
    writer.close("completed")?;
    stored(tape)?;
    Ok((first, ticker))
}

fn lesson_ids(set: &dataset::Reader, cut: u64) -> Test<Vec<String>> {
    let mut ids = Vec::new();
    for index in 0..set.extent().segments {
        if set.boundary(index)?.through > cut {
            break;
        }
        for row in set.segment_at(index, cut)? {
            if let Target::Reading(lesson) = row.example.target {
                ids.push(lesson.choice.id.clone());
            }
        }
    }
    Ok(ids)
}

#[test]
fn claim_withdrawal_preserves_the_other_lessons_of_the_same_receipt() -> Test<()> {
    let root =
        std::env::temp_dir().join(format!("zstar-claims-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let path = root.join("tape");
    let (first, ticker) = markets(&path)?;
    let mut input = TapeReader::open(&path)?;
    let mut intake = Intake::with_blob_store(input.blob_store());
    let mut scoped = SystemOne::new("claims")?;
    let mut ordinary = SystemOne::new("ordinary")?;
    let mut disabled = SystemOne::new("disabled")?;
    scoped.keep_lessons();
    ordinary.keep_lessons();
    let mut labels = Vec::new();
    let mut claims = BTreeSet::<Key>::new();
    let mut withdrawn = None;
    while let Some(env) = input.read_next()? {
        let at = env.seq.0;
        let out = intake.take(&env);
        assert!(out.decode_error.is_none());
        for one in [&mut scoped, &mut ordinary, &mut disabled] {
            one.apply_transition(intake.view(), out.transition.events())?;
        }
        let exact = scoped.take_scoped_lessons();
        let legacy = ordinary.take_lessons();
        assert!(scoped.take_lessons().is_empty());
        assert!(ordinary.take_scoped_lessons().is_empty());
        assert!(disabled.take_scoped_lessons().is_empty());
        assert_eq!(legacy.len(), exact.len());
        for ((key, lesson), old) in exact.into_iter().zip(legacy) {
            assert_eq!(at, first, "a repeated final taught twice");
            assert_eq!(lesson.choice, old.choice);
            assert_eq!(record_seq(&lesson.record)?, first);
            assert!(intake.view().payout_fixes().contains_key(&key));
            if key.1 == ticker.as_bytes() {
                withdrawn = Some(key.clone());
            }
            claims.insert(key.clone());
            labels.push((key, lesson.choice.task.clone(), lesson.choice.id.clone()));
        }
        if at >= first {
            assert_eq!(intake.view().payout_fixes().len(), 6);
            let affected = withdrawn.as_ref().ok_or("bracket taught no lesson")?;
            assert_eq!(
                intake.view().payout_fixes()[affected].disputed,
                at >= first + 3
            );
            assert!(claims
                .iter()
                .filter(|key| *key != affected)
                .all(|key| !intake.view().payout_fixes()[key].disputed));
        }
    }
    assert!(claims.len() > 1);
    let withdrawn = withdrawn.ok_or("no scoped lesson")?;
    let complete: Vec<_> = labels.iter().map(|(_, _, id)| id.clone()).collect();
    let mut cold = BTreeMap::<String, u64>::new();
    let kept: Vec<_> = labels
        .iter()
        .filter(|(key, _, _)| key != &withdrawn)
        .map(|(_, task, id)| {
            *cold.entry(task.clone()).or_default() += 1;
            id.clone()
        })
        .collect();
    assert!(!kept.is_empty() && kept.len() < complete.len());
    let reader = PathBuf::from(std::env::var("SEMARB_TEST_READER")?);
    let set_path = root.join("set");
    let mut write = options(&root, &reader, "write", first);
    write.end = Some(first + 4);
    write.reads = None;
    write.rows = Some((set_path.clone(), 1));
    replay::run(write)?;
    let set = dataset::Reader::open(&set_path)?;
    assert_eq!(lesson_ids(&set, first + 1)?, complete);
    assert_eq!(lesson_ids(&set, first + 2)?, complete);
    assert_eq!(lesson_ids(&set, first + 3)?, kept);
    assert_eq!(lesson_ids(&set, first + 4)?, kept);
    assert!(!set.revises(first + 1, first + 2));
    assert!(set.revises(first + 1, first + 3));
    let report: Value = serde_json::from_slice(&fs::read(root.join("write.json"))?)?;
    assert_eq!(report["lessons"], serde_json::to_value(&cold)?);
    assert_eq!(report["withdrawn_claims"], 1);
    assert_eq!(report["withdrawn_rows"], set.withdrawals()?);
    assert_eq!(report["withdrawn_targets"], set.withdrawals()?);
    let mut train = options(&root, &reader, "train", first);
    train.through = Some(first + 3);
    train.end = Some(first + 4);
    train.batch = 1024;
    let architecture = train.architecture;
    let rates = train.rates;
    replay::run(train)?;
    let trained: Value = serde_json::from_slice(&fs::read(root.join("train.json"))?)?;
    assert_eq!(trained["refit_after_withdrawal"], true);
    assert_eq!(trained["lessons"], report["lessons"]);
    assert_eq!(
        trained["training_examples"],
        set.extent().rows - set.withdrawals()?
    );
    assert_eq!(trained["targets"], report["targets"]);

    // The earlier fit must still see both labels. A resume past the
    // correction cannot inherit the earlier gradient or Adam moments.
    use crate::fit::{self, FitOptions, Split};
    let fit_segment = |name: &str, segments, resume| -> Test<Value> {
        let report = root.join(format!("{name}.json"));
        fit::run(FitOptions {
            rows: vec![set_path.clone()],
            reader: reader.clone(),
            checkpoint: root.join(format!("{name}.pack")),
            report: report.clone(),
            device: "flex".into(),
            reader_dtype: latent::world::FloatDType::F32,
            train: Split::Segments(segments),
            readings: None,
            epochs: 1,
            batch: 1024,
            rates,
            resume,
            architecture,
        })?;
        Ok(serde_json::from_slice(&fs::read(report)?)?)
    };
    let prefix = fit_segment("prefix", 1, None)?;
    // Lessons stated at the settlement receipt train strictly after it.
    assert_eq!(set.boundary(0)?.through, first + 1);
    assert_eq!(prefix["trained_through"], first + 1);
    assert_eq!(prefix["training_examples"], complete.len());
    assert_eq!(prefix["model_invalidated_at"], first + 3);

    // Examples inherit a checkpoint's recall, filters and coder even
    // when the optimizer starts fresh. Check both sides of the dispute.
    for (name, end, corrected) in [("before", first + 2, false), ("after", first + 4, true)] {
        let path = root.join(name);
        let mut recode = options(&root, &reader, name, first);
        recode.reads = None;
        recode.end = Some(end);
        recode.rows = Some((path.clone(), 1));
        recode.resume = Some(root.join("prefix.pack"));
        replay::run(recode)?;
        let coded = dataset::Reader::open(&path)?;
        let status: Value = serde_json::from_slice(&fs::read(root.join(format!("{name}.json")))?)?;
        if corrected {
            assert_eq!(status["recoded_after_withdrawal_at"], first + 3);
            assert_eq!(coded.origin(), set.origin());
            assert_eq!(lesson_ids(&coded, end)?, kept);
            // Every sealed example and the completion statement must
            // match an independent run that never loaded the revoked fit.
            for entry in fs::read_dir(&set_path)? {
                let source = entry?;
                assert_eq!(
                    fs::read(source.path())?,
                    fs::read(path.join(source.file_name()))?
                );
            }
        } else {
            assert!(status["recoded_after_withdrawal_at"].is_null());
            assert_eq!(coded.origin().through, Some(first + 1));
            assert_eq!(
                serde_json::to_value(coded.origin().checkpoint)?,
                prefix["checkpoint_sha256"]
            );
            assert_eq!(lesson_ids(&coded, end)?, complete);
        }
    }
    let refit = fit_segment(
        "refit",
        set.extent().segments,
        Some(root.join("prefix.pack")),
    )?;
    assert_eq!(refit["fit"]["retrained_after_withdrawal"], first + 1);
    assert_eq!(refit["refit_after_withdrawal"], true);
    assert!(refit["model_invalidated_at"].is_null());
    assert_eq!(refit["steps"], 1);
    for field in [
        "training_examples",
        "trained_through",
        "prefix_sha256",
        "training_loss_last",
        "learned_timescales_s",
        "learned_tail_df",
    ] {
        assert_eq!(
            refit[field], trained[field],
            "clean refit differs on {field}"
        );
    }
    fs::remove_dir_all(root)?;
    Ok(())
}
