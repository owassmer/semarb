//! A controlled pair of probability vectors on recorded BTC markets,
//! public depth interventions and actual determination notices. A tiny
//! surviving loss is lost if a withdrawn loss is just subtracted.
use super::*;
use crate::tests::order_evidence::with_orders;
use intake::{bus::Receipt, Fold as Intake};
use observed::{latency::Routes, Emitted, Fold, Kind};
use std::fs;
use tape::store::TapeReader;

#[test]
fn withdrawing_a_large_loss_preserves_every_bit_of_the_surviving_score(
) -> Result<(), Box<dyn std::error::Error>> {
    let root =
        std::env::temp_dir().join(format!("joint-grades-{}", tape::clock::now().monotonic_ns));
    fs::create_dir(&root)?;
    let (through, end) = with_orders(&root)?;
    let mut tape = TapeReader::open(&root.join("tape"))?;
    let mut intake = Intake::with_blob_store(tape.blob_store());
    let horizon = 1_000_000_000;
    let mut orders = Fold::new(vec![horizon], Routes::default())?
        .with_bodies(desk::tape_bodies(tape.blob_store()));
    let mut panel = Panel::default();
    let mut cold = Panel::default();
    let mut earlier = None;
    let mut fills = Vec::new();
    while let Some(env) = tape.read_next()? {
        let out = intake.take(&env);
        orders
            .routes_mut()
            .observe(&Receipt::of(&env.record), &out)?;
        let in_first = env.seq.0 <= through;
        for row in orders.step(intake.folded(), &out.transition)? {
            match row {
                Emitted::Action(action, _) => {
                    let subject = Subject::of(&action, horizon)?;
                    let eps = f64::from(f32::EPSILON).powi(2);
                    let p = if in_first {
                        [0.25; 4]
                    } else if subject.buy {
                        [1. - eps, eps, 0., 0.]
                    } else {
                        [eps, 1. - eps, 0., 0.]
                    };
                    let enroll = |book: &mut Panel| {
                        let q = Pending {
                            subject: subject.clone(),
                            point: Some(Point {
                                p,
                                baseline: Some([0.25; 4]),
                            }),
                            training: None,
                            table_ref: None,
                        };
                        assert!(book.open.insert((subject.action_id, horizon), q).is_none());
                    };
                    enroll(&mut panel);
                    enroll(&mut cold);
                }
                Emitted::Label(label) if !label.change => {
                    panel.observe(&label, |notice| {
                        if let Publication::Outcome { fill, .. } = notice {
                            if in_first {
                                fills.push(*fill);
                            }
                        }
                        Ok(())
                    })?;
                    // The cold scorer sees both fills but the first settlement
                    // only when its replacement becomes authoritative.
                    if in_first
                        && matches!(
                            label.kind,
                            Kind::Settled {
                                preliminary: false,
                                ..
                            }
                        )
                    {
                        assert!(earlier.replace(*label).is_none());
                    } else {
                        cold.observe(&label, |_| Ok(()))?;
                    }
                }
                Emitted::Label(_) => {}
            }
        }
    }
    let original: BTreeMap<_, _> = panel
        .scores
        .by_question
        .iter()
        .map(|(key, value)| (key.clone(), value.cells))
        .collect();
    assert_eq!(panel.scores.determinations, 2);
    assert_eq!(cold.scores.determinations, 1);
    assert!(!fills.is_empty());
    assert!(cold
        .scores
        .by_question
        .values()
        .any(|s| s.brier_sum > 0. && s.brier_sum < f64::EPSILON));
    let mut earlier = earlier.ok_or("missing original grade")?;
    let mut withdrawn = earlier.clone();
    withdrawn.kind = Kind::Retracted { label: earlier.id };
    withdrawn.id = tape::blob::sha256_bytes(b"withdrawal");
    withdrawn.usable = end + 1;
    withdrawn.observed_through = withdrawn.usable;
    let mut changes = 0;
    panel.observe(&withdrawn, |notice| {
        assert!(
            matches!(notice, Publication::Retract { settlement, .. } if settlement == &earlier.id)
        );
        changes += 1;
        Ok(())
    })?;
    assert_eq!(changes, 1);
    assert_eq!(
        serde_json::to_string(&panel.scores.by_question)?,
        serde_json::to_string(&cold.scores.by_question)?
    );
    // Exercise a new authoritative label at the scorer seam. Repeating
    // raw final messages cannot clear a dispute in the venue fold.
    earlier.usable = end + 2;
    earlier.observed_through = earlier.usable;
    earlier.id = tape::blob::sha256_bytes(b"new authoritative grade");
    let mut restored = Vec::new();
    panel.observe(&earlier, |notice| {
        if let Publication::Outcome {
            fill, settlement, ..
        } = notice
        {
            assert_eq!(*settlement, earlier.id);
            restored.push(*fill);
        }
        Ok(())
    })?;
    assert_eq!(fills, restored);
    cold.observe(&earlier, |_| Ok(()))?;
    assert_eq!(panel.scores.determinations, 2);
    assert_eq!(panel.scores.corrected, 1);
    assert_eq!(panel.scores.by_question.len(), original.len());
    for (key, cells) in original {
        assert_eq!(panel.scores.by_question[&key].cells, cells);
    }
    // A replacement is a later receipt. The log losses must be
    // accumulated in the new receipt order on both paths.
    assert_eq!(
        serde_json::to_string(&panel.scores.by_question)?,
        serde_json::to_string(&cold.scores.by_question)?
    );
    fs::remove_dir_all(root)?;
    Ok(())
}
