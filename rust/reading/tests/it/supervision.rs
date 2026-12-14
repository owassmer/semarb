#![cfg(feature = "encoder")]
//! Structural preflight on genuine, independently printed interval bounds.
//! No optimizer, parameter update, or assertion that a correct fit is known.
use burn::prelude::*;
use reading::{
    corpus::Document,
    governance::{
        supervision::{Assignment, Batch},
        Reader,
    },
    processor::Processor,
    source_text::SourceText,
};
use serde_json::Value;
use std::{collections::BTreeSet, path::PathBuf};

#[test]
#[ignore = "requires the original tokenizer and model via SEMARB_TEST_READER"]
fn addressed_choices_are_scored_once_and_refuse_foreign_evidence() -> Result<(), String> {
    let checkpoint = PathBuf::from(std::env::var_os("SEMARB_TEST_READER").ok_or("reader path")?);
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let receipt: Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json"
    ))
    .unwrap();
    let mut batch = Batch::new("public receipt".into(), 7)?;
    let mut pairs = Vec::new();
    for (seq, market) in (1u64..).zip(
        receipt["payload"]["events"][0]["markets"]
            .as_array()
            .unwrap(),
    ) {
        let Some(title) = market["title"].as_str() else {
            continue;
        };
        let Some((lo, hi)) = title.split_once(" to ") else {
            continue;
        };
        let body = market["description"].as_str().unwrap();
        let id = market["id"].as_str().unwrap().as_bytes();
        let rule = Document::field(b"description", id, body.as_bytes().into()).unwrap();
        let title_doc = Document::field(b"title", id, title.as_bytes().into()).unwrap();
        let rule = SourceText::read(&rule).unwrap();
        let title_doc = SourceText::read(&title_doc).unwrap();
        let located = |s: &str, part: &str| {
            let (left, _) = s.split_once(part).unwrap();
            left.len()..left.len() + part.len()
        };
        let a = batch.cite(&processor, &rule, 1, located(body, lo), lo, seq)?;
        let b = batch.cite(&processor, &rule, 1, located(body, hi), hi, seq)?;
        let x = batch.cite(&processor, &title_doc, 1, located(title, lo), lo, seq)?;
        let y = batch.cite(&processor, &title_doc, 1, located(title, hi), hi, seq)?;
        assert!(a != x && b != y);
        assert!(batch
            .cite(&processor, &rule, 1, located(body, lo), hi, seq)
            .is_err());
        assert!(batch
            .cite(&processor, &rule, 1, located(body, lo), lo, 8)
            .is_err());
        assert_eq!(
            processor.raw_ids(body)?,
            processor
                .aligned(body)?
                .into_iter()
                .map(|x| x.0)
                .collect::<Vec<_>>()
        );
        pairs.push((
            Assignment::from([(a, x), (b, y)]),
            Assignment::from([(a, y), (b, x)]),
        ));
        // This check needs two distinct publications of both operands.
        if pairs.len() == 2 {
            break;
        }
    }
    let [(a, b), (c, d)] = pairs.as_slice() else {
        return Err("missing paired publisher ranges".into());
    };
    let all = BTreeSet::from([a.clone(), b.clone()]);
    let affirmed = BTreeSet::from([a.clone()]);
    assert!(batch
        .observe(
            "early".into(),
            "binding".into(),
            0,
            all.clone(),
            affirmed.clone()
        )
        .is_err());
    assert!(batch
        .observe(
            "mixed".into(),
            "binding".into(),
            7,
            all.clone(),
            BTreeSet::from([d.clone()])
        )
        .is_err());
    let compatible = BTreeSet::from([c.clone(), d.clone()]);
    batch.observe(
        "vacuous".into(),
        "binding".into(),
        7,
        compatible.clone(),
        compatible,
    )?;
    assert_eq!(batch.informative(), 0);
    let reader = Reader::load(&checkpoint, Device::flex())?;
    assert!(reader.supervise(&batch)?.is_empty());
    let observe = |b: &mut Batch| {
        b.observe(
            "same".into(),
            "binding".into(),
            7,
            all.clone(),
            affirmed.clone(),
        )
    };
    observe(&mut batch)?;
    let score = |b: &Batch| -> Result<f32, String> {
        let task = reader
            .supervise(b)?
            .remove("binding")
            .ok_or("no supervision")?;
        assert_eq!(task.observed, 1);
        let loss = task.sum.try_into_vec_as::<f32>().unwrap()[0];
        assert!(loss.is_finite() && loss >= 0.0);
        Ok(loss)
    };
    let once = score(&batch)?;
    observe(&mut batch)?;
    assert_eq!(score(&batch)?.to_bits(), once.to_bits());
    assert!(batch
        .observe(
            "same".into(),
            "binding".into(),
            7,
            all,
            BTreeSet::from([b.clone()])
        )
        .is_err());
    assert!(reader.supervise(&batch).is_err());
    Ok(())
}
