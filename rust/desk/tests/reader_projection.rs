//! Cross-crate wire control: no encoder or private evidence in the desk.
use desk::settlement::reader::Projection;
use exact::name::{Scoped, Source};
use exact::num::Cmp;
use exact::schema::{Digest, SourceVersion};
use intake::forecast::{Reading, SourceVersion as Receipt};
use reading::corpus::Document;
use reading::decision::{Activation, Assignment, Decision, Key, Reports};
use reading::source_text::SourceText;
use serde_json::Value;
use std::collections::BTreeMap;
use std::sync::Arc;

fn key(s: &str) -> Key {
    Digest::from_lower_hex(s.as_bytes())
        .unwrap()
        .bytes()
        .try_into()
        .unwrap()
}

#[test]
fn paired_publications_and_one_shared_attachment_survive_transport() {
    let example: Value = serde_json::from_str(include_str!(
        "../../reading/tests/fixtures/doge_teacher.jsonl"
    ))
    .unwrap();
    let page: Value = serde_json::from_str(include_str!(
        "../../reading/tests/fixtures/doge_adjacent.json"
    ))
    .unwrap();
    let teacher:Value=serde_json::from_str(include_str!("../../reading/tests/fixtures/teacher/ebc081cf30225c3c23ce5020f9a772f71208ad635e148a1c8e6ea9e591ef52fa.json")).unwrap();
    let docs: Vec<_> = example["documents"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| {
            Document::field(
                x["registry"].as_str().unwrap().as_bytes(),
                x["code"].as_str().unwrap().as_bytes(),
                Arc::from(x["text"].as_str().unwrap().as_bytes()),
            )
            .unwrap()
        })
        .collect();
    let archive = SourceVersion {
        source: Source::of(Scoped::of(
            b"archived public page",
            page["source"].as_str().unwrap().as_bytes(),
        )),
        digest: Digest::from_lower_hex(page["packed_sha256"].as_str().unwrap().as_bytes()).unwrap(),
    };
    let versions = [docs[0].version(), docs[1].version(), &archive];
    let mut receipts = versions
        .iter()
        .map(|v| Receipt {
            registry: v.source.id().registry().to_vec(),
            code: v.source.id().code().to_vec(),
            sha256: v.digest.bytes().try_into().unwrap(),
            seq: 0,
        })
        .collect::<Vec<_>>();
    let text = SourceText::read(&docs[0]).unwrap();
    let site = text.cite(1, 258..261).unwrap();
    assert_eq!(text.text_at(&site).unwrap(), "Yes");
    let activate = |active| Activation {
        span: &site,
        kind: "resolution",
        active,
    };
    let orientation = key(teacher["request"].as_str().unwrap());
    let reader = key("1aa5af84afcadd1f3369001cfe53557ccce8b31c7913999ba683b8e8776eb91a");
    let opening = key("6af2f6be1fc3c8e70bf0e8cede077b10e31e1aeab04d12c031dcfdf07cffae0e");
    let closing = key("040f820e7cd7988ebf12bd38e3a710e1c5a5db0fcdfc82234de14e72101bed1e");
    let law = serde_json::from_value(
        teacher["body"]["answers"]["comparison_effect"]["probabilities"].clone(),
    )
    .unwrap();
    let reports = Reports::from([(orientation, law)]);
    let facts = &example["publications"];
    let value = |i: usize| {
        exact::decimal::read(
            facts[i]["value"].as_str().unwrap().as_bytes(),
            exact::decimal::Exponents::None,
        )
        .unwrap()
    };
    let mut rows = Vec::new();
    for i in 0..2 {
        for direction in 0..2 {
            let assignment = Assignment::from([
                (opening, facts[i]["address"].as_str().unwrap().to_owned()),
                (closing, facts[2]["address"].as_str().unwrap().to_owned()),
                (orientation, format!("binding_{direction}")),
            ]);
            let (x, k) = if direction == 0 { (2, i) } else { (i, 2) };
            rows.push((assignment, value(x).compare(&value(k)) != Cmp::Less));
        }
    }
    let encode = |rows: &[(Assignment, bool)]| {
        Decision::assemble(
            reader,
            versions.iter().copied().rev(),
            rows.iter().map(|(a, v)| (a, vec![activate(*v)])),
            &reports,
            &BTreeMap::new(),
        )
    };
    let d = encode(&rows).unwrap();
    assert_eq!(
        d.digest(),
        key("d0768c370f11cc6a51f512018b2e924b5b33f33b7318fd5dcd577226c9523de6")
    );
    rows.reverse();
    assert_eq!(d.bytes(), encode(&rows).unwrap().bytes());
    let parsed = Projection::parse(d.bytes()).unwrap();
    assert_eq!(parsed.effects.len(), 4);
    let mut reading = Reading {
        reader_sha256: reader,
        decision_id: d.digest(),
        decision_bytes: u64::try_from(d.bytes().len()).unwrap(),
        row_assignments: vec![parsed.effects.keys().copied().collect()],
    };
    parsed.bind(&reading, &receipts).unwrap();
    for (a, fires) in &rows {
        assert_eq!(
            parsed.effects[&d.assignments()[a]],
            vec![(
                key("7c29cf84c8de62972bc97c2f86bd86e89ccfe2394b84d707599b9eca1db5c50d"),
                *fires
            )]
        );
    }
    receipts[1].sha256[0] ^= 1;
    assert!(parsed.bind(&reading, &receipts).is_err());
    receipts[1].sha256[0] ^= 1;
    reading.row_assignments[0].pop();
    assert!(parsed.bind(&reading, &receipts).is_err());
    rows[0]
        .0
        .insert(opening, "fixing 0.0941597 — entrée".into());
    let changed = encode(&rows).unwrap();
    assert_ne!(d.digest(), changed.digest());
    let raw: Value = serde_json::from_slice(changed.bytes()).unwrap();
    assert!(raw[3].as_array().unwrap().iter().any(|r| r[0]
        .as_array()
        .unwrap()
        .iter()
        .any(|pair| pair[1] == "fixing 0.0941597 — entrée")));
    let changed_projection = Projection::parse(changed.bytes()).unwrap();
    assert!(changed_projection
        .effects
        .contains_key(&changed.assignments()[&rows[0].0]));
    rows.push(rows[0].clone());
    assert!(encode(&rows).is_err());
    rows.last_mut().unwrap().1 = !rows[0].1;
    assert!(encode(&rows).is_err());
}
