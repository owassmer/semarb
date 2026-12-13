//! Real issuer messages in either order. Withdrawal/adoption relationships
//! below are adverse interventions on those versions, not asserted history.
use reading::{
    corpus::Document,
    governing::revision::{
        authority::{identity, Edition, Lineage, Link, Relation, Vintage},
        Index,
    },
};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use view::{
    release::{Bulletin, Series},
    terms::utc_from_wall_ns,
};
fn reports() -> Vec<Bulletin> {
    let rows: Vec<Value> =
        serde_json::from_str(include_str!("fixtures/revision/burbank.json")).unwrap();
    rows.iter()
        .enumerate()
        .map(|(seq, r)| {
            let get = |k: &str| r[k].as_str().unwrap().to_owned();
            let text = get("text");
            let d = Document::field(
                b"zip member",
                get("source").as_bytes(),
                Arc::from(text.as_bytes()),
            )
            .unwrap();
            let v = d.version().clone();
            assert_eq!(
                reading::safetensors::hex(&v.digest.bytes().try_into().unwrap()),
                get("sha256")
            );
            Bulletin {
                version: v,
                issued: utc_from_wall_ns(r["stamp"].as_u64().unwrap() * 1_000_000_000),
                issue_label: r["stamp"].to_string(),
                seq: u64::try_from(seq).unwrap(),
                boundaries: (0..=text.len()).collect(),
                text,
                product: get("pil"),
                office: get("office"),
                heading: get("heading"),
            }
        })
        .collect()
}
fn history() -> (Index, Vec<Edition>, Series) {
    let mut idx = Index::default();
    let src = reports();
    for b in &src {
        assert!(!idx.observe(b).is_empty());
    }
    let versions = src
        .iter()
        .map(|b| {
            idx.lineage()
                .edition(&identity(&b.version))
                .unwrap()
                .clone()
        })
        .collect();
    let high = idx
        .series()
        .find(|s| s.period == "2026-11-18" && s.quantity == "maxTemp")
        .unwrap()
        .clone();
    (idx, versions, high)
}
#[test]
fn published_vectors_and_vintages() {
    let (idx, _, high) = history();
    let low = Series {
        quantity: "minTemp".into(),
        ..high.clone()
    };
    let pairs = |index: &Index, cut, vintage| {
        let values = |s| {
            index
                .lineage()
                .resolve(s, cut, None, vintage)
                .unwrap()
                .into_iter()
                .map(|a| (identity(&a.edition.version), a.value.literal.clone()))
                .collect::<BTreeMap<_, _>>()
        };
        let lo = values(&low);
        values(&high)
            .into_iter()
            .map(|(k, v)| (v, lo[&k].clone()))
            .collect::<BTreeSet<_>>()
    };
    let original = BTreeSet::from([("130".to_owned(), "18".to_owned())]);
    let revised = BTreeSet::from([("67".to_owned(), "45".to_owned())]);
    assert_eq!(pairs(&idx, 4, Vintage::Initial), original);
    assert_eq!(pairs(&idx, 2, Vintage::AsOf), original);
    assert_eq!(
        pairs(&idx, 3, Vintage::AsOf),
        original.union(&revised).cloned().collect()
    );
    assert_eq!(pairs(&idx, 4, Vintage::AsOf), revised);
    let mut cold = Index::default();
    for (i, mut b) in reports().into_iter().rev().enumerate() {
        b.seq = u64::try_from(i).unwrap();
        cold.observe(&b);
        assert!(cold.observe(&b).is_empty());
    }
    assert_eq!(pairs(&cold, 4, Vintage::AsOf), revised);
    let mut tied = reports();
    tied[2].issued = tied[1].issued.clone();
    let mut concurrent = Index::default();
    for b in tied {
        concurrent.observe(&b);
    }
    assert_eq!(pairs(&concurrent, 4, Vintage::AsOf).len(), 2);
}
#[test]
fn retracting_a_withdrawal_restores_its_target_but_not_a_foreign_decision() {
    let (_, versions, high) = history();
    let act = |n: usize, target: usize, relation| {
        let mut e = versions[n].clone();
        let citation = e.fields[&high].site.clone();
        e.fields.clear();
        e.links = vec![Link {
            target: identity(&versions[target].version),
            citation,
            relation,
        }];
        e
    };
    let mut g = Lineage::default();
    let a = act(1, 0, Relation::Withdraws);
    let b = act(2, 1, Relation::Withdraws);
    let mut c = act(3, 0, Relation::Adopts);
    c.issuer = "independent adjudicator".into();
    for e in [c.clone(), b, a, versions[0].clone()] {
        g.record(e).unwrap();
    }
    let count = |cut| g.resolve(&high, cut, None, Vintage::AsOf).unwrap().len();
    assert_eq!([count(1), count(2), count(3), count(4)], [1, 0, 1, 2]);
    let mut illegal = Lineage::default();
    illegal.record(versions[0].clone()).unwrap();
    c.links[0].relation = Relation::Withdraws;
    illegal.record(c).unwrap();
    assert!(illegal.resolve(&high, 4, None, Vintage::AsOf).is_err());
    let mut amended = Lineage::default();
    amended.record(versions[0].clone()).unwrap();
    let mut e = versions[1].clone();
    e.links = act(1, 0, Relation::Supersedes).links;
    amended.record(e).unwrap();
    assert_eq!(
        amended
            .resolve(&high, 2, None, Vintage::AsOf)
            .unwrap()
            .len(),
        1
    );
}
