use latent::factor::{
    scenarios::{
        Engine,
        Measurement::{self, Absent, Observed},
        Panel, Panels,
    },
    Error,
};
use std::collections::BTreeMap;

// First 75 paired historical box-score atoms of the registered 12 Dec
// Milwaukee–Memphis panel, study digest 93f100c7…: one player's 10+, 15+
// and 20+ predicates. Equal columns here are NOT a structural equivalence.
fn points() -> [Vec<Measurement>; 3] {
    let mut lower = vec![Absent; 75];
    lower[23..73].fill(Observed(true));
    let mut higher = lower.clone();
    higher[23..73].fill(Observed(false));
    [lower, higher.clone(), higher]
}
fn compile() -> Engine {
    let [a, b, c] = points();
    let columns = BTreeMap::from([("10".into(), a), ("15".into(), b), ("20".into(), c)]);
    let all = [("10".into(), true), ("15".into(), false)];
    let dup = [("15".into(), true), ("20".into(), false)];
    Panels::compile(vec![Panel {
        columns,
        weights: vec![1.; 75],
    }])
    .unwrap()
    .subscribe([
        (all.as_slice(), 0),
        (all.as_slice(), 1),
        (dup.as_slice(), 0),
    ])
    .unwrap()
}

#[test]
fn a_correction_changes_only_dependent_reads_and_cannot_cross_generations() {
    let mut e = compile();
    let base = e.materialize().unwrap();
    let s = e.snapshot().clone();
    let h = e.handles()[2].clone();
    assert_eq!(base.read(&h, 0).unwrap().joint[2], 0.);
    let active = base.read(&e.handles()[0], 0).unwrap();
    assert!((active.joint[2] - 2. / 3.).abs() < 1e-13);
    assert!((active.independent[2] - 4. / 9.).abs() < 1e-13);
    assert_eq!(active.joint, active.conditional_product);
    let mut moved = points()[1].clone();
    moved[65] = Observed(true);
    let impact = e.refresh(0, &[("15", &moved)], &[]).unwrap();
    assert_eq!(impact.affected(), [0, 1, 2]);
    let updated = e.advance(&base, &impact).unwrap();
    assert_eq!(updated.generation(), 1);
    assert_eq!(base.read(&h, 1), Err(Error::Chronology));
    assert_eq!(updated.read(&h, 0), Err(Error::Chronology));
    assert!(matches!(
        e.advance(&updated, &impact),
        Err(Error::Chronology)
    ));
    let mut tmp = s.scratch().unwrap();
    assert_eq!(s.read(&h, &mut tmp).unwrap().joint[2], 0.);
    assert_eq!(e.snapshot().read(&h, &mut tmp), updated.read(&h, 1));
    assert!((updated.read(&h, 1).unwrap().joint[2] - 1. / 75.).abs() < 1e-13);
    let delta = e.refresh(1, &[("20", &moved)], &[(0, &[1.0; 75])]).unwrap();
    assert_eq!(delta.affected(), [2]);
    assert_eq!(
        e.advance(&updated, &delta)
            .unwrap()
            .read(&h, 2)
            .unwrap()
            .joint[2],
        0.
    );
    assert!(matches!(e.advance(&base, &delta), Err(Error::Chronology)));
    let foreign = compile();
    assert_eq!(
        foreign.snapshot().read(&h, &mut tmp),
        Err(Error::MissingSelection)
    );
    assert!(matches!(
        e.advance(&foreign.materialize().unwrap(), &delta),
        Err(Error::MissingSelection)
    ));
}

#[test]
fn rejected_partial_revision_has_no_effect_even_with_live_readers() {
    let mut e = compile();
    let s = e.snapshot().clone();
    let h = e.handles()[0].clone();
    let mut work = s.scratch().unwrap();
    let frozen = s.read(&h, &mut work).unwrap();
    let original = e.materialize().unwrap();
    let reader = std::thread::spawn(move || {
        assert_eq!(s.read(&h, &mut work).unwrap(), frozen);
        assert_eq!(original.read(&h, 0).unwrap(), frozen);
    });
    let moved = [Observed(false); 75];
    assert!(e.refresh(0, &[("10", &moved)], &[(0, &[0.; 75])]).is_err());
    assert!(e
        .refresh(0, &[("10", &moved), ("15", &moved[..74])], &[])
        .is_err());
    assert!(e
        .refresh(0, &[("15", &moved), ("15", &moved)], &[])
        .is_err());
    assert!(e.refresh(0, &[], &[(0, &[f64::NAN; 75])]).is_err());
    assert!(e.refresh(1, &[("10", &moved)], &[]).is_err());
    assert_eq!(e.snapshot().generation(), 0);
    let q = [("15".into(), false), ("10".into(), true)];
    assert_eq!(e.source().price(&q, 0).unwrap(), frozen);
    let mut weight = [1.; 75];
    weight[64] = 0.0;
    let x = e.refresh(0, &[("10", &moved)], &[(0, &weight)]).unwrap();
    assert_eq!(x.affected(), [0, 1, 2]);
    assert_eq!(e.source().price(&q, 0).unwrap().joint[2], 0.0);
    reader.join().unwrap();
}
