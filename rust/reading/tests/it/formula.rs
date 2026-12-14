//! Exact rational payoff-graph separation, oblique polyhedral faces, tie sensitivity,
//! and joint alternative separation (zero static grammar tables).
use exact::{amount::ScalarExpr as E, num::Q};
use reading::{
    calendar::Day,
    corpus::Document,
    formula::{
        alternatives::separate as separate_alternatives,
        image::{fiber, VersionSpace},
        separate::witness,
        Bindings, Clock, Flow, FlowKey, Graph, Requirement, ValueExpr,
    },
    quantity::quantity,
    source_text::PassageText,
};
use std::collections::BTreeSet;
use std::sync::Arc;

fn q(s: &str) -> Q {
    quantity(s).expect("rational")
}

fn v(x: &str) -> ValueExpr {
    E::Input { name: x.into() }
}

fn c(x: &str) -> ValueExpr {
    E::Const { value: q(x) }
}

fn le(a: ValueExpr, b: ValueExpr) -> ValueExpr {
    E::IfLe {
        a: Box::new(a),
        b: Box::new(b),
        when_le: Box::new(c("1")),
        otherwise: Box::new(c("0")),
    }
}

fn key(obligation: &str, due: Clock) -> FlowKey {
    FlowKey {
        obligation: obligation.into(),
        asset: (b"asset".to_vec(), b"USD".to_vec()),
        observation: Clock::Event("valuation".into()),
        due,
    }
}

fn evidence(text: &str) -> Vec<PassageText> {
    let doc = Document::field(b"layer", b"terms", Arc::from(text.as_bytes())).expect("doc");
    vec![doc.passage(0..text.len()).expect("span").into()]
}

fn digital_graph(k: FlowKey, tie_amount: &str) -> Graph {
    let ev = evidence("Digital payoff at return >= -0.25.");
    let x = v("return");
    let knot = c("-0.25");
    Graph {
        requirements: vec![Requirement {
            obligation: k.obligation.clone(),
            when: c("1"),
            evidence: ev.clone(),
        }],
        flows: vec![Flow {
            key: k,
            when: c("1"),
            amount: E::IfLe {
                a: Box::new(knot.clone()),
                b: Box::new(x.clone()),
                when_le: Box::new(E::IfLe {
                    a: Box::new(x),
                    b: Box::new(knot),
                    when_le: Box::new(c(tie_amount)),
                    otherwise: Box::new(c("1250")),
                }),
                otherwise: Box::new(c("750")),
            },
            evidence: ev,
        }],
    }
}

#[test]
fn curves_agreeing_on_open_intervals_still_separate_at_an_exact_tie() {
    let k = key("maturity", Clock::Scheduled(Day::new(2026, 12, 31).unwrap()));
    let g = digital_graph(k.clone(), "1250");
    let rival = digital_graph(k.clone(), "750");

    assert!(g.separate(&g, &[], &Bindings::new()).unwrap().is_none());

    let x = v("return");
    let knot = c("-0.25");
    let mut forced = vec![le(x.clone(), knot.clone()), le(knot, x)];
    let tie = witness(&forced, &Bindings::new())
        .expect("domain")
        .expect("tie");
    assert!(g.evaluate(&tie).expect("tie")[&k] == q("1250"));

    forced.push(le(v("return"), c("-0.2500000000001")));
    assert!(witness(&forced, &Bindings::new())
        .expect("no tie")
        .is_none());

    let diff = g
        .separate(&rival, &[], &Bindings::new())
        .expect("audit")
        .expect("boundary");
    assert!(diff.history["return"] == q("-0.25"));
    assert!(diff.left[&k] == q("1250") && diff.right[&k] == q("750"));
}

#[test]
fn incomparable_clocks_and_oblique_polyhedral_faces() {
    let sum = E::Add {
        a: Box::new(v("x")),
        b: Box::new(v("y")),
    };
    let dom = [
        le(sum.clone(), c("1")),
        le(c("1"), sum),
        le(v("x"), v("y")),
        le(v("y"), v("x")),
    ];
    let w = witness(&dom, &Bindings::new())
        .expect("project")
        .expect("feasible");
    assert!(w["x"] == q("0.5") && w["y"] == q("0.5"));
    assert!(witness(&dom, &Bindings::from([("x".into(), q("1"))]))
        .expect("project")
        .is_none());

    let g = digital_graph(key("maturity", Clock::Event("maturity".into())), "1250");
    let other = digital_graph(key("maturity", Clock::Event("later".into())), "1250");
    assert!(g
        .separate(&other, &[], &Bindings::new())
        .expect("audit")
        .is_some());

    let nonlinear = E::Mul {
        a: Box::new(v("x")),
        b: Box::new(v("y")),
    };
    assert!(witness(&[nonlinear], &Bindings::new()).is_err());
}

#[test]
fn equal_marginals_do_not_license_independent_readings_and_version_space_tracks_conflicts() {
    let pair = |a: bool, b: bool| {
        let mut g = Graph {
            requirements: vec![],
            flows: vec![],
        };
        for (name, high) in [("first", a), ("second", b)] {
            let k = key(name, Clock::Event("maturity".into()));
            let ev = evidence("paired leg");
            g.requirements.push(Requirement {
                obligation: name.into(),
                when: c("1"),
                evidence: ev.clone(),
            });
            g.flows.push(Flow {
                key: k,
                when: c("1"),
                amount: if high { c("1000") } else { c("500") },
                evidence: ev,
            });
        }
        g
    };
    let together = [pair(false, false), pair(true, true)];
    let apart = [pair(false, true), pair(true, false)];
    let diff = separate_alternatives(&together, &apart, &[], &Bindings::new())
        .expect("audit")
        .expect("dependence");
    assert!(diff.left.iter().all(|a| !diff.right.contains(a)));

    let mut reversed = together.clone();
    reversed.reverse();
    assert!(
        separate_alternatives(&reversed, &together, &[], &Bindings::new())
            .expect("permutation")
            .is_none()
    );

    let g = digital_graph(key("maturity", Clock::Event("maturity".into())), "1250");
    let latent = BTreeSet::from(["return".to_owned()]);
    let mut fit = VersionSpace::default();
    let family = [&g, &g];
    let (first, second) = fit
        .challenge(&family, &[], &Bindings::new(), &latent)
        .unwrap()
        .expect("joint counterexample");
    assert!(first.awards != second.awards);
    let invented = vec![first.awards[0].clone(), second.awards[1].clone()];
    assert!(fiber(&family, &invented, &[], &Bindings::new())
        .unwrap()
        .is_none());
    fit.observe(b"a".to_vec(), &family, &first.awards, &[], &Bindings::new())
        .unwrap();
    fit.observe(b"b".to_vec(), &family, &second.awards, &[], &Bindings::new())
        .unwrap();
    assert_eq!(fit.conflict().unwrap().unwrap().len(), 2);
    assert!(fit.revoke(b"b") && fit.conflict().unwrap().is_none());
}
