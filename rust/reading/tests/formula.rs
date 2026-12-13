use exact::{amount::ScalarExpr as E, num::Q};
use reading::{
    combination::authority::Day,
    corpus::Document,
    formula::{
        history::{coordinate, Monitoring, Units},
        separate::witness,
        Bindings, Clock, FlowKey, Grammar, Graph, Terms, ValueExpr,
    },
    quantity::quantity,
    source_text::SourceText,
};
use std::{collections::BTreeMap, sync::Arc};
#[path = "formula/dates.rs"]
mod dates;

const EXTREMA: &str = include_str!("fixtures/formula/extrema.txt");
const MONITOR: &str = include_str!("fixtures/formula/monitor.txt");
const DIGITAL: &str = include_str!("fixtures/formula/digital.txt");
const DELIVERY: &str = include_str!("fixtures/formula/delivery.txt");
const MONTHLY: &str = include_str!("fixtures/formula/monthly.txt");
#[test]
fn two_local_bases_are_not_one_return_and_two_mentions_are_not_two_choices() {
    // Intervention on the disclosed quotient and guard/amount patterns in
    // the issuer controls. The two measurements have different bases.
    let input="Blue Change: (Blue Final - Blue Initial) / Blue Initial\nAmber Change: (Amber Final - Amber Initial) / Amber Initial\nIf the Blue Change is greater than zero: $1,000 + ($1,000 × Amber Change)\n";
    let terms = read(input);
    terms.check().expect("joint clauses");
    let g = terms.maturity(key(), &Bindings::new()).expect("joint");
    let ports = g.ports();
    assert_eq!(ports.len(), 2);
    let mut h = Bindings::new();
    for name in ports {
        let tag: serde_json::Value = serde_json::from_str(name).expect("named definition");
        h.insert(
            name.to_owned(),
            if tag[1][0] == "blue" {
                q("0.1")
            } else {
                q("-0.2")
            },
        );
    }
    assert!(g.evaluate(&h).expect("positive blue")[&key()] == q("800"));
    let conflict = input
        .replace("Amber Change:", "Blue Change:")
        .replace("× Amber Change", "× Blue Change");
    let doc = Document::field(
        b"layer",
        b"paired definitions",
        Arc::from(conflict.as_bytes()),
    )
    .expect("text");
    let source = SourceText::read(&doc).expect("source");
    let grammar = Grammar::published().expect("training");
    let forest = grammar.read(&source, 1).expect("forest");
    let roots = forest.maximal("award");
    assert_eq!(roots.len(), 1);
    assert!(forest.lower(roots[0], &BTreeMap::new()).is_err());
    let mut results = std::collections::BTreeSet::new();
    let mut count = 0;
    forest
        .readings(&roots, |ps| {
            count += 1;
            let keys = ps[0].expression.inputs();
            assert_eq!(keys.len(), 1);
            results.insert(keys.first().expect("key").to_string());
            Ok(())
        })
        .expect("coupled parses");
    assert_eq!((count, results.len()), (2, 2));
}
fn units() -> Units {
    Units {
        cash: (b"asset".to_vec(), b"USD".to_vec()),
        securities: BTreeMap::from([("GE UN".into(), (b"Bloomberg".to_vec(), b"GE UN".to_vec()))]),
    }
}
fn key() -> FlowKey {
    FlowKey::scheduled(
        "maturity".into(),
        units().cash,
        Clock::Event("valuation".into()),
        Clock::Event("maturity".into()),
    )
}
fn read(text: &str) -> Terms {
    let doc =
        Document::field(b"layer", b"filing", Arc::from(text.as_bytes())).expect("archived text");
    let source = SourceText::read(&doc).expect("source");
    let terms = Grammar::published()
        .expect("fit")
        .extract(&source)
        .expect("extract");
    for s in &terms.sites {
        for cite in &s.provision.evidence {
            assert!(!source.text_at(cite).expect("cited span").is_empty());
        }
    }
    terms
}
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
fn point(g: &Graph, s: &str) -> Bindings {
    g.ports().into_iter().map(|x| (x.into(), q(s))).collect()
}
fn amount(g: &Graph, env: &Bindings, day: Day, s: &str) {
    let out = g.evaluate(env).expect("determination");
    let a = out
        .iter()
        .filter(|(k, _)| k.due == Clock::Scheduled(day))
        .map(|(_, v)| v)
        .collect::<Vec<_>>();
    assert_eq!(a.len(), 1);
    assert!(*a[0] == q(s));
}
#[test]
fn missing_ancestor_is_not_a_complete_partition() {
    for text in [
        EXTREMA.replace(
            "If a One Star Event has not occurred and",
            "If an Independent Event occurs instead",
        ),
        EXTREMA.replace("One Star Event occurs if", "One Star Event might occur if"),
        EXTREMA.replace("$18.92 per", "$18.93 per"),
        EXTREMA.replace(
            "$1,000 + ($1,000 × Reference Return of the Worst Performing Underlying)",
            "$1,000 + (Unbound)",
        ),
    ] {
        assert!(read(&text).check().is_err());
    }
    let t = read(EXTREMA);
    t.check().expect("linked");
    assert_eq!(t.layout.names.len(), 3);
    let a = Bindings::from([("arrears".into(), Q::zero())]);
    let (g, d) = t.extremal_maturity(key(), &a).expect("joint graph");
    let mut flat = read(EXTREMA);
    flat.redemption.scopes.clear();
    flat.redemption.exceptions.clear();
    flat.sites.retain(|s| s.kind != "hit");
    let rival = flat.maturity(key(), &a).expect("isolated inner clauses");
    let fixed = Bindings::from([("return".into(), q("-0.51"))]);
    let w = g
        .separate(&rival, &d, &fixed)
        .expect("separation")
        .expect("different");
    // No hand-authored response choices: ask the graph itself which
    // unresolved dimensions can change the payment in this history.
    let latent = std::collections::BTreeSet::from(["best-return".to_string()]);
    let mut fit = reading::formula::image::VersionSpace::default();
    let family = [&g, &g];
    let (first, second) = fit
        .challenge(&family, &d, &fixed, &latent)
        .unwrap()
        .expect("joint counterexample");
    assert!(first.awards[0] == first.awards[1] && second.awards[0] == second.awards[1]);
    assert!(first.awards != second.awards);
    assert!(first.history["return"] == second.history["return"]);
    let invented = vec![first.awards[0].clone(), second.awards[1].clone()];
    assert!(
        reading::formula::image::fiber(&family, &invented, &d, &fixed)
            .unwrap()
            .is_none()
    );
    let mut images = vec![];
    fit.predict(&family, &d, &fixed, |r| {
        assert!(r.variation.is_none());
        if !images.contains(&r.sample.awards) {
            images.push(r.sample.awards);
        }
        Ok(())
    })
    .unwrap();
    assert_eq!(images.len(), 2);
    let id = b"first".to_vec();
    for _ in 0..2 {
        fit.observe(id.clone(), &family, &first.awards, &d, &fixed)
            .unwrap();
    }
    assert!(fit
        .challenge(&family, &d, &fixed, &latent)
        .unwrap()
        .is_none());
    fit.observe(b"second".to_vec(), &family, &second.awards, &d, &fixed)
        .unwrap();
    assert_eq!(fit.conflict().unwrap().unwrap().len(), 2);
    assert!(fit.revoke(b"second") && fit.conflict().unwrap().is_none());
    assert!(
        fit.revoke(&id)
            && fit
                .challenge(&family, &d, &fixed, &latent)
                .unwrap()
                .is_some()
    );
    assert!(!w.history["best-return"].is_negative());
    assert!(w.left[&key()] == q("1000") && w.right[&key()] == q("490"));
    assert!(g
        .separate(&rival, &d, &Bindings::from([("return".into(), q("-0.50"))]))
        .expect("tie")
        .is_none());
    let mut broken = g.clone();
    broken.flows.retain(|x| x.amount == g.flows[0].amount);
    assert!(broken.audit(&d, &a).expect("missing branch").is_some());
}
#[test]
fn trading_history_and_current_extremum_are_independent() {
    let t = read(MONITOR);
    t.check().expect("linked");
    assert_eq!(t.layout.dates.len(), 15);
    let assumptions = Bindings::from([
        ("coupon-level".into(), q("0.7")),
        ("strike".into(), q("0.65")),
    ]);
    let (g, d) = t.extremal_maturity(key(), &assumptions).expect("monitor");
    let rival = t
        .maturity(
            key(),
            &Bindings::from([
                ("trigger-event".into(), Q::zero()),
                ("coupon-level".into(), q("0.7")),
            ]),
        )
        .expect("no breach");
    let fixed = Bindings::from([("return".into(), q("-0.30"))]);
    let w = g
        .separate(&rival, &d, &fixed)
        .expect("separation")
        .expect("counterexample");
    assert!(w.history["prior-minimum"].sub(&q("-0.35")).is_negative());
    assert!(w.left[&key()] == q("713.61") && w.right[&key()] == q("1013.61"));
    let extra = Day::new(2026, 10, 1).expect("date");
    let mut calendar = Monitoring {
        trading_days: t
            .layout
            .dates
            .iter()
            .map(|r| r.observation)
            .chain([extra])
            .collect(),
        excluded: Default::default(),
    };
    let path = t.history(&units(), Some(&calendar)).expect("path");
    let mut history = point(&path, "-0.20");
    let due = t.layout.dates[14].payment;
    amount(&path, &history, due, "1013.61");
    history.insert(coordinate(extra, "XLE"), q("-0.40"));
    amount(&path, &history, due, "813.61");
    calendar.excluded.insert((extra, "XLE".into()));
    amount(
        &t.history(&units(), Some(&calendar)).expect("disruption"),
        &history,
        due,
        "1013.61",
    );
    let pricing = Day::new(2026, 8, 28).expect("pricing");
    calendar.trading_days.insert(pricing);
    assert!(t.history(&units(), Some(&calendar)).is_err());
    calendar.trading_days.remove(&pricing);
    calendar.trading_days.remove(&extra);
    assert!(t.history(&units(), Some(&calendar)).is_err());
}
#[test]
fn schedule_and_obligations_from_separate_original_layers() {
    let grammar = Grammar::published().unwrap();
    let cut = MONTHLY.split_once("Payment at Maturity:").unwrap().0.len();
    let doc = |code: &[u8], text: &str| {
        Document::field(b"layer", code, Arc::from(text.as_bytes())).unwrap()
    };
    let a = doc(b"economics", &MONTHLY[..cut]);
    let b = doc(b"schedule", &MONTHLY[cut..]);
    let original = read(MONTHLY).history(&units(), None).unwrap();
    let compile = |docs: &[&Document]| grammar.assemble(docs)?.history(&units(), None);
    assert!(compile(&[&a]).is_err() && compile(&[&b]).is_err());
    let joined = compile(&[&b, &a]).unwrap();
    assert!(compile(&[&a, &b, &a]).unwrap() == joined);
    for x in ["-0.90", "-0.4", "-0.20", "0", "0.4"] {
        let h = point(&original, x);
        assert!(original.evaluate(&h).unwrap() == joined.evaluate(&h).unwrap());
    }
    let changed = doc(b"economics", &MONTHLY[..cut].replace("$10.34", "$10.35"));
    assert!(compile(&[&a, &b, &changed]).is_err());
}

#[test]
fn dated_memory_and_early_extinction() {
    for (text, n) in [(EXTREMA, 24), (MONTHLY, 36)] {
        let t = read(text);
        t.check().expect("linked");
        assert_eq!(t.layout.dates.len(), n);
        let path = t.history(&units(), None).expect("path");
        let mut h = point(&path, "-0.90");
        let call = t
            .layout
            .dates
            .iter()
            .position(|d| d.callable)
            .expect("call");
        assert!(call > 0);
        for name in &t.layout.names {
            h.insert(
                coordinate(t.layout.dates[call].observation, name),
                Q::zero(),
            );
        }
        let awards = path.evaluate(&h).expect("flows");
        assert_eq!(awards.len(), 1);
        let (k, p) = awards.first_key_value().expect("redemption");
        assert_eq!(k.due, Clock::Scheduled(t.layout.dates[call].payment));
        let coupon = &t.fixed["coupon"];
        assert!(
            *p == q("1000").add(&coupon.mul(&Q::from_u64(u64::try_from(call + 1).expect("count"))))
        );
        for name in &t.layout.names {
            h.insert(coordinate(t.layout.dates[1].observation, name), Q::one());
        }
        let flows = path.evaluate(&h).expect("no pre-call");
        assert_eq!(flows.len(), 2);
        assert!(flows[k].add(&coupon.mul(&q("2"))) == *p);
        assert!(flows.first_key_value().is_some());
    }
}
#[test]
fn fractional_delivery_is_not_a_cash_redemption() {
    let t = read(DELIVERY);
    t.check().expect("linked");
    assert_eq!(t.layout.dates.len(), 6);
    let path = t.history(&units(), None).expect("path");
    let h = point(&path, "-0.50");
    let paid = path.evaluate(&h).expect("delivery");
    assert_eq!(paid.len(), 2);
    for (key, v) in paid {
        if key.asset == units().cash {
            assert!(v == q("0.8642").mul(&q("180.32")));
        } else {
            assert!(key.asset == units().securities["GE UN"] && v == q("13"));
        }
    }
    let mut unbound = units();
    unbound.securities.clear();
    assert!(t.history(&unbound, None).is_err());
}
#[test]
fn a_curve_can_agree_on_open_intervals_and_differ_only_at_a_tie() {
    let t = read(DIGITAL);
    let g = t.maturity(key(), &Bindings::new()).expect("digital");
    let mut rival = g.clone();
    rival.flows.reverse();
    assert!(g
        .separate(&rival, &[], &Bindings::new())
        .expect("order")
        .is_none());
    let x = v("return");
    let knot = c("-0.25");
    let mut forced = vec![le(x.clone(), knot.clone()), le(knot, x)];
    let tie = witness(&forced, &Bindings::new())
        .expect("domain")
        .expect("tie");
    assert!(g.evaluate(&tie).expect("tie")[&key()] == q("1250"));
    forced.push(le(v("return"), c("-0.2500000000001")));
    assert!(witness(&forced, &Bindings::new())
        .expect("no tie")
        .is_none());
    for f in &mut rival.flows {
        f.amount = E::IfLe {
            a: Box::new(v("return")),
            b: Box::new(c("-0.25")),
            when_le: Box::new(E::IfLe {
                a: Box::new(c("-0.25")),
                b: Box::new(v("return")),
                when_le: Box::new(c("750")),
                otherwise: Box::new(f.amount.clone()),
            }),
            otherwise: Box::new(f.amount.clone()),
        };
    }
    let diff = g
        .separate(&rival, &[], &Bindings::new())
        .expect("audit")
        .expect("boundary");
    assert!(diff.history["return"] == q("-0.25"));
}
#[test]
fn incomparable_clocks_and_oblique_faces() {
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
    let t = read(DIGITAL);
    let g = t.maturity(key(), &Bindings::new()).expect("digital");
    let mut other = g.clone();
    for f in &mut other.flows {
        f.key.due = Clock::Event("later".into());
    }
    assert!(g
        .separate(&other, &[], &Bindings::new())
        .expect("audit")
        .is_some());
    let e = E::Mul {
        a: Box::new(v("x")),
        b: Box::new(v("y")),
    };
    assert!(witness(&[e], &Bindings::new()).is_err());
}
#[test]
fn equal_marginals_do_not_license_independent_readings() {
    use reading::formula::alternatives::separate;
    let t = read(EXTREMA);
    let pair = |a: bool, b: bool| {
        let mut g = Graph {
            requirements: vec![],
            flows: vec![],
        };
        for (k, hit) in [("first", a), ("second", b)] {
            let mut basis = key();
            basis.obligation = k.into();
            let values = Bindings::from([
                ("trigger-event".into(), Q::from_u64(u64::from(hit))),
                ("arrears".into(), Q::zero()),
            ]);
            let h = t.maturity(basis, &values).expect("conditional");
            g.flows.extend(h.flows);
            g.requirements.extend(h.requirements);
        }
        g
    };
    let together = [pair(false, false), pair(true, true)];
    let apart = [pair(false, true), pair(true, false)];
    let obs = Bindings::from([("return".into(), q("-0.51"))]);
    let d = separate(&together, &apart, &[], &obs)
        .expect("audit")
        .expect("dependence");
    assert!(d.left.iter().all(|a| !d.right.contains(a)));
    let mut reversed = together.clone();
    reversed.reverse();
    assert!(separate(&reversed, &together, &[], &obs)
        .expect("permutation")
        .is_none());
}
#[test]
fn issuer_cells_independently_reconstruct_joint_graph() {
    for (text, prior, amount) in [(MONITOR, true, "13.61"), (EXTREMA, false, "18.92")] {
        let t = read(text);
        let (graph, domain) = t
            .extremal_maturity(
                key(),
                &if prior {
                    Bindings::from([
                        ("coupon-level".into(), q("0.70")),
                        ("strike".into(), q("0.65")),
                    ])
                } else {
                    Bindings::from([("arrears".into(), Q::zero())])
                },
            )
            .expect("extrema");
        for x in -100..=100 {
            for y in [-100, -51, -50, -36, -35, -30, -1, 0, 1, 100] {
                let a = q(&format!("{x}/100"));
                let b = q(&format!("{y}/100"));
                let h = Bindings::from([
                    ("return".into(), a.clone()),
                    (
                        (if prior {
                            "prior-minimum"
                        } else {
                            "best-return"
                        })
                        .into(),
                        b,
                    ),
                ]);
                if !prior && x > y {
                    assert!(witness(&domain, &h).expect("order").is_none());
                    continue;
                }
                let principal = if prior {
                    if x.min(y) < -35 && x < 0 {
                        q("1000").mul(&Q::one().add(&a))
                    } else {
                        q("1000")
                    }
                } else if y < 0 && x < -50 {
                    q("1000").mul(&Q::one().add(&a))
                } else {
                    q("1000")
                };
                let award = if x >= if prior { -30 } else { -50 } {
                    principal.add(&q(amount))
                } else {
                    principal
                };
                assert!(graph.evaluate(&h).expect("active")[&key()] == award);
            }
        }
    }
}
