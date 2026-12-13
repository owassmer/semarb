//! Traces and controlling declarations have separate origins. Nothing
//! here treats a predicted illustration as a contractual guarantee.
use exact::num::Q;
use reading::{
    corpus::Document,
    formula::{
        synthesis::{Model, Solutions, Source, Training, Trial},
        Bindings, Clock, FlowKey, Graph, Requirement, ValueExpr,
    },
    quantity::quantity,
    safetensors::hex,
    source_text::SourceText,
};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
const TERMS: &str = include_str!("fixtures/formula/monthly.txt");
fn q(s: &str) -> Q {
    quantity(s).expect("rational")
}
fn src(text: &str) -> Source {
    let d = Document::field(b"disclosure", b"terms", text.as_bytes().into()).unwrap();
    Source::read(&[&SourceText::read(&d).unwrap()]).unwrap()
}
fn port(name: &str) -> FlowKey {
    FlowKey::scheduled(
        name.into(),
        (b"asset".to_vec(), b"USD".to_vec()),
        Clock::Event("determination".into()),
        Clock::Event("payment".into()),
    )
}
fn history(value: &str) -> Bindings {
    Bindings::from([("return".into(), q(value))])
}
fn one(x: &str, y: &str) -> Trial {
    Trial {
        history: history(x),
        awards: BTreeMap::from([(port("maturity"), q(y))]),
    }
}
fn evidence() -> Vec<Trial> {
    // SEC accession 0001104659-26-101198, ILLUSTRATIVE EXAMPLES, first
    // schedule. No prior automatic call and no unpaid earlier coupons.
    assert_eq!(
        hex(&Sha256::digest(TERMS.as_bytes()).into()),
        "f13a9ad33f33542d9a7751290bbefb9d2c31e0871dcd8f39c80f10aaf30b51ea"
    );
    [
        ("1", "1010.34"),
        ("0.75", "1010.34"),
        ("0.50", "1010.34"),
        ("0.25", "1010.34"),
        ("0", "1010.34"),
        ("-0.10", "1010.34"),
        ("-0.20", "1010.34"),
        ("-0.30", "1000"),
        ("-0.40", "1000"),
        ("-0.401", "599"),
        ("-0.50", "500"),
        ("-0.75", "250"),
        ("-0.90", "100"),
        ("-1", "0"),
    ]
    .iter()
    .map(|(x, y)| one(x, y))
    .collect()
}
#[test]
fn synthesize_without_a_parse_then_issue_without_the_table() -> Result<(), String> {
    let src = src(TERMS);
    let mut training = Training::default();
    let trials = evidence();
    let solved = training.induce(src.clone(), &trials)?;
    assert!(!solved.graphs.is_empty());
    assert!(training.induce(src.clone(), &trials).is_err());
    let trained = training.fit(6)?;
    let bytes = trained.bytes()?;
    let digest = Sha256::digest(&bytes).into();
    let net = Model::install(&bytes, digest)?;
    let mut damaged = bytes.clone();
    damaged[0] ^= 1;
    assert!(Model::install(&damaged, digest).is_err());
    let k = port("maturity");
    let read = net.read(&src, std::slice::from_ref(&k))?;
    let predicted = &read.first().ok_or("unbound student")?.graph;
    for t in &trials {
        assert!(predicted.evaluate(&t.history)? == t.awards);
    }
    assert!(predicted.evaluate(&history("-0.45"))?[&k] == q("550"));
    assert!(net.read(&src, &[port("other")])?.is_empty());
    let mut foreign = k.clone();
    foreign.asset.1 = b"EUR".to_vec();
    assert!(net.read(&src, &[foreign])?.is_empty());
    let mut incomplete = Graph {
        requirements: vec![Requirement {
            obligation: k.obligation.clone(),
            when: ValueExpr::Const { value: Q::one() },
            evidence: predicted.requirements[0].evidence.clone(),
        }],
        flows: vec![],
    };
    let composed = net.complete(
        &src,
        std::slice::from_ref(&k),
        &incomplete,
        &[],
        &Bindings::new(),
    )?;
    assert_eq!(composed.candidates.len(), 1);
    assert!(composed.candidates[0].inferred.is_some());
    // A source obligation at the equality singleton contradicts the
    // proposal. No arithmetic average of the two payments is justified.
    let mut rival = predicted.flows[0].clone();
    rival.amount = ValueExpr::Const { value: q("0") };
    let x = ValueExpr::Input {
        name: "return".into(),
    };
    let c = |value| ValueExpr::Const { value };
    let le = |a, b| ValueExpr::IfLe {
        a: Box::new(a),
        b: Box::new(b),
        when_le: Box::new(c(Q::one())),
        otherwise: Box::new(c(Q::zero())),
    };
    rival.when = ValueExpr::Least {
        a: Box::new(le(x.clone(), c(q("-0.40")))),
        b: Box::new(le(c(q("-0.40")), x)),
    };
    incomplete.flows.push(rival);
    let denied = net.complete(&src, &[k], &incomplete, &[], &Bindings::new())?;
    assert!(
        denied.candidates.is_empty() && denied.conflicts.values().any(|h| *h == history("-0.40"))
    );
    let mut reversed = trials.clone();
    reversed.reverse();
    let mut other = Training::default();
    other.induce(src.clone(), &reversed)?;
    assert_eq!(other.fit(6)?.bytes()?, bytes);
    assert!(other.refine(&src, one("-0.40", "0")).is_err());
    assert!(other.fit(6).is_err());
    assert!(training.revoke(&src) && !training.revoke(&src));
    Ok(())
}
#[test]
fn conflicting_labels_withdraw_both_positive_and_negative_support() -> Result<(), String> {
    let mut training = Training::default();
    let original = src(TERMS);
    training.induce(original, &evidence())?;
    let baseline = training.fit(2)?.bytes()?;
    let changed = src(&format!("{TERMS}\nAmended terms.\n"));
    training.induce(changed.clone(), &evidence())?;
    assert_ne!(baseline, training.fit(2)?.bytes()?);
    assert!(training.refine(&changed, one("1", "0")).is_err());
    assert_eq!(baseline, training.fit(2)?.bytes()?);
    assert!(training.revoke(&changed));
    assert_eq!(baseline, training.fit(2)?.bytes()?);
    Ok(())
}

#[test]
fn installed_completion_follows_the_public_cut_and_retracts_on_withdrawal() -> Result<(), String> {
    use exact::{
        name::{Agreement, Quantity, Scoped, Source as Id},
        schema::{Param, ParamValue},
        text::Text,
    };
    use reading::{
        corpus::{Closure, Corpus, Rulebook},
        governing::Public,
    };
    use view::{scoped_key, Event, Stamp, View};
    let mut training = Training::default();
    training.induce(src(TERMS), &evidence())?;
    let model = training.fit(6)?;
    let id = Agreement::of(Scoped::of(b"test layer", b"monthly"));
    let source = Id::of(Scoped::of(b"SEC layer", b"000110465926101198"));
    let mut view = View::new();
    view.apply(
        0,
        Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        },
        &Event::ListingDeclared {
            listing: id.clone(),
            constituting_source: source.clone(),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"pricing supplement")),
                value: ParamValue::Inline {
                    source: source.clone(),
                    text: Text::from_bytes(TERMS.as_bytes()),
                },
            }],
            legs: vec![],
        },
    );
    let doc = Document::field(
        source.id().registry(),
        source.id().code(),
        TERMS.as_bytes().into(),
    )
    .unwrap();
    let version = doc.version().clone();
    let mut corpus = Corpus::default();
    let mut reader = Public::default();
    let k = port("maturity");
    let compile = |_: &Rulebook<'_>, scope: &Closure<'_>| {
        let d = scope.document(&version).map_err(|e| e.to_string())?;
        let provision = Graph {
            requirements: vec![Requirement {
                obligation: k.obligation.clone(),
                when: ValueExpr::Const { value: Q::one() },
                evidence: vec![d
                    .passage(0..d.bytes().len())
                    .map_err(|e| e.to_string())?
                    .into()],
            }],
            flows: vec![],
        };
        model
            .in_scope(
                scope,
                std::slice::from_ref(&k),
                &provision,
                &[],
                &Bindings::new(),
            )?
            .consensus()
    };
    let key = scoped_key(id.id());
    let first = reader.refresh_with(&view, &corpus, std::slice::from_ref(&id), &[], compile)?;
    assert!(first.faults.contains_key(&key));
    corpus.file(doc, vec![]).unwrap();
    let changed = [scoped_key(source.id())];
    let added = reader.refresh_with(&view, &corpus, &[], &changed, compile)?;
    assert_eq!(added.updated.as_slice(), std::slice::from_ref(&key));
    let reading = reader.get(&key).ok_or("unfiled projection")?;
    assert!(!reading.issuer_established() && reading.cut == view.cut());
    assert!(reader.evaluate(&history("-0.401"))?[&key][&k] == q("599"));
    corpus.withdraw(&version);
    reader.refresh_with(&view, &corpus, &[], &changed, compile)?;
    assert!(reader.get(&key).is_none());
    Ok(())
}

#[test]
fn order_of_evidence_cannot_resolve_an_unobserved_boundary() -> Result<(), String> {
    let src = src(TERMS);
    let mut trials = evidence();
    let independent = trials.remove(8);
    let mut training = Training::default();
    let before = training.induce(src.clone(), &trials)?;
    let k = port("maturity");
    let gap = |a: &BTreeMap<FlowKey, Q>, b: &BTreeMap<FlowKey, Q>| a[&k].sub(&b[&k]).abs();
    let question = before
        .challenge(&[], &independent.history, gap)?
        .ok_or("no rival")?;
    assert!(question.value.is_positive());
    // Choose only from executable interventions (here the withheld
    // independent row). The caller sees the entire joint response, not
    // a count of agreeing syntactic variants. No answer is supplied.
    let selected = reading::formula::synthesis::rank_questions(
        &before.graphs,
        &[],
        &Bindings::new(),
        |h, awards| {
            assert_eq!(awards.len(), before.graphs.len());
            Ok(if h == &independent.history {
                Q::one()
            } else {
                Q::zero()
            })
        },
    )?
    .ok_or("no distinguishing intervention")?;
    assert!(selected.history == independent.history && selected.value == Q::one());
    assert!(reading::formula::synthesis::rank_questions(
        &before.graphs,
        &[ValueExpr::Const { value: Q::zero() }],
        &Bindings::new(),
        |_, _| Ok(Q::one())
    )
    .is_err());
    let after = training.refine(&src, independent.clone())?;
    assert!(after.challenge(&[], &independent.history, gap)?.is_none());
    assert!(before.challenge(&[], &independent.history, gap)?.is_some());
    Ok(())
}
#[test]
fn inventory_is_joint_zero_is_distinct_from_inactivity() -> Result<(), String> {
    // Counterfactual labels, two clocks, original terms. The teacher is
    // not handed the coupling or an operator tree.
    let source = src(TERMS);
    let a = port("a");
    let mut b = port("b");
    b.due = Clock::Event("later".into());
    let mut rows = vec![];
    for x in ["-1", "-0.5", "0", "0.5", "1"] {
        for y in ["-1", "0", "1"] {
            let mut h = history(x);
            h.insert("other".into(), q(y));
            let mut awards = BTreeMap::from([(a.clone(), q("1000").mul(&Q::one().add(&q(x))))]);
            if !q(y).is_negative() {
                awards.insert(b.clone(), Q::zero());
            }
            rows.push(Trial { history: h, awards });
        }
    }
    let results = Solutions::synthesize(&source, &[b.clone(), a.clone()], &rows)?;
    assert!(results.graphs.iter().all(|g| g.ports().len() == 2));
    assert!(Solutions::synthesize(&source, std::slice::from_ref(&a), &rows).is_err());
    let mut t = Training::default();
    t.induce(source.clone(), &rows)?;
    let model = t.fit(6)?;
    let direct = model.read(&source, &[a.clone(), b.clone()])?;
    let reverse = model.read(&source, &[b, a])?;
    assert!(!direct.is_empty() && direct[0].graph == reverse[0].graph);
    for sample in rows {
        assert!(direct[0].graph.evaluate(&sample.history)? == sample.awards);
    }
    Ok(())
}
