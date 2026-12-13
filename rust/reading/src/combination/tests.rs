//! Exact expression tests use actual published provisions. Synthetic worlds,
//! amendments and restrictions are counterfactuals on the cited inputs.
use super::evaluate;
use super::{
    authority::Day,
    circuit::{Builder, Field, Sort},
    induction::Reader,
    network::{Binding, Instance, Network},
    selection::{Collection, Declaration, Leg, Limits, Outcome},
    terms::{Clock, Parameters, Plan, Program, Temporal},
    timeline::{Cut, History, Mandate, Revision, RevisionWindow, Status},
};
use crate::{
    corpus::{Corpus, Document},
    quantity::numeral,
    source_text::SourceText,
};
use evaluate::{evaluate, Action};
use exact::num::Q;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    sync::{Arc, OnceLock},
};

fn training() -> Vec<String> {
    include_str!("../../tests/fixtures/combination/training.jsonl")
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect()
}
fn held() -> Vec<String> {
    serde_json::from_str(include_str!("../../tests/fixtures/combination/held.json")).unwrap()
}
fn reader() -> &'static Reader {
    static R: OnceLock<Reader> = OnceLock::new();
    R.get_or_init(|| Reader::fit(&training()).unwrap())
}
fn doc(body: &str) -> Document {
    Document::field(b"public filing", b"criterion", Arc::from(body.as_bytes())).unwrap()
}
fn parse(d: &Document) -> Plan {
    let text = SourceText::read(d).unwrap();
    let read = reader().read(&text).unwrap();
    match read.plan() {
        Ok(plan) => plan,
        Err(e) => panic!("{e}: {:?}", read.roles().keys()),
    }
}
fn plan(index: usize) -> Plan {
    parse(&doc(&training()[index]))
}
fn program(plan: &Plan, n: usize, m: Option<usize>) -> Program {
    let image = plan
        .compile(Parameters {
            arity: n,
            misses: m,
        })
        .unwrap();
    assert!(matches!(
        image.validate(),
        exact::certificate::Verdict::Established { .. }
    ));
    image
}
fn q(s: &str) -> Q {
    numeral(s.as_bytes()).unwrap()
}
fn normal() -> BTreeMap<&'static str, Q> {
    BTreeMap::from([
        ("component-eligibility-established", Q::one()),
        ("review-in-progress", Q::zero()),
        ("review-ruling-issued", Q::zero()),
        ("outcome-impossible", Q::zero()),
        ("special-determination", Q::zero()),
    ])
}
fn run(p: &Program, values: &[&str], facts: &BTreeMap<&str, Q>) -> Result<Action, String> {
    let inputs = values
        .iter()
        .map(|s| if s.is_empty() { None } else { Some(q(s)) })
        .collect::<Vec<_>>();
    let rows = evaluate(p, &inputs, facts)?;
    let [(_, action)] = rows.as_slice() else {
        return Err("competing criteria".into());
    };
    Ok(action.clone())
}
fn paid(p: &Program, values: &[&str], yes: &str, no: &str) {
    let Action::Pay(a, b) = run(p, values, &normal()).unwrap() else {
        panic!("did not pay")
    };
    assert!(a == q(yes));
    if !no.is_empty() {
        assert!(b == Some(q(no)));
    }
}

#[test]
fn published_rank_examples_and_every_cutoff_tie() {
    let rule = plan(0);
    let p = program(&rule, 5, Some(1));
    paid(&p, &["1", "1", "1", "1", "0"], "1", "0");
    paid(&p, &["0", "0", "", "", ""], "0", "1");
    // The rounded-prefix product is 0.9604. Only the final product can be floored.
    paid(
        &p,
        &["0.99", "0.99", "0.99", "0.99", "0"],
        "0.9605",
        "0.0395",
    );
    let mut exceptional = normal();
    exceptional.insert("special-determination", Q::one());
    assert!(run(&p, &["1", "1", "1", "1", ""], &exceptional).is_err());
    exceptional.insert("special-award", q("0.42"));
    assert!(
        matches!(run(&p,&["1","1","1","1",""],&exceptional),Ok(Action::Pay(v,_)) if v==q("0.42"))
    );
    paid(&program(&rule, 3, Some(2)), &["0", "1", "0"], "1", "0");
    let p = program(&rule, 4, Some(1));
    paid(&p, &["1", "1", "1", ""], "1", "0");
    paid(&p, &["0.33", "0.33", "0.33", "0"], "0.0359", "0.9641");
    assert!(matches!(
        run(&p, &["1", "0.5", "0", ""], &normal()),
        Ok(Action::Wait)
    ));
    let p = program(&rule, 3, Some(1));
    paid(&p, &["0.5", "0", "1"], "0.5", "0.5");
    paid(&p, &["0.5", "0.5", "0.5"], "0.25", "0.75");
    paid(&p, &["0.009", "0.009", "0"], "0", "1");
    paid(&p, &["0.70", "0.70", "0.70"], "0.49", "0.51");
    assert!(rule
        .compile(Parameters {
            arity: 3,
            misses: None
        })
        .is_err());
    assert!(rule
        .compile(Parameters {
            arity: 3,
            misses: Some(3)
        })
        .is_err());
}

#[test]
fn arbitrary_arity_and_exact_sorting_without_padding() {
    use exact::num::{Cmp, Mag, PosMag, Sign};
    let rule = plan(0);
    // Independent integer oracle: one division at the end. Folding Q::mul in
    // a left chain on 257 fractions redundantly normalizes huge intermediates.
    let tick = PosMag::from_u64(10000).unwrap();
    for n in (2..=12).chain([17, 29, 64, 127, 134, 257]) {
        for m in [1, n / 2, n - 1] {
            let p = program(&rule, n, Some(m));
            for pivot in 0..n.min(7) {
                let values = (0..n)
                    .map(|i| {
                        Some(q(
                            ["0", "0.99", "0.99", "0.70", "1", "0.82", "0.5"][(i * 5 + pivot) % 7]
                        ))
                    })
                    .collect::<Vec<_>>();
                let mut ranked = values.iter().flatten().cloned().collect::<Vec<_>>();
                ranked.sort_by(|a, b| match a.compare(b) {
                    Cmp::Less => std::cmp::Ordering::Greater,
                    Cmp::Equal => std::cmp::Ordering::Equal,
                    Cmp::Greater => std::cmp::Ordering::Less,
                });
                let mut numer = tick.as_mag().clone();
                let mut denom = PosMag::one();
                for value in &ranked[..n - m] {
                    match value {
                        Q::Zero => {
                            numer = Mag::zero();
                            break;
                        }
                        Q::Of {
                            sign: Sign::Pos,
                            size,
                        } => {
                            numer = numer.mul(size.numer().as_mag());
                            denom = denom.mul(size.denom());
                        }
                        Q::Of {
                            sign: Sign::Neg, ..
                        } => panic!("negative input"),
                    }
                }
                let x = Q::from_ratio(Sign::Pos, numer.div_rem(&denom).quot, tick.clone());
                let result = evaluate(&p, &values, &normal()).unwrap();
                let [(_, Action::Pay(yes, _))] = result.as_slice() else {
                    panic!("no result")
                };
                assert!(*yes == x);
            }
        }
    }
}

#[test]
fn identical_headings_do_not_identify_settlement_or_priority() {
    let p = program(&plan(1), 2, Some(0));
    let other = program(&plan(2), 2, Some(0));
    let input = ["0.5555", "0.5"];
    paid(&other, &input, "0.27", "0.73");
    // Missing authority decision cannot become a product or a zero.
    assert!(run(&p, &input, &normal()).is_err());
    let mut facts = normal();
    facts.insert("fair-price-determined", Q::one());
    facts.insert("fair-price", q("0.41239"));
    assert!(matches!(run(&p,&input,&facts),Ok(Action::Pay(a,_)) if a==q("0.4123")));
    facts.insert("fair-price-determined", Q::zero());
    assert!(run(&p, &input, &facts).is_err());
    for (tie, expected) in [(Q::zero(), "0.2777"), (Q::one(), "0.2778")] {
        facts.insert("midpoint-up", tie);
        assert!(matches!(run(&p,&input,&facts),Ok(Action::Pay(a,_)) if a==q(expected)));
    }
    facts.insert("review-in-progress", Q::one());
    assert!(matches!(run(&p, &["0", ""], &facts), Ok(Action::Review)));
    assert!(run(&p, &["1.01", "0"], &facts).is_err());
    facts.insert("review-in-progress", Q::zero());
    facts.insert("review-ruling-issued", Q::one());
    assert!(run(&p, &["0", ""], &facts).is_err());
    facts.insert("ruling-yes", q("0.50"));
    facts.insert("ruling-no", q("0.50"));
    assert!(matches!(run(&p,&["0",""],&facts),Ok(Action::Pay(a,Some(b)))if a==q("0.50")&&b==a));
}

#[test]
fn different_clocks_same_nominal_product_and_conditional_termination() {
    let early = program(&plan(3), 2, None);
    let ordinary = program(&parse(&doc(&held()[1])), 2, None);
    for p in [&early, &ordinary] {
        paid(p, &["0.83", "0.5"], "0.41", "");
    }
    paid(&early, &["0", ""], "0", "");
    assert!(matches!(
        run(&ordinary, &["0", ""], &normal()),
        Ok(Action::Wait)
    ));
    for conditional in [plan(4), parse(&doc(&held()[0]))] {
        let p = program(&conditional, 2, None);
        assert!(matches!(run(&p, &["", ""], &normal()), Ok(Action::Wait)));
        let mut facts = normal();
        facts.insert("conditioning-event-occurred", Q::zero());
        facts.insert("holder-consideration-ex-fees", q("0.61"));
        assert!(matches!(run(&p,&["0",""],&facts),Ok(Action::Return(x)) if x==q("0.61")));
        facts.insert("conditioning-event-occurred", Q::one());
        assert!(matches!(run(&p, &["1", ""], &facts), Ok(Action::Wait)));
        assert!(matches!(run(&p,&["1","0.29"],&facts),Ok(Action::Pay(x,_)) if x==q("0.29")));
    }
}

#[test]
fn deadline_arguments_and_strict_stopping_are_independent_of_terminal_cash() {
    let cases = [(training()[3].clone(), 1), (held()[1].clone(), 0)];
    for (body, delay) in cases {
        let d = doc(&body);
        let text = SourceText::read(&d).unwrap();
        let chart = reader().read(&text).unwrap();
        for (from, to, days) in [
            (Clock::LastComponentSettlement, Clock::Settlement, delay),
            (Clock::Expiration, Clock::Settlement, 1),
            (Clock::LatestPossibleResolution, Clock::Expiration, 15),
        ] {
            assert!(
                chart.deadlines.iter().any(|e| e.from == from
                    && e.to == to
                    && e.relation
                        == Temporal::Deadline {
                            days,
                            business: false
                        }),
                "missing {from:?}->{to:?} {days}: {:?}",
                chart
                    .deadlines
                    .iter()
                    .map(|e| (&e.relation, text.text_at(&e.site).unwrap()))
                    .collect::<Vec<_>>()
            );
        }
        let p = program(&chart.plan().unwrap(), 2, None);
        for (v, immediate) in [(None, delay == 1), (Some(q("1")), false)] {
            let a = evaluate(&p, &[Some(q("0")), v], &normal()).unwrap();
            assert_eq!(a.len(), 1);
            let clause = &p.branches[a[0].0];
            assert_eq!(
                clause.timing.iter().any(|x| x.relation == Temporal::Upon),
                immediate
            );
        }
    }
}

#[test]
fn duration_interventions_preserve_their_own_clock_and_graded_amount() {
    let original = &training()[3];
    for (duration, days, business) in [
        ("2 days after", 2, false),
        ("30 business days after", 30, true),
        ("3 weeks after", 21, false),
    ] {
        let body = original.replace("the day after the last", &format!("{duration} the last"));
        assert_ne!(&body, original);
        let d = doc(&body);
        let source = SourceText::read(&d).unwrap();
        let chart = reader().read(&source).unwrap();
        assert!(
            chart
                .deadlines
                .iter()
                .any(|e| e.from == Clock::LastComponentSettlement
                    && e.to == Clock::Settlement
                    && e.relation == Temporal::Deadline { days, business }),
            "{duration}: {:?}",
            chart
                .deadlines
                .iter()
                .map(|e| (e.from, e.to, &e.relation))
                .collect::<Vec<_>>()
        );
        let p = program(&chart.plan().unwrap(), 2, None);
        paid(&p, &["0.83", "0.50"], "0.41", "");
    }
    let d = doc(&original.replace(
        "the day after the last",
        "the second trading session before the last",
    ));
    assert!(reader()
        .read(&SourceText::read(&d).unwrap())
        .and_then(|c| c.plan())
        .is_err());
}

#[test]
fn filings_credit_dates_and_retroactive_rulings() {
    let model = super::authority::Reader::fit().unwrap();
    let mut differences = Vec::new();
    for line in include_str!("../../tests/fixtures/combination/dated.jsonl").lines() {
        let test: Value = serde_json::from_str(line).unwrap();
        let d = doc(test["body"].as_str().unwrap());
        let source = SourceText::read(&d).unwrap();
        let mut roles = vec![];
        let dates = model.read(&source).unwrap();
        for event in &dates {
            let [y, m, d] = event.day.fields();
            assert_eq!(y, 2026);
            let statement = source.text_at(&event.site).unwrap();
            let argument = source.text_at(&event.date).unwrap();
            assert_eq!(
                statement.get(statement.len() - argument.len()..),
                Some(argument)
            );
            for role in event.roles() {
                roles.push(format!("{role}:{m:02}{d:02}"));
            }
        }
        if test["labels"] != serde_json::json!(roles) {
            differences.push((
                test["file"].clone(),
                roles,
                dates
                    .iter()
                    .map(|x| (x.day.fields(), x.scores))
                    .collect::<Vec<_>>(),
            ));
        }
    }
    assert!(differences.is_empty(), "{differences:?}");
    // Bind the declared increment before lowering this historical filing.
    let d = doc(&training()[5]);
    let source = SourceText::read(&d).unwrap();
    let input = doc("0.01");
    let value = SourceText::read(&input).unwrap();
    let candidate = reader()
        .read(&source)
        .unwrap()
        .bind_quantum(&value, &value.cite(1, 0..4).unwrap())
        .unwrap();
    let p = program(&candidate, 2, None);
    assert!(p.excludes_issue_on(Day::new(2026, 10, 7).unwrap()).unwrap());
    assert!(!p
        .excludes_issue_on(Day::new(2026, 10, 22).unwrap())
        .unwrap());
    assert!(Day::new(2026, 2, 29).is_err());
}

#[test]
fn a_future_criterion_cannot_repair_an_earlier_determination() {
    let old = parse(&doc(&held()[1]));
    let filing = include_str!("../../tests/fixtures/combination/dated.jsonl")
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .find(|v| v["file"] == "CFTC2.md")
        .unwrap();
    let new = parse(&doc(filing["body"].as_str().unwrap()));
    let mut checked = 0;
    for line in include_str!("../../tests/fixtures/combination/historical.jsonl").lines() {
        let row: Value = serde_json::from_str(line).unwrap();
        let parent = row[3].as_str().unwrap();
        let fields: Vec<_> = parent
            .split_once('T')
            .unwrap()
            .0
            .split('-')
            .map(|x| x.parse::<u64>().unwrap())
            .collect();
        let legs = row[4].as_array().unwrap();
        let mut prefix = Vec::new();
        let mut failed = false;
        for leg in legs {
            let at = leg[4].as_str().unwrap();
            // The published stamps here are UTC milliseconds throughout.
            assert_eq!((at.len(), parent.len()), (24, 24));
            let side = match leg[1].as_str().unwrap() {
                "yes" => 2,
                "no" => 3,
                _ => panic!("unknown side"),
            };
            prefix.push((at <= parent).then(|| q(leg[side].as_str().unwrap())));
            if leg[5] == "Fail" && leg[6].as_str().unwrap() <= parent {
                failed = true;
            }
        }
        assert!(failed && row[2] == "0");
        let prior = program(&old, legs.len(), None);
        assert!(matches!(
            evaluate(&prior, &prefix, &normal()).unwrap().as_slice(),
            [(_, Action::Wait)]
        ));
        let later = program(&new, legs.len(), None);
        assert!(
            matches!(evaluate(&later,&prefix,&normal()).unwrap().as_slice(),[(_,Action::Pay(x,_))] if x.is_zero())
        );
        // Even using the parent's *final* date as an upper bound on
        // issuance, the replacement text was not available for issue.
        assert!(later
            .excludes_issue_on(Day::new(fields[0], fields[1], fields[2]).unwrap())
            .unwrap());
        checked += 1;
    }
    assert_eq!(checked, 15);
}

#[test]
fn archived_conditional_governance_transfers_between_subjects() {
    let mut errors = Vec::new();
    for line in include_str!("../../tests/fixtures/combination/sequences.jsonl").lines() {
        let (file, body): (String, String) = serde_json::from_str(line).unwrap();
        let d = doc(&body);
        let text = SourceText::read(&d).unwrap();
        let plan = match reader().read(&text).and_then(|c| c.plan()) {
            Err(e) => {
                errors.push((file, e));
                continue;
            }
            Ok(p) => p,
        };
        let p = program(&plan, 2, None);
        let mut facts = normal();
        facts.insert("successor-position-established", Q::one());
        facts.insert("conditioning-event-occurred", Q::zero());
        facts.insert("holder-consideration-ex-fees", q("0.47"));
        assert!(
            matches!(run(&p,&["0",""],&facts),Ok(Action::Return(v)) if v==q("0.47")),
            "{file}"
        );
        facts.insert("conditioning-event-occurred", Q::one());
        assert!(
            matches!(run(&p,&["1","0.21"],&facts),Ok(Action::Pay(v,_)) if v==q("0.21")),
            "{file}"
        );
        assert!(
            p.branches.iter().any(|c| c
                .timing
                .iter()
                .any(|x| x.from == Clock::Expiration && x.to == Clock::Settlement)),
            "{file}"
        );
    }
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn moving_the_netting_clause_moves_only_the_named_rights() {
    use super::terms::Qualification;
    use exact::{certificate::Verdict, opt::Opt};
    let scopes: Value =
        serde_json::from_str(include_str!("../../training/combination-scopes.jsonl")).unwrap();
    let paragraph = scopes["text"].as_str().unwrap();
    let other = held().remove(0);
    for body in [
        format!("{paragraph}\n\n{other}"),
        format!("{other}\n\n{paragraph}"),
    ] {
        let p = program(&parse(&doc(&body)), 2, None);
        assert_eq!(p.qualifications().len(), 2);
        for (first, occurs, transition, bar, successor) in [
            (None, None, None, true, false),
            (Some(Q::zero()), Some(Q::zero()), None, false, false),
            (
                Some(Q::one()),
                Some(Q::one()),
                Some(Q::zero()),
                false,
                false,
            ),
            (Some(Q::one()), Some(Q::one()), Some(Q::one()), false, true),
        ] {
            let mut facts = normal();
            facts.insert("holder-consideration-ex-fees", q("0.47"));
            if let Some(x) = occurs {
                facts.insert("conditioning-event-occurred", x);
            }
            if let Some(x) = transition {
                facts.insert("successor-position-established", x);
            }
            let inputs = evaluate::inputs(&p, &[first, None], &facts).unwrap();
            let Verdict::Established { checked } = p.check(&inputs) else {
                panic!("incomplete activation")
            };
            for (label, expected) in [
                ("netting-prohibited", bar),
                ("successor-netting-rule-applies", successor),
            ] {
                let i = p
                    .qualifications()
                    .keys()
                    .position(|key| *key == Qualification::Activation(label.to_owned()))
                    .unwrap();
                assert!(matches!(&checked[i], Opt::Some{value} if value.is_zero()!=expected));
            }
        }
    }
    assert!(program(&parse(&doc(&other)), 2, None)
        .qualifications()
        .is_empty());
}

#[test]
fn missing_or_failed_permission_never_licenses_an_ordinary_payment() {
    let p = program(&plan(3), 2, None);
    let mut facts = normal();
    assert!(matches!(run(&p, &["1", "1"], &facts), Ok(Action::Pay(..))));
    facts.remove("component-eligibility-established");
    assert!(run(&p, &["1", "1"], &facts).is_err());
    facts.insert("component-eligibility-established", Q::zero());
    assert!(run(&p, &["1", "1"], &facts).is_err());
}

#[test]
fn declared_tick_not_the_currency_or_the_quoted_price() {
    let held: String = serde_json::from_str(include_str!(
        "../../tests/fixtures/combination/declared-unit.json"
    ))
    .unwrap();
    for body in [&training()[5], &held] {
        let d = doc(body);
        let source = SourceText::read(&d).unwrap();
        let chart = reader().read(&source).unwrap();
        assert!(chart.plan().is_err());
        let bind = |tick: &str| {
            let input =
                Document::field(b"declaration", b"tickSize", Arc::from(tick.as_bytes())).unwrap();
            let layer = SourceText::read(&input).unwrap();
            chart.bind_quantum(&layer, &layer.cite(1, 0..tick.len()).unwrap())
        };
        for (tick, expected) in [("0.0001", "0.2777"), ("0.001", "0.277"), ("0.01", "0.27")] {
            let rule = match bind(tick) {
                Ok(p) => p,
                Err(e) => panic!("{e}: {:?}", chart.roles().keys()),
            };
            let p = program(&rule, 2, None);
            paid(&p, &["0.5555", "0.5"], expected, "");
            paid(&p, &["0", ""], "0", "");
            assert!(rule
                .compile(Parameters {
                    arity: 2,
                    misses: Some(1)
                })
                .is_err());
        }
        for tick in ["0", "-1", "0.00001", "0.02"] {
            assert!(bind(tick).is_err());
        }
    }
}

#[test]
fn recorded_request_matches_issuer_selections_and_early_resolution() {
    let raw: Value = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/kalshi/comm_rfq_created.json"
    ))
    .unwrap();
    let frame = serde_json::to_vec(&raw["payload"]).unwrap();
    let events = codec::declared_frame("kalshi", "ws/v2", "", 1, &frame).unwrap();
    let mut view = view::View::new();
    for e in events {
        view.apply(
            1,
            view::Stamp {
                wall_ns: 0,
                monotonic_ns: 1,
            },
            &e,
        );
    }
    let record = view.open_rfqs().values().next().unwrap();
    let witness = Document::field(b"public RFQ", record.rfq_id.as_bytes(), frame.into()).unwrap();
    let mut issue = Declaration::request(record, witness.version().clone(), 0).unwrap();
    assert_eq!(issue.misses, Some(0));
    assert_eq!(issue.legs.len(), 7);
    let mut pages = include_str!("../../tests/fixtures/combination/seven.jsonl")
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap()["market"].clone());
    let parent = pages.next().unwrap();
    let published = pages
        .map(|r| (r["ticker"].as_str().unwrap().to_owned(), r))
        .collect::<BTreeMap<_, _>>();
    let mut selection = raw["payload"]["msg"]["mve_selected_legs"].clone();
    for leg in selection.as_array_mut().unwrap() {
        leg.as_object_mut()
            .unwrap()
            .remove("yes_settlement_value_dollars");
    }
    assert_eq!(parent["mve_selected_legs"], selection);
    let mut order = Vec::new();
    for (i, l) in issue.legs.iter().enumerate() {
        let key = std::str::from_utf8(&l.market.1).unwrap();
        let data = &published[key];
        assert!(l.outcome == Outcome::Yes);
        assert_eq!(l.event.as_deref(), data["event_ticker"].as_str());
        let x = q(data["settlement_value_dollars"].as_str().unwrap());
        if let Some(reported) = &l.stated_yes {
            assert!(*reported == x);
        }
        order.push((data["settlement_ts"].as_str().unwrap(), i, x));
    }
    let p = program(&plan(1), 7, issue.misses);
    let mut prefix = vec![None; 7];
    order.sort_by_key(|r| r.0);
    let mut early = None;
    for (time, i, x) in order {
        prefix[i] = Some(x);
        let outcome = evaluate(&p, &prefix, &normal()).unwrap();
        if matches!(outcome.as_slice(),[(_,Action::Pay(y,_))] if y.is_zero()) {
            early.get_or_insert(time);
        }
    }
    assert_eq!(early, Some("2026-12-07T04:13:54.062875Z"));
    assert_eq!(parent["settlement_value_dollars"], "0.0000");
    let limit = Limits {
        minimum: 1,
        maximum: None,
        yes_only: false,
    };
    let mut collection = Collection {
        source: witness.version().clone(),
        name: issue.collection.clone().unwrap(),
        limits: limit,
        events: issue
            .legs
            .iter()
            .map(|l| (l.event.clone().unwrap(), limit))
            .collect(),
        distinct_markets: true,
        one_per_event: false,
        ordered: false,
        misses: Some(0),
    };
    collection.bind(&issue).unwrap();
    issue.misses = None;
    assert!(collection.bind(&issue).is_err());
    issue.misses = Some(0);
    issue.legs[0].outcome = Outcome::No;
    collection
        .events
        .get_mut(issue.legs[0].event.as_ref().unwrap())
        .unwrap()
        .yes_only = true;
    assert!(collection.bind(&issue).is_err());
    issue.legs[0].outcome = Outcome::Yes;
    collection.one_per_event = true;
    assert!(collection.bind(&issue).is_err());
    collection.one_per_event = false;
    issue.legs[1].market = issue.legs[0].market.clone();
    assert!(collection.bind(&issue).is_err());
}

#[test]
fn amendments_and_known_at_are_not_retroactive() {
    let d = doc(&training()[0]);
    let text = SourceText::read(&d).unwrap();
    let mut h = History::default();
    let market = (b"test market".to_vec(), b"settlement".to_vec());
    let l = Leg {
        market: market.clone(),
        event: None,
        outcome: Outcome::No,
        stated_yes: None,
    };
    let revision = |v, seq, effective_ns, yes: &str, no: &str| Revision {
        seq,
        effective_ns,
        until_ns: None,
        version: v,
        correction: v > 0,
        evidence: text.cite(1, 0..d.bytes().len()).unwrap(),
        status: Status::Settled {
            yes: q(yes),
            no: q(no),
        },
    };
    h.insert(market.clone(), revision(1, 12, 8, "0.33", "0.67"))
        .unwrap();
    assert!(h
        .at(
            &l.market,
            Cut {
                valid_ns: 10,
                before_seq: 20
            },
            RevisionWindow::Continuing
        )
        .is_err());
    h.insert(market.clone(), revision(0, 5, 4, "1", "0"))
        .unwrap();
    for (cut, window, expected) in [
        (12, RevisionWindow::Continuing, "0"),
        (13, RevisionWindow::Before(8), "0"),
        (13, RevisionWindow::Through(8), "0.67"),
        (13, RevisionWindow::Original, "0"),
    ] {
        let records = h
            .at(
                &l.market,
                Cut {
                    valid_ns: 10,
                    before_seq: cut,
                },
                window,
            )
            .unwrap();
        assert!(records[0].status.selected(l.outcome) == Some(&q(expected)));
    }
    assert!(h
        .at(
            &l.market,
            Cut {
                valid_ns: 3,
                before_seq: 20
            },
            RevisionWindow::Continuing
        )
        .is_err());
    assert!(h.insert(market, revision(1, 17, 8, "0.5", "0.5")).is_err());
}

#[test]
fn parent_consumes_one_actual_side_assignment_and_preserves_exceptions() {
    use evaluate::Resolution;
    let d = doc(&training()[0]);
    let p = Arc::new(program(&parse(&d), 3, Some(1)));
    let mut corpus = Corpus::default();
    corpus.file(d.clone(), vec![]).unwrap();
    let scope = corpus.close(std::slice::from_ref(&d.version().source));
    let id = |x: u8| (b"claim".to_vec(), vec![x]);
    let legs = [(1, Outcome::Yes), (2, Outcome::No), (3, Outcome::Yes)]
        .into_iter()
        .map(|(x, outcome)| Leg {
            market: id(x),
            event: None,
            outcome,
            stated_yes: None,
        })
        .collect();
    let parent = Instance::bind(
        Declaration {
            source: d.version().clone(),
            row: 0,
            parent: id(4),
            legs,
            collection: None,
            misses: Some(1),
        },
        p,
        None,
        &scope,
    )
    .unwrap();
    let grade = |a, b| Status::Settled {
        yes: q(a),
        no: q(b),
    };
    let mut world = BTreeMap::from([
        (id(1), grade("0.7", "0.3")),
        (id(2), grade("0.3", "0.7")),
        (id(3), grade("0.7", "0.3")),
    ]);
    let Resolution::Branches(branches) = parent.resolve(&world, &normal()).unwrap() else {
        panic!("unexpected exception")
    };
    assert!(
        matches!(branches.as_slice(),[(_,Action::Pay(y,Some(n)))] if *y==q("0.49") && *n==q("0.51"))
    );
    world.insert(id(1), Status::Voided);
    world.insert(id(2), Status::Review);
    let Resolution::Exceptions(exceptions) = parent.resolve(&world, &normal()).unwrap() else {
        panic!("exception became cash")
    };
    assert!(exceptions[&id(1)] == &Status::Voided && exceptions[&id(2)] == &Status::Review);
    world.remove(&id(2));
    assert!(parent.resolve(&world, &normal()).is_err());
    world.insert(id(2), grade("1.01", "0"));
    assert!(parent.resolve(&world, &normal()).is_err());
}

#[test]
fn transitive_uses_withdraw_together_and_failed_cycle_cannot_replace_them() {
    let d = doc(&training()[3]);
    let p = Arc::new(program(&parse(&d), 2, None));
    let mut corpus = Corpus::default();
    corpus.file(d.clone(), vec![]).unwrap();
    let scope = corpus.close(std::slice::from_ref(&d.version().source));
    let id = |x: u8| (b"claim".to_vec(), vec![x]);
    let bind = |parent: u8, a: u8, b: u8| {
        let legs = [a, b].map(|x| Leg {
            market: id(x),
            event: None,
            outcome: Outcome::Yes,
            stated_yes: None,
        });
        Instance::bind(
            Declaration {
                source: d.version().clone(),
                row: usize::from(parent),
                parent: id(parent),
                legs: legs.to_vec(),
                collection: None,
                misses: None,
            },
            p.clone(),
            None,
            &scope,
        )
        .unwrap()
    };
    let mut index = Network::default();
    index.install(bind(3, 1, 2)).unwrap();
    index.install(bind(4, 3, 1)).unwrap();
    let old = doc(&held()[1]);
    let mut authority = History::default();
    let row = |source: &Document, version, seq, effective_ns, until_ns, status| Revision {
        evidence: SourceText::read(source)
            .unwrap()
            .cite(1, 0..source.bytes().len())
            .unwrap(),
        effective_ns,
        until_ns,
        seq,
        version,
        status,
        correction: false,
    };
    let item = index.get(&id(3)).unwrap();
    let issued = Day::new(2026, 11, 15).unwrap();
    let at = |valid_ns, before_seq| Cut {
        valid_ns,
        before_seq,
    };
    authority
        .insert(
            id(3),
            row(&d, 1, 30, 10, None, Mandate::Governs(d.version().clone())),
        )
        .unwrap();
    authority
        .insert(
            id(3),
            row(
                &old,
                0,
                2,
                1,
                Some(10),
                Mandate::Governs(old.version().clone()),
            ),
        )
        .unwrap();
    assert!(item.governing(&authority, issued, at(9, 50)).is_err());
    assert!(item.governing(&authority, issued, at(10, 30)).is_err());
    assert_eq!(
        item.governing(&authority, issued, at(10, 31))
            .unwrap()
            .len(),
        1
    );
    authority
        .insert(
            id(3),
            row(
                &old,
                1,
                32,
                10,
                None,
                Mandate::Governs(old.version().clone()),
            ),
        )
        .unwrap();
    assert_eq!(
        item.governing(&authority, issued, at(11, 33))
            .unwrap()
            .len(),
        2
    );
    authority
        .insert(id(3), row(&d, 2, 40, 12, None, Mandate::Withdrawn))
        .unwrap();
    assert!(item.governing(&authority, issued, at(12, 41)).is_err());
    assert_eq!(
        item.governing(&authority, issued, at(12, 40))
            .unwrap()
            .len(),
        2
    );
    let mut history = History::default();
    for i in [1, 2] {
        history
            .insert(
                id(i),
                Revision {
                    seq: 31,
                    effective_ns: 11,
                    until_ns: None,
                    version: 0,
                    correction: false,
                    evidence: SourceText::read(&d)
                        .unwrap()
                        .cite(1, 0..d.bytes().len())
                        .unwrap(),
                    status: Status::Settled {
                        yes: q("0.26"),
                        no: q("0.74"),
                    },
                },
            )
            .unwrap();
    }
    let bind_cut = |day, seq| {
        item.support_at(
            &authority,
            &history,
            issued,
            at(day, seq),
            super::network::CorrectionBasis::Governing(RevisionWindow::Continuing),
        )
    };
    assert!(bind_cut(11, 31).is_err()); // issuer says settled; receipt still outside the cut
    let evidence = bind_cut(11, 32).unwrap();
    assert_eq!(evidence[0].constituents.len(), 2);
    assert_eq!(evidence[0].governing.len(), 1);
    assert_eq!(bind_cut(11, 33).unwrap()[0].governing.len(), 2);
    assert!(bind_cut(12, 41).is_err());
    assert_eq!(index.changed(&id(1)), [id(3), id(4)].into());
    assert!(index.install(bind(3, 4, 2)).is_err());
    assert_eq!(
        index
            .get(&id(3))
            .unwrap()
            .inputs()
            .filter(|x| matches!(x, Binding::Selected(_)))
            .count(),
        2
    );
    assert_eq!(index.withdraw(d.version()), [id(3), id(4)].into());
    assert!(index.changed(&id(1)).is_empty());
}

#[test]
fn reject_foreign_ports_dead_arms_and_cyclic_precedence() {
    let mut b = Builder::new([Field::Fact(0)]).unwrap();
    let fixed = b.flag(true).unwrap();
    let one = b.scalar(Q::one()).unwrap();
    assert!(b.choose(fixed, one, usize::MAX).is_err());
    assert!(b.neg(fixed).is_err());
    assert!(b.finish(&[(one, Sort::Scalar)]).is_err());
    let d = doc(&training()[4]);
    let mut partial = reader().read(&SourceText::read(&d).unwrap()).unwrap();
    partial.sites.remove("fee_excluded");
    assert!(partial.plan().is_err());
    let mut rule = plan(0);
    rule.clauses[0].overrides.push(0);
    assert!(rule
        .compile(Parameters {
            arity: 5,
            misses: Some(1)
        })
        .is_err());
}
