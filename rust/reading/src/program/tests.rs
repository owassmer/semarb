//! Direct graph-lowering controls. The trained head's independent score is measured by
//! `clause_check`; these exercise compiler invariants against the source-linked annotations.
use super::*;
use crate::corpus::{Corpus, Document};
use crate::prefill::{Deployment, Premises, Reply, COMPARISON};
use exact::name::{Scoped, Source};
use exact::schema::{Digest, SourceVersion};
use serde_json::{json, Value as Json};
use sha2::{Digest as _, Sha256};
use std::sync::Arc;

fn annotation(record: &Json) -> (Document, BTreeMap<usize, Node>) {
    let text = record["text"].as_str().expect("archived text");
    let digest = Digest::from_bytes(&Sha256::digest(text.as_bytes())).expect("sha256");
    let source = Source::of(Scoped::of(b"annotated source", &digest.lower_hex()));
    let doc = Document::of(SourceVersion { source, digest }, Arc::from(text.as_bytes()))
        .expect("source version");
    let mut offsets: Vec<_> = text.char_indices().map(|(at, _)| at).collect();
    offsets.push(text.len());
    let index = |value: &Json| usize::try_from(value.as_u64().expect("index")).expect("index");
    let mut nodes = BTreeMap::new();
    for (i, node) in record["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .enumerate()
    {
        let bytes = offsets[index(&node[1])]..offsets[index(&node[2])];
        let span = PassageText::Verbatim(doc.passage(bytes).expect("cited label"));
        nodes.insert(
            i,
            Node {
                kind: node[0].as_str().expect("role").to_owned(),
                span,
                arguments: BTreeMap::new(),
            },
        );
    }
    for arc in record["edges"].as_array().expect("arcs") {
        let parent = nodes.get_mut(&index(&arc[0])).expect("anchor");
        let role = arc[1].as_str().expect("role");
        assert!(parent
            .arguments
            .insert(role.to_owned(), index(&arc[2]))
            .is_none());
    }
    (doc, nodes)
}

fn records() -> impl Iterator<Item = Json> {
    [
        include_str!("../../training/train.jsonl"),
        include_str!("../../training/development.jsonl"),
        include_str!("../../training/test.jsonl"),
        include_str!("../../training/multi-train.jsonl"),
        include_str!("../../training/multi-test.jsonl"),
    ]
    .into_iter()
    .flat_map(str::lines)
    .map(|line| serde_json::from_str(line).expect("record"))
}

#[test]
fn every_annotated_program_is_typed_and_all_arguments_are_required() {
    let mut count = 0;
    for record in records() {
        let (doc, nodes) = annotation(&record);
        let source = SourceText::read(&doc).expect("text");
        let clause = source.cite(1, 0..doc.bytes().len()).expect("clause");
        let program =
            compile(&source, clause.clone(), nodes.clone()).expect("valid annotated program");
        assert!(!program.inputs().is_empty());
        assert!(matches!(
            program.evaluate([]),
            Err(Fault::MissingBinding(0))
        ));
        let input = &program.inputs()[0];
        assert!(matches!(
            program.evaluate([
                (input, Binding::Proposition(true)),
                (input, Binding::Proposition(false))
            ]),
            Err(Fault::RepeatedBinding(0))
        ));
        for (id, node) in &nodes {
            for role in node.arguments.keys() {
                let mut forged = nodes.clone();
                forged
                    .get_mut(id)
                    .expect("same node")
                    .arguments
                    .remove(role);
                assert!(matches!(
                    compile(&source, clause.clone(), forged),
                    Err(Fault::Signature(..))
                ));
            }
        }
        count += 1;
    }
    assert!(count > 0);
}

#[test]
fn interval_membership_is_joint_and_has_no_effect_off_the_boundary() {
    let mut count = 0;
    for record in records() {
        let (doc, nodes) = annotation(&record);
        if !nodes.values().any(|node| node.kind == "interval") {
            continue;
        }
        let mut corpus = Corpus::default();
        let root = doc.version().source.clone();
        corpus.file(doc, Vec::new()).expect("local passage");
        let scope = corpus.close(&[root]);
        let doc = scope.documents[0];
        let text = SourceText::read(doc).expect("text");
        let program = compile(
            &text,
            text.cite(1, 0..doc.bytes().len()).expect("clause"),
            nodes,
        )
        .expect("valid interval");
        let deployment = Deployment {
            requested: "reference".to_owned(),
            model: "teacher".to_owned(),
            version: "pinned".to_owned(),
        };
        let premises = Premises {
            cut: 0,
            when: &[],
            bindings: &[],
            governing: &[],
        };
        let residuals = program
            .interval_questions(&deployment, &scope, &premises)
            .expect("grounded question");
        let [site] = residuals.as_slice() else {
            panic!("one coupled ambiguity per interval")
        };
        let Kind::Boundary { bound: lo, .. } = &program.inputs()[site.lower_slot].kind else {
            panic!("lower bound")
        };
        let Kind::Boundary { bound: hi, .. } = &program.inputs()[site.upper_slot].kind else {
            panic!("upper bound")
        };
        let criteria = site.question.request()["questions"][COMPARISON]["criteria"]
            .as_object()
            .expect("criteria");
        assert_eq!(criteria.len(), if lo == hi { 2 } else { 4 });
        let mut response = Reply {
            request: site.question.digest(),
            version: deployment.version.clone(),
            body: json!({"model":deployment.model,"answers":{(COMPARISON):{"type":"choice","probabilities":{}}}}),
        };
        assert!(site.question.read(&response).is_err());
        let uniform = 1.0 / f64::from(u32::try_from(criteria.len()).expect("count"));
        for key in criteria.keys() {
            response.body["answers"][COMPARISON]["probabilities"][key] = json!(uniform);
        }
        let law = site
            .question
            .read(&response)
            .expect("complete distribution");
        // Two independently lowered occurrences of this same question must share a
        // choice. The endpoints are different counterfactual inputs, not new draws.
        let second =
            compile(&text, program.clause().clone(), program.nodes().clone()).expect("same graph");
        let mut joint = crate::joint::Joint::default();
        for (p, v) in [(&program, lo), (&second, hi)] {
            joint.interval(p, site, &response).expect("pinned answer");
            let measured = p
                .inputs()
                .iter()
                .find(|o| matches!(o.kind, Kind::Measurement))
                .expect("quantity");
            joint
                .bind(measured, Binding::Measurement(v.clone()))
                .expect("observation");
        }
        assert_eq!(joint.marginals().len(), 1);
        let mut observed = Vec::new();
        joint
            .visit(&[&program, &second], |choices, results| {
                assert_eq!(choices.len(), 1);
                observed.push((results[0][0].1, results[1][0].1));
            })
            .expect("compatible shared law");
        assert_eq!(observed.len(), law.len());
        for (effect, _) in law {
            assert!(observed.contains(&(effect.lower, effect.upper)));
            let holds = |v: Q| {
                let bindings = program
                    .inputs()
                    .iter()
                    .map(|input| match &input.kind {
                        Kind::Measurement => Binding::Measurement(v.clone()),
                        Kind::Boundary { lower, .. } => {
                            Binding::Included(if *lower { effect.lower } else { effect.upper })
                        }
                        Kind::Parameter
                        | Kind::Proposition
                        | Kind::Samples { .. }
                        | Kind::Midpoint { .. } => {
                            panic!("numeric rule")
                        }
                    })
                    .collect::<Vec<_>>();
                program
                    .evaluate(program.inputs().iter().zip(bindings).rev())
                    .expect("guard")[0]
                    .1
            };
            assert_eq!(holds(lo.clone()), effect.lower);
            assert_eq!(holds(hi.clone()), effect.upper);
            assert!(!holds(lo.add(&Q::one().neg())));
            assert!(!holds(hi.add(&Q::one())));
        }
        response.request[0] ^= 1;
        assert!(site.question.read(&response).is_err());
        count += 1;
    }
    assert!(count > 0);
}

/// The two observed PMUS SOL descriptions on either side of the wording change have
/// different quanta. Feed them the same controlled path so only the wording changes.
/// These are counterfactual samples, not a claim to have recovered the historical index ticks.
#[test]
fn one_shared_method_is_applied_to_two_distinct_windows_before_comparison() {
    let mut checked = 0;
    for record in records().filter(|r| {
        r["field"] == "description"
            && (r["page"] == "pmus_closed/d20261023_p0017.json.gz"
                || r["page"] == "pmus_closed/d20261023_p0018.json.gz")
    }) {
        let (doc, nodes) = annotation(&record);
        let source = SourceText::read(&doc).expect("source");
        let program = compile(
            &source,
            source.cite(1, 0..doc.bytes().len()).expect("passage"),
            nodes,
        )
        .expect("two windows");
        let [closing, close_tie, opening, open_tie] = program.inputs() else {
            panic!("two prices, each with its own midpoint choice")
        };
        assert!(closing.cite != opening.cite);
        assert!(close_tie.cite == open_tie.cite);
        let paths = |count: usize, close: &[u8], open: &[u8], tie: bool| {
            vec![
                Binding::Samples(vec![numeral(close).expect("end"); count]),
                Binding::MidpointUp(tie),
                Binding::Samples(vec![numeral(open).expect("start"); 60]),
                Binding::MidpointUp(tie),
            ]
        };
        let consequence = |inputs: Vec<Binding>| {
            let rules = program
                .evaluate(program.inputs().iter().zip(inputs).rev())
                .expect("exact comparison");
            let active = rules
                .iter()
                .filter(|(_, fires)| *fires)
                .map(|(node, _)| source.text_at(&node.span).expect("consequence"))
                .collect::<Vec<_>>();
            assert_eq!(active.len(), 1);
            active[0].to_owned()
        };
        assert!(matches!(
            program.evaluate(program.inputs().iter().zip(paths(
                59,
                b"104.7955",
                b"104.7997",
                true
            ))),
            Err(Fault::Bindings)
        ));
        let two = record["page"] == "pmus_closed/d20261023_p0017.json.gz";
        for tie in [false, true] {
            assert_eq!(
                consequence(paths(60, b"104.7955", b"104.7997", tie)),
                if two { "Up" } else { "Down" }
            );
            assert_eq!(consequence(paths(60, b"104.7997", b"104.7955", tie)), "Up");
            assert_eq!(consequence(paths(60, b"100", b"100", tie)), "Up");
            // 59 at 100.0049 and one at 100.012 average just over 100.005. Rounding
            // each sample first to two places instead gives a mean near 100.00017.
            let mut mixed = paths(60, b"100.0049", b"100.01", tie);
            let Binding::Samples(values) = &mut mixed[0] else {
                panic!("measurements")
            };
            values[0] = numeral(b"100.012").expect("changed sample");
            assert_eq!(consequence(mixed), if two { "Up" } else { "Down" });
        }
        if two {
            assert_eq!(consequence(paths(60, b"100.005", b"100.01", false)), "Down");
            assert_eq!(consequence(paths(60, b"100.005", b"100.01", true)), "Up");
        }
        checked += 1;
    }
    assert_eq!(checked, 2);
}

#[test]
fn published_measurements_share_evidence_but_different_precision_does_not_merge() {
    use crate::measurement::{Coordinate, Evidence};
    let mut methods = BTreeMap::new();
    for record in records().filter(|r| r["field"] == "description") {
        let (doc, nodes) = annotation(&record);
        let source = SourceText::read(&doc).expect("text");
        let whole = source.cite(1, 0..doc.bytes().len()).expect("clause");
        let program = compile(&source, whole, nodes).expect("typed rule");
        let published = program
            .at_published_values(&source)
            .expect("published coordinates");
        for operand in published.inputs() {
            if matches!(operand.kind, Kind::Measurement) {
                let key = record["page"].as_str().expect("page");
                let method = published.method(&source, &operand.cite).expect("method");
                if let Some(earlier) = methods.insert(key.to_owned(), method.clone()) {
                    assert_eq!(earlier, method);
                }
            }
        }
    }
    let coordinate = |page: &str| Coordinate {
        publisher: "polymarket-us".to_owned(),
        series: "SOLUSD_RTI".to_owned(),
        valid_at: "2026-10-23T04:30:00+00:00".to_owned(),
        unit: "USD".to_owned(),
        method: methods[page].clone(),
    };
    // The same observation instant is the end of one archived window and the start of the
    // next. Their resolution methods specify different decimal places.
    let before = coordinate("pmus_closed/d20261023_p0017.json.gz");
    let after = coordinate("pmus_closed/d20261023_p0018.json.gz");
    assert_ne!(before, after);
    let mut evidence = Evidence::default();
    for support in [2, 1, 2] {
        evidence.observe(before.clone(), Q::one(), support);
    }
    assert!(evidence.observations(&after).is_empty());
    // Independent publisher, identical method and all remaining coordinates: no transfer.
    let mut other_publisher = before.clone();
    other_publisher.publisher = "second venue".to_owned();
    assert!(evidence.observations(&other_publisher).is_empty());
    let mut other_time = before.clone();
    other_time.valid_at = "2026-10-23T04:45:00+00:00".to_owned();
    assert!(evidence.observations(&other_time).is_empty());
    let [value] = evidence.observations(&before) else {
        panic!("one observation")
    };
    assert_eq!(&value.witnesses, &[1, 2]);
    evidence.observe(before.clone(), Q::zero(), 3);
    assert_eq!(
        evidence.observations(&before).len(),
        2,
        "a conflicting fix is not last-write-wins"
    );
}

#[test]
fn signed_difference_has_two_distinct_scoped_inputs() {
    let mut checked = 0;
    for row in records().filter(|r| {
        r["nodes"]
            .as_array()
            .expect("nodes")
            .iter()
            .any(|n| n[0] == "difference")
    }) {
        let (doc, nodes) = annotation(&row);
        let source = SourceText::read(&doc).expect("text");
        let whole = source.cite(1, 0..doc.bytes().len()).expect("source");
        let program = compile(&source, whole, nodes).expect("graph");
        let [left, right] = program.inputs() else {
            panic!("expected two distinct measurements")
        };
        let a = program.frame(left).expect("first subject");
        let b = program.frame(right).expect("second subject");
        assert_ne!(
            a.argument(&source, "subject"),
            b.argument(&source, "subject")
        );
        for key in ["scope", "unit"] {
            let label = a.argument(&source, key).expect("scoped operand");
            assert_eq!(b.argument(&source, key).expect("same scope"), label);
        }
        let zero = Binding::Measurement(Q::zero());
        let hundred = Binding::Measurement(Q::from_u64(100));
        assert!(matches!(
            program.evaluate([(left, hundred.clone())]),
            Err(Fault::MissingBinding(1))
        ));
        assert!(
            program
                .evaluate([(right, zero.clone()), (left, hundred.clone())])
                .expect("positive")[0]
                .1
        );
        assert!(
            !program
                .evaluate([(left, zero), (right, hundred)])
                .expect("negative")[0]
                .1
        );
        checked += 1;
    }
    assert!(checked > 0);
}

#[test]
fn cited_instants_not_caller_order_bind_exact_publications() {
    use crate::joint::{Joint, Row};
    use crate::measurement::calendar::Calendar;
    use exact::instant::Offset;
    use exact::num::Mag;
    use exact::schema::ParamValue;
    let raw = include_bytes!("../../tests/fixtures/doge_adjacent.json");
    let events = codec::decode_frame("kalshi", "rest/markets", "", 0, raw).expect("raw records");
    let declarations = events
        .iter()
        .filter_map(|event| {
            if let view::Event::ListingDeclared { params, .. } = event {
                Some(params)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    let term = |i: usize, key: &[u8]| {
        &declarations[i]
            .iter()
            .find(|p| p.quantity.id().code() == key)
            .expect("term")
            .value
    };
    let ParamValue::Instant { value: open } = term(0, b"open_time") else {
        panic!("open")
    };
    let ParamValue::Instant { value: close } = term(0, b"close time") else {
        panic!("close")
    };
    let ParamValue::Instant { value: previous } = term(1, b"close time") else {
        panic!("previous")
    };
    assert!(open == previous);
    let ParamValue::Scalar { value: outer } = term(0, b"floor strike") else {
        panic!("floor")
    };
    let ParamValue::Scalar { value: inner } = term(0, b"custom_strike.floor_strike") else {
        panic!("target")
    };
    let raw: Json = serde_json::from_slice(raw).expect("market");
    let fix = |i: usize| {
        numeral(
            raw["markets"][i]["expiration_value"]
                .as_str()
                .expect("value")
                .as_bytes(),
        )
        .expect("decimal")
    };
    assert!(inner == &fix(1) && outer != inner);
    let doc = Document::inline(term(0, b"primary rules")).expect("declaration");
    let text = SourceText::read(&doc).expect("text");
    let clause = text.cite(1, 0..doc.bytes().len()).expect("clause");
    let mut calendar = Calendar::english();
    calendar.offsets.insert(
        "EDT".to_owned(),
        vec![Offset::Behind {
            hours: Mag::from_u64(4),
            minutes: Mag::zero(),
        }],
    );
    assert!(calendar
        .instants("February 29, 2025 at 8:30 PM EDT")
        .is_err());
    assert!(calendar
        .instants("September 28, 2026 at 8:30 PM ET")
        .is_err());
    // Independent, annotated regression oracle, re-addressed to the raw declaration.
    let annotation_row: Json =
        serde_json::from_str(include_str!("../../tests/fixtures/doge_graph.json")).expect("oracle");
    let (sample, mut nodes) = annotation(&annotation_row);
    assert_eq!(doc.bytes(), sample.bytes());
    let annotated = SourceText::read(&sample).expect("annotated text");
    let whole = annotated.cite(1, 0..sample.bytes().len()).expect("clause");
    for node in nodes.values_mut() {
        let range = annotated.relative_range(&whole, &node.span).expect("range");
        node.span = text.subpassage(&clause, range).expect("publication");
    }
    let mut crossed = nodes.clone();
    crossed
        .get_mut(&1)
        .expect("first")
        .arguments
        .insert("instant".into(), 7);
    assert!(matches!(
        compile(&text, clause.clone(), crossed),
        Err(Fault::OperandType(_))
    ));
    let p = compile(&text, clause, nodes).expect("typed");
    let mut joint = Joint::default();
    for input in p.inputs() {
        let frame = p.frame(input).expect("measurement");
        let at = |order| *frame.at(&text, &calendar, order).expect("timestamp");
        let forward = [(open, true), (close, false)];
        let reverse = [(close, false), (open, true)];
        let opening = at(&forward);
        assert_eq!(opening, at(&reverse));
        assert!(frame
            .at(
                &text,
                &calendar,
                &[(open, 1), (close, 2), (open, 3), (close, 4)]
            )
            .is_err());
        if opening {
            let key =
                Sha256::digest(raw["markets"][0]["ticker"].as_str().expect("id").as_bytes()).into();
            let rows = [("outer", outer), ("custom", inner)].map(|(name, v)| Row {
                choices: BTreeMap::from([(key, name.to_owned())]),
                inputs: vec![(input, Binding::Measurement(v.clone()))],
            });
            joint.factor(rows.into()).expect("two alternatives");
        } else {
            joint
                .bind(input, Binding::Measurement(fix(0)))
                .expect("closing");
        }
    }
    let mut outcomes = BTreeMap::new();
    joint
        .visit(&[&p], |choices, effects| {
            outcomes.insert(
                choices.values().next().expect("assignment").clone(),
                effects[0][0].1,
            );
        })
        .expect("joint");
    assert_eq!(
        outcomes,
        BTreeMap::from([("custom".to_owned(), false), ("outer".to_owned(), true)])
    );
    assert_eq!(raw["markets"][0]["result"], "no");
    // Same learned structure, different timestamps. Re-read both slots at *their*
    // new addresses. The previous market's closing measurement is this one's open.
    let mut index =
        crate::structure::Index::new(Sha256::digest(raw.to_string().as_bytes()).into(), calendar);
    index
        .insert(&text, p.clause(), std::slice::from_ref(&p))
        .expect("index");
    let other = Document::inline(term(1, b"primary rules")).expect("previous");
    let source = SourceText::read(&other).expect("text");
    let whole = source
        .cite(1, 0..other.bytes().len())
        .expect("previous clause");
    let moved = index.instantiate(&source, &whole).expect("substitution");
    assert_eq!(moved.len(), 1);
    let earlier = &moved[0].program;
    for input in earlier.inputs() {
        assert!(text.text_at(&input.cite).is_err());
    }
    assert_eq!(
        earlier
            .frame(&earlier.inputs()[0])
            .expect("fixing")
            .argument(&source, "instant")
            .expect("time"),
        "8:15 PM EDT on Sep 28, 2026"
    );
    let changed = source
        .text_at(&whole)
        .expect("rule")
        .replace("at least", "less than");
    let control = Document::field(
        b"control",
        b"changed operator",
        Arc::from(changed.as_bytes()),
    )
    .expect("version");
    let altered = SourceText::read(&control).expect("text");
    let citation = altered.cite(1, 0..changed.len()).expect("address");
    assert!(index
        .instantiate(&altered, &citation)
        .expect("query")
        .is_empty());
    assert!(index.instantiate(&altered, &whole).is_err());
    let mut wrong = Joint::default();
    wrong
        .bind(&earlier.inputs()[0], Binding::Measurement(fix(1)))
        .expect("assignment");
    assert!(wrong
        .visit(&[&p], |_, _| panic!("foreign binding must not emit"))
        .is_err());
}

#[test]
fn learned_symbolic_predicates_rebind_exactly_and_preserve_conflicts() {
    let mut grammar = crate::notation::Notation::default();
    let mut count = 0;
    for row in records().filter(|r| r["issuer"] == "CDNA" && r["split"] == "train") {
        let (doc, nodes) = annotation(&row);
        let text = SourceText::read(&doc).expect("source");
        let clause = text.cite(1, 0..doc.bytes().len()).expect("clause");
        let program = compile(&text, clause, nodes).expect("table predicate");
        grammar.learn(&text, &program, [1; 32]).expect("notation");
        count += 1;
    }
    assert!(count > 0);
    for row in records().filter(|r| r["issuer"] == "CDNA" && r["split"] == "test") {
        let body = row["text"].as_str().expect("declaration");
        let instance = grammar.parse(body).expect("parse").expect("symbol");
        let (doc, nodes) = annotation(&row);
        let text = SourceText::read(&doc).expect("source");
        let clause = text.cite(1, 0..doc.bytes().len()).expect("clause");
        let program = compile(&text, clause.clone(), nodes.clone()).expect("test predicate");
        let [definition] = instance.definitions else {
            panic!("one shared extension")
        };
        assert_eq!(&body[instance.symbol], ">");
        assert_eq!(definition.cells, [false, false, true]);
        for x in [
            instance.parameter.add(&Q::one().neg()),
            instance.parameter.clone(),
            instance.parameter.add(&Q::one()),
        ] {
            let exact = program
                .evaluate([(&program.inputs()[0], Binding::Measurement(x.clone()))])
                .expect("exact");
            assert_eq!(definition.holds(&x, &instance.parameter), exact[0].1);
        }
    }
    assert!(grammar
        .parse("Crude Oil (Mar >67.90 (2:30PM)")
        .expect("grammar")
        .is_none());
    let signed = grammar
        .parse("GDP >=-9.0%")
        .expect("signed")
        .expect("predicate");
    assert!(signed.definitions[0].holds(&signed.parameter, &signed.parameter));
    assert!(grammar
        .parse("GDP >=-9.0% cancellation")
        .expect("syntax")
        .is_none());
    assert!(grammar.parse("AUD/JPY >72.20 (7AM) >20").is_err());
    assert!(grammar
        .parse("AUD/JPY >72.20 (7AM) extra")
        .expect("syntax")
        .is_none());
    let row = records()
        .find(|r| r["text"] == "AUD/JPY >72.20 (7AM)")
        .expect("raw issue");
    let (doc, mut nodes) = annotation(&row);
    let text = SourceText::read(&doc).expect("source");
    let clause = text.cite(1, 0..doc.bytes().len()).expect("clause");
    nodes.get_mut(&1).expect("operator").kind = "ge".to_owned();
    let altered = compile(&text, clause, nodes).expect("counterfactual");
    grammar
        .learn(&text, &altered, [2; 32])
        .expect("competing reading");
    let binding = grammar
        .parse("ZCASH >700 (6PM)")
        .expect("syntax")
        .expect("test");
    assert_eq!(binding.definitions.len(), 2);
    assert_ne!(
        binding.definitions[0].cells[1],
        binding.definitions[1].cells[1]
    );
}

#[test]
fn source_qualifiers_cannot_disappear_or_absorb_an_attached_operand() {
    let record = records()
        .find(|r| r["identity"] == "ECUNE")
        .expect("held-out unemployment clause");
    let (doc, nodes) = annotation(&record);
    let source = SourceText::read(&doc).expect("source");
    let whole = source.cite(1, 0..doc.bytes().len()).expect("clause");
    let text = source.text_at(&whole).expect("text");
    let observed = source
        .relative_range(&whole, &nodes[&1].span)
        .expect("measured quantity");
    let op = source
        .relative_range(&whole, &nodes[&2].span)
        .expect("operator");
    let qualifier = " (as reported by BLS)";
    let head = observed.end - qualifier.len();
    assert_eq!(&text[head..observed.end], qualifier);
    let links = [(op.start, "that")];
    assert_eq!(
        qualifier_end(text, head, &links, &BTreeSet::new()),
        Some(observed.end)
    );
    assert_eq!(
        qualifier_end(text, head, &links, &BTreeSet::from([head + 2])),
        None
    );
    assert_eq!(
        qualifier_end(text, head, &[(op.start, "or")], &BTreeSet::new()),
        None
    );
    assert_eq!(
        qualifier_end(&text[..observed.end - 1], head, &links, &BTreeSet::new()),
        None
    );
}

#[test]
fn declaration_parameters_and_measurements_cannot_swap() {
    for row in records().filter(|r| r["issuer"] == "ForecastEx" || r["issuer"] == "CME") {
        let (doc, nodes) = annotation(&row);
        let text = SourceText::read(&doc).expect("source");
        let clause = text.cite(1, 0..doc.bytes().len()).expect("clause");
        let program = compile(&text, clause, nodes).expect("question");
        let [x, k] = program.inputs() else {
            panic!("expected two arguments")
        };
        assert!(matches!(
            program.evaluate([
                (k, Binding::Measurement(Q::one())),
                (x, Binding::Parameter(Q::one()))
            ]),
            Err(Fault::Bindings)
        ));
        let holds = |v| {
            program
                .evaluate([
                    (k, Binding::Parameter(Q::one())),
                    (x, Binding::Measurement(v)),
                ])
                .expect("test")[0]
                .1
        };
        let expected = match row["nodes"][2][0].as_str().expect("order") {
            "lt" => [true, false, false],
            "le" => [true, true, false],
            "eq" => [false, true, false],
            "ge" => [false, true, true],
            "gt" => [false, false, true],
            other => panic!("missing truth table for {other}"),
        };
        assert_eq!(
            [holds(Q::zero()), holds(Q::one()), holds(Q::from_u64(2))],
            expected,
            "{}",
            row["text"]
        );
    }
}

#[test]
fn grouped_numerals_preserve_exact_values_and_reject_broken_groups() {
    assert!(numeral(b"+50,700") == Some(Q::from_u64(50700)));
    assert!(numeral(b"-1,234.125") == numeral(b"-1234.125"));
    for invalid in [
        b"1,00".as_slice(),
        b"2,3.4",
        b"1.2,345",
        b"1,234.0.8",
        b"$4",
        b"42-43",
    ] {
        assert!(numeral(invalid).is_none());
    }
}

#[test]
fn factorized_mixed_ladders_match_exact_in_both_directions_and_at_ties() {
    use crate::factor::Axis;
    use crate::measurement::{
        link::{exercise, quantity},
        separation::{cells, partition, Test},
    };
    let mut programs = Vec::new();
    for row in records().filter(|r| r["issuer"] == "CME" || r["issuer"] == "ForecastEx") {
        let (doc, nodes) = annotation(&row);
        let source = SourceText::read(&doc).unwrap();
        let clause = source.cite(1, 0..doc.bytes().len()).unwrap();
        programs.push(compile(&source, clause, nodes).unwrap());
    }
    // Actual FF_121026_3.875 strike and other observed publication levels.
    let strikes = ["4.125", "3.875", "3.875", "-0.1", "4.00", "3.75"].map(|s| quantity(s).unwrap());
    let claims = programs
        .iter()
        .zip(strikes.iter().cycle())
        .collect::<Vec<_>>();
    let axis = Axis::new(
        claims
            .iter()
            .map(|(p, k)| ((*k).clone(), cells(p).unwrap())),
    )
    .unwrap();
    assert_eq!(axis.cuts().len(), 5);
    assert_eq!(axis.claims(), programs.len());
    let points = [
        "4-1/4", "3.875", "3‑3/4", "-0.2", "-0.1", "0", "4", "3.875", "4.125",
    ]
    .map(|s| quantity(s).unwrap());
    for x in &points {
        for y in &points {
            let mut expected = BTreeMap::new();
            for (i, (program, k)) in claims.iter().enumerate() {
                let before = exercise(program, x, k).unwrap();
                let after = exercise(program, y, k).unwrap();
                assert_eq!(axis.at(x).active(i), Some(before));
                if before != after {
                    expected.insert(i, after);
                }
            }
            let mut actual = BTreeMap::new();
            axis.changes(x, y, |i, b| assert!(actual.insert(i, b).is_none()));
            assert_eq!(actual, expected);
        }
    }
    let tests = claims
        .iter()
        .map(|(program, k)| Test {
            program,
            point: &points[0],
            threshold: k,
        })
        .collect::<Vec<_>>();
    let witnesses = partition(&tests).unwrap();
    assert_eq!(witnesses.len(), 2 * axis.cuts().len() + 1);
    for cell in witnesses {
        let x = points[0].add(&cell.offset);
        let pos = axis.at(&x);
        assert_eq!(cell.boundary, axis.cuts().contains(&x));
        for (i, y) in cell.activations.into_iter().enumerate() {
            assert_eq!(Some(y), pos.active(i));
        }
    }
}

#[test]
fn a_quoted_level_is_scoped_by_version_and_date_not_table_position() {
    use crate::measurement::{
        calendar::Calendar,
        column::Columns,
        link::{quantity, Reduction},
    };
    // ForecastEx FFTermsandConditions and the Federal Reserve openmarket.htm
    // table, December 2026. Only the physical order of the two rows is varied.
    let rule="the official website of the Federal Reserve in the latest table entry under the Column titled “Level (%)”";
    let terms = Document::field(b"terms", b"FF", Arc::from(rule.as_bytes())).unwrap();
    let source = SourceText::read(&terms).unwrap();
    let site = source.cite(1, 0..rule.len()).unwrap();
    let rows = [
        "| December 10  | 25       | 0        | 4.00-4.25 |",
        "| September 17 | 25       | 0        | 3.75-4.00 |",
    ];
    let mut previous = None;
    for order in [[0, 1], [1, 0]] {
        let table=format!("#### 2026\n\n| Date         | Increase | Decrease | Level (%) |\n|--------------|----------|----------|-----------|\n{}\n{}\n",rows[order[0]],rows[order[1]]);
        let snapshot = Document::field(
            b"Federal Reserve",
            b"openmarket.htm",
            Arc::from(table.as_bytes()),
        )
        .unwrap();
        let layer = SourceText::read(&snapshot).unwrap();
        let columns = Columns::read(&layer, &Calendar::english()).unwrap();
        let names = columns.references(&source, &site).unwrap();
        let [field] = names.as_slice() else {
            panic!("expected one quoted column")
        };
        assert!(field.latest_at(20260916).is_err());
        assert!(field.latest_at(20260229).is_err());
        let prior = &field.latest_at(20261209).unwrap()[0];
        let current = &field.latest_at(20261210).unwrap()[0];
        assert!(prior.reduce(&layer, Reduction::Mean).unwrap() == quantity("3.875").unwrap());
        assert!(current.reduce(&layer, Reduction::Mean).unwrap() == quantity("4.125").unwrap());
        assert!(current.reduce(&layer, Reduction::Least).unwrap() == quantity("4").unwrap());
        assert!(current.reduce(&layer, Reduction::Greatest).unwrap() == quantity("4.25").unwrap());
        if let Some(ref old) = previous {
            assert!(layer.text_at(old).is_err());
        }
        previous = Some(current.cell.clone());
    }
    assert!(quantity("-3‑1/2") == quantity("-3.5"));
    for bad in ["1/0", "1/2/3", "3‑/4", "1--2/3"] {
        assert!(quantity(bad).is_none());
    }
}
