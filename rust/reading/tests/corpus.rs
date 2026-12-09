use std::sync::Arc;

use codec::rows_description::LoadedCatalog;
use codec::{project_grammar_node, tree::http_exchange_node};
use exact::evidence::{Arrived, Assertion, BootClock, Establishes, Flow, Projected, Stamp, Writer};
use exact::history::{VenueEntry, Written};
use exact::name::Source;
use exact::num::Mag;
use exact::opt::Opt;
use exact::schema::{ByteSpan, Digest, ParamValue, Passage, SourceVersion};
use exact::text::Text;
use reading::corpus::{Corpus, Document, DocumentError, Reference, ReferenceKind};
use reading::prefill::{Binding, Context, Deployment, Fault, Order, PairQuestion, Reply, NAME};
use reading::relation::{project, Projection, Relation, Support};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};

fn read_capture(fixture: &Value) -> Vec<Assertion> {
    let catalog =
        LoadedCatalog::from_json_bytes(include_bytes!("../../../rows/compiled/full.json"))
            .expect("the desk catalog");
    let origin = fixture["origin"].as_str().expect("capture origin");
    let channel = fixture["channel"].as_str().expect("capture channel");
    let exchange = &fixture["http_exchange"];
    let desc = catalog
        .received_channel(origin, channel)
        .expect("the catalog describes the read");
    let bytes = serde_json::to_vec(&fixture["payload"]).expect("reply bytes");
    let body = project_grammar_node(&desc.grammar, &bytes).expect("the reply's tree");
    let target = exchange["target"]
        .as_str()
        .expect("the exchange's request target");
    let root = http_exchange_node(0, "GET", target, None, 200, &[], Some(body))
        .expect("the exchange tree");
    let stamp = Stamp {
        wall_ns: Mag::zero(),
        monotonic_ns: Mag::zero(),
    };
    let writer = Writer {
        run: Mag::zero(),
        clock: BootClock {
            host: Text::from_bytes(b"host"),
            boot: Text::from_bytes(b"boot"),
            clock: Text::from_bytes(b"clock"),
        },
    };
    let arrived = Arrived::from_delivered(
        Mag::one(),
        Flow::Received {
            origin: Text::from_bytes(origin.as_bytes()),
            channel: Text::from_bytes(channel.as_bytes()),
        },
        Opt::Some { value: Mag::zero() },
        stamp,
        writer,
        Opt::None,
        Opt::None,
        Projected::Tree { root },
    );
    let Establishes::What { assertions } = catalog.establishes(&arrived) else {
        panic!("the reply is as described");
    };
    assertions
}

fn source_names() -> [Source; 4] {
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_list.json"
    ))
    .expect("a retained Series reply");
    let assertions = read_capture(&fixture);
    let names: Vec<Source> = assertions
        .iter()
        .flat_map(|assertion| match &assertion.occurrence().written {
            Written::Venue {
                entry: VenueEntry::ListingTerms { params, .. },
                ..
            } => params
                .iter()
                .filter_map(|param| {
                    if let ParamValue::Source { source } = &param.value {
                        Some(source.clone())
                    } else {
                        None
                    }
                })
                .collect(),
            Written::Venue { .. }
            | Written::Publisher { .. }
            | Written::Power { .. }
            | Written::Rail { .. }
            | Written::Keeper { .. }
            | Written::Issuer { .. }
            | Written::Parties { .. } => Vec::new(),
        })
        .collect();
    names
        .try_into()
        .ok()
        .expect("four source names in the reply")
}

#[test]
fn recorded_market_text_carries_the_conditional_question_and_its_versions() {
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json"
    ))
    .expect("the retained Market reply");
    let assertions = read_capture(&fixture);
    let fields = &fixture["payload"]["markets"][0];
    let mut sources: Vec<Document> = assertions
        .iter()
        .flat_map(|assertion| {
            if let Written::Venue {
                entry: VenueEntry::ListingTerms { params, .. },
                ..
            } = &assertion.occurrence().written
            {
                params
                    .iter()
                    .filter_map(|param| Document::inline(&param.value))
                    .collect()
            } else {
                Vec::new()
            }
        })
        .collect();
    assert_eq!(sources.len(), 2);
    let secondary = sources.pop().expect("the secondary description");
    let primary = sources.pop().expect("the primary description");
    assert_eq!(
        primary.bytes(),
        fields["rules_primary"].as_str().unwrap().as_bytes()
    );
    assert_eq!(
        secondary.bytes(),
        fields["rules_secondary"].as_str().unwrap().as_bytes()
    );
    assert!(primary.version().source != secondary.version().source);
    let primary_rule = primary.passage(0..primary.bytes().len()).unwrap();
    let secondary_rule = secondary.passage(0..secondary.bytes().len()).unwrap();
    let roots = [
        primary.version().source.clone(),
        secondary.version().source.clone(),
    ];
    let mut corpus = Corpus::default();
    corpus
        .file(primary, vec![])
        .expect("the primary description");
    corpus
        .file(secondary, vec![])
        .expect("the secondary description");
    let scope = corpus.close(&roots);
    // These two model answers exercise the wiring. The archived text and its version are the
    // test data. The two proposed interpretations and the model replies are controls.
    let Some(Projection::Open(open)) = project([
        Support::from(Relation::AImpliesB),
        Support::from(Relation::Independent),
    ]) else {
        panic!("the two interpretations disagree");
    };
    let model = Deployment {
        requested: "example-alias".into(),
        model: "example-model".into(),
        version: "revision".into(),
    };
    let asked = PairQuestion::conditioned(
        model.clone(),
        "2026-12-07",
        &scope,
        Context {
            cut: Mag::from_u64(2),
            a: primary_rule.clone(),
            b: secondary_rule.clone(),
            when: vec![primary_rule.clone()],
            bindings: vec![Binding {
                occurrence: primary_rule.clone(),
                definition: secondary_rule.clone(),
            }],
            rules: vec![secondary_rule.clone()],
        },
        open,
    )
    .expect("both governing passages are in scope");
    assert_ne!(asked.digest(Order::AThenB), asked.digest(Order::BThenA));
    let received = |order, option: Relation, p: f64| {
        let request = asked.request(order);
        let criteria = request["questions"][NAME]["criteria"]
            .as_object()
            .expect("the partition");
        assert_eq!(criteria.len(), 2);
        let probabilities: serde_json::Map<String, Value> = criteria
            .keys()
            .map(|key| {
                (
                    key.clone(),
                    json!(if key == option.key() { p } else { 1.0 - p }),
                )
            })
            .collect();
        Reply {
            request: asked.digest(order),
            version: model.version.clone(),
            body: json!({"model": model.model, "answers": { (NAME): {
                "type": "choice", "probabilities": probabilities
            }}}),
        }
    };
    let forward = received(Order::AThenB, Relation::AImpliesB, 0.25);
    let mut reverse = received(Order::BThenA, Relation::BImpliesA, 0.5);
    let answer = asked.answer(&forward, &reverse).expect("both orders");
    assert_eq!(answer.relations.ab.of(Relation::AImpliesB), 0.25);
    assert_eq!(answer.relations.ba.of(Relation::AImpliesB), 0.5);
    assert_eq!(answer.supports.len(), 2);
    assert!(answer.context.a == primary_rule && answer.context.b == secondary_rule);
    assert!(matches!(
        asked.answer(&reverse, &forward),
        Err(Fault::Request(Order::AThenB))
    ));
    reverse.version.push('2');
    assert!(matches!(
        asked.answer(&forward, &reverse),
        Err(Fault::Deployment(Order::BThenA))
    ));
}

fn document(source: Source, bytes: &'static [u8]) -> Document {
    let digest = Digest::from_bytes(&Sha256::digest(bytes)).expect("SHA-256");
    Document::of(SourceVersion { source, digest }, Arc::from(bytes)).expect("the source's bytes")
}

fn reference(document: &Document, target: &Source, kind: ReferenceKind) -> Reference {
    let length = u64::try_from(document.bytes().len()).expect("document length in a word");
    Reference {
        passage: Passage {
            version: document.version().clone(),
            span: ByteSpan::of(Mag::zero(), Mag::from_u64(length)).expect("a span"),
        },
        target: target.clone(),
        kind,
    }
}

fn sources(scope: &reading::corpus::Closure<'_>) -> Vec<Source> {
    scope
        .documents
        .iter()
        .map(|document| document.version().source.clone())
        .collect()
}

#[test]
fn corpus_closes_both_ways_and_invalidates_readers_of_a_revision() {
    let [root, referenced, amendment, independent] = source_names();
    let terms = document(root.clone(), b"See the settlement methodology.");
    let method = document(referenced.clone(), b"The methodology in force.");
    let change = document(
        amendment.clone(),
        b"This amendment governs the settlement methodology.",
    );
    let lower = reference(&terms, &referenced, ReferenceKind::Reads);
    let upper = reference(&change, &referenced, ReferenceKind::Governs);

    let mut corpus = Corpus::default();
    corpus.file(terms, vec![lower]).expect("the terms");
    corpus
        .file(document(independent.clone(), b"Other terms."), vec![])
        .expect("other terms");
    assert!(corpus.close(std::slice::from_ref(&root)).owed == vec![referenced.clone()]);
    corpus.file(method, vec![]).expect("the methodology");
    let affected = corpus
        .file(change.clone(), vec![upper.clone()])
        .expect("the amendment");
    assert!(affected.len() == 3 && affected.contains(&root) && !affected.contains(&independent));
    let scope = corpus.close(std::slice::from_ref(&root));
    assert!(scope.owed.is_empty() && scope.references.len() == 2);
    assert!(sources(&scope).contains(&amendment));
    assert!(corpus
        .file(change.clone(), vec![upper.clone(), upper])
        .expect("restated")
        .is_empty());

    let revised = document(amendment.clone(), b"This text now governs other terms.");
    let new_ref = reference(&revised, &independent, ReferenceKind::Governs);
    let affected = corpus.file(revised, vec![new_ref]).expect("a revision");
    assert!(affected.contains(&independent) && affected.contains(&root));
    assert!(!sources(&corpus.close(std::slice::from_ref(&root))).contains(&amendment));
    assert!(sources(&corpus.close(std::slice::from_ref(&independent))).contains(&amendment));
    assert!(
        corpus.withdraw(change.version()).is_empty(),
        "a past version cannot withdraw a revision"
    );
}

#[test]
fn a_read_and_a_governing_reference_each_support_their_common_dependence() {
    let [root, referenced, _, _] = source_names();
    let terms = document(root.clone(), b"See the rule.");
    let rule = document(referenced.clone(), b"This rule governs those terms.");
    let dependency = reference(&terms, &referenced, ReferenceKind::Reads);
    let governance = reference(&rule, &root, ReferenceKind::Governs);
    let mut corpus = Corpus::default();
    corpus.file(terms, vec![dependency]).expect("the terms");
    corpus
        .file(rule, vec![governance.clone()])
        .expect("the rule");
    let revision = document(referenced.clone(), b"This rule stands on its own now.");
    assert!(matches!(
        corpus.file(revision.clone(), vec![governance]),
        Err(DocumentError::Version)
    ));
    corpus.file(revision.clone(), vec![]).expect("the revision");
    assert!(sources(&corpus.close(std::slice::from_ref(&root))).contains(&referenced));
    corpus.withdraw(revision.version());
    assert!(corpus.close(&[root]).owed == vec![referenced]);
}
