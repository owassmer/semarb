use std::sync::Arc;

use codec::rows_description::LoadedCatalog;
use codec::{project_grammar_node, tree::http_exchange_node};
use exact::amount::ScalarExpr;
use exact::description::{Citation, Code};
use exact::evidence::{Arrived, Assertion, BootClock, Establishes, Flow, Projected, Stamp, Writer};
use exact::history::{FixBasis, VenueEntry, Written};
use exact::name::Source;
use exact::num::{Mag, Q};
use exact::opt::Opt;
use exact::payout::{
    BasisWritten, Fixes, FormWritten, Held, Owed, Paid, PayInput, Position, ProductWritten,
    QuantityRef, Release, Said, When,
};
use exact::schema::{ByteSpan, Digest, ParamValue, Passage, SourceVersion};
use exact::text::Text;
use exact::view::{Applied, View};
use reading::corpus::{Corpus, Document, DocumentError, Reference, ReferenceKind, Rulebook};
use reading::prefill::{Binding, Context, Deployment, Fault, Order, PairQuestion, Reply, NAME};
use reading::relation::{project, Projection, Relation, Support};
use reading::settlement::{Fault as SettlementFault, JointSettlement, Program};
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};

fn catalog() -> LoadedCatalog {
    LoadedCatalog::from_json_bytes(include_bytes!("../../../rows/compiled/full.json"))
        .expect("the desk catalog")
}

fn arrive(catalog: &LoadedCatalog, fixture: &Value, position: Mag) -> Arrived {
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
    Arrived::from_delivered(
        position,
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
    )
}

fn read_capture(fixture: &Value) -> Vec<Assertion> {
    let catalog = catalog();
    let arrived = arrive(&catalog, fixture, Mag::one());
    let Establishes::What { assertions } = catalog.establishes(&arrived) else {
        panic!("the reply is as described");
    };
    assertions
}

#[test]
fn a_declared_market_has_a_rulebook_at_the_shared_view_cut_before_any_book() {
    let catalog = catalog();
    let market: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json"
    ))
    .expect("the retained Market reply");
    let series: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_list.json"
    ))
    .expect("the retained Series reply");
    let arrived = arrive(&catalog, &market, Mag::zero());
    let next = arrive(&catalog, &series, Mag::one());
    let (descriptions, writers, terms) = catalog.into_view_parts();
    let view = View::under(descriptions, writers, terms);
    let Applied::After { now: view, .. } = view.apply(arrived) else {
        panic!("the market arrives at the view's cut");
    };
    let Applied::After { now: view, .. } = view.apply(next) else {
        panic!("the series arrive at the next cut");
    };
    let books: Vec<_> = Rulebook::listings(&view).collect();
    assert_eq!(books.len(), 1, "series are agreements above the listing");
    let book = &books[0];
    assert_eq!(
        book.listing.agreement.id().code(),
        b"KXBTC15M-26DEC071730-30"
    );
    assert!(book.cut == *view.next() && book.cut == Mag::from_u64(2));
    assert!(book.listing.records.iter().any(Mag::is_zero));
    assert!(
        !book.listing.wants.is_empty(),
        "the listing's parent terms are still owed"
    );
    let corpus = Corpus::default();
    let scope = book.close(&corpus);
    assert_eq!(
        scope.unread.len(),
        2,
        "both inline descriptions are available to compile"
    );
    assert!(scope.documents.iter().any(|document| {
        document.bytes()
            == market["payload"]["markets"][0]["rules_primary"]
                .as_str()
                .unwrap()
                .as_bytes()
    }));
}

#[test]
fn a_shared_term_and_governing_passage_reach_the_exact_joint_cash_law() {
    let catalog = catalog();
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json"
    ))
    .unwrap();
    let recorded = arrive(&catalog, &fixture, Mag::zero());
    let (descriptions, writers, terms) = catalog.into_view_parts();
    let Applied::After { now: view, .. } =
        View::under(descriptions, writers, terms).apply(recorded)
    else {
        panic!("the retained listing was read at the current cut");
    };
    let book = Rulebook::listings(&view).next().expect("the listing");
    let corpus = Corpus::default();
    let closure = book.close(&corpus);
    let code = |registry: &[u8], code: &[u8]| Code {
        registry: Text::from_bytes(registry),
        code: Text::from_bytes(code),
    };
    let citations: Vec<_> = closure
        .documents
        .iter()
        .map(|document| {
            let passage = document.passage(0..document.bytes().len()).unwrap();
            let source = passage.version.source.id();
            Citation {
                source: code(source.registry(), source.code()),
                version: passage.version.digest,
                span: passage.span,
            }
        })
        .collect();
    let term = |name: &[u8]| {
        book.listing
            .terms
            .iter()
            .find_map(|parameter| {
                if parameter.quantity.id().code() == name {
                    if let ParamValue::Scalar { value } = &parameter.value {
                        return Some(value.clone());
                    }
                }
                None
            })
            .expect("the retained listing gives the parameter")
    };
    let pay = |when_le: Q, otherwise: Q| ScalarExpr::IfLe {
        a: Box::new(ScalarExpr::Input {
            name: PayInput::Param { at: 0 },
        }),
        b: Box::new(ScalarExpr::Input {
            name: PayInput::Settled,
        }),
        when_le: Box::new(ScalarExpr::Const { value: when_le }),
        otherwise: Box::new(ScalarExpr::Const { value: otherwise }),
    };
    // This program exercises the recorded market's nominal condition. The outstanding parent
    // terms and reference readings remain open, including any provisions outside that condition.
    let whole = term(b"notional value");
    let mut products = [ProductWritten {
        product: code(b"kalshi product", b"KXBTC15M"),
        params: vec![
            Text::from_bytes(b"floor strike"),
            Text::from_bytes(b"window"),
        ],
        constants: Vec::new(),
        asset: code(b"asset", b"USD"),
        bases: vec![BasisWritten {
            basis: FixBasis::Nominal,
            when: When::Released {
                of: QuantityRef {
                    party: code(b"party", b"CF Benchmarks"),
                    quantity: code(b"quantity", b"BRTI 60-second simple average rounded to 2dp"),
                    period: 1,
                },
                deadline: Opt::None,
            },
            fixes: Fixes::Released {
                release: Release::First,
            },
            owed: Owed::Unbounded,
            passages: citations.clone(),
        }],
        forms: vec![FormWritten {
            name: Text::from_bytes(b"at least"),
            yes: pay(whole.clone(), Q::zero()),
            no: pay(Q::zero(), whole.clone()),
        }],
        passages: citations,
    }];
    let identity = &book.listing.agreement;
    let positions = [Held::Yes, Held::No].map(|held| Position {
        listing: code(identity.id().registry(), identity.id().code()),
        product: 0,
        form: 0,
        held,
        said: vec![
            Said::Number {
                value: term(b"floor strike"),
            },
            Said::Text {
                value: Text::from_bytes(b"60 seconds before 2026-12-07 17:30 EST"),
            },
        ],
    });
    let scope = [identity.clone(), identity.clone()];
    let read = |products: &[ProductWritten]| {
        JointSettlement::read(
            &view,
            &scope,
            &corpus,
            [Program {
                products,
                positions: &positions,
            }],
        )
    };
    let Ok(joint) = read(&products) else {
        panic!("the current listing and exact citations support the nominal program");
    };
    assert!(joint.cut == *view.next());
    assert_eq!(joint.listings.len(), 2);
    assert_eq!(joint.unread.len(), 2);
    assert!(joint
        .listings
        .iter()
        .all(|listing| !listing.owed.is_empty()));
    let paid_whole = |paid: &Paid| match paid {
        Paid::Exact { value } => Some(value == &whole),
        Paid::Determined { .. } | Paid::Unresolved => None,
    };
    assert_eq!(
        joint.project(
            |_, cell| Some(
                cell.paid
                    .iter()
                    .all(|paid| matches!(paid, Paid::Exact { .. }))
            ),
            |_, cell| Some((paid_whole(&cell.paid[0])?, paid_whole(&cell.paid[1])?)),
        ),
        Some(Projection::Determined(Support::from(Relation::Negation)))
    );
    products[0].passages[0].version = products[0].passages[1].version.clone();
    assert!(matches!(
        read(&products),
        Err(SettlementFault::Passage(DocumentError::Version))
    ));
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
                entry: VenueEntry::AgreementTerms { params },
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
    let Ok(names) = names.try_into() else {
        panic!("four source names in the reply");
    };
    names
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
            a: primary_rule.clone().into(),
            b: secondary_rule.clone().into(),
            when: vec![primary_rule.clone().into()],
            bindings: vec![Binding {
                occurrence: primary_rule.clone().into(),
                definition: secondary_rule.clone().into(),
            }],
            rules: vec![secondary_rule.clone().into()],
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
    assert!(answer.context.a.original() == &primary_rule);
    assert!(answer.context.b.original() == &secondary_rule);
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
