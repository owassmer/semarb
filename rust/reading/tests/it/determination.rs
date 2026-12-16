//! Determinations as lessons, on real settled Kalshi markets.
//!
//! The fixture is every settled market of one Kalshi series (KXHIGHNY, the high temperature in
//! New York City) the venue served on 14 December 2026: each market's rules text, the value the
//! exchange states it settled on (`expiration_value`), and what one Yes contract paid
//! (`settlement_value_dollars`). Sibling markets of one day differ only in their strikes, so the
//! determinations of each construction (greater than, less than, between) are trials of one
//! payout program, and the synthesis must find a program that reproduces every one of them from
//! the strikes the text writes and the stated value, boundaries included.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use reading::formula::Bindings;
use reading::semantic::determination::{lessons, number_text, Governing, READING_TASK, TASK};
use reading::semantic::index::{HierarchicalIndex, RouteQuery};
use reading::semantic::egraph::{Allowed, ClaimKey, LoweredReading, NormativeOutcome, WallAuthority};
use reading::semantic::relation::{candidates, check_factors, observation_counts, relation};
use reading::semantic::graph::BindingTarget;
use reading::semantic::shard::{
    BodyRecord, CaseRecord, DocumentRecord, Families, Name, Receipt, SlotSite, StatedBy,
    TextPageRecord, TextRecord, Window,
};
use serde_json::Value;
use sha2::{Digest, Sha256};

const FIXTURE: &str = include_str!("../fixtures/kalshi_kxhighny_settled.json");

fn hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn name(registry: &str, code: &str) -> Name {
    Name {
        registry: registry.into(),
        code: code.into(),
    }
}

/// The spans of a rules text a template fills: each month-name date whole (a date is one
/// value), and each other run of digits.
fn values(text: &str) -> Vec<Range<usize>> {
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let month = MONTHS
            .iter()
            .find(|m| text.get(i..i + m.len()) == Some(**m) && bytes.get(i + m.len()) == Some(&b' '));
        if let Some(m) = month {
            // `Mon D, YYYY`
            let mut j = i + m.len() + 1;
            while bytes.get(j).is_some_and(u8::is_ascii_digit) {
                j += 1;
            }
            if text.get(j..j + 2) == Some(", ") {
                let mut k = j + 2;
                while bytes.get(k).is_some_and(u8::is_ascii_digit) {
                    k += 1;
                }
                out.push(i..k);
                i = k;
                continue;
            }
        }
        if bytes[i].is_ascii_digit() {
            let start = i;
            while bytes.get(i).is_some_and(|b| b.is_ascii_digit() || *b == b'.') {
                i += 1;
            }
            out.push(start..i);
            continue;
        }
        i += 1;
    }
    out
}

struct Market {
    ticker: String,
    event: String,
    rules: String,
    stated: String,
    paid: String,
    settled_ns: u64,
}

fn markets() -> Vec<Market> {
    let fixture: Value = serde_json::from_str(FIXTURE).expect("fixture");
    let mut out = Vec::new();
    for m in fixture["markets"].as_array().expect("markets") {
        let ts = m["settlement_ts"].as_str().expect("settlement_ts");
        // `2026-12-13T13:08:10.389377Z` read as nanoseconds of its order, not of the calendar:
        // the digits in sequence order the settlements exactly.
        let digits: String = ts.chars().filter(char::is_ascii_digit).collect();
        let settled_ns: u64 = digits[..17].parse().expect("timestamp digits");
        out.push(Market {
            ticker: m["ticker"].as_str().expect("ticker").into(),
            event: m["event_ticker"].as_str().expect("event").into(),
            rules: m["rules_primary"].as_str().expect("rules").into(),
            stated: m["expiration_value"].as_str().expect("stated").into(),
            paid: m["settlement_value_dollars"].as_str().expect("paid").into(),
            settled_ns,
        });
    }
    out.sort_by_key(|m| m.settled_ns);
    out
}

struct View {
    cases: Vec<CaseRecord>,
    texts: BTreeMap<String, TextRecord>,
    bodies: BTreeMap<String, BodyRecord>,
    sites: BTreeMap<String, Vec<SlotSite>>,
    documents: BTreeMap<Name, DocumentRecord>,
    index: HierarchicalIndex,
    cut: u64,
}

impl View {
    fn governing(&self) -> Governing<'_> {
        Governing {
            documents: &self.documents,
            index: &self.index,
        }
    }
}

/// The corpus a shard would hold for these markets: one text per rules page, the slots each
/// template fills (a value that differs across the siblings sharing a skeleton), and one case
/// per determination.
fn view(markets: &[Market]) -> View {
    let mut bodies = BTreeMap::new();
    let mut texts = BTreeMap::new();
    let mut cases = Vec::new();
    // Template: the rules text with every value written as `{}`; its members are each
    // market's layer, value spans and text.
    type Members = Vec<(String, Vec<Range<usize>>, String)>;
    let mut by_skeleton: BTreeMap<String, Members> = BTreeMap::new();
    for (i, m) in markets.iter().enumerate() {
        let layer = hex(m.rules.as_bytes());
        bodies.insert(
            layer.clone(),
            BodyRecord {
                sha256: layer.clone(),
                bytes: u64::try_from(m.rules.len()).expect("len"),
                text: m.rules.clone(),
            },
        );
        let spans = values(&m.rules);
        let mut skeleton = String::new();
        let mut at = 0;
        for s in &spans {
            skeleton.push_str(&m.rules[at..s.start]);
            skeleton.push_str("{}");
            at = s.end;
        }
        skeleton.push_str(&m.rules[at..]);
        by_skeleton
            .entry(skeleton)
            .or_default()
            .push((layer.clone(), spans, m.rules.clone()));
        let receipt = Receipt {
            tape: "kalshi-settled".into(),
            seq: u64::try_from(i).expect("seq"),
            wall_ns: m.settled_ns,
            cut_ns: m.settled_ns,
        };
        let stated_by = StatedBy {
            origin: "kalshi".into(),
            grammar: "rest/markets".into(),
        };
        let text_id = format!("text:{}", m.ticker);
        texts.insert(
            text_id.clone(),
            TextRecord {
                id: text_id.clone(),
                subject_agreement: name("kalshi market", &m.ticker),
                subject_parameter: name("term", "rules_primary"),
                stated_by: stated_by.clone(),
                constituting_source: Some(name("kalshi series", "KXHIGHNY")),
                parents: vec![name("kalshi event", &m.event)],
                extraction: "inline-utf8".into(),
                pages: vec![TextPageRecord {
                    number: 1,
                    layer,
                    bytes: u64::try_from(m.rules.len()).expect("len"),
                    cell: None,
                }],
                usable_from: receipt.clone(),
            },
        );
        cases.push(CaseRecord {
            id: format!("case:{}", m.ticker),
            determination: format!("determination:{}", m.ticker),
            listing: name("kalshi market", &m.ticker),
            stated_by,
            declared: receipt.clone(),
            texts: vec![text_id],
            declared_fields: vec![],
            label: String::new(),
            payout: m.paid.clone(),
            unit_asset: Some(name("currency", "USD")),
            unit_scale: "1".into(),
            basis: None,
            preliminary: false,
            stated_underlying_text: Some(m.stated.clone()),
            stated_underlying_exact: Some(m.stated.clone()),
            supersedes: None,
            usable_from: receipt,
            families: Families {
                sources: vec![name("kalshi series", "KXHIGHNY")],
                parents: vec![],
                construction: None,
            },
        });
    }
    let mut sites: BTreeMap<String, Vec<SlotSite>> = BTreeMap::new();
    for (skeleton, members) in &by_skeleton {
        let template = hex(skeleton.as_bytes());
        let slots = members[0].1.len();
        for k in 0..slots {
            let varies = members
                .iter()
                .any(|(_, spans, text)| text[spans[k].clone()] != members[0].2[members[0].1[k].clone()]);
            if !varies {
                continue;
            }
            for (layer, spans, text) in members {
                sites.entry(layer.clone()).or_default().push(SlotSite {
                    template: template.clone(),
                    slot: u32::try_from(k).expect("slot"),
                    layer: layer.clone(),
                    bytes: spans[k].clone(),
                    quote: text[spans[k].clone()].to_owned(),
                    usable_cut_ns: 0,
                });
            }
        }
    }
    let cut = markets.iter().map(|m| m.settled_ns).max().expect("markets") + 1;
    View {
        cases,
        texts,
        bodies,
        sites,
        documents: BTreeMap::new(),
        index: HierarchicalIndex::new(8).expect("index"),
        cut,
    }
}

#[test]
fn every_settled_kxhighny_market_is_reproduced_by_its_construction_and_teaches_its_boundaries() {
    let markets = markets();
    assert_eq!(markets.len(), 408);
    let v = view(&markets);
    let taught = lessons(&v.cases, &v.texts, &v.bodies, &v.sites, &v.governing(), Window::before(v.cut))
        .expect("lessons");
    let c = &taught.census;
    assert_eq!(c.cases, 408);
    assert_eq!(
        (c.without_stated_value, c.without_asset_unit, c.without_text, c.unreadable_payout),
        (0, 0, 0, 0)
    );
    // Greater than, less than, between: three constructions, each explained by programs that
    // pay what every one of its determinations paid.
    assert_eq!(c.constructions, 3, "{:?}", taught.constructions);
    assert_eq!(c.explained_constructions, 3, "{:?}", c.unexplained_constructions);
    assert_eq!(c.reproduced_cases, 408);
    // Some determinations narrowed what the texts could mean within their construction, and
    // every determination was read against its issuer's programs as they then stood.
    eprintln!("census {c:?}");
    assert!(c.choices > 0);
    assert_eq!(c.readings + c.readings_without_contrast, 408);
    assert!(c.readings > 0);
    assert_eq!(c.choices + c.readings, taught.choices.len());
    for choice in &taught.choices {
        assert!(choice.task == TASK || choice.task == READING_TASK);
        assert!(choice.compatible.iter().any(|&b| b) && choice.compatible.iter().any(|&b| !b));
        // Every alternative is a whole composed program read from the listing's own text.
        for alt in &choice.alternatives {
            for edge in alt {
                assert!(matches!(edge.target, BindingTarget::Composed { .. }));
                assert!(v.bodies.contains_key(&edge.source_layer));
            }
        }
    }

    // The between construction pays at both of its strikes: a market at its lower strike and
    // one at its upper strike each settled Yes, and every program left says so.
    let between = taught
        .constructions
        .iter()
        .find(|k| k.cases == 272)
        .expect("the between construction");
    assert!(!between.programs.is_empty());
    for (lower_day, x, lower, upper) in [("26DEC12", "48", "48", "49"), ("26DEC11", "50", "49", "50")] {
        let m = markets
            .iter()
            .find(|m| {
                m.ticker.split('-').nth(1) == Some(lower_day)
                    && m.stated == format!("{x}.00")
                    && m.paid == "1.0000"
            })
            .expect("a boundary market");
        let case = v
            .cases
            .iter()
            .find(|c| c.listing.code == m.ticker)
            .expect("its case");
        let sites = &v.sites[&v.texts[&case.texts[0]].pages[0].layer];
        let strikes: Vec<&str> = sites.iter().map(|s| s.quote.as_str()).collect();
        assert!(strikes.contains(&lower) && strikes.contains(&upper), "{strikes:?}");
        let mut history = Bindings::new();
        let stated = reading::quantity::quantity(&m.stated).expect("stated");
        history.insert("underlying".into(), stated.clone());
        for (k, s) in sites.iter().enumerate() {
            match reading::quantity::quantity(&s.quote) {
                Some(value) => {
                    history.insert(format!("underlying-slot{k}"), stated.sub(&value));
                    history.insert(format!("slot{k}"), value);
                }
                None => {
                    history.insert(format!("underlying=slot{k}"), exact::num::Q::zero());
                }
            }
        }
        for program in &between.programs {
            let paid = program.evaluate(&history).expect("evaluates");
            assert_eq!(
                paid.values().map(number_text).collect::<Vec<_>>(),
                vec!["1".to_owned()],
                "{} at {x}",
                m.ticker
            );
        }
    }
}

#[test]
fn a_determination_that_contradicts_its_siblings_leaves_its_construction_unexplained() {
    let mut markets = markets();
    // Adversarial: one market settled at its lower strike now says it paid nothing, while every
    // other market of its construction at a lower strike paid one.
    let m = markets
        .iter_mut()
        .find(|m| m.ticker == "KXHIGHNY-26DEC12-B48.5")
        .expect("the boundary market");
    assert_eq!((m.stated.as_str(), m.paid.as_str()), ("48.00", "1.0000"));
    m.paid = "0.0000".into();
    let v = view(&markets);
    let taught = lessons(&v.cases, &v.texts, &v.bodies, &v.sites, &v.governing(), Window::before(v.cut))
        .expect("lessons");
    let c = &taught.census;
    assert_eq!(c.constructions, 3);
    assert_eq!(c.explained_constructions, 2, "{:?}", taught.constructions);
    assert_eq!(c.reproduced_cases, 408 - 272);
    let between = taught
        .constructions
        .iter()
        .find(|k| k.cases == 272)
        .expect("the between construction");
    assert!(between.programs.is_empty() && between.unexplained.is_some());

    // And a determination with no stated value teaches nothing and is counted, not dropped.
    let mut v = view(&markets);
    v.cases[0].stated_underlying_text = None;
    v.cases[0].stated_underlying_exact = None;
    let taught = lessons(&v.cases, &v.texts, &v.bodies, &v.sites, &v.governing(), Window::before(v.cut))
        .expect("lessons");
    assert_eq!(taught.census.without_stated_value, 1);
    assert_eq!(taught.census.cases, 408);
}

#[test]
fn a_window_admits_only_the_lessons_that_became_known_inside_it() {
    let markets = markets();
    let v = view(&markets);
    let all = lessons(&v.cases, &v.texts, &v.bodies, &v.sites, &v.governing(), Window::before(v.cut))
        .expect("lessons");
    // The lessons come where the version spaces narrowed: cut the window at the middle one.
    let mut taught_at: Vec<u64> = all
        .choices
        .iter()
        .map(|c| {
            let ticker = c.id.rsplit(':').next().expect("case id");
            markets
                .iter()
                .find(|m| m.ticker == ticker)
                .expect("a lesson's market")
                .settled_ns
        })
        .collect();
    taught_at.sort_unstable();
    eprintln!("lessons at {taught_at:?}, census {:?}", all.census);
    let mid = taught_at[taught_at.len() / 2];
    let later = lessons(
        &v.cases,
        &v.texts,
        &v.bodies,
        &v.sites,
        &v.governing(),
        Window::between(mid, v.cut).expect("window"),
    )
    .expect("lessons");
    // The same version spaces narrowed the same way; only which lessons are targets differs.
    assert_eq!(all.census.narrowed, later.census.narrowed);
    assert_eq!(all.census.revised, later.census.revised);
    assert!(later.census.outside_window > 0);
    let ids: std::collections::BTreeSet<&str> = all.choices.iter().map(|c| c.id.as_str()).collect();
    assert!(later.choices.iter().all(|c| ids.contains(c.id.as_str())));
    assert!(!later.choices.is_empty() && later.choices.len() < all.choices.len());
}

/// The reader learns from a determination through the composed program: one lesson within a
/// construction and one reading, on the real markets, put through the verified GLiNER2.5
/// checkpoint in one differentiable pass. Both are scored as their own tasks, the loss is
/// finite, and the gradient reaches the composer, the relation head and the backbone.
#[cfg(feature = "encoder")]
#[test]
fn determination_lessons_train_the_reader_through_their_composed_programs() -> Result<(), String> {
    use burn::optim::GradientsParams;
    use burn::prelude::*;
    use reading::processor::Processor;
    use reading::semantic::graph::GraphChoice;
    use reading::semantic::model::SemanticGraph;

    let checkpoint = std::path::PathBuf::from(
        std::env::var_os("SEMARB_TEST_READER")
            .ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?,
    );
    let markets = markets();
    let v = view(&markets);
    let taught = lessons(&v.cases, &v.texts, &v.bodies, &v.sites, &v.governing(), Window::before(v.cut))?;
    let mut batch: Vec<GraphChoice> = Vec::new();
    for task in [TASK, READING_TASK] {
        batch.push(
            taught
                .choices
                .iter()
                .find(|c| c.task == task)
                .cloned()
                .ok_or("a lesson of each task")?,
        );
    }
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let model = SemanticGraph::load(&checkpoint, Device::flex().autodiff())?.train();
    let step = model.forward_slice(&processor, &v.bodies, &[], &[], &batch)?;
    for task in [TASK, READING_TASK] {
        assert!(
            step.graph_choices.get(task).is_some_and(|l| l.observed == 1),
            "{task} scored once"
        );
    }
    let total = step.total_loss()?.ok_or("a loss")?;
    let value = total
        .clone()
        .try_into_vec_as::<f32>()
        .map_err(|e| format!("{e:?}"))?;
    assert!(value.first().is_some_and(|x| x.is_finite() && *x > 0.0), "{value:?}");
    let mut grads = total.backward();
    assert!(!GradientsParams::from_module(&mut grads, &model.heads.composer).is_empty());
    assert!(!GradientsParams::from_module(&mut grads, &model.heads.relation).is_empty());
    assert!(!GradientsParams::from_module(&mut grads, &model.reader).is_empty());
    Ok(())
}

/// What one contract of each market paid.
fn paid(markets: &[Market]) -> BTreeMap<ClaimKey, exact::num::Q> {
    markets
        .iter()
        .map(|m| {
            (
                ClaimKey {
                    registry: "kalshi market".into(),
                    code: m.ticker.clone(),
                },
                reading::quantity::quantity(&m.paid).expect("paid"),
            )
        })
        .collect()
}

/// Whether every row of a factor pays one contract at most once across its claims, and one row
/// pays none.
fn at_most_one_pays(allowed: &Allowed) -> (usize, bool, bool) {
    let Allowed::Rows(rows) = allowed else {
        panic!("a factor of rows")
    };
    let one = NormativeOutcome::Cash(exact::num::Q::one());
    let zero = NormativeOutcome::Cash(exact::num::Q::zero());
    let at_most_one = rows
        .iter()
        .all(|r| r.iter().filter(|o| **o == one).count() <= 1 && r.iter().all(|o| *o == one || *o == zero));
    let none = rows.iter().any(|r| r.iter().all(|o| *o == zero));
    (rows.len(), at_most_one, none)
}

/// Every listing is read against its construction's programs, determined or not. A day's four
/// between-markets read one observation by their texts alone (the same words, the same day, only
/// the strikes differ), so they share a certified coordinate. The rows their programs allow are
/// the buckets: one pays or none does. Those programs are induced from the settlements, not
/// compiled from the text, so the factor stands in `K` with its count. The day's two tails are
/// worded differently, so only the issuer's settled history joins them to the buckets: in all 68
/// settled days every pair of a day's markets stated one value, 1,020 pairs, so that unification
/// is credal too and carries those counts. Every factor admits the row the day's determinations
/// realized. A series is a parent too, and its days stated different values, so it joins nothing.
#[test]
fn every_listing_is_read_and_one_observation_is_shared_only_where_text_or_history_establishes_it(
) -> Result<(), String> {
    let markets = markets();
    let v = view(&markets);
    let taught = lessons(&v.cases, &v.texts, &v.bodies, &v.sites, &v.governing(), Window::before(v.cut))?;
    let (listings, census) = candidates(&v.texts, &v.bodies, &v.sites, &v.governing(), &taught.constructions)?;
    assert_eq!(census.listings, 408);
    assert_eq!((census.without_source, census.without_candidates), (0, 0));
    assert_eq!(census.single + census.competing, 408);
    assert!(listings.iter().all(|l| !l.programs.is_empty() && l.programs.len() == l.alternatives.len()));
    let counts = observation_counts(&v.cases, &v.texts)?;
    let event = counts
        .get(&("kalshi series KXHIGHNY".to_owned(), "kalshi event".to_owned()))
        .ok_or("the events' counts")?;
    assert_eq!((event.pairs, event.disagreements), (1020, 0));
    // The reader's weights come from the model; here every candidate weighs alike.
    let weights: Vec<Vec<f32>> = listings.iter().map(|l| vec![1.0; l.programs.len()]).collect();
    let graph = relation(&listings, &weights, "uniform", &counts)?;
    let lowered = graph.lower_joint_relation(&[], &Bindings::new())?;
    assert_eq!(lowered.claims.len(), 408);
    let mut competing = 0;
    for c in &lowered.claims {
        if let LoweredReading::Competing { witness, .. } = &c.reading {
            assert!(witness.left != witness.right);
            competing += 1;
        }
    }
    eprintln!("competing readings: {competing}; unlowered {:?}", lowered.unlowered);
    // 68 days, four buckets each, on one certified coordinate by their texts.
    let mut sizes: Vec<usize> = lowered
        .coordinate_classes
        .values()
        .filter(|m| m.len() > 1)
        .map(BTreeSet::len)
        .collect();
    sizes.sort_unstable();
    assert_eq!(sizes.len(), 68, "{sizes:?}");
    assert!(sizes.iter().all(|&n| n == 4), "{sizes:?}");
    // Their programs are induced from the days' settlements, not compiled from the text, so every
    // factor over them stands in `K`, never in `Γ`, with how many settlements its programs reproduce.
    assert!(lowered.factors.is_empty());
    let (buckets, events): (Vec<_>, Vec<_>) = lowered
        .credal_factors
        .iter()
        .partition(|f| f.observation.is_some());
    assert_eq!(buckets.len(), 68);
    for f in &buckets {
        assert_eq!(f.claims.len(), 4);
        assert!(f.authorities.iter().any(|a| matches!(a, WallAuthority::Compiled { .. })));
        assert!(f.authorities.iter().any(|a| matches!(a, WallAuthority::Inferred { .. })));
        // Four buckets and the gaps between them: each bucket alone, or none.
        assert_eq!(at_most_one_pays(&f.allowed), (5, true, true));
    }
    // The tails join the buckets only through the settled history: 1,020 settled pairs, none
    // apart. A tail that never paid in any settled day has a program that reads no observation,
    // so it is left out by name rather than stated as never paying.
    assert_eq!(events.len(), 68);
    for f in &events {
        assert!(f
            .authorities
            .iter()
            .any(|a| matches!(a, WallAuthority::Inferred { pairs: 1020, disagreements: 0, .. })));
        assert!(f.claims.len() == 5 || f.claims.len() == 6, "{}", f.claims.len());
        let (_, at_most_one, none) = at_most_one_pays(&f.allowed);
        assert!(at_most_one && none);
    }
    if let Some(f) = events.first() {
        let Allowed::Rows(rows) = &f.allowed else { panic!("rows") };
        let names: Vec<&str> = f.claims.iter().map(|c| c.code.as_str()).collect();
        eprintln!("credal factor over {names:?}: {} rows", rows.len());
    }
    assert!(lowered
        .unlowered
        .iter()
        .all(|(_, why)| *why == reading::semantic::egraph::Unlowered::OneOutcome));
    // Every factor admits what its claims' determinations realized (D4).
    let realized = paid(&markets);
    let held = check_factors(&lowered.credal_factors, &realized);
    assert_eq!((held.checked, held.violations.len()), (136, 0));
    // The same readings presented in another order are the same hypergraph.
    let reversed: Vec<_> = listings.iter().rev().cloned().collect();
    let reversed_weights: Vec<_> = weights.iter().rev().cloned().collect();
    assert_eq!(
        relation(&reversed, &reversed_weights, "uniform", &counts)?.canonical_digest()?,
        graph.canonical_digest()?
    );
    // Adversarial: a weight vector of the wrong length is refused.
    let mut short = weights.clone();
    short[0].push(1.0);
    assert!(relation(&listings, &short, "uniform", &counts).is_err());

    // Adversarial: a day whose bucket paid where another of its buckets did is a row no factor
    // admits.
    let mut wrong = realized.clone();
    let bucket = &buckets[0].claims;
    for c in bucket.iter().take(2) {
        wrong.insert(c.clone(), exact::num::Q::one());
    }
    let bucket_factor: Vec<_> = lowered.credal_factors.iter().filter(|f| f.claims == *bucket).cloned().collect();
    assert_eq!(check_factors(&bucket_factor, &wrong).violations.len(), 1);

    // Adversarial: every market also declared under its series. The series' days stated
    // different values, so the series joins nothing, and every class and factor stands as it was.
    let mut series = v;
    for t in series.texts.values_mut() {
        t.parents.push(name("kalshi series", "KXHIGHNY"));
    }
    let counts = observation_counts(&series.cases, &series.texts)?;
    let kind = counts
        .get(&("kalshi series KXHIGHNY".to_owned(), "kalshi series".to_owned()))
        .ok_or("the series' counts")?;
    assert!(kind.disagreements > 0);
    let (listings, _) = candidates(
        &series.texts,
        &series.bodies,
        &series.sites,
        &series.governing(),
        &taught.constructions,
    )?;
    let lowered = relation(&listings, &weights, "uniform", &counts)?.lower_joint_relation(&[], &Bindings::new())?;
    assert_eq!(lowered.credal_factors.len(), 136);
    assert!(lowered.credal_factors.iter().all(|f| f.claims.len() <= 6));
    assert!(lowered.coordinate_classes.values().all(|m| m.len() <= 4));
    Ok(())
}

/// The reader weighs a listing's candidate programs at tick zero: a distribution over them,
/// finite and summing to one, from the verified GLiNER2.5 checkpoint.
#[cfg(feature = "encoder")]
#[test]
fn the_reader_weighs_a_listings_candidate_programs() -> Result<(), String> {
    use burn::prelude::*;
    use reading::processor::Processor;
    use reading::semantic::model::SemanticGraph;

    let checkpoint = std::path::PathBuf::from(
        std::env::var_os("SEMARB_TEST_READER")
            .ok_or("SEMARB_TEST_READER names the verified GLiNER2.5 checkpoint directory")?,
    );
    let markets = markets();
    let v = view(&markets);
    let taught = lessons(&v.cases, &v.texts, &v.bodies, &v.sites, &v.governing(), Window::before(v.cut))?;
    let (listings, _) = candidates(&v.texts, &v.bodies, &v.sites, &v.governing(), &taught.constructions)?;
    let processor = Processor::load(&checkpoint).map_err(|e| e.to_string())?;
    let model = SemanticGraph::load(&checkpoint, Device::flex())?;
    let l = listings
        .iter()
        .find(|l| l.programs.len() > 1)
        .ok_or("a listing with competing programs")?;
    let probs = model.score_alternatives(&processor, &v.bodies, &l.alternatives)?;
    assert_eq!(probs.len(), l.programs.len());
    assert!(probs.iter().all(|p| p.is_finite() && *p >= 0.0));
    let total: f32 = probs.iter().sum();
    assert!((total - 1.0).abs() < 1e-4, "{probs:?}");
    // And they enter the hypergraph exactly.
    let graph = relation(std::slice::from_ref(l), &[probs], "checkpoint", &BTreeMap::new())?;
    assert_eq!(graph.lower_joint_relation(&[], &Bindings::new())?.claims.len(), 1);
    Ok(())
}

/// A listing reads its governing pages beside its own texts: every page of the document it is
/// constituted under, and every page the index routes to by the codes it is declared under, on
/// the real archived governing PDFs.
#[test]
fn a_listing_reads_the_governing_pages_its_constituting_document_and_its_codes_route_to(
) -> Result<(), String> {
    use reading::archive::Archive;
    use reading::semantic::egraph::ClauseId;
    use reading::semantic::graph::ByteSpan;

    let source_dir =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/sources");
    let manifest: Value = serde_json::from_slice(
        &std::fs::read(source_dir.join("manifest.json")).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    let archive = Archive::open(&source_dir).map_err(|e| e.to_string())?;
    let mut index = HierarchicalIndex::new(8)?;
    let mut documents = BTreeMap::new();
    for entry in manifest["documents"].as_array().ok_or("documents")? {
        let file = entry["file"].as_str().ok_or("file")?;
        if file.rsplit_once('.').map(|(_, ext)| ext) != Some("pdf") {
            continue;
        }
        let key = entry["doc_key"].as_str().ok_or("doc_key")?;
        let sha = entry["sha256"].as_str().ok_or("sha256")?;
        let digest = exact::schema::Digest::from_lower_hex(sha.as_bytes()).ok_or("sha")?;
        let source = exact::name::Source::of(exact::name::Scoped::of(b"governing-document", key.as_bytes()));
        let doc = archive
            .document(exact::schema::SourceVersion { source, digest })
            .map_err(|e| e.to_string())?;
        let text = reading::source_text::SourceText::read(&doc).map_err(|e| e.to_string())?;
        let mut pages = Vec::new();
        let mut records = Vec::new();
        for n in 1..=text.page_count() {
            let Some(page) = text.page(n) else { continue };
            if page.is_empty() {
                continue;
            }
            let layer = hex(page.as_bytes());
            let number = u32::try_from(n).map_err(|e| e.to_string())?;
            pages.push((ClauseId::new(layer.clone(), ByteSpan::new(0, page.len())?)?, number, page.to_owned()));
            records.push(TextPageRecord {
                number,
                layer,
                bytes: u64::try_from(page.len()).map_err(|e| e.to_string())?,
                cell: None,
            });
        }
        let borrowed: Vec<(ClauseId, u32, &str)> =
            pages.iter().map(|(c, n, t)| (c.clone(), *n, t.as_str())).collect();
        index.index_pages(sha, &borrowed)?;
        documents.insert(
            name("governing-document", key),
            DocumentRecord {
                id: key.into(),
                source: name("governing-document", key),
                sha256: sha.into(),
                pages: records,
                usable_from: Receipt {
                    tape: "archive".into(),
                    seq: 0,
                    wall_ns: 1,
                    cut_ns: 1,
                },
            },
        );
    }
    assert!(documents.len() >= 15);
    let governing = Governing {
        documents: &documents,
        index: &index,
    };
    // Constituted under the Kalshi rulebook: every one of its pages, in order.
    let rulebook = name("governing-document", "kalshi_rulebook_v1_32_pdf");
    let pages = governing.pages_for(&[&rulebook], &[])?;
    let expected: Vec<String> = documents[&rulebook].pages.iter().map(|p| p.layer.clone()).collect();
    assert!(!expected.is_empty());
    assert_eq!(pages[..expected.len()], expected[..]);
    // Declared under an underlying whose code governing pages name (an XSP option is declared
    // under XSP, and Cboe's fact sheet governs it): exactly the pages the index routes to by
    // that code, which the exhaustive scan confirms.
    let underlying = name("ibkr underlying", "XSP");
    let routed = governing.pages_for(&[], &[&underlying])?;
    let scan: Vec<String> = index
        .brute_force_route(&RouteQuery::text("XSP"))?
        .into_iter()
        .map(|c| String::from(c.layer))
        .collect();
    assert!(!routed.is_empty());
    assert_eq!(routed, scan);
    // A code nothing names routes nowhere.
    assert!(governing
        .pages_for(&[], &[&name("kalshi series", "NONEXISTENTSERIESXYZ")])?
        .is_empty());
    Ok(())
}
