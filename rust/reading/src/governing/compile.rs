//! Bind cited operands before looking at any release. The strings used as
//! incidence keys encode hypotheses of identity, not certified equalities.
use crate::{
    calendar::Calendar,
    clause::boundary,
    corpus::{Closure, Document, Rulebook},
    formula::{
        history::Units, Clock, Flow, FlowKey, Grammar, Graph, Requirement, Statement,
        ValueExpr as E,
    },
    rules::{self, order, Comparison},
    source_text::{PassageText, SourceText},
};
use exact::{num::Q, schema::ParamValue};
use serde_json::json;
use std::{collections::BTreeMap, sync::OnceLock};
use view::{scoped_key, Key};

/// A participant is selected by name in one scope, never by feed position.
/// The opposite role requires positive evidence that the population is a pair.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Input {
    Measurement,
    /// Truth of a complete cited event, independent of the issuer's payment.
    Proposition,
    UnitAmount,
    Participant {
        subject: String,
        scope: String,
        opposite: bool,
    },
    Boundary {
        lower: bool,
    },
    /// One switch for the entire declaration, not one coin flip per use.
    Structured,
    Qualifier {
        name: String,
    },
    Coded,
}
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Basis {
    pub inputs: BTreeMap<String, Input>,
    /// The occurrence a scalar issuer report *proposes* to measure. Never
    /// assigned to a score by assuming an orientation of a reported total.
    pub reported: Option<String>,
    /// A signed answer to the cited proposition, not an inferred converse
    /// of a one-way payment provision. The contract class must separately
    /// establish the monetary consequences of a correct/incorrect answer.
    pub answer: Option<bool>,
    pub series: Option<view::release::Series>,
    /// Latest declared expiry bounds ordinary admissibility, not release of funds.
    pub latest_expiration: Option<exact::instant::UtcInstant>,
    pub conversions: BTreeMap<String, Q>,
    /// Overrides are separately exercisable even when the ordinary
    /// measurement does not exist. Their guards are world statements.
    pub overrides: Vec<crate::formula::Flow>,
}
pub struct Meaning {
    pub basis: Basis,
    pub graph: Graph,
}
fn number(value: Q) -> E {
    E::Const { value }
}
fn bit(on: bool) -> E {
    number(if on { Q::one() } else { Q::zero() })
}
fn input(name: &str) -> E {
    E::Input {
        name: name.to_owned(),
    }
}
fn compare(c: Comparison, x: E, y: E) -> E {
    c.select(x, y, bit(true), bit(false))
}
fn cite(doc: &Document, range: std::ops::Range<usize>) -> Result<PassageText, String> {
    doc.passage(range)
        .map(PassageText::Verbatim)
        .map_err(|e| e.to_string())
}
fn inline<'a>(
    book: &Rulebook<'_>,
    scope: &'a Closure<'_>,
    field: &[u8],
) -> Result<Option<&'a Document>, String> {
    let Some(value) = rules::term(book, field) else {
        return Ok(None);
    };
    let ParamValue::Inline { source, text } = value else {
        return Err("unaddressed provision".into());
    };
    scope
        .documents
        .iter()
        .copied()
        .find(|d| &d.version().source == source && d.bytes() == text.bytes())
        .map(Some)
        .ok_or_else(|| "provision not in scope".into())
}
fn paired(s: &str) -> String {
    // Only normalize a calendar field, not arbitrary tokens in the name.
    static CAL: OnceLock<Calendar> = OnceLock::new();
    let cal = CAL.get_or_init(Calendar::english);
    let parts = s.rsplitn(4, char::is_whitespace).collect::<Vec<_>>();
    if let [year, day, month, head] = parts.as_slice() {
        if let (Ok(y), Some(Ok(d)), Some(m)) = (
            year.parse(),
            order::slot(day, "", ",").map(str::parse),
            cal.months.get(*month),
        ) {
            if let Ok(day) = crate::combination::authority::Day::new(y, *m, d) {
                return json!([head, day.fields()]).to_string();
            }
        }
    }
    json!([s]).to_string()
}
fn tag_rules(
    doc: &Document,
    threshold: &Q,
    port: &str,
    basis: &mut Basis,
    evidence: &mut Vec<PassageText>,
    mut guard: E,
) -> Result<E, String> {
    static TAGS: OnceLock<Grammar> = OnceLock::new();
    let grammar = TAGS.get_or_init(|| {
        Grammar::fit(include_str!("../../training/indicators.jsonl"))
            .expect("aligned qualifications")
    });
    let source = SourceText::read(doc).map_err(|e| e.to_string())?;
    let chart = grammar.read(&source, 1)?;
    for i in chart.maximal("conversion") {
        let (term, sites) = chart.lower(i, &BTreeMap::new())?;
        let Statement::Definition(code, E::Const { value }) = term else {
            return Err("non-constant report conversion".into());
        };
        if basis
            .conversions
            .insert(code, value.clone())
            .is_some_and(|v| v != value)
        {
            return Err("competing code conversions".into());
        }
        evidence.extend(sites);
    }
    let mut tags = None;
    for id in chart.maximal("award") {
        let p = chart.provision(id, &BTreeMap::new())?;
        let mut defs = BTreeMap::from([("threshold".to_owned(), number(threshold.clone()))]);
        for name in p.expression.inputs() {
            if defs.contains_key(name) {
                continue;
            }
            let key = json!([port, "qualifier", name]).to_string();
            basis.inputs.insert(
                key.clone(),
                Input::Qualifier {
                    name: name.to_owned(),
                },
            );
            defs.insert(name.to_owned(), input(&key));
        }
        let Statement::Award { when, amount } = p.expression.resolve(&defs)? else {
            return Err("unbound qualification".into());
        };
        if amount != bit(true) {
            return Err("competing award amount".into());
        }
        evidence.extend(p.evidence);
        tags = Some(match tags {
            None => when,
            Some(old) => E::Greatest {
                a: Box::new(old),
                b: Box::new(when),
            },
        });
    }
    if let Some(when) = tags {
        let key = json!([port, "coded"]).to_string();
        basis.inputs.insert(key.clone(), Input::Coded);
        guard = crate::clause::Order::AtMost.select(input(&key), bit(false), guard, when);
    }
    Ok(guard)
}

/// A complete layer may supply a dated graph instead of an ordinary trigger.
/// Selection follows cited structure; a broken dated construction is not retried
/// as a one-dimensional terminal payment.
pub fn declaration(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Meaning, String> {
    let Some(ParamValue::Asset { asset }) = rules::term(book, b"quote_currency") else {
        return Err("no declared settlement unit".into());
    };
    // A question declares a proposition; it is not itself an entitlement.
    // Only a signed answer in the very same resolved declaration attaches
    // the event to the claim. Other sections retain their own guards.
    let question = inline(book, scope, b"question")?;
    let mut layers = vec![];
    for p in &book.listing.params {
        if let ParamValue::Inline { source, text } = &p.value {
            let typed = matches!(
                p.quantity.id().code(),
                b"primary rules" | b"pricing supplement"
            );
            if !typed
                && !order::single_frame(
                    std::str::from_utf8(text.bytes()).map_err(|e| e.to_string())?,
                )
            {
                continue;
            }
            let layer = scope
                .documents
                .iter()
                .copied()
                .find(|d| &d.version().source == source && d.bytes() == text.bytes())
                .ok_or("primary evidence outside scope")?;
            if !layers
                .iter()
                .any(|d: &&Document| d.version() == layer.version())
            {
                layers.push(layer);
            }
        }
    }
    // The same schedule can be distributed over an instrument, a
    // supplement and incorporated terms. Only a clause with a witnessed
    // proposition takes the direct order path. A document title is
    // neither necessary nor sufficient to identify the payment inventory.
    let mut orders = Vec::new();
    for d in layers.iter().copied() {
        if order::single_frame(std::str::from_utf8(d.bytes()).map_err(|e| e.to_string())?) {
            orders.push(d)
        }
    }
    let mut orders = orders.into_iter();
    let primary = orders.next().or(question);
    if orders.next().is_some() {
        return Err("competing primary layers".into());
    }
    let secondary = inline(book, scope, b"secondary rules")?;
    let id = book.listing.agreement.id();
    let units = Units {
        cash: scoped_key(asset.id()),
        securities: BTreeMap::new(),
    };
    let whole = match rules::term(book, b"notional value") {
        Some(ParamValue::Scalar { value }) => Some(value),
        _ => None,
    };
    let mut meaning = if let Some(primary) = primary {
        if layers.iter().any(|d| d.version() != primary.version()) {
            return Err("unresolved scope of concurrent provisions".into());
        }
        interpret(
            primary,
            secondary,
            &scoped_key(id),
            &units,
            whole,
            Some(book),
        )?
    } else {
        if scope.documents.is_empty() || !scope.owed.is_empty() || !scope.disputed.is_empty() {
            return Err("no unique governing scope".into());
        }
        scheduled(&scope.documents, &units)?
    };
    if let Some(ParamValue::Instant { value }) = rules::term(book, b"latest_expiration_time") {
        meaning.basis.latest_expiration = Some(value.clone());
    }
    meaning.govern(book, scope)?;
    Ok(meaning)
}
fn scheduled(documents: &[&Document], units: &Units) -> Result<Meaning, String> {
    static TERMS: OnceLock<Grammar> = OnceLock::new();
    let grammar = TERMS.get_or_init(|| Grammar::published().expect("aligned term trees"));
    let terms = grammar.assemble(documents)?;
    let graph = terms.history(units, None)?;
    let inputs = graph
        .ports()
        .into_iter()
        .map(|p| (p.to_owned(), Input::Measurement))
        .collect();
    Ok(Meaning {
        basis: Basis {
            inputs,
            ..Basis::default()
        },
        graph,
    })
}
fn validate_terms(book: &Rulebook<'_>, r: &order::Reading<'_>) -> Result<(), String> {
    if let [k] = r.limits.as_slice() {
        k.order.ok_or("unpaired endpoint")?;
    }
    if matches!(r.limits.as_slice(),[a,b] if a.order.is_some()&&b.order.is_none()) {
        for (term, k) in [
            (b"floor strike".as_slice(), &r.limits[0]),
            (b"cap strike", &r.limits[1]),
        ] {
            if !matches!(rules::term(book,term),Some(ParamValue::Scalar{value})if value==&k.value) {
                return Err("unbound range under scalar comparator".into());
            }
        }
    }
    Ok(())
}
/// Standalone source interface for other constituting layouts. Neither the
/// fixing nor the eventual result is an argument.
pub fn compile(
    primary: &Document,
    secondary: Option<&Document>,
    claim: &Key,
    units: &Units,
    whole: Option<&Q>,
) -> Result<Meaning, String> {
    interpret(primary, secondary, claim, units, whole, None)
}
fn interpret(
    primary: &Document,
    secondary: Option<&Document>,
    claim: &Key,
    units: &Units,
    whole: Option<&Q>,
    book: Option<&Rulebook<'_>>,
) -> Result<Meaning, String> {
    let text = std::str::from_utf8(primary.bytes()).map_err(|e| e.to_string())?;
    let answer = match book {
        Some(b) if matches!(rules::term(b,b"question"),Some(ParamValue::Inline{source,..}) if source==&primary.version().source) => {
            Some(super::question::orientation(&b.listing)?)
        }
        Some(_) | None => None,
    };
    let reading = match answer {
        Some(_) => order::read_inside(text, 0..text.len()),
        None => order::parse(text),
    };
    // A conditional with a native two-sided declaration names the affirmative
    // leg. The separate class witness still has to license its money amount.
    let affirmative = book.is_some_and(|book| {
        matches!(rules::term(book, b"primary rules"), Some(ParamValue::Inline {source, ..})
            if source == &primary.version().source)
            && (matches!(rules::term(book, b"market type"), Some(ParamValue::Quantity {quantity})
                if quantity.id().code() == b"binary")
                || matches!(rules::term(book, b"payoff sides"), Some(ParamValue::Quantity {quantity})
                    if quantity.id().code() == b"yes_no"))
    });
    let r = match reading {
        Some(r) => r,
        None if answer.is_some() => return Err("question lacks a complete measured order".into()),
        None if affirmative && order::single_frame(text) => {
            let predicate = order::predicate(text).ok_or("competing conditional scopes")?;
            order::Reading {
                subject: &text[predicate.clone()],
                predicate,
                unit: "",
                suffix: "",
                limits: Vec::new(),
                relative: None,
            }
        }
        None => return scheduled(&[primary], units),
    };
    let proposition = r.limits.is_empty() && r.relative.is_none();
    if let Some(b) = book {
        validate_terms(b, &r)?;
    }
    let consequence = if r.predicate.end == text.len() {
        0..r.predicate.start
    } else {
        r.predicate.end..text.len()
    };
    let mut evidence = vec![cite(primary, r.predicate.clone())?];
    if answer.is_none() {
        evidence.push(cite(primary, consequence)?);
    }
    let mut basis = Basis {
        answer: answer.or(affirmative.then_some(true)),
        series: if proposition {
            if let Some(doc) = secondary {
                evidence.push(cite(doc, 0..doc.bytes().len())?);
            }
            None
        } else {
            super::observation::identify(&r, secondary, &mut evidence)?
        },
        ..Basis::default()
    };
    let amount = match whole {
        Some(q) if q.is_positive() => number(q.clone()),
        Some(_) => return Err("nonpositive unit amount".into()),
        None => {
            let name = json!([claim, "unit amount"]).to_string();
            basis.inputs.insert(name.clone(), Input::UnitAmount);
            input(&name)
        }
    };
    let method = secondary.map(|doc| {
        crate::safetensors::hex(&doc.version().digest.bytes().try_into().expect("SHA-256"))
    });
    let event = book.and_then(|b| rules::term(b, b"event")).and_then(|v| {
        if let ParamValue::Agreement { agreement } = v {
            Some(scoped_key(agreement.id()))
        } else {
            None
        }
    });
    let scope = match &event {
        Some(e) => e,
        None => claim,
    };
    let named = |s: &str| {
        if answer.is_some() {
            json!([scope, method, s, r.unit, r.suffix]).to_string()
        } else {
            json!([claim.0, method, s, r.unit, r.suffix]).to_string()
        }
    };
    // Alternatives that attach to the same proposition are one choice
    // across its answer claims. Without an event link no such identity is
    // inferred from equal-looking prose alone.
    let local = match (answer, &event) {
        (Some(_), Some(parent)) => json!([parent, method, text]),
        _ => json!(claim),
    };
    let port = if proposition {
        json!([scope, method, "proposition", r.subject]).to_string()
    } else if r.relative.is_some() {
        named(&paired(r.subject))
    } else {
        named(r.subject)
    };
    let x = if proposition {
        basis.inputs.insert(port.clone(), Input::Proposition);
        input(&port)
    } else if let Some((subject, operation)) = r.difference() {
        let mut score = |opposite: bool| {
            let key = json!([port, operation, opposite]).to_string();
            basis.inputs.insert(
                key.clone(),
                Input::Participant {
                    subject: subject.into(),
                    scope: r.suffix.into(),
                    opposite,
                },
            );
            input(&key)
        };
        E::Add {
            a: Box::new(score(false)),
            b: Box::new(E::Neg {
                a: Box::new(score(true)),
            }),
        }
    } else {
        basis.inputs.insert(port.clone(), Input::Measurement);
        basis.reported = Some(port.clone());
        input(&port)
    };
    let mut when = if proposition {
        compare(Comparison::AtLeast, x, bit(true))
    } else if let Some((cmp, right)) = r.relative {
        let key = named(&paired(right));
        basis.inputs.insert(key.clone(), Input::Measurement);
        let start = r.predicate.end - right.len();
        evidence.extend([
            cite(
                primary,
                r.predicate.start..r.predicate.start + r.subject.len(),
            )?,
            cite(primary, start..r.predicate.end)?,
        ]);
        compare(cmp, x, input(&key))
    } else {
        let mut guards = Vec::new();
        for (i, k) in r.limits.iter().enumerate() {
            evidence.push(cite(primary, k.span.clone())?);
            let native = book.and_then(|b| match rules::term(b, b"strike type") {
                Some(ParamValue::Quantity { quantity }) if r.limits.len() == 1 => {
                    Comparison::by_strike(quantity.id().code())
                }
                _ => None,
            });
            let term = match native.or(k.order) {
                Some(op) => op.strike_term(),
                None if i == 0 => b"floor strike",
                None => b"cap strike",
            };
            let mut b = number(k.value.clone());
            let range = if i == 0 {
                b"range_lower".as_slice()
            } else {
                b"range_upper".as_slice()
            };
            // A single-threshold question can carry the native strike without
            // a direction label. The question supplies the comparison. Do not
            // assign a lone strike to either endpoint of a range.
            let scalar = answer.is_some() && r.limits.len() == 1;
            let mut declared = book
                .into_iter()
                .flat_map(|b| &b.listing.params)
                .filter(|p| {
                    let id = p.quantity.id();
                    id.registry() == b"term"
                        && (id.code() == term
                            || id.code() == range
                            || (scalar && id.code() == b"strike"))
                })
                .map(|p| &p.value);
            let mut alternative = None;
            if let Some(first) = declared.next() {
                let ParamValue::Scalar { value } = first else {
                    return Err("nonscalar comparison endpoint".into());
                };
                if declared.any(|v| v != first) {
                    return Err("multiple structured values for one operand".into());
                }
                if value != &k.value || native.is_some_and(|op| Some(op) != k.order) {
                    let name = json!([local, "structured"]).to_string();
                    basis.inputs.insert(name.clone(), Input::Structured);
                    // Select a whole interpretation. Switching only the
                    // number could mix "at least 800" with "> 799.5".
                    if let (Some(written), Some(published)) = (k.order, native) {
                        alternative = Some(crate::clause::Order::AtMost.select(
                            input(&name),
                            bit(false),
                            compare(written, x.clone(), b.clone()),
                            compare(published, x.clone(), number(value.clone())),
                        ));
                    } else {
                        b = crate::clause::Order::AtMost.select(
                            input(&name),
                            bit(false),
                            b,
                            number(value.clone()),
                        );
                    }
                }
            } else if native.is_some_and(|op| Some(op) != k.order) {
                return Err("missing declared comparison endpoint".into());
            }
            guards.push(if let Some(guard) = alternative {
                guard
            } else if let Some(c) = k.order {
                compare(c, x.clone(), b)
            } else {
                let lower = i == 0;
                let key = json!([local, "boundary", lower]).to_string();
                basis.inputs.insert(key.clone(), Input::Boundary { lower });
                let (a, b) = if lower {
                    (b, x.clone())
                } else {
                    (x.clone(), b)
                };
                boundary(a, b, input(&key))
            });
        }
        guards
            .into_iter()
            .reduce(|a, b| E::Least {
                a: Box::new(a),
                b: Box::new(b),
            })
            .ok_or("no predicate")?
    };
    if let (Some(doc), [k]) = (secondary, r.limits.as_slice()) {
        when = tag_rules(doc, &k.value, &port, &mut basis, &mut evidence, when)?;
    }
    // Negate only the cited Boolean proposition for a declared negative
    // answer. Never derive a converse from an inactive payment clause.
    if answer == Some(false) {
        when = crate::clause::Order::AtMost.select(when, bit(false), bit(true), bit(false));
    }
    let obligation = match answer {
        Some(side) => json!([claim, "answer", side]),
        None => json!([claim, "affirmative"]),
    }
    .to_string();
    let key = FlowKey {
        obligation: obligation.clone(),
        asset: units.cash.clone(),
        observation: Clock::Event(port),
        due: Clock::Event(json!([claim, "settlement"]).to_string()),
    };
    let graph = Graph {
        requirements: vec![Requirement {
            obligation,
            when: when.clone(),
            evidence: evidence.clone(),
        }],
        flows: vec![Flow {
            key,
            when,
            amount,
            evidence,
        }],
    };
    Ok(Meaning { basis, graph })
}
pub fn conditional(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Graph, String> {
    Ok(declaration(book, scope)?.graph)
}
