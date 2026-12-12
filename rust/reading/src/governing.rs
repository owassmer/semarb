//! Source-bound conditional settlement effects at an exclusive public cut.
//! The output is for joint valuation and separation, not authorization. In
//! particular an inactive implication is not an award to the other side.
use crate::{
    corpus::{Closure, Rulebook},
    formula::{Clock, Flow, FlowKey, Graph, Requirement},
    rules::{self, Coordinate, Threshold},
    source_text::PassageText,
};
use exact::{
    amount::ScalarExpr as E,
    name::Agreement,
    num::{Cmp, Mag, Q},
    schema::{ParamValue, SourceVersion},
};
use std::collections::BTreeMap;
use view::scoped_key;
mod public;
pub use public::{Delta, Ladder, Public};

pub struct Reading {
    pub cut: Mag,
    pub claim: Agreement,
    pub sources: Vec<SourceVersion>,
    pub records: Vec<Mag>,
    pub graph: Graph,
}
impl Reading {
    /// A text-derived partition can only enter the inferred layer. Its
    /// citations are issuer bytes, not an issuer guarantee of the inference.
    pub fn issuer_established(&self) -> bool {
        false
    }
}
fn complete(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<(), String> {
    if !book.listing.obligations.is_empty()
        || !scope.owed.is_empty()
        || !scope.unread.is_empty()
        || !scope.disputed.is_empty()
    {
        return Err("incomplete or competing governing evidence".into());
    }
    Ok(())
}
fn inferred(book: &Rulebook<'_>, scope: &Closure<'_>, graph: Graph) -> Result<Reading, String> {
    graph.check_shape()?;
    let mut records = book.listing.records.clone();
    records.extend(scope.served.iter().map(|s| s.record.clone()));
    if records.is_empty() || records.iter().any(|r| r.compare(&book.cut) != Cmp::Less) {
        return Err("missing or future evidence".into());
    }
    records.sort_by(|a, b| match a.compare(b) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    });
    records.dedup();
    let mut sources = BTreeMap::new();
    for doc in &scope.documents {
        let v = doc.version();
        if sources
            .insert(scoped_key(v.source.id()), v.clone())
            .is_some_and(|old| old != *v)
        {
            return Err("competing source versions".into());
        }
    }
    let mut layers = BTreeMap::new();
    for site in graph
        .flows
        .iter()
        .flat_map(|f| &f.evidence)
        .chain(graph.requirements.iter().flat_map(|r| &r.evidence))
    {
        let v = &site.original().version;
        let doc = scope.document(v).map_err(|e| e.to_string())?;
        let k = scoped_key(v.source.id());
        if let std::collections::btree_map::Entry::Vacant(entry) = layers.entry(k.clone()) {
            entry.insert(crate::source_text::SourceText::read(doc).map_err(|e| e.to_string())?);
        }
        if layers[&k]
            .text_at(site)
            .map_err(|e| e.to_string())?
            .is_empty()
        {
            return Err("empty source span".into());
        }
    }
    Ok(Reading {
        claim: book.listing.agreement.clone(),
        cut: book.cut.clone(),
        records,
        sources: sources.into_values().collect(),
        graph,
    })
}
/// Expose only the affirmative consequence in the text. A binary valuation
/// conditioned on a determination is a different projection (rules::Compiled).
pub(crate) fn condition(
    book: &Rulebook<'_>,
    coord: &Coordinate,
    t: &Threshold,
) -> Result<Graph, String> {
    let Some(ParamValue::Asset { asset }) = rules::term(book, b"quote_currency") else {
        return Err("no declared settlement unit".into());
    };
    let port = coord.port();
    let when = t.comparison.select(
        E::Input { name: port.clone() },
        E::Const {
            value: t.strike.clone(),
        },
        E::Const { value: Q::one() },
        E::Const { value: Q::zero() },
    );
    let evidence = vec![
        PassageText::Verbatim(t.predicate.clone()),
        PassageText::Verbatim(t.operand.clone()),
        PassageText::Verbatim(t.consequence.clone()),
    ];
    let id = book.listing.agreement.id();
    let obligation = serde_json::json!([id.registry(), id.code(), "affirmative"]).to_string();
    let key = FlowKey {
        obligation: obligation.clone(),
        asset: scoped_key(asset.id()),
        observation: Clock::Event(port),
        due: Clock::Event(serde_json::json!([id.registry(), id.code(), "settlement"]).to_string()),
    };
    Ok(Graph {
        requirements: vec![Requirement {
            obligation,
            when: when.clone(),
            evidence: evidence.clone(),
        }],
        flows: vec![Flow {
            key,
            when,
            amount: E::Const {
                value: t.whole.clone(),
            },
            evidence,
        }],
    })
}
/// Compile the stated conditional consequence. Do not project a governing
/// dependency past a competing mandate or a missing referenced document.
pub fn at(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Reading, String> {
    complete(book, scope)?;
    inferred(book, scope, conditional(book, scope)?)
}
/// A separate nominal inquiry can be useful before the reference closure
/// passes. It carries no all-bases verdict and cannot be installed in Public.
pub fn conditional(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Graph, String> {
    let (coord, t) = rules::threshold(book, scope).ok_or("no complete scalar consequence")?;
    condition(book, &coord, &t)
}
