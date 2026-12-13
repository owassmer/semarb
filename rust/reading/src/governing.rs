//! Source-bound conditional settlement effects at an exclusive public cut.
//! The output is for joint valuation and separation, not authorization. In
//! particular an inactive implication is not an award to the other side.
use crate::{
    corpus::{Closure, Rulebook},
    formula::Graph,
};
use exact::{
    name::Agreement,
    num::{Cmp, Mag},
    schema::SourceVersion,
};
use std::collections::BTreeMap;
use view::scoped_key;
mod boundaries;
mod compile;
mod observation;
mod public;
pub(crate) use boundaries::BoundaryRule;
pub mod disagreement;
pub mod question;
pub mod revision;
pub use compile::{compile, conditional, declaration, Basis, Input, Meaning};
pub use public::{Delta, Ladder, Public};

#[derive(Clone)]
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
/// Compile the stated conditional consequence. Do not project a governing
/// dependency past a competing mandate or a missing referenced document.
pub fn at(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Reading, String> {
    complete(book, scope)?;
    inferred(book, scope, conditional(book, scope)?)
}
