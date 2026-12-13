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

/// A program and the evidence it used while its reference graph is open.
#[derive(Clone)]
pub struct Conditional {
    pub graph: Graph,
    pub sources: Vec<SourceVersion>,
}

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
// A conditional reading may use retained documents before their own
// reference graphs are filed. Never use a competing or absent document.
pub fn applicable(scope: &Closure<'_>) -> Result<(), String> {
    if scope.owed.is_empty() && scope.disputed.is_empty() {
        return Ok(());
    }
    let mut causes = std::collections::BTreeSet::new();
    for source in &scope.owed {
        causes.insert(format!("missing source {}", name(source.id())));
    }
    for source in &scope.disputed {
        causes.insert(format!("competing source {}", name(source.id())));
    }
    Err(causes.into_iter().collect::<Vec<_>>().join(", "))
}

fn name(id: &exact::name::Scoped) -> String {
    use sha2::{Digest, Sha256};
    let mut digest = Sha256::new();
    for value in [id.registry(), id.code()] {
        digest.update(value.len().to_string().as_bytes());
        digest.update([0]);
        digest.update(value);
    }
    format!("{:x}", digest.finalize())
}

fn complete(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<(), String> {
    if !book.listing.obligations.is_empty()
        || !scope.owed.is_empty()
        || !scope.unread.is_empty()
        || !scope.disputed.is_empty()
    {
        // Preserve the dependency that could change the reading. Exclude
        // private account and URL parameters from the public explanation.
        let mut causes = std::collections::BTreeSet::new();
        if let Err(detail) = applicable(scope) {
            causes.insert(detail);
        }
        for obligation in &book.listing.obligations {
            use view::ObligationKind;
            causes.insert(match obligation {
                ObligationKind::ParentAgreementMissing { agreement } => {
                    format!("missing parent {}", name(agreement.id()))
                }
                ObligationKind::GoverningSourceUnfetched { source, .. } => {
                    format!("missing source {}", name(source.id()))
                }
                ObligationKind::GoverningBodyMissing { source, .. } => {
                    format!("missing document {}", name(source.id()))
                }
                ObligationKind::HistoryStreamIncomplete { .. } => {
                    "private history dependency".into()
                }
            });
        }
        for doc in &scope.unread {
            causes.insert(format!(
                "unresolved references {}",
                name(doc.version().source.id())
            ));
        }
        return Err(causes.into_iter().collect::<Vec<_>>().join(", "));
    }
    Ok(())
}
fn versions(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Vec<SourceVersion>, String> {
    let mut sources = BTreeMap::new();
    for v in scope
        .documents
        .iter()
        .map(|doc| doc.version())
        .chain(book.field_publications().map(|r| &r.version))
    {
        if sources
            .insert(scoped_key(v.source.id()), v.clone())
            .is_some_and(|old| old != *v)
        {
            return Err("competing source versions".into());
        }
    }
    Ok(sources.into_values().collect())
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
    let sources = versions(book, scope)?;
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
        sources,
        graph,
    })
}
/// Compile the stated conditional consequence. Do not project a governing
/// dependency past a competing mandate or a missing referenced document.
pub fn at(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Reading, String> {
    complete(book, scope)?;
    inferred(book, scope, conditional(book, scope)?)
}
