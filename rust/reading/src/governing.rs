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
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Key};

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
fn inferred(book: &Rulebook<'_>, scope: &Closure<'_>, graph: Graph) -> Result<Reading, String> {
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
    if !book.listing.obligations.is_empty()
        || !scope.owed.is_empty()
        || !scope.unread.is_empty()
        || !scope.disputed.is_empty()
    {
        return Err("incomplete or competing governing evidence".into());
    }
    let (coord, t) = rules::threshold(book, scope).ok_or("no complete scalar consequence")?;
    inferred(book, scope, condition(book, &coord, &t)?)
}
/// A separate nominal inquiry can be useful before the reference closure
/// passes. It carries no all-bases verdict and cannot be installed in Index.
pub fn conditional(book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<Graph, String> {
    let (coord, t) = rules::threshold(book, scope).ok_or("no complete scalar consequence")?;
    condition(book, &coord, &t)
}
/// Incremental incidence: all sources read, even ones that didn't change
/// the final amount, plus the shared measurement ports of every claim.
#[derive(Default)]
pub struct Index {
    claims: BTreeMap<Key, Reading>,
    by_source: BTreeMap<Key, BTreeSet<Key>>,
    by_port: BTreeMap<String, BTreeSet<Key>>,
}
impl Index {
    pub fn get(&self, key: &Key) -> Option<&Reading> {
        self.claims.get(key)
    }
    pub fn affected(&self, port: &str) -> impl Iterator<Item = &Key> {
        self.by_port.get(port).into_iter().flatten()
    }
    pub fn withdraw(&mut self, claim: &Key) -> Option<Reading> {
        let r = self.claims.remove(claim)?;
        for version in &r.sources {
            let k = scoped_key(version.source.id());
            if let Some(set) = self.by_source.get_mut(&k) {
                set.remove(claim);
                if set.is_empty() {
                    self.by_source.remove(&k);
                }
            }
        }
        for port in r.graph.ports() {
            if let Some(set) = self.by_port.get_mut(port) {
                set.remove(claim);
                if set.is_empty() {
                    self.by_port.remove(port);
                }
            }
        }
        Some(r)
    }
    pub fn invalidate(&mut self, source: &Key) -> BTreeSet<Key> {
        let Some(claims) = self.by_source.remove(source) else {
            return BTreeSet::new();
        };
        for claim in &claims {
            self.withdraw(claim);
        }
        claims
    }
    /// A failed replacement retires the old reading, never resurrecting it.
    pub fn update(&mut self, book: &Rulebook<'_>, scope: &Closure<'_>) -> Result<&Reading, String> {
        let key = scoped_key(book.listing.agreement.id());
        if self
            .claims
            .get(&key)
            .is_some_and(|old| old.cut.compare(&book.cut) == Cmp::Greater)
        {
            return Err("evidence cut regressed".into());
        }
        self.withdraw(&key);
        let r = at(book, scope)?;
        for version in &r.sources {
            self.by_source
                .entry(scoped_key(version.source.id()))
                .or_default()
                .insert(key.clone());
        }
        for port in r.graph.ports() {
            self.by_port
                .entry(port.to_owned())
                .or_default()
                .insert(key.clone());
        }
        Ok(self.claims.entry(key).or_insert(r))
    }
}
