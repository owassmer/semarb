//! Cold public projection from the same retained receipts as the advancing
//! subscriber. Nothing here sees a private account or an eventual label.
use super::{Corpus, Effects, Index};
use exact::{
    name::{Agreement, Scoped},
    num::{Mag, Q},
};
use intake::forecast::SourceVersion;
use reading::{
    corpus::Rulebook,
    governing::{self, Input},
};
use std::collections::BTreeMap;
use view::{
    release::{Observation, Series},
    scoped_key, Key, View,
};

#[derive(Clone, PartialEq, Eq)]
pub struct Publication {
    pub seq: u64,
    pub sha256: [u8; 32],
    pub ordinary: Vec<Vec<Q>>,
    pub sources: Vec<SourceVersion>,
}
fn receipt(v: &exact::schema::SourceVersion, seq: u64) -> Result<SourceVersion, String> {
    let (registry, code) = scoped_key(v.source.id());
    Ok(SourceVersion {
        registry,
        code,
        seq,
        sha256: v
            .digest
            .bytes()
            .try_into()
            .map_err(|_| "invalid document digest")?,
    })
}
#[derive(Default)]
struct Reports {
    rows: BTreeMap<Series, Vec<Observation>>,
    revisions: Index,
}
impl Reports {
    fn read(view: &View) -> Result<Self, String> {
        let mut reports = Self::default();
        for line in view.source_lineages().values() {
            for rev in &line.revisions {
                let Some(body) = &rev.body else { continue };
                let mut event = body.clone().into_event();
                if let view::Event::SourceServed {
                    published_at,
                    supersedes,
                    ..
                } = &mut event
                {
                    published_at.clone_from(&rev.published_at);
                    supersedes.clone_from(&rev.supersedes);
                }
                let release =
                    intake::fold::decode_publication(&event, rev.observed_cut, rev.observed_at)?;
                if let Some(b) = release.bulletin {
                    reports.revisions.observe(&b);
                }
                for row in release.observations {
                    for s in row.series_keys() {
                        reports.rows.entry(s.clone()).or_default().push(row.clone());
                    }
                }
            }
        }
        if reports.revisions.faults().next().is_some() {
            return Err("unresolved publication correspondence".into());
        }
        Ok(reports)
    }
}
/// Native order is exactly caller order (including repeated uses). Absence
/// of an entitlement does not establish a zero. A contested source, multiple
/// clocks, or a remaining economic alternative precludes a point projection.
pub fn publication(view: &View, claims: &[Key]) -> Result<Option<Publication>, String> {
    if claims.is_empty() {
        return Err("empty projection".into());
    }
    let mut books = vec![];
    for (r, c) in claims {
        let a = Agreement::of(Scoped::of(r, c));
        if view.payout_fixes().contains_key(&(r.clone(), c.clone())) {
            return Ok(None);
        }
        let Some(book) = Rulebook::listing(view, &a) else {
            return Ok(None);
        };
        books.push(book);
    }
    // Compile the declaration before decoding any possible answer. Retain
    // only referenced bodies; a cold call need not hydrate the whole catalog.
    let mut corpus = Corpus::default();
    for book in &books {
        let scope = book.close(&corpus);
        let mut documents = vec![];
        for s in scope.served {
            if let Some(d) = view.retained_governing_document(&s.version) {
                documents.push(
                    reading::corpus::Document::of(s.version, std::sync::Arc::from(d.bytes()))
                        .map_err(|e| e.to_string())?,
                );
            }
        }
        for d in documents {
            corpus.receive(d);
        }
    }
    let mut programs = vec![];
    let mut sources = vec![];
    for book in &books {
        let scope = book.close(&corpus);
        if !scope.owed.is_empty() || !scope.disputed.is_empty() {
            return Ok(None);
        }
        let Ok(m) = governing::declaration(book, &scope) else {
            return Ok(None);
        };
        if m.basis.series.is_none()
            || m.basis
                .inputs
                .values()
                .any(|k| matches!(k, Input::UnitAmount))
        {
            return Ok(None);
        }
        for doc in &scope.documents {
            let v = doc.version();
            let hash = v.digest.bytes().try_into().map_err(|_| "source digest")?;
            let seq = book
                .listing
                .records
                .iter()
                .filter_map(|m| match m {
                    Mag::Small { value }
                        if view.has_inline_source_receipt(&v.source, &hash, *value) =>
                    {
                        Some(*value)
                    }
                    Mag::Small { .. } | Mag::Wide { .. } => None,
                })
                .chain(
                    scope
                        .served
                        .iter()
                        .filter(|s| s.version == *v)
                        .filter_map(|s| match &s.record {
                            Mag::Small { value } => Some(*value),
                            Mag::Wide { .. } => None,
                        }),
                )
                .min()
                .ok_or("source without receipt")?;
            sources.push(receipt(v, seq)?);
        }
        programs.push(m);
    }
    let reports = Reports::read(view)?;
    let mut observations = vec![];
    let mut row = vec![];
    for m in programs {
        let series = m.basis.series.as_ref().expect("checked measurement");
        let Some(rows) = reports.rows.get(series) else {
            return Ok(None);
        };
        let mut prior = None;
        for o in rows {
            let v = &o.value.version;
            let Some(line) = view.source_lineage(&v.source) else {
                return Err("missing source lineage".into());
            };
            if line.has_conflict()
                || line.unavailable.is_some()
                || line.active().is_none_or(|r| &r.version != v)
                || o.official != Some(true)
                || !reports
                    .revisions
                    .challenges(o, m.basis.latest_expiration.as_ref())
                    .is_empty()
            {
                return Ok(None);
            }
            if let Some(t) = &m.basis.latest_expiration {
                if o.published_at
                    .as_ref()
                    .is_some_and(|p| !p.ends_at_or_before(t))
                {
                    return Ok(None);
                }
            }
            let facts = m.basis.report(o)?;
            if prior.as_ref().is_some_and(|f| f != &facts) {
                return Ok(None);
            }
            prior = Some(facts);
            observations.push(receipt(v, o.seq)?);
        }
        let Effects::Identified(awards) =
            m.basis.project(&m.graph, &prior.ok_or("no observation")?)?
        else {
            return Ok(None);
        };
        if awards.len() != 1 {
            return Ok(None);
        }
        row.push(awards.into_values().next().expect("one award"));
    }
    let anchor = observations
        .iter()
        .max_by_key(|x| (x.seq, &x.registry, &x.code, x.sha256))
        .ok_or("missing trigger")?
        .clone();
    sources.extend(observations);
    sources.sort_by(|a, b| {
        (a.seq, &a.registry, &a.code, a.sha256).cmp(&(b.seq, &b.registry, &b.code, b.sha256))
    });
    sources.dedup();
    if sources.iter().any(|x| x.seq >= view.cut_u64()) {
        return Err("future publication".into());
    }
    Ok(Some(Publication {
        seq: anchor.seq,
        sha256: anchor.sha256,
        ordinary: vec![row],
        sources,
    }))
}
