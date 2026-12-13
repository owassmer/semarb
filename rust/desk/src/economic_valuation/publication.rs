//! Cold public projection from the same retained receipts as the advancing
//! subscriber. Nothing here sees a private account or an eventual label.
use super::{Corpus, Index};
use exact::{
    name::{Agreement, Scoped},
    num::{Mag, Q},
};
use intake::forecast::SourceVersion;
use reading::formula::{image::VersionSpace, Bindings};
#[path = "joint.rs"]
mod joint;
#[path = "teaching.rs"]
mod teaching;
pub use joint::Joint;
use reading::{
    corpus::Rulebook,
    governing::{self, Input},
};
use std::{
    cell::{OnceCell, RefCell},
    collections::BTreeMap,
    sync::Arc,
};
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
    rows: BTreeMap<Series, Vec<Arc<Observation>>>,
    revisions: Index,
}
impl Reports {
    fn read(view: &View) -> Result<Self, String> {
        let mut reports = Self::default();
        for line in view.source_lineages().values() {
            for rev in &line.revisions {
                let Some(body) = &rev.body else { continue };
                if rev.version.source.id().registry() != b"url" {
                    continue;
                }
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
                    let row = Arc::new(row);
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
    Publications::new(view).project(claims)
}

/// Cited joint native payouts, before observing a fixing. No publication
/// clock or authority to eliminate exceptional outcomes is implicit here.
#[derive(Clone, PartialEq, Eq)]
pub struct Ordinary {
    pub rows: Vec<Vec<Q>>,
    pub sources: Vec<SourceVersion>,
}

#[test]
fn ordinary_publication_retains_the_contract_fixing_and_answer() -> Result<(), String> {
    use crate::economic::valuation::Cursor;
    use intake::provenance::{load_scoped_bundle, SourceFrame, DOCUMENT_ORIGIN};
    use tape::{
        clock::Stamp,
        record::{Direction, Envelope, Record, Seq},
    };

    fn push(
        fold: &mut intake::Fold,
        cursor: &mut Cursor,
        frame: SourceFrame,
    ) -> Result<(), String> {
        let seq = fold.view().cut_u64();
        let outcome = fold.take(&Envelope {
            seq: Seq(seq),
            stamp: Stamp {
                wall_ns: 1_797_134_400_000_000_000 + seq,
                monotonic_ns: seq,
            },
            record: Record::Frame {
                origin: frame.origin,
                channel: frame.channel,
                stream_id: 1,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: frame.payload,
            },
        });
        if let Some(e) = outcome.decode_error {
            return Err(e.to_string());
        }
        cursor.advance(fold.view(), &outcome)
    }

    let mut fold = intake::Fold::declared().map_err(|e| e.to_string())?;
    fold.subscribe_publications()?;
    let mut cursor = Cursor::default();
    push(
        &mut fold,
        &mut cursor,
        SourceFrame {
            origin: "ibkr".into(),
            channel: "tws/v228".into(),
            payload: include_bytes!("../../../../rows/evidence/fixtures/ibkr/cfbtc-contract.pb")
                .to_vec(),
        },
    )?;
    let dir = intake::terms::locate_sources_dir().ok_or("missing term directory")?;
    let bundle = load_scoped_bundle(&dir, |_| false).map_err(|e| e.to_string())?;
    // The listing predates the rule and the cited documents precede their
    // declaration. No repeat of the listing triggers the live re-read.
    for frame in bundle.frames.into_iter().rev() {
        if frame.origin == "ibkr" || frame.origin == DOCUMENT_ORIGIN {
            push(&mut fold, &mut cursor, frame)?;
        }
    }
    let view = fold.view();
    let listing = view.resolved_listings().next().ok_or("missing contract")?;
    assert_eq!(
        intake::forecast::close(view, &listing.agreement)?,
        1_797_141_600_000_000_000
    );
    let key = scoped_key(listing.agreement.id());
    let state = cursor.get(&key).ok_or("missing live declaration")?;
    let image = Publications::new(view)
        .ordinary(std::slice::from_ref(&key))?
        .ok_or("missing ordinary image")?;
    assert_eq!(image.rows.len(), 2);
    for name in ["forecastex_cfbtc", "ibkr_api_event_contracts"] {
        let code = name.as_bytes();
        let mut versions = image.sources.iter().filter(|s| s.code == code);
        let receipt = versions.next().ok_or("missing field publication")?;
        assert!(versions.next().is_none());
        assert!(state
            .sources
            .iter()
            .any(|v| { v.source.id().code() == code && v.digest.bytes() == receipt.sha256 }));
        assert!(receipt.seq < cursor.cut());
    }
    push(
        &mut fold,
        &mut cursor,
        SourceFrame {
            origin: DOCUMENT_ORIGIN.into(),
            channel: "ibkr_api_event_contracts".into(),
            payload: b"superseded mapping".to_vec(),
        },
    )?;
    assert!(cursor.get(&key).is_none());
    assert!(
        matches!(Publications::new(fold.view()).ordinary(&[key]), Err(e) if e == "missing side")
    );
    Ok(())
}

fn canonical_sources(sources: &mut Vec<SourceVersion>, cut: u64) -> Result<(), String> {
    sources.sort_by(|a, b| {
        (a.seq, &a.registry, &a.code, a.sha256).cmp(&(b.seq, &b.registry, &b.code, b.sha256))
    });
    sources.dedup();
    if sources.is_empty() || sources.iter().any(|x| x.seq >= cut) {
        return Err("empty or future authority".into());
    }
    Ok(())
}

type Declared = Result<Option<Arc<Declaration>>, String>;
struct Declaration {
    sources: Vec<SourceVersion>,
    meaning: governing::Meaning,
}
type Cached = Result<Option<Arc<Projection>>, String>;
/// One immutable evidence prefix. The view borrow prevents stale reuse;
/// repeated claims, mirrored uses and overlapping portfolios do not re-read
/// the same receipts or recompile the same clause. No process-global cache.
pub struct Publications<'a> {
    view: &'a View,
    reports: OnceCell<Result<Reports, String>>,
    claims: RefCell<BTreeMap<Key, Cached>>,
    declarations: RefCell<BTreeMap<Key, Declared>>,
    lessons: OnceCell<joint::Lessons>,
    corpus: RefCell<Corpus>,
}
struct Projection {
    sources: Vec<SourceVersion>,
    observations: Vec<SourceVersion>,
    declaration: Arc<Declaration>,
    facts: Bindings,
}
impl<'a> Publications<'a> {
    pub fn new(view: &'a View) -> Self {
        Self {
            view,
            reports: OnceCell::new(),
            claims: RefCell::new(BTreeMap::new()),
            declarations: RefCell::new(BTreeMap::new()),
            lessons: OnceCell::new(),
            corpus: RefCell::new(Corpus::default()),
        }
    }
    fn declaration(&self, key: &Key) -> Declared {
        if self.view.payout_fixes().contains_key(key) {
            return Ok(None);
        }
        self.declarations
            .borrow_mut()
            .entry(key.clone())
            .or_insert_with(|| self.compile(key))
            .clone()
    }
    fn compile(&self, key: &Key) -> Declared {
        let view = self.view;
        let a = Agreement::of(Scoped::of(&key.0, &key.1));
        let Some(book) = Rulebook::listing(view, &a) else {
            return Ok(None);
        };
        self.load_documents(&book)?;
        let corpus = self.corpus.borrow();
        let scope = book.close(&corpus);
        governing::applicable(&scope)?;
        let m = governing::declaration(&book, &scope)?;
        let sources = self.sources(&book, &scope)?;
        Ok(Some(Arc::new(Declaration {
            sources,
            meaning: m,
        })))
    }
    fn load_documents(&self, book: &Rulebook<'_>) -> Result<(), String> {
        let view = self.view;
        let mut corpus = self.corpus.borrow_mut();
        let mut documents = vec![];
        let closure = book.close(&corpus);
        for source in closure.served {
            if closure
                .documents
                .iter()
                .any(|d| d.version() == &source.version)
            {
                continue;
            }
            if let Some(d) = view.retained_governing_document(&source.version) {
                documents.push(
                    reading::corpus::Document::of(source.version, Arc::from(d.bytes()))
                        .map_err(|e| e.to_string())?,
                );
            }
        }
        for d in documents {
            corpus.receive(d);
        }
        Ok(())
    }
    fn sources(
        &self,
        book: &Rulebook<'_>,
        scope: &reading::corpus::Closure<'_>,
    ) -> Result<Vec<SourceVersion>, String> {
        let view = self.view;
        let mut sources = book
            .field_publications()
            .map(|r| receipt(&r.version, r.observed_cut))
            .collect::<Result<Vec<_>, _>>()?;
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
        Ok(sources)
    }
    fn read(&self, key: &Key) -> Cached {
        let view = self.view;
        let Some(declaration) = self.declaration(key)? else {
            return Ok(None);
        };
        let m = &declaration.meaning;
        let Some(series) = m.basis.series.as_ref() else {
            return Ok(None);
        };
        let mut sources = declaration.sources.clone();
        let mut scale = Bindings::new();
        if m.basis
            .inputs
            .values()
            .any(|k| matches!(k, Input::UnitAmount))
        {
            let Some(full) = self.scale(key, &mut sources)? else {
                return Ok(None);
            };
            for (port, role) in &m.basis.inputs {
                if *role == Input::UnitAmount {
                    scale.insert(port.clone(), full.clone());
                }
            }
        }
        let reports = self
            .reports
            .get_or_init(|| Reports::read(view))
            .as_ref()
            .map_err(Clone::clone)?;
        let mut observations = vec![];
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
            let mut facts = m.basis.report(o)?;
            facts.extend(scale.clone());
            if prior.as_ref().is_some_and(|f| f != &facts) {
                return Ok(None);
            }
            prior = Some(facts);
            observations.push(receipt(v, o.seq)?);
        }
        Ok(Some(Arc::new(Projection {
            sources,
            observations,
            declaration,
            facts: prior.ok_or("no observation")?,
        })))
    }
    fn scale(&self, key: &Key, sources: &mut Vec<SourceVersion>) -> Result<Option<Q>, String> {
        let v = self.view;
        let listing = v
            .listing(&Agreement::of(Scoped::of(&key.0, &key.1)))
            .ok_or("claim not declared")?;
        let Some((term, spec)) = crate::economic::shadow::public_spec(v, &listing)? else {
            return Ok(None);
        };
        if (!spec.is_binary && spec.measured.is_none()) || !listing.obligations.is_empty() {
            return Ok(None);
        }
        let unit = crate::economic::shadow::settlement(v, &listing)?.unit;
        for c in &term.provenance {
            let r = v.term_publication(c).ok_or("missing class reference")?;
            sources.push(receipt(&r.version, r.observed_cut)?);
        }
        Ok(Some(unit))
    }
    fn projection(&self, key: &Key) -> Cached {
        self.claims
            .borrow_mut()
            .entry(key.clone())
            .or_insert_with(|| self.read(key))
            .clone()
    }
    pub fn project(&self, claims: &[Key]) -> Result<Option<Publication>, String> {
        if claims.is_empty() {
            return Err("empty projection".into());
        }
        let view = self.view;
        let mut effects = Vec::with_capacity(claims.len());
        let mut observed = Bindings::new();
        let mut observations = vec![];
        let mut sources = vec![];
        for k in claims {
            let Some(effect) = self.projection(k)? else {
                return Ok(None);
            };
            for (name, q) in &effect.facts {
                if observed
                    .insert(name.clone(), q.clone())
                    .is_some_and(|old| old != *q)
                {
                    return Err("conflicting public bindings of one coordinate".into());
                }
            }
            observations.extend_from_slice(&effect.observations);
            sources.extend_from_slice(&effect.sources);
            effects.push(effect);
        }
        let programs = effects
            .iter()
            .map(|p| (&p.declaration.meaning.basis, &p.declaration.meaning.graph))
            .collect::<Vec<_>>();
        let mut ordinary = Vec::new();
        let mut complete = true;
        governing::Basis::joint(&programs, &observed, &VersionSpace::default(), |region| {
            if region.variation.is_some() || region.sample.awards.iter().any(|a| a.len() != 1) {
                complete = false;
                return Ok(());
            }
            let row: Vec<Q> = region
                .sample
                .awards
                .into_iter()
                .map(|a| a.into_values().next().expect("one award"))
                .collect();
            if !ordinary.contains(&row) {
                ordinary.push(row);
            }
            Ok(())
        })?;
        if !complete || ordinary.is_empty() {
            return Ok(None);
        }
        let anchor = observations
            .iter()
            .max_by_key(|x| (x.seq, &x.registry, &x.code, x.sha256))
            .ok_or("missing trigger")?
            .clone();
        sources.extend(observations);
        canonical_sources(&mut sources, view.cut_u64())?;
        Ok(Some(Publication {
            seq: anchor.seq,
            sha256: anchor.sha256,
            ordinary,
            sources,
        }))
    }
}
