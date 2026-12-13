//! WAL-only scorecard. A second cursor reconstructs the issue at its *original*
//! information cut. Neither current quotes nor post-issue grades enter that replay.
use super::calibration::{CalibrationStep, IssuedLaw, ShadowAssessment, Survivor};
use crate::Desk;
use exact::name::{Agreement, Scoped, Source};
use exact::num::{Mag, Q};
use exact::schema::{BookLevel, ParamValue};
use intake::forecast::{close, Manifest, NativeDomain, SourceVersion, TestFamily};
use latent::{JointDomain, JointLaw, JointLesson, Latent, LatentState};
use proposer::q_to_ratio_string;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use tape::blob::sha256_bytes;
use tape::record::{encode_envelope, Seq};
use tape::store::TapeReader;
use tape::submission::Submitter;
use view::{scoped_key, Key, View};

pub(super) fn ordinal(m: &Mag) -> Result<u64, String> {
    match m {
        Mag::Small { value } => Ok(*value),
        Mag::Wide { .. } => Err("cut exceeds tape clock".into()),
    }
}

fn lineage(
    view: &View,
    listing: &Agreement,
    seqs: &mut BTreeSet<u64>,
) -> Result<Vec<SourceVersion>, String> {
    let terms = view.listing(listing).ok_or("unknown agreement")?;
    let mut sources = BTreeMap::new();
    let mut add = |source: &Source| -> Result<(), String> {
        if let Some(lineage) = view.source_lineage(source) {
            for revision in &lineage.revisions {
                let (registry, code) = scoped_key(source.id());
                let sha256 = revision
                    .version
                    .digest
                    .bytes()
                    .try_into()
                    .map_err(|_| "source digest")?;
                let seq = revision.observed_cut;
                seqs.insert(seq);
                sources.insert(
                    (registry.clone(), code.clone(), seq, sha256),
                    SourceVersion {
                        registry,
                        code,
                        seq,
                        sha256,
                    },
                );
            }
        }
        Ok(())
    };
    add(&terms.constituting_source)?;
    for param in &terms.params {
        if let ParamValue::Source { source } | ParamValue::Inline { source, .. } = &param.value {
            add(source)?;
        }
    }
    Ok(sources.into_values().collect())
}

fn public_binding(view: &View, name: &Agreement, a: &SourceVersion) -> bool {
    let Some(terms) = view.listing(name) else {
        return false;
    };
    let source = Source::of(Scoped::of(&a.registry, &a.code));
    let has_revision = view.source_lineage(&source).is_some_and(|line| {
        line.revisions.iter().any(|r| {
            r.has_body() && r.observed_cut == a.seq && r.version.digest.bytes() == a.sha256
        })
    });
    if terms.constituting_source == source && has_revision {
        return true;
    }
    terms.params.iter().any(|p| match &p.value {
        ParamValue::Source { source: s } => s == &source && has_revision,
        ParamValue::Inline { source: s, text } => {
            s == &source
                && sha256_bytes(text.bytes()) == a.sha256
                && terms.records.contains(&Mag::from_u64(a.seq))
        }
        ParamValue::Asset { .. }
        | ParamValue::Scalar { .. }
        | ParamValue::Quantity { .. }
        | ParamValue::Instant { .. }
        | ParamValue::Flag { .. }
        | ParamValue::Legs { .. }
        | ParamValue::Agreement { .. } => false,
    })
}

/// Recomputed on replay, never supplied by a forecaster. A registered
/// order policy does not change which predictor generated the law.
struct Prepared {
    program: Option<super::observation::Program>,
    manifest: Manifest,
    forecast: JointLaw,
    bytes: Vec<u8>,
    native_prediction: bool,
}

fn prepare(
    desk: &Desk,
    domain: NativeDomain,
    calibration: Option<TestFamily>,
    reading: Option<intake::forecast::Reading>,
    prior: Option<intake::forecast::MarketPrior>,
    observation: Option<intake::forecast::Observation>,
) -> Result<Prepared, String> {
    if desk.counts().decode_errors != 0 {
        return Err("broken issuer prefix".into());
    }
    let view = desk.view();
    let model = desk.latent().ok_or("no issuer")?;
    let query = JointDomain {
        claims: domain.claims().collect(),
        outcomes: domain.payouts()?,
    };
    let mut book_seqs = BTreeSet::new();
    let (profile, market) = match prior {
        Some(p) => {
            let (fit, stats) = super::market::fit(desk, &query, p, &mut book_seqs)?;
            (Some(fit), Some(stats))
        }
        None => (None, None),
    };
    let mut forecast = model
        .conditioned(desk.state().ok_or("no state")?, view, query, profile)
        .map_err(|e| e.to_string())?;
    let mut native_prediction = true;
    let mut verified_program = None;
    if let Some(o) = &observation {
        let program = desk
            .blob_store()
            .get_verified(&o.plan_sha256)
            .map_err(|e| e.to_string())?;
        if u64::try_from(program.len()).map_err(|_| "program length")? != o.plan_bytes
            || market.is_some()
        {
            return Err("observation program mismatch".into());
        }
        let claim = domain.claims().next().ok_or("empty observation domain")?;
        let parsed = super::observation::Program::parse(&program)?;
        let expected = parsed.derive(
            desk,
            (o.plan_sha256, o.plan_bytes),
            &o.role,
            claim.id().code(),
            calibration.as_ref().and_then(|t| t.previous),
        )?;
        if expected.domain != domain
            || &expected.observation != o
            || Some(&expected.calibration) != calibration.as_ref()
        {
            return Err("forecast differs from registered program".into());
        }
        // An aggregate target is useful for a shadow score only. It is
        // not a supervised vector of the individual contracts' payouts.
        if o.menu.as_ref().is_some_and(|menu|menu.residual_grade.is_some()) {
            native_prediction=false;
        }
        verified_program = Some(parsed);
        book_seqs.extend(expected.evidence);
        match expected.prediction {
            super::observation::Prediction::Measured(point) => {
                native_prediction = false;
                forecast.probabilities = point;
            }
            super::observation::Prediction::NativeJoint => {}
        }
    }
    let mut seqs = forecast
        .term_records
        .iter()
        .map(ordinal)
        .collect::<Result<BTreeSet<_>, _>>()?;
    seqs.extend(book_seqs);
    let mut sources = Vec::new();
    let mut close_wall_ns = u64::MAX;
    for claim in &forecast.domain.claims {
        close_wall_ns = close_wall_ns.min(close(view, claim)?);
        for source in lineage(view, claim, &mut seqs)? {
            if !sources.contains(&source) {
                sources.push(source);
            }
        }
    }
    for factor in &domain.factors {
        for a in &factor.authority {
            if !factor.claims.iter().any(|(registry, code)| {
                let name = Agreement::of(Scoped::of(registry, code));
                public_binding(view, &name, a)
            }) {
                return Err("native authority not bound to its own factor".into());
            }
            if !sources.contains(a) {
                sources.push(a.clone());
            }
            seqs.insert(a.seq);
        }
    }
    if let Some(r) = &reading {
        let bytes = desk
            .blob_store()
            .get_verified(&r.decision_id)
            .map_err(|e| e.to_string())?;
        super::reader::Projection::parse(&bytes)?.bind(r, &sources)?;
    }
    let bytes = model.to_bytes().map_err(|e| e.to_string())?;
    let m = Manifest {
        kind: "forecast".into(),
        schema: 1,
        cut: ordinal(&forecast.cut)?,
        model_training_cut: match &forecast.fitted_through {
            Some(t) => ordinal(t)?,
            None => 0,
        },
        weights_sha256: forecast.weights,
        model_sha256: sha256_bytes(&bytes),
        model_bytes: u64::try_from(bytes.len()).map_err(|_| "artifact length")?,
        domain,
        calibration,
        close_wall_ns,
        probabilities: forecast
            .probabilities
            .iter()
            .map(q_to_ratio_string)
            .collect(),
        evidence_seqs: seqs.into_iter().collect(),
        sources,
        reading,
        market,
        observation,
    };
    m.at_receipt(
        view,
        Seq(view.cut_u64()),
        view.last_stamp().ok_or("no wall clock")?.wall_ns,
    )?;
    Ok(Prepared { manifest: m, forecast, bytes, native_prediction, program: verified_program })
}

#[cfg(test)]
pub(crate) fn recorded_observation(
    desk: &Desk,
    f: super::observation::Forecast,
) -> Result<Manifest, String> {
    let Prepared { manifest, bytes, .. } = prepare(
        desk,
        f.domain,
        Some(f.calibration),
        None,
        None,
        Some(f.observation),
    )?;
    if desk.blob_store().put(&bytes).map_err(|e| e.to_string())? != manifest.model_sha256 {
        return Err("changed model hash".into());
    }
    Ok(manifest)
}

pub fn archive_model(
    desk: &Desk,
    domain: NativeDomain,
    calibration: Option<TestFamily>,
    reading: Option<intake::forecast::Reading>,
    prior: Option<intake::forecast::MarketPrior>,
) -> Result<Manifest, String> {
    let Prepared { manifest, bytes, .. } = prepare(desk, domain, calibration, reading, prior, None)?;
    if desk.blob_store().put(&bytes).map_err(|e| e.to_string())? != manifest.model_sha256 {
        return Err("model digest".into());
    }
    Ok(manifest)
}

pub struct Market {
    pub origin: String,
    pub claim: Key,
    pub seq: u64,
    pub bid: Option<BookLevel>,
    pub ask: Option<BookLevel>,
}

pub struct Entry {
    // Retain the exact program whose derivation matched this physical issue.
    // Publication changes recheck its evidence, not the filesystem.
    pub(crate) program: Option<super::observation::Program>,
    pub issue: IssuedLaw,
    pub forecast: JointLaw,
    pub markets: Vec<Market>,
    pub first_usable: Option<u64>,
    pub resolved: Vec<Option<(u64, Q)>>,
    consumed: bool,
    native_prediction: bool,
    // Commitment of the independent model replay at manifest.cut, not issue.seq.
    evidence_prefix: Option<Prefix>,
}

impl Entry {
    fn grades_before(&self, cut: u64) -> impl Iterator<Item = Option<&(u64, Q)>> {
        self.resolved
            .iter()
            .map(move |s| s.as_ref().filter(|(seq, _)| *seq < cut))
    }

    pub fn grades(&self) -> Option<Vec<Q>> {
        self.resolved.iter().map(|s|s.as_ref().map(|(_,q)|q.clone())).collect()
    }
    /// Only the shadow target may use the registered aggregate cell. Actual
    /// amounts and their individual release times never change.
    pub fn scoring_grade(&self)->Option<Vec<Q>>{
        let raw=self.grades()?;
        let residual=self.issue.manifest.observation.as_ref().and_then(|o|o.menu.as_ref()?.residual_grade);
        match residual {
            Some(i) if !self.forecast.domain.outcomes.contains(&raw)=>self.forecast.domain.outcomes.get(i).cloned(),
            _=>Some(raw),
        }
    }
}

/// Independent public forecasting cursor. Ingest the canonical observations,
/// but never ask the learner to unroll or re-grade an old prediction on this lane.
/// The journal owns all audit, resolution and optimizer state.
pub struct Issuer {
    dir: PathBuf,
    desk: Desk,
}
impl Issuer {
    pub fn open(dir: &Path, model: Latent, blobs: Option<PathBuf>) -> Result<Self, String> {
        let mut desk = Desk::open(dir, model).map_err(|e| e.to_string())?;
        if let Some(path) = blobs {
            desk.set_blob_dir(path);
        }
        Ok(Self {
            dir: dir.to_owned(),
            desk,
        })
    }
    pub fn advance(&mut self) -> Result<u64, String> {
        while let Some(seq) = self.desk.step_one().map_err(|e| e.to_string())? {
            if seq.checked_add(1) != Some(self.desk.counts().records) {
                return Err(format!("broken issuance prefix at {seq}"));
            }
        }
        if self.desk.counts().decode_errors != 0
            || self.desk.counts().records != self.desk.view().cut_u64()
        {
            return Err("invalid forecast prefix".into());
        }
        Ok(self.desk.view().cut_u64())
    }
    pub fn desk(&self) -> &Desk {
        &self.desk
    }
    pub fn submit_observation(
        &self,
        f: super::observation::Forecast,
    ) -> Result<(u64, Manifest), String> {
        Self::publish(&self.desk,&self.dir,f, |_| Ok(()))
    }
    fn publish(desk:&Desk,dir:&Path,f:super::observation::Forecast, before_send:impl FnOnce([u8;32])->Result<(),String>)->Result<(u64,Manifest),String>{
        let Prepared { manifest, bytes, .. } = prepare(
            desk,
            f.domain,
            Some(f.calibration),
            None,
            None,
            Some(f.observation),
        )?;
        if desk.blob_store().put(&bytes)
            .map_err(|e| e.to_string())?
            != manifest.model_sha256
        {
            return Err("model digest".into());
        }
        before_send(sha256_bytes(&serde_json::to_vec(&manifest).map_err(|e|e.to_string())?))?;
        let seq = Self::persist(desk,dir,&manifest)?;
        Ok((seq, manifest))
    }
    /// No live trade or custody capability. The acknowledgement is a locator,
    /// not evidence of eligibility: admission is decided at the recorded cut.
    pub fn submit(
        &self,
        domain: NativeDomain,
        calibration: Option<TestFamily>,
        reading: Option<intake::forecast::Reading>,
        prior: Option<intake::forecast::MarketPrior>,
    ) -> Result<u64, String> {
        let m = archive_model(&self.desk, domain, calibration, reading, prior)?;
        Self::persist(&self.desk,&self.dir,&m)
    }
    fn persist(desk:&Desk,dir:&Path, m: &Manifest) -> Result<u64, String> {
        let bytes = serde_json::to_vec(m).map_err(|e| e.to_string())?;
        let digest = desk
            .blob_store()
            .put(&bytes)
            .map_err(|e| e.to_string())?;
        let locator = intake::forecast::Submission {
            kind: m.kind.clone(),
            schema: m.schema,
            sha256: digest,
            bytes: u64::try_from(bytes.len()).map_err(|_| "manifest length")?,
        };
        let request = serde_json::to_vec(&locator).map_err(|e| e.to_string())?;
        let ack = Submitter::decisions(dir)
            .send(&request)
            .map_err(|e| e.to_string())?;
        let Some(("recorded", seq)) = ack.split_once(':') else {
            return Err("invalid WAL acknowledgement".into());
        };
        let seq = seq.parse::<u64>().map_err(|e| e.to_string())?;
        if seq < m.cut {
            return Err("receipt before evidence".into());
        }
        Ok(seq)
    }
}

/// A conditional assessment over the supplied independent domain, never a
/// funding certificate. The desk is at the exclusive evidence cut, not the
/// forecast receipt, and contains no outcomes from outside that prefix.
pub struct CheckedAssessment {
    pub desk: Desk,
    pub issue: IssuedLaw,
    pub survivors: Vec<Survivor>,
}

#[path = "comparison.rs"]
mod comparison;
pub(crate) use comparison::{EconomicCursor, Prefix};

pub struct Journal {
    dir: PathBuf,
    archive: Option<PathBuf>,
    tape: [u8; 32],
    desk: Desk,
    verifier: Option<Desk>,
    receipt_prefix: Option<Prefix>,
    verifier_prefix: Option<Prefix>,
    seen: BTreeMap<[u8; 32], usize>,
    pending: BTreeMap<Key, Vec<(usize, usize)>>,
    entries: Vec<Entry>,
    ready: BTreeSet<usize>,
    duplicates: u64,
    delivered: usize,
    failed: bool,
}

impl Journal {
    /// Publish directly from the advancing, graded model. Audit the original
    /// receipt on the next step; never send order instructions from this lane.
    pub fn publish(&self, f:super::observation::Forecast)->Result<(u64,Manifest),String>{
        self.publish_with(f, |_| Ok(()))
    }
    pub fn publish_with(&self,f:super::observation::Forecast,before_send:impl FnOnce([u8;32])->Result<(),String>)->Result<(u64,Manifest),String>{
        if self.failed || !self.ready.is_empty(){return Err("incomplete issuer journal".into());}
        Issuer::publish(&self.desk,&self.dir,f,before_send)
    }
    pub fn open(dir: &Path, initial: Latent, blobs: Option<PathBuf>) -> Result<Self, String> {
        Self::from_desk(
            dir,
            Desk::open(dir, initial).map_err(|e| e.to_string())?,
            blobs,
        )
    }
    pub fn audit(dir: &Path, blobs: Option<PathBuf>) -> Result<Self, String> {
        Self::from_desk(
            dir,
            Desk::open_view_only(dir).map_err(|e| e.to_string())?,
            blobs,
        )
    }
    fn from_desk(dir: &Path, desk: Desk, blobs: Option<PathBuf>) -> Result<Self, String> {
        Self::from_archive(dir, desk, blobs, None)
    }
    fn from_archive(
        dir: &Path,
        mut desk: Desk,
        blobs: Option<PathBuf>,
        archive: Option<&Path>,
    ) -> Result<Self, String> {
        if let Some(path) = blobs {
            desk.set_blob_dir(path);
        }
        let first = match archive {
            Some(path) => TapeReader::open_with_archive(dir, path),
            None => TapeReader::open(dir),
        }
        .and_then(|mut r| r.read_next())
        .map_err(|e| e.to_string())?
        .ok_or("empty tape")?;
        if first.seq.0 != 0 {
            return Err("missing origin".into());
        }
        let tape = sha256_bytes(&encode_envelope(&first).map_err(|e| e.to_string())?);
        Ok(Self::from_origin(dir,desk,archive,tape))
    }
    pub(crate) fn receipt_audit(dir:&Path, blobs:tape::blob::BlobStore, archive:Option<&Path>, rows:crate::receipts::Receipts)->Result<Self,String>{
        let tape=rows.identity()?;
        let desk=Desk::from_reader(crate::receipts::Reader::prefix(rows,dir,archive,blobs),None);
        let mut audit=Self::from_origin(dir,desk,archive,tape);
        audit.receipt_prefix=Some(Prefix::default());
        Ok(audit)
    }
    fn from_origin(dir:&Path,desk:Desk,archive:Option<&Path>,tape:[u8;32])->Self {
        Self {
            dir: dir.to_owned(),
            desk,
            tape,
            archive: archive.map(Path::to_path_buf),
            verifier: None,
            receipt_prefix: None,
            verifier_prefix: None,
            seen: BTreeMap::new(),
            pending: BTreeMap::new(),
            entries: Vec::new(),
            ready: BTreeSet::new(),
            duplicates: 0,
            delivered: 0,
            failed: false,
        }
    }
    pub fn desk(&self) -> &Desk {
        &self.desk
    }
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }
    pub fn duplicates(&self) -> u64 {
        self.duplicates
    }

    fn verify(&mut self, issue: IssuedLaw) -> Result<Entry, String> {
        issue.check_identity()?;
        let m = &issue.manifest;
        let store = self.desk.blob_store();
        if !self.verifier.as_ref().is_some_and(|d| {
            d.view().cut_u64() <= m.cut
                && d.latent().is_some_and(|l| {
                    l.digest() == &m.weights_sha256
                        && match l.fitted_through() {
                            Some(t) => t == &Mag::from_u64(m.model_training_cut),
                            None => m.model_training_cut == 0,
                        }
                })
        }) {
            let bytes = store
                .get_verified(&m.model_sha256)
                .map_err(|e| e.to_string())?;
            let model = Latent::from_bytes(&bytes).map_err(|e| e.to_string())?;
            let mut replay = self.replay_desk()?;
            replay.latent = Some((model, LatentState::new()));
            replay.set_blob_dir(store.root().to_owned());
            self.verifier = Some(replay);
            self.verifier_prefix = self.receipt_prefix.map(|_| Prefix::default());
        }
        let replay = self.verifier.as_mut().ok_or("no replay cursor")?;
        while replay.view().cut_u64() < m.cut {
            replay
                .step_observed(|env| match &mut self.verifier_prefix {
                    Some(prefix) => prefix.push(env),
                    None => Ok(()),
                })
                .map_err(|e| e.to_string())?
                .ok_or("truncated prefix")?;
        }
        let Prepared { manifest: expected, forecast, native_prediction, program, .. } = prepare(
            replay,
            m.domain.clone(),
            m.calibration.clone(),
            m.reading.clone(),
            m.market.as_ref().map(|p| p.prior.clone()),
            m.observation.clone(),
        )?;
        if expected != *m {
            return Err("issued manifest differs from replay".into());
        }
        let claims: BTreeSet<_> = forecast
            .domain
            .claims
            .iter()
            .map(|c| scoped_key(c.id()))
            .collect();
        let markets = replay
            .view()
            .books()
            .values()
            .filter(|b| {
                claims.contains(&scoped_key(b.listing.id()))
                    && !replay.view().is_in_maintenance(&b.origin)
            })
            .map(|b| Market {
                origin: b.origin.clone(),
                claim: scoped_key(b.listing.id()),
                seq: b.cut,
                bid: b.bids.first().cloned(),
                ask: b.asks.first().cloned(),
            })
            .collect();
        Ok(Entry {
            program,
            issue,
            forecast,
            markets,
            first_usable: None,
            resolved: vec![None; claims.len()],
            consumed: false,
            native_prediction,
            evidence_prefix: self.verifier_prefix,
        })
    }

    /// Deliver each verified issue once in receipt order. A short tail can be
    /// retried after the writer advances, with no consumed-but-unreported range.
    pub fn advance_before(
        &mut self,
        exclusive_tail: u64,
    ) -> Result<std::ops::Range<usize>, String> {
        if self.failed || self.desk.view().cut_u64() > exclusive_tail {
            return Err("invalid or backwards assessment prefix".into());
        }
        while self.desk.view().cut_u64() < exclusive_tail {
            self.step()?.ok_or("incomplete assessment prefix")?;
        }
        let range = self.delivered..self.entries.len();
        self.delivered = range.end;
        Ok(range)
    }

    pub fn binding(&self, index: usize) -> Result<&IssuedLaw, String> {
        if self.failed {
            return Err("invalid assessment prefix".into());
        }
        self.entries
            .get(index)
            .map(|x| &x.issue)
            .ok_or_else(|| "no such physical issue".into())
    }

    pub fn step(&mut self) -> Result<Option<u64>, String> {
        if self.failed {
            return Err("invalid assessment prefix".into());
        }
        self.failed = true;
        let result = self.step_checked();
        self.failed = result.is_err();
        result
    }
    fn step_checked(&mut self) -> Result<Option<u64>, String> {
        let expected = self.desk.view().cut_u64();
        let Some(out) = self
            .desk
            .step_observed(|env| match &mut self.receipt_prefix {
                Some(prefix) => prefix.push(env),
                None => Ok(()),
            })
            .map_err(|e| e.to_string())?
        else {
            return Ok(None);
        };
        let seq = out.cut;
        let stamp = out.stamp;
        if seq != expected || seq.checked_add(1) != Some(self.desk.counts().records) {
            return Err(format!("missing forecast evidence at {expected}"));
        }
        if self.desk.counts().decode_errors != 0 {
            return Err(format!("invalid evidence at {seq}"));
        }
        if let Some(reference) = out.forecast_receipt {
            let m = Manifest::load(&self.desk.blob_store(), reference)?;
            if self.seen.contains_key(&reference.0) {
                self.duplicates += 1;
                return Ok(Some(seq));
            }
            let issue = IssuedLaw {
                tape: self.tape,
                seq,
                wall_ns: stamp.wall_ns,
                manifest_sha256: reference.0,
                manifest: m,
            };
            if issue.manifest.observation.is_some() {
                let test = issue
                    .manifest
                    .calibration
                    .as_ref()
                    .ok_or("missing observation family")?;
                let prev = self.entries.iter().rev().find(|x| {
                    x.issue
                        .manifest
                        .calibration
                        .as_ref()
                        .is_some_and(|h| h.protocol == test.protocol)
                });
                if test.previous != prev.map(|x| x.issue.manifest_sha256)
                    || prev.is_some_and(|x| {
                        x.issue.seq >= issue.manifest.cut
                            || x.issue.manifest.observation.as_ref().zip(issue.manifest.observation.as_ref()).is_none_or(|(last,next)| last.before_ns >= next.before_ns || last.before_ns > issue.wall_ns)
                    })
                {
                    return Err("repeated window or disconnected observation protocol".into());
                }
            }
            let entry = self.verify(issue)?;
            let i = self.entries.len();
            for (j, c) in entry.forecast.domain.claims.iter().enumerate() {
                self.pending
                    .entry(scoped_key(c.id()))
                    .or_default()
                    .push((i, j));
            }
            self.seen.insert(reference.0, i);
            self.entries.push(entry);
        }
        for event in &out.events {
            let (view::Event::Determination { listing, .. }
            | view::Event::SettlementFinalized { listing }) = event
            else {
                continue;
            };
            let key = &scoped_key(listing.id());
            if let Some(links) = self.pending.get(key) {
                let fix = self
                    .desk
                    .view()
                    .payout_fixes()
                    .get(key)
                    .ok_or("no fix at determination")?;
                if fix.disputed {
                    return Err(format!("disputed determination at {seq}"));
                }
                for &(i, j) in links {
                    let entry = &mut self.entries[i];
                    // A socket can deliver a determination before our write but
                    // enqueue it afterwards. Increasing tape sequence alone is
                    // insufficient to establish prospective receipt order.
                    if fix.stamp.wall_ns <= entry.issue.wall_ns {
                        return Err(format!("outcome received before physical issue at {seq}"));
                    }
                    entry.first_usable.get_or_insert(seq);
                    if !fix.preliminary && entry.resolved[j].is_none() {
                        // A dollar per contract is not a cent, a unit of another
                        // currency, or an underlying reference print. Resolve the
                        // grade only in the factor's exact base unit.
                        use exact::unit::{Denominator, Dimension};
                        let Dimension::Asset { asset } = fix.unit.numerator() else {
                            return Err("non-asset settlement amount".into());
                        };
                        let factor = entry
                            .issue
                            .manifest
                            .domain
                            .factors
                            .iter()
                            .find(|f| f.claims.contains(key))
                            .ok_or("missing native factor")?;
                        if factor.asset != scoped_key(asset.id())
                            || !matches!(
                                fix.unit.denominator(),
                                Denominator::Of {
                                    dimension: Dimension::Count
                                }
                            )
                        {
                            return Err("settlement denomination mismatch".into());
                        }
                        entry.resolved[j] = Some((seq, fix.unit.quantity(&fix.value)));
                        // Do not optimize an unrelated neural score for a source model.
                        if entry.native_prediction
                            && entry.resolved.iter().all(Option::is_some)
                        {
                            self.ready.insert(i);
                        }
                    }
                }
            }
        }
        Ok(Some(seq))
    }

    /// Reconstruct the full pre-issue sequence from actual receipts, not a
    /// user-supplied selection of favorable labels or bets.
    pub fn assessment(&self, index: usize) -> Result<ShadowAssessment, String> {
        let current = self.binding(index)?.clone();
        let protocol = current
            .manifest
            .calibration
            .as_ref()
            .ok_or("uncalibrated issue")?
            .protocol;
        // A late auditor can see both the future and records received while
        // the current issue was queued. Neither belongs to its information set.
        let cut = current.manifest.cut;
        let mut history = Vec::new();
        for entry in &self.entries[..index] {
            if entry
                .issue
                .manifest
                .calibration
                .as_ref()
                .is_some_and(|c| c.protocol == protocol)
            {
                history.push(CalibrationStep {
                    issue: entry.issue.clone(),
                    first_usable: entry.first_usable.filter(|&seq| seq < cut),
                    resolved: entry
                        .grades_before(cut)
                        .map(|grade| grade.cloned())
                        .collect(),
                });
            }
        }
        Ok(ShadowAssessment { current, history })
    }

    pub fn tape_identity(&self) -> [u8; 32] {
        self.tape
    }

    /// Only a physically replayed, distinct issue can be selected. Deliberately
    /// do not take a caller-constructed history or use this journal's tail view.
    pub fn at_economic_cut(
        &self,
        tape: [u8; 32],
        evidence_cut: u64,
        issue_seq: u64,
        compiled: &NativeDomain,
    ) -> Result<CheckedAssessment, String> {
        self.at_economic_cut_with_reading(tape, evidence_cut, issue_seq, compiled, None)
    }

    /// The caller supplies the independent pre-reduction domain and reader
    /// assignment map, and must approve the protocol and its population. This
    /// function establishes replay and arithmetic, not those external premises.
    pub fn at_economic_cut_with_reading(
        &self,
        tape: [u8; 32],
        evidence_cut: u64,
        issue_seq: u64,
        compiled: &NativeDomain,
        reading: Option<&intake::forecast::Reading>,
    ) -> Result<CheckedAssessment, String> {
        if self.failed || tape != self.tape || evidence_cut == 0 || evidence_cut > issue_seq {
            return Err("foreign tape or acausal receipt".into());
        }
        let i = self
            .entries
            .binary_search_by_key(&issue_seq, |entry| entry.issue.seq)
            .map_err(|_| "no distinct physical issue")?;
        let current = &self.entries[i].issue;
        if current.manifest.cut != evidence_cut
            || current.manifest.domain != *compiled
            || current.manifest.reading.as_ref() != reading
        {
            return Err("independent domain, cut or reader mismatch".into());
        }
        if current.manifest.calibration.is_none() {
            return Err("uncalibrated issue".into());
        }
        // Re-read the original receipt prefix. A stale in-memory assessment must
        // not survive a replaced tape, modified document, or lost model artifact.
        let root = self.desk.blob_store().root().to_owned();
        let mut audit = Self::comparison_audit(&self.dir, root, self.archive.as_deref())?;
        if audit.tape != tape {
            return Err("different replay origin".into());
        }
        for expected in 0..=issue_seq {
            if audit.step()? != Some(expected) {
                return Err(format!("incomplete prefix at {expected}"));
            }
        }
        if audit.entries.len() != i + 1
            || !audit.entries.iter().zip(&self.entries).all(|(a, b)| {
                a.issue.seq == b.issue.seq
                    && a.issue.manifest_sha256 == b.issue.manifest_sha256
                    && a.issue.wall_ns == b.issue.wall_ns
            })
        {
            return Err("different physical issue chain".into());
        }
        let mut cursor = EconomicCursor::default();
        cursor.advance(&audit, i)?;
        cursor.check(self, &audit, i)
    }

    fn check_history(
        &self,
        audit: &Self,
        i: usize,
    ) -> Result<(ShadowAssessment, Vec<Survivor>), String> {
        let current = audit.binding(i)?;
        let evidence_cut = current.manifest.cut;
        let compiled = &current.manifest.domain;
        let reading = current.manifest.reading.as_ref();
        if current.manifest.calibration.is_none() {
            return Err("uncalibrated issue".into());
        }
        let witness = audit.assessment(i)?;
        if witness.current.manifest.observation.is_some() {
            audit.entries[i].program.as_ref().ok_or("missing verified observation program")?
                .check_population(&witness)?;
        }
        if witness
            .history
            .iter()
            .map(|s| &s.issue)
            .chain(std::iter::once(&witness.current))
            .any(|issue| {
                issue
                    .manifest
                    .domain
                    .factors
                    .iter()
                    .any(|f| f.authority.is_empty())
            })
        {
            return Err("unbound public authority".into());
        }
        if current.manifest.observation.as_ref().is_some_and(|o|o.menu.as_ref().is_some_and(|m|m.residual_grade.is_some())) {
            return Err("aggregate scoring partition is not a native cash law".into());
        }
        let survivors = witness.invert_with_reading(compiled, evidence_cut, reading)?;
        // A public group has a replay-verified, issuer-derived settlement
        // restriction or the full adverse envelope even at its first cut.
        // A surviving test is not an execution or cash guarantee. Other
        // protocols based on the forecast alone still require history.
        if current.manifest.observation.as_ref().is_none_or(|o|o.menu.is_none()) && survivors.iter().any(|s| s.settled_stakes == 0) {
            return Err("no prior resolved calibration evidence".into());
        }
        // Every prior settlement must come from the recorded prefix, even when
        // the auditor has subsequently observed additional determinations.
        for step in &witness.history {
            let original = self
                .entries
                .binary_search_by_key(&step.issue.seq, |e| e.issue.seq)
                .map_err(|_| "unrecorded calibration issue")?;
            let stored = &self.entries[original];
            if stored.first_usable.filter(|&seq| seq < evidence_cut) != step.first_usable
                || !stored
                    .grades_before(evidence_cut)
                    .eq(step.resolved.iter().map(Option::as_ref))
            {
                return Err("calibration outcome changed on replay".into());
            }
        }
        Ok((witness, survivors))
    }

    fn rebuild(&self, model: Latent, cut: u64, training: bool) -> Result<Desk, String> {
        let mut replay = Desk::open(&self.dir, model).map_err(|e| e.to_string())?;
        replay.set_blob_dir(self.desk.blob_store().root().to_owned());
        if training {
            let (_, state) = replay.latent.as_mut().ok_or("no training cursor")?;
            *state = LatentState::training_replay();
        }
        while replay.view().cut_u64() < cut {
            replay
                .step_one()
                .map_err(|e| e.to_string())?
                .ok_or("truncated model rebuild")?;
        }
        if replay.view().cut_u64() != cut || replay.counts().decode_errors != 0 {
            return Err("incomplete model rebuild".into());
        }
        Ok(replay)
    }

    pub fn learn(&mut self, rate: f64) -> Result<usize, String> {
        if self.ready.is_empty() {
            return Ok(0);
        }
        let mut candidate = self.desk.latent().ok_or("read-only audit")?.clone();
        let mut groups: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
        let mut through = 0;
        for &i in &self.ready {
            let item = &self.entries[i];
            if item.consumed {
                return Err("duplicate training delivery".into());
            }
            through = through.max(
                item.resolved
                    .iter()
                    .flatten()
                    .map(|(s, _)| s)
                    .max()
                    .ok_or("unresolved")?
                    .checked_add(1)
                    .ok_or("cut overflow")?,
            );
            groups.entry(item.issue.manifest.cut).or_default().push(i);
        }
        for (cut, indices) in groups {
            let replay = self.rebuild(candidate.clone(), cut, true)?;
            let labels = indices
                .iter()
                .map(|&i| self.entries[i].grades().ok_or("unresolved"))
                .collect::<Result<Vec<_>, _>>()?;
            let lessons = indices
                .iter()
                .zip(&labels)
                .map(|(&i, y)| JointLesson {
                    issued: &self.entries[i].forecast,
                    realized: y,
                })
                .collect::<Vec<_>>();
            candidate = candidate
                .fit_native(
                    replay.state().ok_or("no state")?,
                    replay.view(),
                    &lessons,
                    &Mag::from_u64(through),
                    rate,
                )
                .map_err(|e| e.to_string())?
                .model;
        }
        let rebuilt = self.rebuild(candidate.clone(), self.desk.view().cut_u64(), false)?;
        self.desk
            .blob_store()
            .put(&candidate.to_bytes().map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
        self.desk.latent = rebuilt.latent;
        let n = self.ready.len();
        for i in std::mem::take(&mut self.ready) {
            self.entries[i].consumed = true;
        }
        Ok(n)
    }
    pub fn train_through_tail(&mut self, rate: f64) -> Result<usize, String> {
        let mut n = 0;
        while self.step()?.is_some() {
            n += self.learn(rate)?;
        }
        Ok(n)
    }
    pub fn catch_up(&mut self) -> Result<(), String> {
        while self.step()?.is_some() {}
        Ok(())
    }
}
