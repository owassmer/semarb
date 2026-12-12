//! WAL-only scorecard. A second cursor reconstructs the issue at its *original*
//! information cut. Neither current quotes nor post-issue grades enter that replay.
use super::calibration::{CalibrationStep, IssuedLaw, ShadowAssessment};
use crate::Desk;
use exact::name::{Agreement, Source};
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

fn prepare(
    desk: &Desk,
    domain: NativeDomain,
    calibration: Option<TestFamily>,
    reading: Option<intake::forecast::Reading>,
    prior: Option<intake::forecast::MarketPrior>,
) -> Result<(Manifest, JointLaw, Vec<u8>), String> {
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
    let forecast = model
        .conditioned(desk.state().ok_or("no state")?, view, query, profile)
        .map_err(|e| e.to_string())?;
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
    if domain
        .factors
        .iter()
        .flat_map(|f| &f.authority)
        .any(|a| !sources.contains(a))
    {
        return Err("native authority not bound at cut".into());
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
    };
    m.at_receipt(
        view,
        Seq(view.cut_u64()),
        view.last_stamp().ok_or("no wall clock")?.wall_ns,
    )?;
    Ok((m, forecast, bytes))
}

pub fn archive_model(
    desk: &Desk,
    domain: NativeDomain,
    calibration: Option<TestFamily>,
    reading: Option<intake::forecast::Reading>,
    prior: Option<intake::forecast::MarketPrior>,
) -> Result<Manifest, String> {
    let (manifest, _, bytes) = prepare(desk, domain, calibration, reading, prior)?;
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
    pub issue: IssuedLaw,
    pub forecast: JointLaw,
    pub markets: Vec<Market>,
    pub first_usable: Option<u64>,
    pub resolved: Vec<Option<(u64, Q)>>,
    consumed: bool,
}

impl Entry {
    pub fn grades(&self) -> Option<Vec<Q>> {
        self.resolved
            .iter()
            .map(|s| s.as_ref().map(|(_, q)| q.clone()))
            .collect()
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
        self.desk.catch_up().map_err(|e| e.to_string())?;
        if self.desk.counts().decode_errors != 0 {
            return Err("invalid forecast prefix".into());
        }
        Ok(self.desk.view().cut_u64())
    }
    pub fn desk(&self) -> &Desk {
        &self.desk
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
        let bytes = serde_json::to_vec(&m).map_err(|e| e.to_string())?;
        let digest = self
            .desk
            .blob_store()
            .put(&bytes)
            .map_err(|e| e.to_string())?;
        let locator = intake::forecast::Submission {
            kind: m.kind,
            schema: m.schema,
            sha256: digest,
            bytes: u64::try_from(bytes.len()).map_err(|_| "manifest length")?,
        };
        let request = serde_json::to_vec(&locator).map_err(|e| e.to_string())?;
        let ack = Submitter::decisions(&self.dir)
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

pub struct Journal {
    dir: PathBuf,
    tape: [u8; 32],
    desk: Desk,
    verifier: Option<Desk>,
    seen: BTreeMap<[u8; 32], usize>,
    pending: BTreeMap<Key, Vec<(usize, usize)>>,
    entries: Vec<Entry>,
    ready: BTreeSet<usize>,
    duplicates: u64,
}

impl Journal {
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
    fn from_desk(dir: &Path, mut desk: Desk, blobs: Option<PathBuf>) -> Result<Self, String> {
        if let Some(path) = blobs {
            desk.set_blob_dir(path);
        }
        let first = TapeReader::open(dir)
            .and_then(|mut r| r.read_next())
            .map_err(|e| e.to_string())?
            .ok_or("empty tape")?;
        if first.seq.0 != 0 {
            return Err("missing origin".into());
        }
        let tape = sha256_bytes(&encode_envelope(&first).map_err(|e| e.to_string())?);
        Ok(Self {
            dir: dir.to_owned(),
            desk,
            tape,
            verifier: None,
            seen: BTreeMap::new(),
            pending: BTreeMap::new(),
            entries: Vec::new(),
            ready: BTreeSet::new(),
            duplicates: 0,
        })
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
            let mut replay = Desk::open(&self.dir, model).map_err(|e| e.to_string())?;
            replay.set_blob_dir(store.root().to_owned());
            self.verifier = Some(replay);
        }
        let replay = self.verifier.as_mut().ok_or("no replay cursor")?;
        while replay.view().cut_u64() < m.cut {
            replay
                .step_one()
                .map_err(|e| e.to_string())?
                .ok_or("truncated prefix")?;
        }
        let (expected, forecast, _) = prepare(
            replay,
            m.domain.clone(),
            m.calibration.clone(),
            m.reading.clone(),
            m.market.as_ref().map(|p| p.prior.clone()),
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
            issue,
            forecast,
            markets,
            first_usable: None,
            resolved: vec![None; claims.len()],
            consumed: false,
        })
    }

    pub fn step(&mut self) -> Result<Option<u64>, String> {
        let Some(seq) = self.desk.step_one().map_err(|e| e.to_string())? else {
            return Ok(None);
        };
        if self.desk.counts().decode_errors != 0 {
            return Err(format!("invalid evidence at {seq}"));
        }
        if let Some((reference, stamp)) = self.desk.fold.forecast_receipt() {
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
        for key in self.desk.fold.changed_fixes() {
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
                        if entry.resolved.iter().all(Option::is_some) {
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
        let current = self.entries.get(index).ok_or("no issue")?.issue.clone();
        let protocol = current
            .manifest
            .calibration
            .as_ref()
            .ok_or("uncalibrated issue")?
            .protocol;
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
                    first_usable: entry.first_usable.ok_or("unresolved bet")?,
                    resolved: entry
                        .resolved
                        .clone()
                        .into_iter()
                        .collect::<Option<Vec<_>>>()
                        .ok_or("missing final grade")?,
                });
            }
        }
        Ok(ShadowAssessment { current, history })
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
