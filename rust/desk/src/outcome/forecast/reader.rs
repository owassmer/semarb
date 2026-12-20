//! Optional native forecasts. The receipt frontier is exclusive. Rows at
//! a future frontier wait for it even when another writer's earlier row
//! arrives later. Each decision cites the exact prefix it actually used.
use crate::outcome::{
    credal::{CredalSet, OrderRef},
    forecast::{
        calibration::{Calibration, Design, Stratum},
        Digest, Disputes, Issue, Publication,
    },
};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{BufReader, Read, Seek, SeekFrom},
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    sync::{mpsc, Arc},
};
use tape::blob::BlobStore;

type Id = (Digest, u64);
fn reason(e: impl std::fmt::Display) -> String {
    format!("joint order evidence: {e}")
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Batch {
    tape: Digest,
    previous: Option<Digest>,
    design: Option<Digest>,
    through: u64,
    end: u64,
    source: Digest,
    records: Vec<Publication>,
}

#[derive(Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Citation {
    head: Digest,
    through: u64,
    end: u64,
    questions: u64,
    outcomes: u64,
    censored: u64,
    withdrawals: u64,
}

pub struct Bound {
    pub order: OrderRef,
    pub constraints: CredalSet,
    pub until: u64,
    issued: u64,
    receipt: u64,
    book: u64,
    stratum: Stratum,
    support: Arc<BTreeSet<view::Key>>,
    ordinal: u64,
    model_weights: Digest,
}

#[derive(Clone, Default)]
pub struct Snapshot {
    pub citation: Option<Citation>,
    // Polling a quiet publication shares one immutable index, including
    // when a custody-only cut moves while no order evidence changed.
    active: Arc<[Arc<Bound>]>,
    trained_through: Option<u64>,
}

impl Snapshot {
    /// The decision fold may have already consumed a withdrawal whose
    /// asynchronous forecast publication has not reached this snapshot.
    fn supported<'a>(&'a self, disputes: &'a Disputes) -> impl Iterator<Item = &'a Arc<Bound>> {
        let invalid = self
            .trained_through
            .is_some_and(|cut| disputes.affects(cut));
        let active = if invalid { &[] } else { &self.active[..] };
        active
            .iter()
            .filter(move |bound| !disputes.disputed(&bound.support))
    }

    /// Changes of time alone can add or remove a matching order law.
    /// Return the earliest monotonic crossing with this valuation's reads.
    pub fn applicable(
        &self,
        snapshot: &crate::outcome::menu::PricingSnapshot,
        now: u64,
        disputes: &Disputes,
    ) -> (Vec<Arc<Bound>>, Option<u64>) {
        let mut next: Option<u64> = None;
        let mut ready = Vec::new();
        for bound in self.supported(disputes) {
            if bound.receipt >= snapshot.cut || now >= bound.until {
                continue;
            }
            let subject = &bound.order;
            let name = (subject.origin.clone(), subject.listing.clone());
            if snapshot.payout_fixed(&name)
                || snapshot.index.cell(&name)
                    .and_then(|cell| cell.book.as_ref())
                    .is_none_or(|b| b.cut != bound.book)
            {
                continue;
            }
            let crossing = if now < bound.issued {
                bound.issued
            } else {
                ready.push(Arc::clone(bound));
                bound.until
            };
            if next.is_none_or(|known| crossing < known) {
                next = Some(crossing);
            }
        }
        (ready, next)
    }
}

type Target = (String, view::Key, bool, bool, bool, String, String);

struct Question {
    issued: u64,
    at: u64,
    fill: Option<(Digest, bool)>,
    resolved: bool,
}

struct Notice {
    ordinal: u64,
    ids: BTreeSet<Id>,
}

/// Either a single authorized `Design` object (legacy compatible) or a multi-scope array of
/// `Design`s covering arbitrary origins, execution bases (`Displayed`, `TradedThrough`), and
/// horizons simultaneously under exact union-bound `share(risk_rank)` allocation.
#[derive(Deserialize)]
#[serde(untagged)]
enum DesignPayload {
    One(Box<Design>),
    Many(Vec<Design>),
}

struct Ledger {
    tape: Digest,
    store: BlobStore,
    designs: Option<(Digest, Vec<Design>)>,
    calibration: Calibration,
    citation: Option<Citation>,
    active: BTreeMap<Id, Arc<Bound>>,
    latest: BTreeMap<Target, Id>,
    issued: BTreeMap<Id, Question>,
    resolved: BTreeMap<Digest, Notice>,
    withdrawn: BTreeSet<Digest>,
    invalid_models: BTreeSet<Digest>,
    dependents: BTreeMap<Stratum, BTreeSet<(u64, Id)>>,
}

impl Ledger {
    fn new(tape: &Path) -> Result<Self, String> {
        Ok(Self {
            tape: crate::source_epoch(tape)?,
            store: BlobStore::new(tape.join("joint-order-evidence")),
            designs: None,
            calibration: Calibration::default(),
            citation: None,
            active: BTreeMap::new(),
            latest: BTreeMap::new(),
            issued: BTreeMap::new(),
            resolved: BTreeMap::new(),
            withdrawn: BTreeSet::new(),
            invalid_models: BTreeSet::new(),
            dependents: BTreeMap::new(),
        })
    }

    fn authorize(&mut self, tape: &Path, id: Digest, bytes: &[u8]) -> Result<(), String> {
        let payload: DesignPayload = serde_json::from_slice(bytes).map_err(reason)?;
        let list = match payload {
            DesignPayload::One(d) => vec![*d],
            DesignPayload::Many(v) => v,
        };
        if list.is_empty() {
            return Err("empty order transport design list".into());
        }
        let blobs = BlobStore::for_tape_dir(tape);
        let mut seen_ranks = BTreeSet::new();
        let mut seen_scopes = BTreeSet::new();
        for design in &list {
            design.validate(self.tape)?;
            if !seen_ranks.insert(design.risk_rank) {
                return Err("duplicate risk_rank across authorized transport designs".into());
            }
            if !seen_scopes.insert((
                design.origin.clone(),
                design.basis,
                design.route_rtt,
                design.horizon_ns,
            )) {
                return Err("overlapping (origin, basis, horizon) transport designs".into());
            }
            let proof = blobs
                .get_verified(&design.evidence_sha256)
                .map_err(reason)?;
            if proof.is_empty() {
                return Err("empty intervention stability evidence".into());
            }
        }
        self.designs = Some((id, list));
        Ok(())
    }

    fn design_for(&self, issue: &Issue) -> Option<&Design> {
        let ([subject], Some((_, list))) = (issue.orders.as_slice(), &self.designs) else {
            return None;
        };
        list.iter().find(|d| d.covers(issue, subject))
    }

    fn record(&mut self, head: Digest, batch: Batch) -> Result<(), String> {
        if batch.tape != self.tape
            || batch.design != self.designs.as_ref().map(|d| d.0)
            || batch.previous != self.citation.map(|c| c.head)
            || batch.records.is_empty()
            || batch.records.iter().any(|r| r.evidence() >= batch.through)
            || self
                .citation
                .is_some_and(|c| c.through > batch.through || c.end > batch.end)
        {
            return Err("unlinked or foreign joint evidence history".into());
        }
        let mut citation = match self.citation {
            Some(c) => c,
            None => Citation {
                head,
                through: batch.through,
                end: batch.end,
                questions: 0,
                outcomes: 0,
                censored: 0,
                withdrawals: 0,
            },
        };
        citation.head = head;
        citation.through = batch.through;
        citation.end = batch.end;
        for row in batch.records {
            let ordinal =
                citation.questions + citation.outcomes + citation.censored + citation.withdrawals;
            match &row {
                Publication::Issue(issue) => {
                    if self.invalid_models.contains(&issue.model.weights_sha256) {
                        return Err("reissued a withdrawn joint model".into());
                    }
                    let same_tape = issue.model.tape == self.tape;
                    let cross_tape_causal = !same_tape
                        && issue
                            .model
                            .max_maturity_wall_ns
                            .zip(issue.wall_ns)
                            .is_some_and(|(max_wall, wall)| wall > max_wall);
                    if (!same_tape && !cross_tape_causal) || issue.chain == [0; 32] {
                        return Err("joint read belongs to another recording".into());
                    }
                    let design = self.design_for(issue).cloned();
                    let read = self.calibration.issue(design.as_ref(), issue)?;
                    citation.questions += 1;
                    for order in &issue.orders {
                        if order.book > issue.evidence
                            || self
                                .issued
                                .insert(
                                    (order.action_id, order.horizon_ns),
                                    Question {
                                        issued: issue.evidence,
                                        at: issue.evidence,
                                        fill: None,
                                        resolved: false,
                                    },
                                )
                                .is_some()
                        {
                            return Err("duplicate order read or future depth".into());
                        }
                    }
                    let ([subject], Some(design)) = (issue.orders.as_slice(), design) else {
                        continue;
                    };
                    let max_age_ns = design.max_age_ns;
                    let id = (subject.action_id, subject.horizon_ns);
                    let target = (
                        subject.origin.clone(),
                        subject.listing.clone(),
                        subject.buy,
                        subject.immediate,
                        subject.post_only,
                        subject.limit.clone(),
                        subject.quantity.clone(),
                    );
                    if let Some(&prior) = self.latest.get(&target) {
                        if self.issued[&prior].issued > issue.evidence {
                            continue;
                        }
                        self.remove(prior);
                    }
                    self.latest.insert(target, id);
                    let constraints =
                        CredalSet::from_reads(std::slice::from_ref(&read), issue.evidence)?;
                    if !constraints.laws.is_empty() {
                        let stratum = Stratum::from(subject);
                        self.dependents
                            .entry(stratum.clone())
                            .or_default()
                            .insert((ordinal, id));
                        self.active.insert(
                            id,
                            Arc::new(Bound {
                                support: self.calibration.support(&stratum)?,
                                stratum,
                                ordinal,
                                order: read.orders[0].clone(),
                                constraints,
                                issued: issue.monotonic_ns,
                                receipt: issue.evidence,
                                book: subject.book,
                                until: issue
                                    .monotonic_ns
                                    .checked_add(max_age_ns)
                                    .ok_or("forecast validity overflow")?,
                                model_weights: issue.model.weights_sha256,
                            }),
                        );
                    }
                }
                Publication::Outcome {
                    action,
                    horizon_ns,
                    settlement,
                    fill,
                    whole,
                    ..
                } => {
                    if self.withdrawn.contains(settlement) {
                        return Err("reused withdrawn settlement identity".into());
                    }
                    let id = (*action, *horizon_ns);
                    self.finish(id, row.evidence(), Some((*fill, *whole)))?;
                    self.resolved
                        .entry(*settlement)
                        .or_insert_with(|| Notice {
                            ordinal,
                            ids: BTreeSet::new(),
                        })
                        .ids
                        .insert(id);
                    self.calibration.observe(&row)?;
                    citation.outcomes += 1;
                }
                Publication::Censored {
                    action, horizon_ns, ..
                } => {
                    self.finish((*action, *horizon_ns), row.evidence(), None)?;
                    self.calibration.observe(&row)?;
                    citation.censored += 1;
                }
                Publication::Invalidate {
                    evidence,
                    model,
                    first,
                    claim,
                } => {
                    if model.tape != self.tape
                        || model.weights_sha256 == [0; 32]
                        || *first > model.trained_through
                        || model.trained_through >= *evidence
                        || claim.0.is_empty()
                        || claim.1.is_empty()
                        || !self.invalid_models.insert(model.weights_sha256)
                    {
                        return Err("invalid or repeated model withdrawal".into());
                    }
                    if let Some((_, list)) = &self.designs {
                        let mut matched = false;
                        for design in list {
                            if design.model.weights_sha256 == model.weights_sha256 {
                                if &design.model != model {
                                    return Err(
                                        "withdrawn model differs from the calibrated lineage"
                                            .into(),
                                    );
                                }
                                matched = true;
                            }
                        }
                        if matched {
                            let drop_ids: Vec<Id> = self
                                .active
                                .iter()
                                .filter(|(_, b)| b.model_weights == model.weights_sha256)
                                .map(|(&id, _)| id)
                                .collect();
                            for id in drop_ids {
                                self.remove(id);
                            }
                            self.latest.retain(|_, id| self.active.contains_key(id));
                        }
                    }
                    citation.withdrawals += 1;
                }
                Publication::Retract { settlement, .. } => {
                    let notice = self
                        .resolved
                        .remove(settlement)
                        .ok_or("withdrawal without an issued determination")?;
                    self.withdrawn.insert(*settlement);
                    for id in notice.ids {
                        let state = self.issued.get_mut(&id).ok_or("withdrawal without issue")?;
                        if row.evidence() < state.at || !state.resolved {
                            return Err("withdrawal predates its award".into());
                        }
                        state.at = row.evidence();
                        state.resolved = false;
                    }
                    // The bound was frozen at issue. Retain independent
                    // cohorts and reads issued before this determination.
                    for key in self.calibration.affected(settlement) {
                        if let Some(index) = self.dependents.get_mut(&key) {
                            for (_, id) in index.split_off(&(notice.ordinal, ([0; 32], 0))) {
                                self.active.remove(&id);
                            }
                        }
                    }
                    self.calibration.observe(&row)?;
                    citation.withdrawals += 1;
                }
            }
        }
        self.citation = Some(citation);
        Ok(())
    }

    fn finish(&mut self, id: Id, at: u64, fill: Option<(Digest, bool)>) -> Result<(), String> {
        let state = self
            .issued
            .get_mut(&id)
            .ok_or("joint result without issue")?;
        if at <= state.issued
            || at < state.at
            || state.resolved
            || state.fill.is_some() && state.fill != fill
        {
            return Err("joint result disagrees with the original trial or fill".into());
        }
        state.at = at;
        state.resolved = true;
        state.fill = fill;
        self.remove(id);
        Ok(())
    }

    fn remove(&mut self, id: Id) {
        if let Some(bound) = self.active.remove(&id) {
            if let Some(index) = self.dependents.get_mut(&bound.stratum) {
                index.remove(&(bound.ordinal, id));
            }
        }
    }

    fn snapshot(&self) -> Snapshot {
        Snapshot {
            citation: self.citation,
            active: self.active.values().cloned().collect(),
            trained_through: self
                .designs
                .as_ref()
                .and_then(|(_, list)| {
                    list.iter()
                        .filter(|plan| plan.model.tape == self.tape)
                        .map(|plan| plan.model.trained_through)
                        .max()
                }),
        }
    }
}

pub struct Reader {
    input: BufReader<File>,
    path: PathBuf,
    offset: u64,
    source: Sha256,
    future: BTreeMap<(u64, u64), Publication>,
    ledger: Ledger,
    current: Snapshot,
}

impl Reader {
    pub fn open(tape: &Path, path: PathBuf, plan: Option<&Path>) -> Result<Self, String> {
        let input = BufReader::new(File::open(&path).map_err(reason)?);
        let mut ledger = Ledger::new(tape)?;
        if let Some(plan) = plan {
            let bytes = std::fs::read(plan).map_err(reason)?;
            let id = ledger.store.put(&bytes).map_err(reason)?;
            ledger.authorize(tape, id, &bytes)?;
        }
        Ok(Self {
            input,
            path,
            offset: 0,
            source: Sha256::new(),
            future: BTreeMap::new(),
            ledger,
            current: Snapshot::default(),
        })
    }

    // A crash can leave a complete future question in the spool. Re-read
    // the original frames up to each cited boundary, restoring both the
    // accepted rows and every outstanding question before accepting more.
    fn resume(&mut self, wanted: Citation) -> Result<(), String> {
        let mut pending = Vec::new();
        let mut next = Some(wanted.head);
        while let Some(id) = next {
            let data = self.ledger.store.get_verified(&id).map_err(reason)?;
            let batch: Batch = serde_json::from_slice(&data).map_err(reason)?;
            pending.push((id, batch.through, batch.end));
            next = batch.previous;
        }
        for (id, through, end) in pending.into_iter().rev() {
            let actual = self.advance(through, Some(end))?.citation;
            if actual.map(|c| c.head) != Some(id) {
                return Err("forecast spool disagrees with its recorded prefix".into());
            }
        }
        if self.current.citation != Some(wanted) {
            return Err("forecast history census differs at restart".into());
        }
        Ok(())
    }

    pub fn attach(
        mut self,
        tape: &Path,
        cursor: &intake::execution::PolicyCursor,
    ) -> Result<Live, String> {
        if let Some(prior) = &cursor.prior {
            use tape::{
                record::{Record, Seq, ECONOMIC_INLINE_SCHEMA},
                store::TapeReader,
            };
            let mut input = TapeReader::open_at_custody(tape, Seq(prior.seq)).map_err(reason)?;
            let env = input
                .read_next()
                .map_err(reason)?
                .ok_or("missing prior decision")?;
            let Record::EconomicDecision {
                cut,
                schema,
                payload,
            } = env.record
            else {
                return Err("forecast checkpoint does not cite a decision".into());
            };
            if env.seq.0 != prior.seq
                || tape::blob::sha256_bytes(&payload) != prior.digest
                || schema != ECONOMIC_INLINE_SCHEMA
            {
                return Err("mismatched prior forecast decision".into());
            }
            let record: serde_json::Value = serde_json::from_slice(&payload).map_err(reason)?;
            if let Some(value) = record["zstar"].get("history") {
                let wanted: Citation = serde_json::from_value(value.clone()).map_err(reason)?;
                if wanted.through > cut.0 {
                    return Err("prior forecast history extends beyond the decision".into());
                }
                self.resume(wanted)?;
            }
        }
        Live::start(self)
    }

    fn scan(&mut self, boundary: Option<u64>) -> Result<(), String> {
        let source = self.input.get_ref().metadata().map_err(reason)?;
        let current = self.path.metadata().map_err(reason)?;
        if (source.dev(), source.ino()) != (current.dev(), current.ino())
            || current.len() < self.offset
        {
            return Err("joint spool was replaced or truncated".into());
        }
        let length = match boundary {
            Some(end) if end > current.len() || end < self.offset => {
                return Err("forecast spool truncated at a recorded boundary".into())
            }
            Some(end) => end,
            None => current.len(),
        };
        self.input
            .seek(SeekFrom::Start(self.offset))
            .map_err(reason)?;
        let mut header = [0; 8];
        // classified(wire_fact): eight little-endian bytes precede a forecast body.
        while length - self.offset >= 8 {
            self.input.read_exact(&mut header).map_err(reason)?;
            let len = u64::from_le_bytes(header);
            if len == 0 {
                return Err("empty forecast frame".into());
            }
            let end = self
                .offset
                .checked_add(8)
                .and_then(|v| v.checked_add(len))
                .ok_or("forecast frame overflow")?;
            if end > length {
                break;
            }
            let mut data = Vec::new();
            self.input
                .by_ref()
                .take(len)
                .read_to_end(&mut data)
                .map_err(reason)?;
            if u64::try_from(data.len()) != Ok(len) {
                return Err("truncated forecast body".into());
            }
            #[derive(Deserialize)]
            struct Header<'a> {
                kind: &'a str,
                #[serde(borrow)]
                body: &'a serde_json::value::RawValue,
            }
            let name: Header<'_> = serde_json::from_slice(&data).map_err(reason)?;
            if name.kind == "whole_paid"
                || matches!(name.kind.split_once('.'), Some(("whole_paid", _)))
            {
                let row: Publication = serde_json::from_slice(&data).map_err(reason)?;
                self.future.insert((row.evidence(), self.offset), row);
            } else {
                // Marginal price and quantity forecasts have separate
                // consumers. Never turn two marginals into a joint law.
                #[derive(Deserialize)]
                struct Scalar {
                    mean: f64,
                    deviation: f64,
                    horizon_ns: u64,
                }
                let body: Scalar = serde_json::from_str(name.body.get()).map_err(reason)?;
                if !body.mean.is_finite()
                    || !body.deviation.is_finite()
                    || !name
                        .kind
                        .split(':')
                        .any(|k| k.parse::<u64>() == Ok(body.horizon_ns))
                {
                    return Err("unrecognized forecast row".into());
                }
            }
            self.source.update(header);
            self.source.update(&data);
            self.offset = end;
        }
        if boundary.is_some_and(|end| end != self.offset) {
            return Err("forecast spool boundary splits a frame".into());
        }
        Ok(())
    }

    pub fn poll(&mut self, cut: u64) -> Result<&Snapshot, String> {
        self.advance(cut, None)
    }

    fn advance(&mut self, cut: u64, boundary: Option<u64>) -> Result<&Snapshot, String> {
        if self.current.citation.is_some_and(|c| c.through > cut) {
            return Err("decreasing order forecast cut".into());
        }
        self.scan(boundary)?;
        let mut records = Vec::new();
        while self
            .future
            .first_key_value()
            .is_some_and(|(&(at, _), _)| at < cut)
        {
            let (_, row) = self
                .future
                .pop_first()
                .ok_or("lost queued joint forecast")?;
            records.push(row);
        }
        if !records.is_empty() {
            let batch = Batch {
                tape: self.ledger.tape,
                previous: self.current.citation.map(|c| c.head),
                design: self.ledger.designs.as_ref().map(|p| p.0),
                through: cut,
                end: self.offset,
                source: self.source.clone().finalize().into(),
                records,
            };
            let head = self
                .ledger
                .store
                .put(&serde_json::to_vec(&batch).map_err(reason)?)
                .map_err(reason)?;
            self.ledger.record(head, batch)?;
            self.current = self.ledger.snapshot();
        }
        Ok(&self.current)
    }
}

pub struct Replay {
    tape: PathBuf,
    ledger: Ledger,
    current: Snapshot,
}
impl Replay {
    pub fn open(tape: &Path) -> Result<Self, String> {
        Ok(Self {
            tape: tape.to_owned(),
            ledger: Ledger::new(tape)?,
            current: Snapshot::default(),
        })
    }

    pub fn restore(
        &mut self,
        record: &serde_json::Value,
        cut: u64,
    ) -> Result<Option<&Snapshot>, String> {
        let Some(value) = record["zstar"].get("history") else {
            return Ok(None);
        };
        let wanted: Citation = serde_json::from_value(value.clone()).map_err(reason)?;
        if wanted.through > cut {
            return Err("joint replay would use a future evidence frontier".into());
        }
        if self.current.citation == Some(wanted) {
            return Ok(Some(&self.current));
        }
        let mut head = Some(wanted.head);
        let mut steps = Vec::new();
        while head != self.current.citation.map(|c| c.head) {
            let id = head.ok_or("joint history did not extend the previous decision")?;
            let bytes = self.ledger.store.get_verified(&id).map_err(reason)?;
            let batch: Batch = serde_json::from_slice(&bytes).map_err(reason)?;
            if batch.records.iter().any(|row| row.evidence() >= cut) {
                return Err("joint replay would read future evidence".into());
            }
            head = batch.previous;
            steps.push((id, batch));
        }
        for (id, batch) in steps.into_iter().rev() {
            if self.ledger.citation.is_none() {
                if let Some(plan) = batch.design {
                    let bytes = self.ledger.store.get_verified(&plan).map_err(reason)?;
                    self.ledger.authorize(&self.tape, plan, &bytes)?;
                }
            }
            self.ledger.record(id, batch)?;
        }
        if self.ledger.citation != Some(wanted) {
            return Err("joint history census differs".into());
        }
        self.current = self.ledger.snapshot();
        Ok(Some(&self.current))
    }
}

/// Parsing, validation, calibration and fsync run on the spool reader.
/// The ledger loop only exchanges immutable publications with it.
pub struct Live {
    request: mpsc::SyncSender<u64>,
    answer: mpsc::Receiver<Result<Snapshot, String>>,
    current: Snapshot,
    through: Option<u64>,
    working: bool,
    dirty: bool,
    #[cfg(target_os = "linux")]
    watch: std::os::fd::OwnedFd,
}

impl Live {
    pub fn start(mut reader: Reader) -> Result<Self, String> {
        #[cfg(target_os = "linux")]
        let watch = {
            use rustix::fs::inotify::{self, CreateFlags, WatchFlags};
            let watch =
                inotify::init(CreateFlags::CLOEXEC | CreateFlags::NONBLOCK).map_err(reason)?;
            inotify::add_watch(
                &watch,
                &reader.path,
                WatchFlags::MODIFY | WatchFlags::MOVE_SELF | WatchFlags::DELETE_SELF,
            )
            .map_err(reason)?;
            watch
        };
        let current = reader.current.clone();
        let (request, tasks) = mpsc::sync_channel(1);
        let (publish, answer) = mpsc::sync_channel(1);
        std::thread::Builder::new()
            .name("order-forecasts".into())
            .spawn(move || {
                // The next request acknowledges replacement of the prior
                // index. Retain a reference until then so destroying an
                // entire expired cohort never falls to the decision loop.
                let mut retired = None;
                for cut in tasks {
                    drop(retired.replace(reader.current.clone()));
                    let next = reader.poll(cut).cloned();
                    let failed = next.is_err();
                    if publish.send(next).is_err() || failed {
                        break;
                    }
                }
            })
            .map_err(reason)?;
        Ok(Self {
            request,
            answer,
            current,
            through: None,
            working: false,
            dirty: true,
            #[cfg(target_os = "linux")]
            watch,
        })
    }

    pub fn refresh(&mut self, cut: u64) -> Result<bool, String> {
        #[cfg(target_os = "linux")]
        {
            // classified(wire_fact): inotify event with space for a pathname.
            let mut space = [std::mem::MaybeUninit::<u8>::uninit(); 4096];
            let mut events = rustix::fs::inotify::Reader::new(&self.watch, &mut space);
            loop {
                match events.next() {
                    // Wakes only request a scan. The worker reads every
                    // complete record from its byte cursor, so a busy file
                    // cannot keep this thread draining notifications.
                    Ok(_) => {
                        self.dirty = true;
                        break;
                    }
                    Err(rustix::io::Errno::AGAIN) => break,
                    Err(rustix::io::Errno::INTR) => continue,
                    Err(e) => return Err(reason(e)),
                }
            }
        }
        let mut changed = false;
        if self.working {
            match self.answer.try_recv() {
                Ok(result) => {
                    let next = result?;
                    changed = self.current.citation != next.citation;
                    self.current = next;
                    self.working = false;
                }
                Err(mpsc::TryRecvError::Empty) => return Ok(false),
                Err(mpsc::TryRecvError::Disconnected) => return Err("order reader stopped".into()),
            }
        }
        if self.through != Some(cut) || self.dirty {
            self.request.try_send(cut).map_err(reason)?;
            self.working = true;
            self.dirty = false;
            self.through = Some(cut);
        }
        Ok(changed)
    }

    pub fn current(&self) -> &Snapshot {
        &self.current
    }
    pub fn pending(&self) -> bool {
        self.working || self.dirty
    }
}

#[cfg(test)]
mod tests;
