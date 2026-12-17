//! A decision narrows what its caller may send. It never establishes funding.
//! Publication is ordered with WAL reservation, not with network responses. The
//! strategy lane checks the publisher chain and indexes grants before publication;
//! neither the order thread nor an emergency cancel scans decision documents.
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use intake::execution::{GrantReady, ExerciseId, PolicyBinding, PolicyOwner, PolicyCursor, Issuance};
use serde::Deserialize;
use tape::blob::{digest_hex, sha256_bytes};
use tape::record::{Record, Seq, ECONOMIC_INLINE_SCHEMA};
use intake::bus::join::{Chains, Publishers};
use tape::store::{TapeReader, TapeWriter};
use view::{encoding::Encoded, Exercise, MarketRead};

mod retention;
use retention::{Attribution, Retention};

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Authorization {
    menu: [u8; 32],
    alternative: u64,
    chain: [u8; 32],
    cut: u64,
    client_order_id: String,
    request_sha256: [u8; 32],
    market_sha256: Option<[u8; 32]>,
    pin: Option<(String, view::Key)>,
    expires_monotonic_ns: u64,
}

#[derive(Deserialize)]
struct Act {
    column: u64,
    kind: Option<String>,
}

#[derive(Deserialize)]
struct Decision {
    cut: u64,
    chain: String,
    menu: String,
    orders: Vec<String>,
    acts: Vec<Act>,
    authorizations: Vec<Authorization>,
    #[serde(default)]
    order_attribution: Vec<retention::Leg>,
}

/// One serving decision and its tentative successor. Spent IDs remain until
/// supersession. The persistent custody ledger enforces uniqueness across decisions.
#[derive(Default)]
pub(crate) struct Grants {
    staged: Option<Box<Grants>>,
    receipt: Option<Arc<GrantReady>>,
    pub(crate) last_intent: Option<Seq>,
    pub(crate) rights: Option<Arc<crate::orders::prepare::Rights>>,
    // No writer or socket may keep a superseded publication alive.
    active: Arc<()>,
    pub(crate) seq: Option<u64>,
    pub(crate) prepared: Vec<Option<Arc<crate::orders::prepare::Slot>>>,
    bindings: Arc<Bindings>,
    spent: Vec<bool>,
    live_until: BTreeSet<(u64, usize)>,
}

#[derive(Default)]
pub(crate) struct Bindings {
    binding: Option<PolicyBinding>,
    entries: BTreeMap<String, (usize, Authorization)>,
    attribution: Attribution,
}

/// Serialize competing writers of the policy sequence. A stage and its
/// activation must occur in the same order on tape and in memory. Spending
/// and custody notifications never acquire this writer mutex.
#[derive(Default)]
pub(crate) struct PublicationBook {
    pub(crate) switch: Mutex<()>,
    grants: Mutex<Grants>,
}

impl std::ops::Deref for PublicationBook {
    type Target = Mutex<Grants>;
    fn deref(&self) -> &Self::Target { &self.grants }
}

pub(crate) type Shared = Arc<PublicationBook>;

pub(crate) enum PublicationChange {
    Retry(Seq),
    Replace(Grants),
    Retain { cut: u64, chain: String, witness: Option<Retention> },
}

impl PublicationChange {
    pub(crate) fn read(record: &Record, cursor: &PolicyCursor, digest: [u8; 32]) -> Result<Self, String> {
        let Record::EconomicDecision { cut, schema: ECONOMIC_INLINE_SCHEMA, payload } = record else {
            // Archived witnesses cannot issue live orders.
            return Ok(Self::Replace(Grants::default()));
        };
        let mut value: serde_json::Value = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
        if value.get("authorizations").is_some() || value.get("retain_grant").is_some() {
            let issuance: Issuance = serde_json::from_value(value["issuance"].take())
                .map_err(|_| "invalid_decision_issuance")?;
            if let Some(seq) = cursor.compare(&issuance.cursor, digest)? {
                return Ok(Self::Retry(Seq(seq)));
            }
        }
        let retain = value.get("retain_grant") == Some(&serde_json::Value::Bool(true));
        let witness = if retain {
            let null = serde_json::Value::Null;
            if value.get("search_interrupted") != Some(&serde_json::Value::Bool(true))
                || value.pointer("/evidence/search_budget_hit") != Some(&serde_json::Value::Bool(true))
                || ["chosen", "holding", "tier"].iter().any(|key| value.get(key) != Some(&null))
            {
                return Err("invalid_grant_retention".into());
            }
            Retention::parse(&value["sleeves"])?
        } else {
            if value.get("authorizations").is_none() {
                if ["issuance", "orders", "acts", "order_attribution"].iter().any(|k| value.get(k).is_some()) {
                    return Err("missing_decision_authorizations".into());
                }
                return Ok(Self::Replace(Grants::default()));
            }
            None
        };
        let decision: Decision = serde_json::from_value(value).map_err(|e| e.to_string())?;
        let mut orders: BTreeMap<_, _> = decision.orders.iter().enumerate().map(|(i, id)| (id, i)).collect();
        let columns: BTreeSet<_> = decision.acts.iter().map(|a| a.column).collect();
        if decision.cut != cut.0 || orders.len() != decision.orders.len()
            || columns.len() != decision.acts.len() || orders.len() != decision.authorizations.len()
        {
            return Err("inconsistent_decision_membership".into());
        }
        if retain {
            if !orders.is_empty() || !columns.is_empty() || !decision.order_attribution.is_empty() {
                return Err("nonempty_grant_retention".into());
            }
            return Ok(Self::Retain { cut: decision.cut, chain: decision.chain, witness });
        }
        let mut grants = BTreeMap::new();

        for grant in decision.authorizations {
            if grant.cut != cut.0 || grant.client_order_id.is_empty()
                || !columns.contains(&grant.alternative)
                || decision.menu != digest_hex(&grant.menu) || decision.chain != digest_hex(&grant.chain)
                || grant.expires_monotonic_ns == 0
            {
                return Err("unbound_order_authorization".into());
            }
            if grant.pin.as_ref().is_some_and(|(origin, key)| origin.is_empty() || key.0.is_empty() || key.1.is_empty()) {
                return Err("invalid_grant_listing".into());
            }
            let i = orders.remove(&grant.client_order_id).ok_or("unbound_order_authorization")?;
            grants.insert(grant.client_order_id.clone(), (i, grant));
        }
        let attribution = Attribution::bind(&grants, decision.acts, decision.order_attribution)?;
        Ok(Self::Replace(Grants {
            live_until: grants.values().map(|(index, g)| (g.expires_monotonic_ns, *index)).collect(),
            spent: vec![false; grants.len()],
            bindings: Arc::new(Bindings { entries: grants, binding: None, attribution }),
            ..Grants::default()
        }))
    }
}

impl Grants {
    pub(crate) fn bind(&mut self, cursor: &PolicyCursor, payload: [u8; 32]) -> Result<(), &'static str> {
        // Issuance ancestry advances even if preparation later fails.
        let binding = PolicyBinding::successor(&cursor.owner, cursor.policy(), payload)?;
        Arc::get_mut(&mut self.bindings).ok_or("already_shared_grant")?.binding = Some(binding);
        Ok(())
    }

    pub(crate) fn stage(&mut self, mut next: Self, seq: Seq) -> Option<Box<Self>> {
        next.seq = Some(seq.0);
        if next.bindings.entries.is_empty() {
            next.last_intent = self.last_intent;
            let mut prior = std::mem::replace(self, next);
            drop(std::mem::take(&mut prior.active));
            return Some(Box::new(prior));
        }
        self.staged.replace(Box::new(next))
    }

    pub(crate) fn preparation(&self, seq: u64) -> Result<(Arc<Bindings>, Option<Arc<GrantReady>>), &'static str> {
        if self.seq == Some(seq) && self.receipt.is_some() {
            return Ok((self.bindings.clone(), self.receipt.clone()));
        }
        let next = self.staged.as_ref().filter(|g| g.seq == Some(seq)).ok_or("decision_superseded")?;
        Ok((next.bindings.clone(), None))
    }

    fn candidate(&self, ready: &GrantReady) -> Result<&Self, &'static str> {
        let next = self.staged.as_deref().filter(|g| g.seq == Some(ready.seq)).ok_or("decision_superseded")?;
        if next.bindings.policy()? != &ready.binding || ready.ready.is_empty()
            || next.spent.len() != ready.ready.len() + ready.failed.len()
            || ready.ready.iter().chain(ready.failed.keys()).any(|id| !next.names(id))
        {
            return Err("activation_membership_mismatch");
        }
        if !ready.failed.is_empty() {
            let failed: BTreeSet<_> = ready.failed.keys()
                .map(|id| next.bindings.entries[id].1.alternative).collect();
            if ready.ready.iter().any(|id| failed.contains(&next.bindings.entries[id].1.alternative)) {
                return Err("partial_alternative_activation");
            }
        }
        Ok(next)
    }

    pub(crate) fn activate(&mut self, ready: Arc<GrantReady>) -> Result<Self, &'static str> {
        self.candidate(&ready)?;
        let mut next = *self.staged.take().expect("verified candidate");
        for id in ready.failed.keys() {
            let (index, grant) = &next.bindings.entries[id];
            next.spent[*index] = true;
            next.live_until.remove(&(grant.expires_monotonic_ns, *index));
        }
        next.receipt = Some(ready);
        next.last_intent = self.last_intent;
        let mut prior = std::mem::replace(self, next);
        drop(std::mem::take(&mut prior.active));
        Ok(prior)
    }

    pub(crate) fn verify_switch(&self, bindings: &Arc<Bindings>, ready: &GrantReady, now: u64) -> Result<(), &'static str> {
        let next = self.candidate(ready)?;
        if !Arc::ptr_eq(bindings, &next.bindings) {
            return Err("decision_superseded");
        }
        if self.last_intent.is_some_and(|intent| intent.0 >= ready.through) {
            return Err("reservation_after_proof");
        }
        if !ready.failed.is_empty() && self.live_until.last().is_some_and(|&(until, _)| now < until) {
            return Err("incomplete_successor");
        }
        Ok(())
    }

    /// A direct entry must have charged the exact publication that still
    /// owns the collateral when its own intent becomes irrevocable.
    pub(crate) fn check_direct(
        &self,
        id: &str,
        charged: Option<&Arc<crate::orders::prepare::Rights>>,
    ) -> Result<(), &'static str> {
        if self.names(id) || self.staged.as_ref().is_some_and(|next| next.names(id)) {
            return Err("missing_decision_reference");
        }
        match (self.rights.as_ref(), charged) {
            (None, None) => Ok(()),
            (Some(active), Some(read)) if Arc::ptr_eq(active, read) => Ok(()),
            (Some(_), Some(_) | None) | (None, Some(_)) => Err("grant_rights_changed_before_commit"),
        }
    }

    pub(crate) fn names(&self, id: &str) -> bool {
        self.bindings.entries.contains_key(id)
    }

    pub(crate) fn validity(&self) -> std::sync::Weak<()> {
        Arc::downgrade(&self.active)
    }

    fn grant(&self, exercise: &Exercise, now: u64, check_bytes: bool) -> Result<usize, &'static str> {
        let request = &exercise.request;
        let (index, grant) = self.bindings.entries.get(&request.client_order_id)
            .ok_or("unrecorded_decision_order")?;
        if self.spent[*index] {
            return Err("consumed_decision_order");
        }
        if check_bytes {
            grant.check(exercise)?;
        }
        if request.deadline_monotonic_ns > grant.expires_monotonic_ns || now >= request.deadline_monotonic_ns {
            return Err("decision_order_expired_or_extended");
        }
        Ok(*index)
    }

    pub(crate) fn preflight(
        &self,
        exercise: &Exercise,
        now: u64,
    ) -> Result<Arc<crate::orders::prepare::Slot>, &'static str> {
        let index = self.grant(exercise, now, true)?;
        let slot = self.prepared.get(index).and_then(Option::as_ref).ok_or("grant_not_prepared")?;
        slot.check()?;
        Ok(slot.clone())
    }

    /// Preflight a contingent child grant: verifies canonical grant bytes, deadline,
    /// and custody group validity even when its same-account parent's fill/outcome
    /// bumped `FundingRevision` or `PreparedBook`, returning `(slot, slot_is_fresh)`.
    /// When `slot_is_fresh` is false, the caller must verify funding and depth freshly
    /// on `ledger.as_custody` before committing WAL and consuming the one-shot grant.
    pub(crate) fn preflight_contingent(
        &self,
        exercise: &Exercise,
        now: u64,
    ) -> Result<(Arc<crate::orders::prepare::Slot>, bool), &'static str> {
        let index = self.grant(exercise, now, true)?;
        let slot = self.prepared.get(index).and_then(Option::as_ref).ok_or("grant_not_prepared")?;
        let fresh = match slot.check() {
            Ok(()) => true,
            Err("funding_changed_before_commit" | "liquidity_binding_changed") => {
                slot.check_dispatch()?;
                false
            }
            Err(reason) => return Err(reason),
        };
        Ok((slot.clone(), fresh))
    }

    pub(crate) fn slot(&self, seq: u64, slot: usize) -> Result<&Arc<crate::orders::prepare::Slot>, &'static str> {
        if self.seq != Some(seq) {
            return Err("decision_superseded");
        }
        self.prepared.get(slot).and_then(Option::as_ref).ok_or("grant_not_prepared")
    }

    pub(crate) fn unspent(&self, slot: usize) -> bool {
        self.spent.get(slot) == Some(&false)
    }

    pub(crate) fn consume_live(
        &mut self,
        exercise: &Exercise,
        prepared: &Arc<crate::orders::prepare::Slot>,
        now: u64,
    ) -> Result<(), &'static str> {
        let index = self.grant(exercise, now, false)?;
        let slot = self.prepared.get(index).and_then(Option::as_ref).ok_or("grant_not_prepared")?;
        if !Arc::ptr_eq(prepared, slot) {
            return Err("decision_superseded");
        }
        slot.check()?;
        self.spent[index] = true;
        let deadline = self.bindings.entries[&exercise.request.client_order_id].1.expires_monotonic_ns;
        self.live_until.remove(&(deadline, index));
        Ok(())
    }

    /// Consume a one-shot grant for a partial-fill scaled contingent child whose
    /// custody funding was freshly verified after its parent confirmed filled.
    /// Enforces exact decision-publication identity (`ExerciseId`), canonical grant
    /// hash, attribution, and deadline without requiring pre-reconcile `Arc::ptr_eq`.
    pub(crate) fn consume_scaled_contingent(
        &mut self,
        exercise: &Exercise,
        identity: ExerciseId,
        now: u64,
    ) -> Result<(), &'static str> {
        self.check_identity(&exercise.request.client_order_id, identity)?;
        self.consume(exercise, now)
    }

    /// Replay derives this from the durable owner and every predecessor.
    /// Check before classifying a recovered intent with a missing tape suffix.
    pub(crate) fn check_identity(&self, client: &str, identity: ExerciseId) -> Result<(), &'static str> {
        if self.bindings.exercise_id(client)? != identity {
            return Err("decision_exercise_id_changed");
        }
        Ok(())
    }

    /// Check the exact request bytes, including the guards and column zero.
    /// The only mutable field is a deadline, which can only tighten expiry.
    pub(crate) fn consume(&mut self, exercise: &Exercise, now: u64) -> Result<(), &'static str> {
        let index = self.grant(exercise, now, true)?;
        self.bindings.attribution.verify(&exercise.request)?;
        self.spent[index] = true;
        let deadline = self.bindings.entries[&exercise.request.client_order_id].1.expires_monotonic_ns;
        self.live_until.remove(&(deadline, index));
        Ok(())
    }
}

impl Bindings {
    pub(crate) fn policy(&self) -> Result<&PolicyBinding, &'static str> {
        self.binding.as_ref().ok_or("unbound_policy")
    }

    pub(crate) fn exercise_id(&self, client_id: &str) -> Result<ExerciseId, &'static str> {
        let (index, grant) = self.entries.get(client_id).ok_or("unrecorded_decision_order")?;
        self.policy()?.one_shot(grant.alternative, *index)
    }

    pub(crate) fn verify(&self, templates: &[Exercise]) -> Result<Vec<u64>, &'static str> {
        if templates.is_empty() || templates.len() != self.entries.len() {
            return Err("grant_membership_mismatch");
        }
        templates.iter().enumerate().map(|(i, exercise)| {
            let (index, grant) = self.entries.get(&exercise.request.client_order_id)
                .ok_or("unrecorded_decision_order")?;
            if *index != i {
                return Err("grant_membership_mismatch");
            }
            grant.check(exercise)?;
            self.attribution.verify(&exercise.request)?;
            Ok(grant.expires_monotonic_ns)
        }).collect()
    }
}

impl Authorization {
    fn check(&self, exercise: &Exercise) -> Result<(), &'static str> {
        let request = &exercise.request;
        let cited = request.decision.as_ref().ok_or("missing_decision_reference")?;
        if self.cut != cited.cut || self.menu != cited.menu || self.chain != cited.chain
            || self.alternative != cited.alternative
        {
            return Err("decision_reference_mismatch");
        }
        let market = (!exercise.reads.is_empty()).then(|| MarketRead::commitment(&exercise.reads));
        if self.market_sha256 != market {
            return Err("decision_market_changed");
        }
        let mut canonical = request.clone();
        canonical.deadline_monotonic_ns = 0;
        let mut bytes = Vec::new();
        canonical.encode(&mut bytes);
        if sha256_bytes(&bytes) != self.request_sha256 || self.pin != request.pin_target() {
            return Err("decision_order_changed");
        }
        Ok(())
    }
}

/// Independent catalog and custody publishers for the exclusive cuts in decision order.
/// Never advance custody to read a decision digest. A rewind gets a separate
/// reader, preserving the high-water cursor for subsequent orders.
#[derive(Default)]
pub(crate) struct TapeChain {
    cursor: Option<(TapeReader, Box<Publishers>)>,
}

impl TapeChain {
    pub(crate) fn at(
        &mut self,
        dir: &Path,
        archive: Option<&Path>,
        blobs: &tape::blob::BlobStore,
        cut: u64,
    ) -> Result<[u8; 32], String> {
        let rewind = self.cursor.as_ref().is_some_and(|(r, _)| r.next_seq().0 > cut);
        // A failed take can have advanced the reader without a matching
        // digest. Restore the pair only after the complete prefix succeeds.
        let current = if rewind { None } else { self.cursor.take() };
        let (mut reader, mut publisher) = match current {
            Some(pair) => pair,
            None => {
                let reader = match archive {
                    Some(path) => TapeReader::open_with_archive(dir, path),
                    None => TapeReader::open(dir),
                }.map_err(|e| format!("open publisher for cut {cut}: {e}"))?;
                (reader, Box::new(Publishers::new(blobs.clone())))
            }
        };
        while reader.next_seq().0 < cut {
            let at = reader.next_seq();
            let env = reader.read_next().map_err(|e| format!("read publisher at {at:?}: {e}"))?
                .ok_or_else(|| format!("tape ends at {at:?} before decision cut {cut}"))?;
            publisher.take(&env).map_err(|e| format!("publish at {at:?}: {e}"))?;
        }
        let chain = publisher.chain();
        if !rewind {
            self.cursor = Some((reader, publisher));
        }
        Ok(chain)
    }
}

/// Both publisher heads authenticate the exclusive evidence cut. Only the decision
/// recorder reads their ring tails. The event and order threads consume local rights.
pub(crate) struct Publication {
    pub(crate) cursor: PolicyCursor,
    pub(crate) grants: Shared,
    ring: Option<(PathBuf, u64)>,
    reader: Option<Chains>,
    standalone: TapeChain,
    last: Option<(u64, [u8; 32])>,
}

impl Publication {
    pub(crate) fn new(path: Option<PathBuf>, owner: PolicyOwner) -> Self {
        let ring = path.map(|path| (path, owner.run));
        Self { cursor: PolicyCursor::new(owner), grants: Shared::default(), ring, reader: None, standalone: TapeChain::default(), last: None }
    }

    pub(crate) fn chain(&mut self, writer: &TapeWriter, cut: u64) -> Result<[u8; 32], String> {
        if let Some((at, chain)) = self.last {
            if at == cut {
                return Ok(chain);
            }
        }
        if let Some((path, run)) = &self.ring {
            if self.reader.is_none() {
                self.reader = Some(Chains::attach(path, *run)?);
            }
            let read = |reader: &mut Option<Chains>| {
                reader.as_mut().ok_or("missing_decision_ring")?.at(cut)
            };
            let heads = match read(&mut self.reader) {
                Ok(heads) => heads,
                Err(reason) if reason == "decision_evidence_overrun" || reason == "decision_outside_published_history" => {
                    // An idle recorder can be lapped even though the cited cuts still remain.
                    self.reader = Some(Chains::attach(path, *run)?);
                    read(&mut self.reader)?
                }
                Err(reason) => return Err(reason),
            };
            let chain = heads.chain();
            self.last = Some((cut, chain));
            return Ok(chain);
        }
        // Standalone capture without a bus: the tape is the publisher.
        self.standalone.at(&writer.dir(), None, &writer.blob_store(), cut)
    }

    pub(crate) fn record(&mut self, writer: &TapeWriter, record: Record, evidence: &[Seq]) -> Result<Seq, String> {
        let Record::EconomicDecision { ref payload, .. } = record else {
            return Err("invalid_policy_record".into());
        };
        let payload_hash = sha256_bytes(payload);
        let mut grants = match PublicationChange::read(&record, &self.cursor, payload_hash)? {
            PublicationChange::Retry(seq) => return Ok(seq),
            PublicationChange::Replace(grants) => grants,
            PublicationChange::Retain { cut, chain, witness } => {
                if digest_hex(&self.chain(writer, cut)?) != chain {
                    return Err("decision_chain_mismatch".into());
                }
                let _switch = self.grants.switch.lock().map_err(|_| "decision_publication_lost")?;
                if let Some(witness) = witness {
                    // Spend can only shrink the required set after this snapshot.
                    let snapshot = self.grants.lock().map_err(|_| "decision_publication_lost")?.retention()?;
                    witness.verify(snapshot)?;
                }
                // No change to slot ownership. A concurrent exercise can
                // reserve and spend its slot while the interruption is logged.
                let env = writer.append_durable_with_deps(record, evidence)
                    .map_err(|e| format!("decision_wal_failed:{:?}", e.kind()))?;
                self.cursor.commit(env.seq.0, payload_hash, true)?;
                return Ok(env.seq);
            }
        };
        if let Some((_, first)) = grants.bindings.entries.values().next() {
            if self.chain(writer, first.cut)? != first.chain {
                return Err("decision_chain_mismatch".into());
            }
        }
        grants.bind(&self.cursor, payload_hash)?;
        let _switch = self.grants.switch.lock().map_err(|_| "decision_publication_lost")?;
        // A tentative issuance cannot stall exercise during its durable write.
        // An explicit withdrawal must serialize with the old reservation.
        let lock = || self.grants.lock().map_err(|_| "decision_publication_lost");
        let fence = if grants.bindings.entries.is_empty() { Some(lock()?) } else { None };
        let env = writer.append_durable_with_deps(record, evidence)
            .map_err(|e| format!("decision_wal_failed:{:?}", e.kind()))?;
        self.cursor.commit(env.seq.0, payload_hash, false)?;
        let mut current = match fence { Some(guard) => guard, None => lock()? };
        let prior = current.stage(grants, env.seq);
        drop(current);
        drop(prior);
        Ok(env.seq)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tape::store::TapeConfig;

    #[test]
    fn live_chain_is_the_exact_publisher_at_the_exclusive_cut_of_this_run() {
        let run = tape::clock::now().wall_ns;
        let dir = std::env::temp_dir().join(format!("grant-chain-{run}"));
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
        let path = dir.join("publisher.ring");
        let mut publisher = Publishers::new(writer.blob_store());
        publisher.ring(&path, 65536, run, 0).expect("ring");
        let began = writer.append_durable(Record::Began {
            run_id: run,
            monotonic_clock: tape::clock::MONOTONIC_CLOCK.into(),
            binary_sha256: [0; 32],
        }).expect("begin");
        let owner = PolicyOwner { epoch: began.seq.0, run, tape: crate::orders::tape_identity(&writer).unwrap().1 };
        let mut publication = Publication::new(Some(path.clone()), owner.clone());
        let through = began.seq.0 + 1;
        assert!(publication.chain(&writer, through).is_err());
        publisher.take(&began).expect("published").expect("run boundary");
        let published = publisher.heads();
        assert_eq!(publication.chain(&writer, through), Ok(published.chain()));
        assert_eq!(publication.chain(&writer, through), Ok(published.chain()));
        let mut tape = TapeChain::default();
        let blobs = writer.blob_store();
        let first = tape.at(&dir, None, &blobs, through).expect("first cut");
        assert_eq!(first, published.chain());
        let cursor = tape.cursor.as_ref().map(|(_, p)| std::ptr::from_ref(p.as_ref()));
        assert_eq!(tape.at(&dir, None, &blobs, through), Ok(first));
        let next = writer.append_durable(Record::Began {
            run_id: run + 1,
            monotonic_clock: tape::clock::MONOTONIC_CLOCK.into(),
            binary_sha256: [0; 32],
        }).expect("second record");
        publisher.take(&next).expect("published next").expect("next joint step");
        let last = publisher.chain();
        assert_ne!(last, first);
        assert_eq!(tape.at(&dir, None, &blobs, next.seq.0 + 1), Ok(last));
        assert_eq!(tape.at(&dir, None, &blobs, through), Ok(first));
        let (reader, retained) = tape.cursor.as_ref().expect("cached exact publisher");
        assert_eq!(reader.next_seq().0, next.seq.0 + 1);
        assert_eq!(cursor, Some(std::ptr::from_ref(retained.as_ref())));
        assert!(tape.at(&dir, None, &blobs, next.seq.0 + 2).is_err());
        assert_eq!(tape.at(&dir, None, &blobs, next.seq.0 + 1), Ok(last));
        let mut foreign = Publication::new(Some(path), PolicyOwner { run: run ^ 1, ..owner });
        assert_eq!(foreign.chain(&writer, through), Err("foreign_decision_ring".into()));
        let pending = publication.grants.lock().expect("active grant").validity();
        let hold = |orders: Vec<&str>, cursor: &PolicyCursor| Record::EconomicDecision {
            cut: next.seq,
            schema: ECONOMIC_INLINE_SCHEMA,
            payload: serde_json::to_vec(&serde_json::json!({
                "cut": next.seq.0, "chain": digest_hex(&published.chain()),
                "menu": digest_hex(&[0; 32]), "acts": [],
                "orders": orders, "authorizations": [], "issuance": Issuance { cursor: cursor.clone(), content: [0;32] },
            })).expect("decision"),
        };
        assert!(publication.record(&writer, hold(vec!["ungranted"], &publication.cursor), &[]).is_err());
        assert_eq!(pending.strong_count(), 1, "a refusal cannot revoke an active decision");
        let charged = Arc::new(crate::orders::prepare::Rights::default());
        {
            let mut active = publication.grants.lock().unwrap();
            assert_eq!(active.check_direct("manual", None), Ok(()));
            active.rights = Some(charged.clone());
            assert_eq!(active.check_direct("manual", None), Err("grant_rights_changed_before_commit"));
        }
        let interrupted = Record::EconomicDecision {
            cut: next.seq,
            schema: ECONOMIC_INLINE_SCHEMA,
            payload: serde_json::to_vec(&serde_json::json!({
                "cut": next.seq.0, "chain": digest_hex(&published.chain()),
                "menu": digest_hex(&[0; 32]), "acts": [], "orders": [], "authorizations": [],
                "issuance": Issuance { cursor: publication.cursor.clone(), content: [1;32] },
                "retain_grant": true, "search_interrupted": true,
                "evidence": {"search_budget_hit": true}, "sleeves": {"halted": []},
                "chosen": null, "holding": null, "tier": null,
            })).unwrap(),
        };
        let stale = hold(Vec::new(), &publication.cursor);
        let seq = publication.record(&writer, interrupted.clone(), &[began.seq]).expect("retain published rights");
        let through = writer.next_seq();
        assert_eq!(publication.record(&writer, interrupted, &[began.seq]), Ok(seq));
        assert_eq!(writer.next_seq(), through);
        assert_eq!(publication.record(&writer, stale, &[began.seq]), Err("stale_or_conflicting_issuance".into()));
        let direct = || publication.grants.lock().unwrap().check_direct("manual", Some(&charged));
        assert_eq!(direct(), Ok(()));
        publication.record(&writer, hold(Vec::new(), &publication.cursor), &[began.seq]).expect("publish hold");
        assert_eq!(publication.grants.lock().unwrap().check_direct("manual", Some(&charged)),
            Err("grant_rights_changed_before_commit"));
        assert_eq!(pending.strong_count(), 0, "superseded before the network write");
        writer.close("done").expect("close");
        std::fs::remove_dir_all(dir).expect("cleanup");
    }
}
