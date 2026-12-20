//! A decision narrows what its caller may send. It never establishes funding.
//! Publication is ordered with WAL reservation, not with network responses. The
//! strategy lane checks the publisher chain and indexes grants before publication;
//! neither the order thread nor an emergency cancel scans decision documents.
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use intake::execution::{
    scope_key_from_origins, ExerciseId, GrantReady, Issuance, IssuanceReceipt, PolicyBinding,
    PolicyCursor, PolicyOwner,
};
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
    #[serde(default)]
    scope_origins: Option<BTreeSet<String>>,
}

/// One serving decision, concurrent tentative successors keyed by decision `seq`, and any
/// disjoint-origin standing scopes from earlier decisions that remain independently live
/// until their own venues supersede them.
#[derive(Default)]
pub(crate) struct Grants {
    staged: BTreeMap<u64, Box<Grants>>,
    standing: BTreeMap<u64, Box<Grants>>,
    scope_origins: Option<BTreeSet<String>>,
    receipt: Option<Arc<GrantReady>>,
    pub(crate) last_intent: Option<Seq>,
    pub(crate) last_intent_by_origin: BTreeMap<String, Seq>,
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
    Replace { scope: String, grants: Grants },
    Retain { scope: String, cut: u64, chain: String, witness: Option<Retention> },
}

impl PublicationChange {
    pub(crate) fn read(
        record: &Record,
        resolve_cursor: impl Fn(&str) -> PolicyCursor,
        digest: [u8; 32],
    ) -> Result<Self, String> {
        let Record::EconomicDecision { cut, schema: ECONOMIC_INLINE_SCHEMA, payload } = record else {
            // Archived witnesses cannot issue live orders.
            return Ok(Self::Replace { scope: String::new(), grants: Grants::default() });
        };
        let mut value: serde_json::Value = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
        let mut scope = String::new();
        if value.get("authorizations").is_some() || value.get("retain_grant").is_some() {
            let issuance: Issuance = serde_json::from_value(value["issuance"].take())
                .map_err(|_| "invalid_decision_issuance")?;
            scope = issuance.cursor.scope.clone();
            let cursor = resolve_cursor(&scope);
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
                return Ok(Self::Replace { scope, grants: Grants::default() });
            }
            None
        };
        let decision: Decision = serde_json::from_value(value).map_err(|e| e.to_string())?;
        if !scope.is_empty() {
            let Some(ref declared) = decision.scope_origins else {
                return Err("scoped_decision_missing_origins".into());
            };
            let canonical = scope_key_from_origins(declared.iter().map(String::as_str));
            if canonical != scope {
                return Err("scoped_decision_origin_mismatch".into());
            }
        }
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
            return Ok(Self::Retain { scope, cut: decision.cut, chain: decision.chain, witness });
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
            if !scope.is_empty() {
                if let (Some(ref declared), Some((origin, _))) = (&decision.scope_origins, &grant.pin) {
                    if !declared.contains(origin) {
                        return Err("scoped_decision_foreign_origin".into());
                    }
                }
            }
            let i = orders.remove(&grant.client_order_id).ok_or("unbound_order_authorization")?;
            grants.insert(grant.client_order_id.clone(), (i, grant));
        }
        let attribution = Attribution::bind(&grants, decision.acts, decision.order_attribution)?;
        Ok(Self::Replace {
            scope,
            grants: Grants {
                live_until: grants.values().map(|(index, g)| (g.expires_monotonic_ns, *index)).collect(),
                spent: vec![false; grants.len()],
                bindings: Arc::new(Bindings { entries: grants, binding: None, attribution }),
                scope_origins: decision.scope_origins,
                ..Grants::default()
            },
        })
    }
}

impl Grants {
    pub(crate) fn bind(&mut self, cursor: &PolicyCursor, payload: [u8; 32]) -> Result<(), &'static str> {
        // Issuance ancestry advances independently within `cursor.scope` even if preparation later fails.
        let binding =
            PolicyBinding::successor_for_scope(&cursor.owner, &cursor.scope, cursor.policy(), payload)?;
        Arc::get_mut(&mut self.bindings).ok_or("already_shared_grant")?.binding = Some(binding);
        Ok(())
    }

    pub(crate) fn note_intent(&mut self, origin: &str, seq: Seq) {
        self.last_intent = Some(match self.last_intent {
            Some(prev) => Seq(prev.0.max(seq.0)),
            None => seq,
        });
        if !origin.is_empty() {
            let entry = self
                .last_intent_by_origin
                .entry(origin.to_owned())
                .or_insert(seq);
            if seq.0 > entry.0 {
                *entry = seq;
            }
        }
    }

    /// Whether any reservation intent overlapping `origins` landed at or after `through`.
    /// Unscoped legacy decisions (`origins.is_empty()`) fall back to global `last_intent`.
    pub(crate) fn intent_at_or_after(&self, origins: &BTreeSet<String>, through: u64) -> bool {
        if origins.is_empty() {
            return self.last_intent.is_some_and(|intent| intent.0 >= through);
        }
        origins.iter().any(|origin| {
            self.last_intent_by_origin
                .get(origin)
                .is_some_and(|intent| intent.0 >= through)
        })
    }

    pub(crate) fn stage(&mut self, mut next: Self, seq: Seq) -> Option<Box<Self>> {
        next.seq = Some(seq.0);
        if next.bindings.entries.is_empty() {
            let scoped = next.scope_origins.clone();
            next.last_intent = self.last_intent;
            next.last_intent_by_origin = self.last_intent_by_origin.clone();
            let mut prior = std::mem::replace(self, next);
            let prior_standing = std::mem::take(&mut prior.standing);
            let prior_staged = std::mem::take(&mut prior.staged);
            if let Some(ref origins) = scoped {
                // Scoped per-origin withdrawal: revoke only overlapping scopes (both active and
                // staged), keeping disjoint-origin standing and staged scopes independently live.
                let mut retain_or_drop = |mut scope: Self| {
                    let old_origins = scope.origins();
                    let keep = !old_origins.is_empty()
                        && old_origins.is_disjoint(origins)
                        && !scope.live_until.is_empty();
                    if let (true, Some(old_seq)) = (keep, scope.seq) {
                        self.standing.insert(old_seq, Box::new(scope));
                    } else {
                        drop(std::mem::take(&mut scope.active));
                    }
                };
                if prior.seq.is_some() && !prior.bindings.entries.is_empty() {
                    retain_or_drop(prior);
                } else {
                    drop(std::mem::take(&mut prior.active));
                }
                for (_, scope) in prior_standing {
                    retain_or_drop(*scope);
                }
                for (staged_seq, scope) in prior_staged {
                    let staged_origins = scope.origins();
                    if !staged_origins.is_empty() && staged_origins.is_disjoint(origins) {
                        self.staged.insert(staged_seq, scope);
                    }
                }
                return None;
            }
            drop(std::mem::take(&mut prior.active));
            for mut scope in prior_standing.into_values() {
                drop(std::mem::take(&mut scope.active));
            }
            return Some(Box::new(prior));
        }
        // Keep disjoint-origin staged successors concurrently preparable; replace only overlapping
        // staged scopes (or all staged scopes when `next` is unscoped).
        let next_origins = next.origins();
        if next_origins.is_empty() {
            let replaced = self.staged.values().next().map(|_| ());
            self.staged.clear();
            self.staged.insert(seq.0, Box::new(next));
            let _ = replaced;
            return None;
        }
        self.staged.retain(|_, existing| {
            let old_origins = existing.origins();
            !old_origins.is_empty() && old_origins.is_disjoint(&next_origins)
        });
        self.staged.insert(seq.0, Box::new(next))
    }

    pub(crate) fn origins(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for slot in self.prepared.iter().flatten() {
            out.insert(slot.origin().to_owned());
        }
        if out.is_empty() {
            if let Some(scoped) = &self.scope_origins {
                out.extend(scoped.iter().cloned());
            }
        }
        if out.is_empty() {
            for (_, auth) in self.bindings.entries.values() {
                if let Some((origin, _)) = &auth.pin {
                    out.insert(origin.clone());
                }
            }
        }
        out
    }

    pub(crate) fn scope_ref(&self, seq: u64) -> Option<&Self> {
        if self.seq == Some(seq) {
            Some(self)
        } else {
            self.standing.get(&seq).map(Box::as_ref)
        }
    }

    pub(crate) fn scope_mut(&mut self, seq: u64) -> Option<&mut Self> {
        if self.seq == Some(seq) {
            Some(self)
        } else {
            self.standing.get_mut(&seq).map(Box::as_mut)
        }
    }

    fn scope_for_order(&self, id: &str) -> Option<&Self> {
        if self.bindings.entries.contains_key(id) {
            Some(self)
        } else {
            self.standing
                .values()
                .map(Box::as_ref)
                .find(|scope| scope.bindings.entries.contains_key(id))
        }
    }

    fn scope_for_order_mut(&mut self, id: &str) -> Option<&mut Self> {
        if self.bindings.entries.contains_key(id) {
            Some(self)
        } else {
            self.standing
                .values_mut()
                .map(Box::as_mut)
                .find(|scope| scope.bindings.entries.contains_key(id))
        }
    }

    pub(crate) fn preparation(&self, seq: u64) -> Result<(Arc<Bindings>, Option<Arc<GrantReady>>), &'static str> {
        if let Some(scope) = self.scope_ref(seq) {
            if scope.receipt.is_some() {
                return Ok((scope.bindings.clone(), scope.receipt.clone()));
            }
        }
        let next = self.staged.get(&seq).ok_or("decision_superseded")?;
        Ok((next.bindings.clone(), None))
    }

    fn candidate(&self, ready: &GrantReady) -> Result<&Self, &'static str> {
        let next = self.staged.get(&ready.seq).ok_or("decision_superseded")?;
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

    pub(crate) fn activate(&mut self, ready: Arc<GrantReady>) -> Result<(Vec<Self>, Vec<u64>), &'static str> {
        self.activate_with_origins(ready, None)
    }

    pub(crate) fn activate_with_origins(
        &mut self,
        ready: Arc<GrantReady>,
        explicit_origins: Option<BTreeSet<String>>,
    ) -> Result<(Vec<Self>, Vec<u64>), &'static str> {
        self.candidate(&ready)?;
        let mut next = *self.staged.remove(&ready.seq).expect("verified candidate");
        for id in ready.failed.keys() {
            let (index, grant) = &next.bindings.entries[id];
            next.spent[*index] = true;
            next.live_until.remove(&(grant.expires_monotonic_ns, *index));
        }
        next.receipt = Some(ready);
        next.last_intent = self.last_intent;
        next.last_intent_by_origin = self.last_intent_by_origin.clone();
        let next_origins = match explicit_origins {
            Some(origins) if !origins.is_empty() => origins,
            Some(_) | None => next.origins(),
        };
        let mut prior = std::mem::replace(self, next);
        let prior_standing = std::mem::take(&mut prior.standing);
        self.staged = std::mem::take(&mut prior.staged);
        let mut superseded = Vec::new();
        let mut superseded_seqs = Vec::new();
        let mut consider = |mut scope: Self| {
            let Some(old_seq) = scope.seq else {
                drop(std::mem::take(&mut scope.active));
                superseded.push(scope);
                return;
            };
            let old_origins = scope.origins();
            let disjoint = !old_origins.is_empty()
                && !next_origins.is_empty()
                && old_origins.is_disjoint(&next_origins);
            if disjoint && !scope.live_until.is_empty() {
                self.standing.insert(old_seq, Box::new(scope));
            } else {
                drop(std::mem::take(&mut scope.active));
                superseded_seqs.push(old_seq);
                superseded.push(scope);
            }
        };
        consider(prior);
        for (_, scope) in prior_standing {
            consider(*scope);
        }
        Ok((superseded, superseded_seqs))
    }

    pub(crate) fn verify_switch(&self, bindings: &Arc<Bindings>, ready: &GrantReady) -> Result<(), &'static str> {
        let next = self.candidate(ready)?;
        if !Arc::ptr_eq(bindings, &next.bindings) {
            return Err("decision_superseded");
        }
        if self.intent_at_or_after(&next.origins(), ready.through) {
            return Err("reservation_after_proof");
        }
        Ok(())
    }

    pub(crate) fn verify_switch_intent(&self, ready: &GrantReady) -> Result<(), &'static str> {
        let next = self.candidate(ready)?;
        if self.intent_at_or_after(&next.origins(), ready.through) {
            return Err("reservation_after_proof");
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
        if self.names(id) || self.staged.values().any(|next| next.names(id)) {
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
            || self
                .standing
                .values()
                .any(|scope| scope.bindings.entries.contains_key(id))
    }

    #[cfg(test)]
    pub(crate) fn validity(&self) -> std::sync::Weak<()> {
        Arc::downgrade(&self.active)
    }

    #[cfg(test)]
    pub(crate) fn validity_for(&self, seq: u64) -> std::sync::Weak<()> {
        match self.scope_ref(seq) {
            Some(scope) => Arc::downgrade(&scope.active),
            None => std::sync::Weak::new(),
        }
    }

    pub(crate) fn validity_for_order(&self, id: &str) -> std::sync::Weak<()> {
        match self.scope_for_order(id) {
            Some(scope) => Arc::downgrade(&scope.active),
            None => std::sync::Weak::new(),
        }
    }

    pub(crate) fn rights_for_order(&self, id: &str) -> Option<Arc<crate::orders::prepare::Rights>> {
        self.scope_for_order(id).and_then(|s| s.rights.clone())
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
        let scope = self
            .scope_for_order(&exercise.request.client_order_id)
            .ok_or("unrecorded_decision_order")?;
        let index = scope.grant(exercise, now, true)?;
        let slot = scope.prepared.get(index).and_then(Option::as_ref).ok_or("grant_not_prepared")?;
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
        let scope = self
            .scope_for_order(&exercise.request.client_order_id)
            .ok_or("unrecorded_decision_order")?;
        let index = scope.grant(exercise, now, true)?;
        let slot = scope.prepared.get(index).and_then(Option::as_ref).ok_or("grant_not_prepared")?;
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
        let scope = self.scope_ref(seq).ok_or("decision_superseded")?;
        scope.prepared.get(slot).and_then(Option::as_ref).ok_or("grant_not_prepared")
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
        let scope = self
            .scope_for_order_mut(&exercise.request.client_order_id)
            .ok_or("unrecorded_decision_order")?;
        let index = scope.grant(exercise, now, false)?;
        let slot = scope.prepared.get(index).and_then(Option::as_ref).ok_or("grant_not_prepared")?;
        if !Arc::ptr_eq(prepared, slot) {
            return Err("decision_superseded");
        }
        slot.check()?;
        scope.spent[index] = true;
        let deadline = scope.bindings.entries[&exercise.request.client_order_id].1.expires_monotonic_ns;
        scope.live_until.remove(&(deadline, index));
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
        let scope = self
            .scope_for_order(client)
            .ok_or("unrecorded_decision_order")?;
        if scope.bindings.exercise_id(client)? != identity {
            return Err("decision_exercise_id_changed");
        }
        Ok(())
    }

    /// Check the exact request bytes, including the guards and column zero.
    /// The only mutable field is a deadline, which can only tighten expiry.
    pub(crate) fn consume(&mut self, exercise: &Exercise, now: u64) -> Result<(), &'static str> {
        let scope = self
            .scope_for_order_mut(&exercise.request.client_order_id)
            .ok_or("unrecorded_decision_order")?;
        let index = scope.grant(exercise, now, true)?;
        scope.bindings.attribution.verify(&exercise.request)?;
        scope.spent[index] = true;
        let deadline = scope.bindings.entries[&exercise.request.client_order_id].1.expires_monotonic_ns;
        scope.live_until.remove(&(deadline, index));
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
type TapeChainCursor = (TapeReader, Box<Publishers>, Option<tape::record::Envelope>, u64);

#[derive(Default)]
pub(crate) struct TapeChain {
    cursor: Option<TapeChainCursor>,
}

impl TapeChain {
    pub(crate) fn at(
        &mut self,
        dir: &Path,
        archive: Option<&Path>,
        blobs: &tape::blob::BlobStore,
        cut: u64,
    ) -> Result<[u8; 32], String> {
        let rewind = self
            .cursor
            .as_ref()
            .is_some_and(|(_, _, _, through)| *through > cut);
        // A failed take can have advanced the reader without a matching
        // digest. Restore the pair only after the complete prefix succeeds.
        let current = if rewind { None } else { self.cursor.take() };
        let (mut reader, mut publisher, mut peeked, mut through) = match current {
            Some(state) => state,
            None => {
                let reader = TapeReader::open_at_permanent_with_archive(dir, archive, Seq(0))
                    .map_err(|e| format!("open publisher for cut {cut}: {e}"))?;
                (reader, Box::new(Publishers::new(blobs.clone())), None, 0u64)
            }
        };
        let mut saw_at_or_after = false;
        while through < cut {
            let env = match peeked.take() {
                Some(env) => env,
                None => {
                    let at = reader.next_seq();
                    match reader
                        .read_next()
                        .map_err(|e| format!("read publisher at {at:?}: {e}"))?
                    {
                        Some(env) => env,
                        None => break,
                    }
                }
            };
            if env.seq.0 >= cut {
                saw_at_or_after = true;
                peeked = Some(env);
                break;
            }
            let at = env.seq;
            publisher
                .take(&env)
                .map_err(|e| format!("publish at {at:?}: {e}"))?;
            through = at.0 + 1;
        }
        if !saw_at_or_after && through < cut {
            // Permanent stores hit EOF before `cut`. Verify whether the tape actually contains a
            // rolling record at `cut - 1` by seeking directly to `Seq(cut - 1)` (never scanning
            // earlier rolling segments), failing closed if `cut` is past the tape's true end.
            let target = cut.checked_sub(1).ok_or("invalid zero cut")?;
            let mut probe = match archive {
                Some(path) => TapeReader::open_with_archive(dir, path),
                None => TapeReader::open_at(dir, Seq(target)),
            }
            .map_err(|e| format!("probe tape end before decision cut {cut}: {e}"))?;
            let found = if archive.is_some() {
                let mut ok = false;
                while let Some(env) = probe
                    .read_next()
                    .map_err(|e| format!("probe archive before decision cut {cut}: {e}"))?
                {
                    if env.seq.0 >= target {
                        ok = true;
                        break;
                    }
                }
                ok
            } else {
                probe
                    .read_next()
                    .map_err(|e| format!("probe tape at seq {target}: {e}"))?
                    .is_some_and(|env| env.seq.0 >= target)
            };
            if !found {
                return Err(format!("tape ends at {:?} before decision cut {cut}", Seq(through)));
            }
        }
        through = through.max(cut);
        let chain = publisher.chain();
        if !rewind {
            self.cursor = Some((reader, publisher, peeked, through));
        }
        Ok(chain)
    }
}

/// Both publisher heads authenticate the exclusive evidence cut. Only the decision
/// recorder reads their ring tails. Each scope key holds its own independent `PolicyCursor`
/// so disjoint venues/islands issue, stage, and activate without serializing globally.
pub(crate) struct Publication {
    pub(crate) owner: PolicyOwner,
    pub(crate) cursors: BTreeMap<String, PolicyCursor>,
    pub(crate) grants: Shared,
    ring: Option<(PathBuf, u64)>,
    reader: Option<Chains>,
    standalone: TapeChain,
    last: Option<(u64, [u8; 32])>,
}

impl Publication {
    pub(crate) fn new(path: Option<PathBuf>, owner: PolicyOwner) -> Self {
        let ring = path.map(|path| (path, owner.run));
        let mut cursors = BTreeMap::new();
        cursors.insert(String::new(), PolicyCursor::new(owner.clone()));
        Self { owner, cursors, grants: Shared::default(), ring, reader: None, standalone: TapeChain::default(), last: None }
    }

    pub(crate) fn cursor_for(&self, scope: &str) -> PolicyCursor {
        match self.cursors.get(scope) {
            Some(cursor) => cursor.clone(),
            None => PolicyCursor::for_scope(self.owner.clone(), scope),
        }
    }

    /// Highest committed `IssuanceReceipt` across every independent scope cursor, used on
    /// `decide` restart so `attachment.restore` sees the actual latest custody issuance even
    /// when live per-island decisions never advance scope `""`.
    pub(crate) fn latest_issuance(&self) -> Option<IssuanceReceipt> {
        self.cursors
            .values()
            .filter_map(|c| c.prior.as_ref())
            .max_by_key(|r| r.seq)
            .cloned()
    }

    fn commit_scope_entry(
        owner: &PolicyOwner,
        cursors: &mut BTreeMap<String, PolicyCursor>,
        scope: String,
        seq: u64,
        payload_hash: [u8; 32],
        retain: bool,
    ) -> Result<(), &'static str> {
        let entry = cursors
            .entry(scope.clone())
            .or_insert_with(|| PolicyCursor::for_scope(owner.clone(), scope));
        entry.commit(seq, payload_hash, retain)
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
        let (scope, mut grants) = match PublicationChange::read(&record, |s| self.cursor_for(s), payload_hash)? {
            PublicationChange::Retry(seq) => return Ok(seq),
            PublicationChange::Replace { scope, grants } => (scope, grants),
            PublicationChange::Retain { scope, cut, chain, witness } => {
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
                Self::commit_scope_entry(&self.owner, &mut self.cursors, scope, env.seq.0, payload_hash, true)?;
                return Ok(env.seq);
            }
        };
        if let Some((_, first)) = grants.bindings.entries.values().next() {
            if self.chain(writer, first.cut)? != first.chain {
                return Err("decision_chain_mismatch".into());
            }
        }
        let scope_cursor = self.cursor_for(&scope);
        grants.bind(&scope_cursor, payload_hash)?;
        let _switch = self.grants.switch.lock().map_err(|_| "decision_publication_lost")?;
        // A tentative issuance cannot stall exercise during its durable write.
        // An explicit withdrawal must serialize with the old reservation.
        let lock = || self.grants.lock().map_err(|_| "decision_publication_lost");
        let fence = if grants.bindings.entries.is_empty() { Some(lock()?) } else { None };
        let env = writer.append_durable_with_deps(record, evidence)
            .map_err(|e| format!("decision_wal_failed:{:?}", e.kind()))?;
        Self::commit_scope_entry(&self.owner, &mut self.cursors, scope, env.seq.0, payload_hash, false)?;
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
        let cursor = tape.cursor.as_ref().map(|(_, p, _, _)| std::ptr::from_ref(p.as_ref()));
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
        let (reader, retained, _, through_pos) = tape.cursor.as_ref().expect("cached exact publisher");
        assert_eq!(*through_pos, next.seq.0 + 1);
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
        assert!(publication.record(&writer, hold(vec!["ungranted"], &publication.cursor_for("")), &[]).is_err());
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
                "issuance": Issuance { cursor: publication.cursor_for(""), content: [1;32] },
                "retain_grant": true, "search_interrupted": true,
                "evidence": {"search_budget_hit": true}, "sleeves": {"halted": []},
                "chosen": null, "holding": null, "tier": null,
            })).unwrap(),
        };
        let stale = hold(Vec::new(), &publication.cursor_for(""));
        let seq = publication.record(&writer, interrupted.clone(), &[began.seq]).expect("retain published rights");
        let through = writer.next_seq();
        assert_eq!(publication.record(&writer, interrupted, &[began.seq]), Ok(seq));
        assert_eq!(writer.next_seq(), through);
        assert_eq!(publication.record(&writer, stale, &[began.seq]), Err("stale_or_conflicting_issuance".into()));
        let direct = || publication.grants.lock().unwrap().check_direct("manual", Some(&charged));
        assert_eq!(direct(), Ok(()));
        publication.record(&writer, hold(Vec::new(), &publication.cursor_for("")), &[began.seq]).expect("publish hold");
        assert_eq!(publication.grants.lock().unwrap().check_direct("manual", Some(&charged)),
            Err("grant_rights_changed_before_commit"));
        assert_eq!(pending.strong_count(), 0, "superseded before the network write");
        writer.close("done").expect("close");
        std::fs::remove_dir_all(dir).expect("cleanup");
    }

    #[test]
    fn disjoint_origin_decisions_stay_independently_active_while_same_origin_and_hold_supersede() {
        let mk_scope = |seq: u64, origin: &str, client_id: &str| {
            let mut entries = BTreeMap::new();
            entries.insert(
                client_id.to_owned(),
                (
                    0usize,
                    Authorization {
                        menu: [1; 32],
                        alternative: 0,
                        chain: [2; 32],
                        cut: seq,
                        client_order_id: client_id.to_owned(),
                        request_sha256: [3; 32],
                        market_sha256: None,
                        pin: Some((origin.to_owned(), (b"reg".to_vec(), b"code".to_vec()))),
                        expires_monotonic_ns: u64::MAX,
                    },
                ),
            );
            let mut live_until = BTreeSet::new();
            live_until.insert((u64::MAX, 0));
            let binding = PolicyBinding::successor(
                &PolicyOwner { epoch: 1, run: 1, tape: [0; 32] },
                None,
                [u8::try_from(seq).unwrap(); 32],
            )
            .unwrap();
            let ready = Arc::new(GrantReady {
                binding: binding.clone(),
                seq,
                through: seq + 1,
                orders: 1,
                ready: vec![client_id.to_owned()],
                failed: BTreeMap::new(),
            });
            let grants = Grants {
                seq: Some(seq),
                bindings: Arc::new(Bindings {
                    binding: Some(binding),
                    entries,
                    attribution: Attribution::default(),
                }),
                spent: vec![false],
                live_until,
                ..Grants::default()
            };
            (grants, ready)
        };

        let mut book = Grants::default();
        let (kalshi1, r_k1) = mk_scope(10, "kalshi", "k-ord-1");
        book.stage(kalshi1, Seq(10));
        let (_, sup1) = book.activate(r_k1).expect("activate kalshi-1");
        assert!(sup1.is_empty());
        let k1_valid = book.validity_for(10);
        assert_eq!(k1_valid.strong_count(), 1);

        // Disjoint-origin PMUS decision must keep standing Kalshi scope alive and valid.
        let (pmus1, r_p1) = mk_scope(20, "polymarket-us", "p-ord-1");
        book.stage(pmus1, Seq(20));
        let (_, sup2) = book.activate(r_p1).expect("activate pmus-1");
        assert!(sup2.is_empty(), "disjoint origin must not supersede kalshi");
        assert_eq!(k1_valid.strong_count(), 1, "kalshi validity stays live");
        assert!(book.names("k-ord-1") && book.names("p-ord-1"));
        let p1_valid = book.validity_for(20);
        assert_eq!(p1_valid.strong_count(), 1);

        // A newer Kalshi decision supersedes ONLY Kalshi (seq 10), keeping PMUS (seq 20) alive.
        let (kalshi2, r_k2) = mk_scope(30, "kalshi", "k-ord-2");
        book.stage(kalshi2, Seq(30));
        let (_, sup3) = book.activate(r_k2).expect("activate kalshi-2");
        assert_eq!(sup3, vec![10]);
        assert_eq!(k1_valid.strong_count(), 0, "prior kalshi scope superseded");
        assert_eq!(p1_valid.strong_count(), 1, "disjoint pmus scope remains live");
        assert!(!book.names("k-ord-1") && book.names("k-ord-2") && book.names("p-ord-1"));

        // Explicit empty desk withdrawal supersedes ALL standing scopes.
        let _ = book.stage(Grants::default(), Seq(40));
        assert_eq!(p1_valid.strong_count(), 0, "empty hold revokes all standing scopes");
        assert!(!book.names("p-ord-1") && !book.names("k-ord-2"));
    }

    #[test]
    fn per_scope_policy_cursors_stage_and_commit_independently_and_reject_cross_scope_forgery() {
        let dir = std::env::temp_dir().join(format!("semarb-per-scope-cursor-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("writer");
        let began = writer.append_durable(Record::Began {
            run_id: 7, monotonic_clock: "test".into(), binary_sha256: [7; 32],
        }).expect("began");
        let owner = PolicyOwner { tape: [9; 32], epoch: began.seq.0, run: 7 };
        let mut publication = Publication::new(None, owner);
        let chain = publication.chain(&writer, began.seq.0 + 1).expect("chain");
        let menu_hash = [4u8; 32];
        let req_hash = [5u8; 32];
        let make_scoped = |scope: &str, origins: &[&str], pin_origin: &str, client: &str, cursor: PolicyCursor| {
            Record::EconomicDecision {
                cut: Seq(began.seq.0 + 1),
                schema: ECONOMIC_INLINE_SCHEMA,
                payload: serde_json::to_vec(&serde_json::json!({
                    "cut": began.seq.0 + 1,
                    "chain": digest_hex(&chain),
                    "menu": digest_hex(&menu_hash),
                    "acts": [{"column": 0}],
                    "orders": [client],
                    "scope_origins": origins,
                    "authorizations": [{
                        "menu": menu_hash,
                        "alternative": 0,
                        "chain": chain,
                        "cut": began.seq.0 + 1,
                        "client_order_id": client,
                        "request_sha256": req_hash,
                        "market_sha256": null,
                        "pin": [pin_origin, [[1, 2], [3, 4]]],
                        "expires_monotonic_ns": u64::MAX,
                    }],
                    "issuance": Issuance { cursor: PolicyCursor { scope: scope.to_owned(), ..cursor }, content: [6; 32] },
                })).expect("scoped decision"),
            }
        };

        // Positive: kalshi and polymarket-us record & stage concurrently on independent cursors.
        let k_cursor0 = publication.cursor_for("kalshi");
        let p_cursor0 = publication.cursor_for("polymarket-us");
        let k_seq = publication
            .record(&writer, make_scoped("kalshi", &["kalshi"], "kalshi", "k-1", k_cursor0), &[])
            .expect("record kalshi");
        // polymarket-us uses its OWN untouched cursor (next_ordinal == 1) even after kalshi advanced!
        let p_seq = publication
            .record(&writer, make_scoped("polymarket-us", &["polymarket-us"], "polymarket-us", "p-1", p_cursor0), &[])
            .expect("record pmus");
        let k_cursor1 = publication.cursor_for("kalshi");
        let p_cursor1 = publication.cursor_for("polymarket-us");
        assert_eq!(k_cursor1.next_ordinal, 2);
        assert_eq!(p_cursor1.next_ordinal, 2);
        assert_ne!(
            k_cursor1.policy().expect("kalshi policy").scope,
            p_cursor1.policy().expect("pmus policy").scope,
            "independent scopes must carry distinct cryptographic scope digests"
        );
        // BOTH staged decisions survive concurrently in `grants.staged` for parallel `prepare_grant`.
        // And `latest_issuance()` reports the highest committed seq across scopes even while scope "" has none.
        assert!(publication.cursor_for("").prior.is_none());
        let latest = publication.latest_issuance().expect("latest across scopes");
        assert_eq!(latest.seq, p_seq.0);
        {
            let mut guard = publication.grants.lock().expect("grants");
            let (k_bindings, _) = guard.preparation(k_seq.0).expect("kalshi staged preserved");
            assert!(guard.preparation(p_seq.0).is_ok(), "pmus staged preserved");
            // Disjoint PMUS reservation intent at seq 500 must NOT fence Kalshi activating at through 450.
            guard.note_intent("polymarket-us", Seq(500));
            let k_ready = GrantReady {
                binding: k_bindings.policy().expect("kalshi binding").clone(),
                seq: k_seq.0,
                through: 450,
                orders: 1,
                ready: vec!["k-1".into()],
                failed: BTreeMap::new(),
            };
            assert_eq!(guard.verify_switch(&k_bindings, &k_ready), Ok(()));
            // Same-origin Kalshi reservation intent at seq 500 MUST fence Kalshi with reservation_after_proof.
            guard.note_intent("kalshi", Seq(500));
            assert_eq!(
                guard.verify_switch(&k_bindings, &k_ready),
                Err("reservation_after_proof")
            );
        }

        // Adversarial: a kalshi-scoped cursor cannot smuggle a polymarket-us order or wrong scope_origins.
        let forged_pin = make_scoped("kalshi", &["kalshi"], "polymarket-us", "forged-1", k_cursor1.clone());
        assert_eq!(
            publication.record(&writer, forged_pin, &[]),
            Err("scoped_decision_foreign_origin".into())
        );
        let forged_origins = make_scoped("kalshi", &["polymarket-us"], "polymarket-us", "forged-2", k_cursor1);
        assert_eq!(
            publication.record(&writer, forged_origins, &[]),
            Err("scoped_decision_origin_mismatch".into())
        );

        writer.close("done").expect("close");
        std::fs::remove_dir_all(dir).expect("cleanup");
    }
}
