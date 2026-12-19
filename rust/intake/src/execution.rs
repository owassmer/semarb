//! What an order record carries about the decision and the capture that admitted it: the decision
//! an intent cites, and capture's verifier frame naming its protocol, binary and run.
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cited {
    pub menu: [u8; 32],
    pub alternative: u64,
    pub chain: [u8; 32],
    pub cut: u64,
}

/// A generation advances within a funded scope. Neither an evidence cut
/// nor the position of a decision in the WAL identifies this policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PolicyId {
    pub owner_epoch: u64,
    pub generation: u64,
    pub scope: [u8; 32],
    pub digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExerciseId {
    pub policy: PolicyId,
    pub branch: u64,
    pub slot: u64,
    pub occurrence: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PolicyOwner {
    pub tape: [u8; 32],
    pub epoch: u64,
    pub run: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PolicyBinding {
    pub policy: PolicyId,
    pub predecessors: Vec<PolicyId>,
    pub owner: PolicyOwner,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IssuanceReceipt {
    pub seq: u64,
    pub digest: [u8; 32],
    pub policy: Option<PolicyId>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PolicyCursor {
    pub owner: PolicyOwner,
    pub next_ordinal: u64,
    pub prior: Option<IssuanceReceipt>,
    /// Independent policy scope key (empty for legacy joint-bankroll cursors, or canonical
    /// sorted origin key such as `"polymarket-us"` / `"kalshi+polymarket-us"` for per-island
    /// asynchronous decision streams).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub scope: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Issuance {
    pub cursor: PolicyCursor,
    pub content: [u8; 32],
}

view::encoded_record!(PolicyId { owner_epoch, generation, scope, digest });
view::encoded_record!(PolicyOwner { tape, epoch, run });
view::encoded_record!(IssuanceReceipt { seq, digest, policy });
view::encoded_record!(PolicyCursor { owner, next_ordinal, prior; derived scope });

/// Canonical sorted scope key for a set of origins (e.g. `"polymarket-us"` or
/// `"kalshi+polymarket-us"`). Returns an empty string when `origins` is empty.
pub fn scope_key_from_origins<'a>(origins: impl IntoIterator<Item = &'a str>) -> String {
    let unique: std::collections::BTreeSet<&str> =
        origins.into_iter().filter(|o| !o.is_empty()).collect();
    let mut out = String::new();
    for (i, origin) in unique.into_iter().enumerate() {
        if i > 0 {
            out.push('+');
        }
        out.push_str(origin);
    }
    out
}

impl PolicyCursor {
    pub fn new(owner: PolicyOwner) -> Self {
        Self::for_scope(owner, String::new())
    }

    pub fn for_scope(owner: PolicyOwner, scope: impl Into<String>) -> Self {
        Self { owner, next_ordinal: 1, prior: None, scope: scope.into() }
    }

    pub fn policy(&self) -> Option<PolicyId> {
        self.prior.as_ref().and_then(|receipt| receipt.policy)
    }

    /// A retained interruption advances the issuance sequence within this scope but preserves
    /// the previous rights, including their original expiry and spent slots.
    pub fn commit(&mut self, seq: u64, digest: [u8; 32], retain: bool) -> Result<(), &'static str> {
        if seq <= self.owner.epoch || self.prior.as_ref().is_some_and(|r| seq <= r.seq) {
            return Err("non_monotone_issuance_receipt");
        }
        let policy = if retain {
            self.policy()
        } else {
            Some(
                PolicyBinding::successor_for_scope(
                    &self.owner,
                    &self.scope,
                    self.policy(),
                    digest,
                )?
                .policy,
            )
        };
        self.next_ordinal = self.next_ordinal.checked_add(1).ok_or("issuance_overflow")?;
        self.prior = Some(IssuanceReceipt { seq, digest, policy });
        Ok(())
    }

    /// Only the immediately preceding exact submission in the same scope can recover a lost
    /// acknowledgement. The payload digest includes its complete cursor.
    pub fn compare(&self, proposed: &Self, digest: [u8; 32]) -> Result<Option<u64>, &'static str> {
        if self == proposed {
            if self.next_ordinal == u64::MAX {
                return Err("issuance_overflow");
            }
            return Ok(None);
        }
        if let Some(last) = &self.prior {
            if self.owner == proposed.owner
                && self.scope == proposed.scope
                && proposed.next_ordinal.checked_add(1) == Some(self.next_ordinal)
                && digest == last.digest
            {
                return Ok(Some(last.seq));
            }
        }
        Err("stale_or_conflicting_issuance")
    }
}

impl PolicyBinding {
    /// Legacy joint-bankroll successor (empty scope key).
    pub fn successor(owner: &PolicyOwner, previous: Option<PolicyId>, payload: [u8; 32]) -> Result<Self, &'static str> {
        Self::successor_for_scope(owner, "", previous, payload)
    }

    /// Compute the cryptographic successor policy inside `scope_key`. Empty `scope_key` uses the
    /// legacy joint-bankroll scope digest; non-empty `scope_key` derives an independent domain-
    /// separated scope digest so disjoint venues/islands never serialize on a shared cursor.
    pub fn successor_for_scope(
        owner: &PolicyOwner,
        scope_key: &str,
        previous: Option<PolicyId>,
        payload: [u8; 32],
    ) -> Result<Self, &'static str> {
        let owner_epoch = owner.epoch;
        let mut scope = tape::sha256::Sha256::new();
        if scope_key.is_empty() {
            scope.update(b"semarb:joint-bankroll:v1");
            scope.update(&owner.tape);
        } else {
            scope.update(b"semarb:scope:v1");
            scope.update(&owner.tape);
            scope.update(scope_key.as_bytes());
        }
        let scope = scope.finalize();
        let mut hash = tape::sha256::Sha256::new();
        hash.update(b"semarb:policy:v1");
        hash.update(&owner_epoch.to_le_bytes());
        hash.update(&owner.run.to_le_bytes());
        hash.update(&scope);
        let generation = if let Some(parent) = previous {
            if parent.owner_epoch != owner_epoch || parent.scope != scope {
                return Err("foreign_policy_predecessor");
            }
            hash.update(&[1]);
            hash.update(&parent.generation.to_le_bytes());
            hash.update(&parent.digest);
            parent.generation.checked_add(1).ok_or("policy_generation_overflow")?
        } else {
            hash.update(&[0]);
            1
        };
        hash.update(&generation.to_le_bytes());
        hash.update(&payload);
        Ok(Self {
            policy: PolicyId { owner_epoch, generation, scope, digest: hash.finalize() },
            predecessors: previous.into_iter().collect(),
            owner: owner.clone(),
        })
    }

    pub fn verify(&self, payload: [u8; 32]) -> Result<(), &'static str> {
        self.verify_for_scope("", payload)
    }

    pub fn verify_for_scope(&self, scope_key: &str, payload: [u8; 32]) -> Result<(), &'static str> {
        let expected =
            Self::successor_for_scope(&self.owner, scope_key, self.predecessors.first().copied(), payload)?;
        if *self != expected {
            return Err("policy_binding_mismatch");
        }
        Ok(())
    }

    pub fn one_shot(&self, branch: u64, slot: usize) -> Result<ExerciseId, &'static str> {
        let slot = u64::try_from(slot).map_err(|_| "policy_slot_overflow")?;
        Ok(ExerciseId { policy: self.policy, branch, slot, occurrence: 0 })
    }
}

/// Custody has bound these complete alternatives to the durable decision
/// at `seq`, using the exclusive custody prefix `through`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GrantReady {
    pub binding: PolicyBinding,
    pub seq: u64,
    pub through: u64,
    pub orders: u64,
    pub ready: Vec<String>,
    pub failed: std::collections::BTreeMap<String, String>,
}

/// The order request a decider puts on capture's submission socket, in `view::encoding`'s
/// bytes, and the act it asks for.
pub use view::{Act, OrderRequest};

/// Publisher identity of both custody verifier frame kinds.
pub const VERIFIER_ORIGIN: &str = "capture";
pub const VERIFIER_CHANNEL: &str = "order/verifier";
// classified(wire_fact): capture verifier stream, kind 1 identifies the verifier, 2 activates a grant.
pub const ACTIVATION_KIND: u16 = 2;

impl GrantReady {
    pub fn activation(&self) -> Result<tape::record::Record, String> {
        Ok(tape::record::Record::Frame {
            stream_id: 0, origin: VERIFIER_ORIGIN.into(), channel: VERIFIER_CHANNEL.into(),
            account: String::new(), direction: tape::record::Direction::In, kind: ACTIVATION_KIND,
            payload: serde_json::to_vec(self).map_err(|e| e.to_string())?,
        })
    }

    pub fn decode_activation(
        record: &tape::record::Record, seq: u64, run: Option<(u64, u64)>,
    ) -> Result<Self, String> {
        let tape::record::Record::Frame {
            stream_id: 0, origin, channel, account, direction: tape::record::Direction::In,
            kind: ACTIVATION_KIND, payload,
        } = record else { return Err("invalid_activation_frame".into()) };
        if origin != VERIFIER_ORIGIN || channel != VERIFIER_CHANNEL || !account.is_empty() {
            return Err("invalid_activation_frame".into());
        }
        Self::decode_activation_body(payload, seq, run)
    }

    /// The ring has verified the frame coordinates before tagging this body.
    /// Tape and ring both verify the exclusive proof prefix and declared run.
    pub fn decode_activation_body(payload: &[u8], seq: u64, run: Option<(u64, u64)>) -> Result<Self, String> {
        let ack: Self = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
        let owner = &ack.binding.owner;
        let ids: std::collections::BTreeSet<_> = ack.ready.iter().chain(ack.failed.keys()).collect();
        if run != Some((owner.epoch, owner.run)) || ack.binding.policy.owner_epoch != owner.epoch
            || ack.seq <= owner.epoch || ack.seq >= ack.through || ack.through > seq
            || ack.ready.is_empty() || ids.len() != ack.ready.len() + ack.failed.len()
            || ids.iter().any(|id| id.is_empty()) || u64::try_from(ids.len()) != Ok(ack.orders)
        {
            return Err("invalid_activation_receipt".into());
        }
        Ok(ack)
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Verifier {
    pub protocol: String,
    pub binary_sha256: [u8; 32],
    /// Independently pinned public designs, including the transport hypothesis.
    /// No plan means no statistical execution authority.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub execution_plans: Option<Vec<[u8; 32]>>,
    pub run_id: u64,
}

impl Verifier {
    pub fn record(&self) -> Result<tape::record::Record, String> {
        Ok(tape::record::Record::Frame {
            stream_id: 0,
            origin: VERIFIER_ORIGIN.into(),
            channel: VERIFIER_CHANNEL.into(),
            account: String::new(),
            direction: tape::record::Direction::In,
            kind: 1,
            payload: serde_json::to_vec(self).map_err(|e| e.to_string())?,
        })
    }
    pub fn decode(env: &tape::record::Envelope) -> Result<Self, String> {
        let tape::record::Record::Frame {
            stream_id: 0,
            origin,
            channel,
            account,
            direction: tape::record::Direction::In,
            kind: 1,
            payload,
        } = &env.record
        else {
            return Err("invalid verifier frame".into());
        };
        let v: Self = serde_json::from_slice(payload).map_err(|e| e.to_string())?;
        if origin != VERIFIER_ORIGIN
            || channel != VERIFIER_CHANNEL
            || !account.is_empty()
            || v.protocol != crate::admission::PROTOCOL
            || v.run_id == 0
            || v.binary_sha256 == [0; 32]
            || v.execution_plans.as_ref().is_some_and(|p| {
                p.is_empty() || p.contains(&[0; 32]) || p.windows(2).any(|w| w[0] >= w[1])
            })
        {
            return Err("invalid verifier protocol or identity".into());
        }
        Ok(v)
    }
}
