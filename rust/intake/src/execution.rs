//! Private binding between an economic receipt and its ordered native writes.
//! No capability follows from a digest alone: the compiler verifies the economic
//! solution and the custodian independently admits each native wire on current facts.
use serde::{Deserialize, Serialize};
use tape::blob::sha256_bytes;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DecisionKey {
    pub tape: [u8; 32],
    pub seq: u64,
    pub cut: u64,
    pub sha256: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Link {
    pub schema: u32,
    pub decision: DecisionKey,
    pub basket: [u8; 32],
    pub prefix: String,
    pub leg: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Leg {
    pub id: String,
    pub origin: String,
    pub account: String,
    /// SHA256 of the canonical submission before adding the decision citation
    /// and the physical evidence pin (which would be self-referential).
    pub wire_sha256: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub schema: u32,
    pub prefix: String,
    pub deadline_monotonic_ns: u64,
    pub legs: Vec<Leg>,
}

impl Manifest {
    pub fn validate(&self) -> Result<(), String> {
        if self.schema != 1
            || self.prefix.is_empty()
            || self.deadline_monotonic_ns == 0
            || self.legs.is_empty()
            || self
                .legs
                .iter()
                .any(|l| l.id.is_empty() || l.origin.is_empty() || l.account.is_empty())
        {
            return Err("invalid execution manifest".into());
        }
        Ok(())
    }

    /// The deadline and client ID are inside each wire. The solution hash
    /// commits the whole economic payload, including this manifest.
    pub fn basket_id(&self, key: &DecisionKey) -> Result<[u8; 32], String> {
        self.validate()?;
        let roster: Vec<_> = self
            .legs
            .iter()
            .map(|l| (&l.origin, &l.account, &l.id, l.wire_sha256))
            .collect();
        Ok(sha256_bytes(
            &serde_json::to_vec(&("economic-basket-v1", key, &self.prefix, roster))
                .map_err(|e| e.to_string())?,
        ))
    }
}

/// The decision an order intent cites, as the intent's payload states it: the fields of
/// [`view::DecisionRef`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cited {
    pub tape: [u8; 32],
    pub seq: u64,
    pub cut: u64,
    pub sha256: [u8; 32],
    pub leg: u64,
}

/// The order request a decider puts on capture's submission socket, in `view::encoding`'s
/// bytes, and the act it asks for.
pub use view::{Act, OrderRequest};

pub const VERIFIER_CHANNEL: &str = "order/verifier";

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
            origin: "capture".into(),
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
        if origin != "capture"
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn order_identity_binds_solution_roster_and_position() {
        let key = DecisionKey {
            tape: [1; 32],
            seq: 42,
            cut: 41,
            sha256: [2; 32],
        };
        let mut m = Manifest {
            schema: 1,
            prefix: "batch".into(),
            deadline_monotonic_ns: 200,
            legs: ["a", "b"]
                .map(|id| Leg {
                    id: id.into(),
                    origin: "source".into(),
                    account: "acct".into(),
                    wire_sha256: sha256_bytes(id.as_bytes()),
                })
                .into(),
        };
        let digest = m.basket_id(&key).expect("basket");
        let mut changed = key.clone();
        changed.sha256[0] ^= 1;
        assert_ne!(m.basket_id(&changed).expect("changed decision"), digest);
        changed = key.clone();
        changed.tape[0] ^= 1;
        assert_ne!(m.basket_id(&changed).expect("other tape"), digest);
        m.legs.swap(0, 1);
        assert_ne!(m.basket_id(&key).expect("reordered"), digest);
        m.legs.swap(0, 1);
        m.legs[1].wire_sha256[1] ^= 1;
        assert_ne!(m.basket_id(&key).expect("different wire"), digest);
        m.legs[1].account.clear();
        assert!(m.basket_id(&key).is_err());
    }
}
