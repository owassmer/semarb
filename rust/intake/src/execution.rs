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

/// Custody has bound these complete alternatives to the durable decision
/// at `seq`, using the exclusive custody prefix `through`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GrantReady {
    pub seq: u64,
    pub through: u64,
    pub orders: u64,
    pub ready: Vec<String>,
    pub failed: std::collections::BTreeMap<String, String>,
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
