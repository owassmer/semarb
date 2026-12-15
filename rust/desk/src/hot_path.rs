//! Decision-side publication and compiled evaluation. No custody or execution authority lives
//! here: capture checks the recorded grants again, reserves and journals before writing.
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use view::{encoding::Encoded, DecisionRef, OrderRequest};

/// Immutable order commitment recorded on the economic decision. The runtime deadline may be
/// shorter than the evidence expiry; neither changes the price, size, guards, account or route.
#[derive(Clone, PartialEq, Eq)]
pub struct Authorization {
    decision: DecisionRef,
    client_order_id: String,
    request_sha256: [u8; 32],
    pin: Option<(String, view::Key)>,
    expires_monotonic_ns: u64,
}

impl Authorization {
    /// Called by the strategic publisher, never by a reaction. Expiry is derived from the
    /// observations used by the decision, not from when the optimizer finished.
    pub fn new(request: &OrderRequest, expires_monotonic_ns: u64) -> Result<Self, &'static str> {
        let decision = request.decision.clone().ok_or("order has no decision")?;
        if request.client_order_id.is_empty()
            || request.origin.is_empty()
            || expires_monotonic_ns == 0
        {
            return Err("incomplete order grant");
        }
        let mut canonical = request.clone();
        canonical.deadline_monotonic_ns = 0;
        let mut bytes = Vec::new();
        canonical.encode(&mut bytes);
        Ok(Self {
            decision,
            pin: request.pin_target(),
            client_order_id: canonical.client_order_id,
            request_sha256: Sha256::digest(bytes).into(),
            expires_monotonic_ns,
        })
    }

    pub fn json(&self) -> Value {
        json!({
            "menu": self.decision.menu,
            "alternative": self.decision.alternative,
            "chain": self.decision.chain,
            "cut": self.decision.cut,
            "client_order_id": self.client_order_id,
            "request_sha256": self.request_sha256,
            "pin": self.pin,
            "expires_monotonic_ns": self.expires_monotonic_ns,
        })
    }
}

pub mod market;
mod reactor;
pub use reactor::{Change, Condition, Reactor, Region, State, Trigger};

#[cfg(test)]
mod tests;
