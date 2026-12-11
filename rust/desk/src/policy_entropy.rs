//! Recorded independent entropy for one complete policy alternative.
//!
//! The kernel alone converts bytes into a rational draw. This shell collects bytes, binds
//! them to the source cut and certified distribution, and retains the complete consumed
//! prefix for replay. Reconstructing a receipt does not confer execution authority.

use exact::num::Q;
use exact::policy_certificate::PolicyModel;
use exact::policy_binding::{choice_row, ChoiceDomain};
use exact::policy_entropy::{choice_from_entropy, DrawProgress, EntropyChoice};
use proposer::qmath::{q_to_ratio_string, verdict_to_result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use tape::sha256::Sha256;
use tape::decision_custody::{DecisionCustody, ENTROPY_CHUNK_BYTES};
use tape::record::Seq;
use tape::submission::Submitter;
use std::path::Path;

pub(crate) use crate::persistence::CommittedPolicyPlan;

fn policy_rows(model: &PolicyModel) -> ChoiceDomain {
    ChoiceDomain { states: model.states.len(),
        actions: model.actions.iter().map(|action| action.from_state).collect() }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PolicyEntropyContext {
    schema: u16,
    cut: u64,
    policy_sha256: [u8; 32],
    distribution_sha256: [u8; 32],
    state: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PolicyEntropyReceipt {
    context: PolicyEntropyContext,
    bytes: Vec<u8>,
}

fn digest(value: &Value) -> Result<[u8; 32], String> {
    let bytes = serde_json::to_vec(value).map_err(|error| error.to_string())?;
    let mut hash = Sha256::new();
    hash.update(&bytes);
    Ok(hash.finalize())
}

impl PolicyEntropyContext {
    pub(crate) fn digest(&self) -> Result<[u8; 32], String> {
        digest(&json!({"kind":"semarb-durable-policy-entropy-v1", "context":self}))
    }
    /// `policy_identity` is rebuilt by the source compiler and includes the complete model,
    /// native plans and their source ancestry, excluding this draw and receipt.
    pub(crate) fn new(
        cut: u64,
        policy_identity: &Value,
        probabilities: &[Q],
        state: usize,
    ) -> Result<Self, String> {
        Ok(Self {
            schema: 1,
            cut,
            policy_sha256: digest(&json!({
                "kind":"semarb-policy-source-v1", "policy":policy_identity
            }))?,
            distribution_sha256: digest(&json!({
                "kind":"semarb-policy-distribution-v1",
                "masses":probabilities.iter().map(q_to_ratio_string).collect::<Vec<_>>()
            }))?,
            state,
        })
    }
}

impl PolicyEntropyReceipt {
    pub fn to_json(&self) -> Value {
        // Every field has an infallible JSON representation: bytes, fixed digests and integers.
        json!(self)
    }

    /// The source chooser must use the prefix that custody retained before exposing it.
    /// A deterministic row has an empty prefix; its full decision is still committed.
    pub(crate) fn verify_journal(&self, tape_dir: &Path) -> Result<(), String> {
        let custody = DecisionCustody::open(tape_dir)?;
        let context = self.context.digest()?;
        let original = custody.entropy(Seq(self.context.cut), &context)?;
        if original.get(..self.bytes.len()) != Some(self.bytes.as_slice()) {
            return Err("policy entropy differs from its original durable byte stream".to_owned());
        }
        Ok(())
    }

    /// The caller supplies a freshly reconstructed context and certified action masses.
    /// A retained receipt is evidence to check, never a replacement policy or distribution.
    pub(crate) fn verify(
        &self,
        model: &PolicyModel,
        probabilities: &[Q],
        expected: &PolicyEntropyContext,
    ) -> Result<EntropyChoice, String> {
        self.verify_domain(&policy_rows(model), probabilities, expected)
    }

    pub(crate) fn verify_row(&self, probabilities: &[Q], expected: &PolicyEntropyContext)
        -> Result<EntropyChoice, String> {
        self.verify_domain(&choice_row(probabilities.len()), probabilities, expected)
    }

    fn verify_domain(&self, model: &ChoiceDomain, probabilities: &[Q],
        expected: &PolicyEntropyContext) -> Result<EntropyChoice, String> {
        if &self.context != expected {
            return Err("policy entropy receipt belongs to a different source cut, model, state or distribution".to_owned());
        }
        match verdict_to_result(choice_from_entropy(
            model,
            probabilities,
            expected.state,
            &self.bytes,
        ))
        .map_err(|error| error.to_string())?
        {
            DrawProgress::Complete { value } if value.consumed == self.bytes.len() => Ok(value),
            DrawProgress::Complete { .. } => Err(
                "policy entropy receipt contains bytes after the first accepted draw".to_owned(),
            ),
            DrawProgress::More { .. } => {
                Err("policy entropy receipt ends before an accepted draw".to_owned())
            }
        }
    }
}

/// Only this byte acquisition belongs outside `exact`; no financial arithmetic lives here.
/// `fill` must supply independent uniform bytes. Its failure returns before any plan is chosen.
pub(crate) fn sample_with<F>(
    model: &ChoiceDomain,
    probabilities: &[Q],
    context: PolicyEntropyContext,
    mut fill: F,
) -> Result<(PolicyEntropyReceipt, EntropyChoice), String>
where
    F: FnMut(&mut [u8]) -> Result<(), String>,
{
    let mut bytes = Vec::new();
    loop {
        match verdict_to_result(choice_from_entropy(
            model,
            probabilities,
            context.state,
            &bytes,
        ))
        .map_err(|error| error.to_string())?
        {
            DrawProgress::Complete { value } => {
                if value.consumed != bytes.len() {
                    return Err("policy entropy producer supplied an unconsumed suffix".to_owned());
                }
                return Ok((PolicyEntropyReceipt { context, bytes }, value));
            }
            DrawProgress::More { bytes: additional } => {
                let previous = bytes.len();
                let next = previous
                    .checked_add(additional)
                    .ok_or("policy entropy receipt exceeds addressable memory")?;
                bytes.resize(next, 0);
                fill(&mut bytes[previous..])?;
            }
        }
    }
}

pub(crate) fn sample(
    model: &PolicyModel,
    probabilities: &[Q],
    context: PolicyEntropyContext,
    tape_dir: &Path,
) -> Result<(PolicyEntropyReceipt, EntropyChoice), String> {
    sample_domain(&policy_rows(model), probabilities, context, tape_dir)
}

/// Sample the current complete alternatives without constructing a financial state model.
pub(crate) fn sample_row(probabilities: &[Q], context: PolicyEntropyContext, tape_dir: &Path)
    -> Result<(PolicyEntropyReceipt, EntropyChoice), String> {
    sample_domain(&choice_row(probabilities.len()), probabilities, context, tape_dir)
}

fn sample_domain(model: &ChoiceDomain, probabilities: &[Q], context: PolicyEntropyContext,
    tape_dir: &Path) -> Result<(PolicyEntropyReceipt, EntropyChoice), String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Reply {
        kind: String,
        cut: u64,
        context_sha256: [u8; 32],
        offset: usize,
        bytes: Vec<u8>,
    }
    let context_sha256 = context.digest()?;
    let cut = context.cut;
    let mut offset = 0usize;
    let result = sample_with(model, probabilities, context, |bytes| {
        for chunk in bytes.chunks_mut(ENTROPY_CHUNK_BYTES) {
            let request = serde_json::to_vec(&json!({
                "kind":"decision_entropy", "cut":cut, "context_sha256":context_sha256,
                "offset":offset, "bytes":chunk.len()
            })).map_err(|error| error.to_string())?;
            let reply = Submitter::decisions(tape_dir).send(&request)
                .map_err(|error| format!("durable policy entropy: {error}"))?;
            let reply: Reply = serde_json::from_str(&reply).map_err(|error| format!("entropy receipt: {error}"))?;
            if reply.kind != "decision_entropy" || reply.cut != cut ||
                reply.context_sha256 != context_sha256 || reply.offset != offset || reply.bytes.len() != chunk.len() {
                return Err("durable entropy receipt does not match its source context and requested byte range".to_owned());
            }
            chunk.copy_from_slice(&reply.bytes);
            offset = offset.checked_add(chunk.len()).ok_or("entropy offset exceeds address space")?;
        }
        Ok(())
    })?;
    result.0.verify_journal(tape_dir)?;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::num::{PosMag, Sign};

    fn q(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(
            Sign::Pos,
            n,
            PosMag::from_u64(d).expect("positive denominator"),
        )
    }

    fn model() -> ChoiceDomain {
        choice_row(2)
    }

    #[test]
    fn receipt_retains_rejected_prefix_and_replays_the_same_single_plan() {
        let model = model();
        let masses = [q(1, 3), q(2, 3)];
        let identity = json!({"source_digest":"hypothetical", "native_plans":[3,7]});
        let context = PolicyEntropyContext::new(41, &identity, &masses, 0).unwrap();
        let source = [255, 1];
        let mut count = 0;
        let (receipt, choice) = sample_with(&model, &masses, context.clone(), |bytes| {
            assert_eq!(bytes.len(), 1);
            bytes[0] = source[count];
            count += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(count, 2);
        assert_eq!(receipt.bytes, source);
        assert_eq!(choice.action, 1);
        assert_eq!(choice.attempts, 2);
        assert!(choice.choice.draw == q(1, 3));
        let decoded: PolicyEntropyReceipt = serde_json::from_value(receipt.to_json()).unwrap();
        assert!(decoded.verify_row(&masses, &context).unwrap() == choice);

        let mut incomplete = receipt.clone();
        incomplete.bytes.pop();
        assert!(incomplete.verify_row(&masses, &context).is_err());
        let mut extra = receipt.clone();
        extra.bytes.push(0);
        assert!(extra.verify_row(&masses, &context).is_err());

        for changed in [
            PolicyEntropyContext::new(42, &identity, &masses, 0).unwrap(),
            PolicyEntropyContext::new(41, &json!({"native_plans":[7,3]}), &masses, 0).unwrap(),
            PolicyEntropyContext::new(41, &identity, &[q(2, 3), q(1, 3)], 0).unwrap(),
            PolicyEntropyContext::new(41, &identity, &masses, 1).unwrap(),
        ] {
            assert!(receipt.verify_row(&masses, &changed).is_err());
        }
    }

    #[test]
    fn source_failure_produces_no_choice_and_deterministic_row_needs_no_entropy() {
        let model = model();
        let masses = [q(1, 3), q(2, 3)];
        let context = PolicyEntropyContext::new(1, &json!({}), &masses, 0).unwrap();
        assert!(sample_with(&model, &masses, context, |_| Err(
            "source unavailable".into()
        ))
        .is_err());
        let masses = [Q::zero(), Q::one()];
        let context = PolicyEntropyContext::new(1, &json!({}), &masses, 0).unwrap();
        let (receipt, choice) = sample_with(&model, &masses, context, |_| {
            panic!("a deterministic row must not request entropy")
        })
        .unwrap();
        assert!(receipt.bytes.is_empty());
        assert_eq!(choice.action, 1);
    }
}
