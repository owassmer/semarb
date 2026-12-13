//! Public policy identity. This is NOT the economic decision, wire identity,
//! assignment probability, or evidence that a proposed basket actually ran.
//! The economic recorder must persist the citation *at* decision, verify its
//! own admissibility/freshness and bind the complete ordered program. Do not
//! search the menu retrospectively for a tag matching a successful execution.
use super::{
    observation::protocol,
    response::{Leg, Responses},
};
use exact::{num::Q, schema::Side};
use proposer::q_to_ratio_string as ratio;
use serde::{Deserialize, Serialize};
use tape::blob::sha256_bytes;

mod sources;
pub(crate) use sources::Issuances;

pub type Digest = [u8; 32];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Citation {
    pub issue_seq: u64,
    pub issue_sha256: Digest,
    pub tag: String,
}

/// Only these coordinates may cross the boundary from an economic instruction.
/// In particular NEVER hash a serialized private order and call it an arm ID.
#[derive(Clone, PartialEq, Eq)]
pub struct Instruction {
    pub origin: String,
    pub listing: view::Key,
    pub buy: bool,
    pub limit: Q,
    pub quantity: Q,
    pub condition: String,
    pub reduce_only: bool,
    pub book_seq: Option<u64>,
}
impl From<&Leg> for Instruction {
    fn from(leg: &Leg) -> Self {
        Self {
            origin: leg.origin.clone(),
            listing: leg.listing.clone(),
            buy: leg.side == Side::Buy,
            limit: leg.limit.clone(),
            quantity: leg.quantity.clone(),
            condition: leg.condition.clone(),
            reduce_only: leg.reduce_only,
            book_seq: leg.book_seq,
        }
    }
}

#[derive(Clone)]
pub struct PublicArm {
    tape: Digest,
    decision_seq: u64,
    id: Digest,
    realization: Digest,
    tag: String,
    instructions: Vec<Instruction>,
}
fn hash(value: &impl Serialize) -> Result<Digest, String> {
    let encoded = serde_json::to_vec(value).map_err(|e| e.to_string())?;
    Ok(sha256_bytes(&encoded))
}
impl PublicArm {
    /// When the decision consumes the entire prefix preceding its own receipt.
    pub fn bind(
        response: &Responses<'_>,
        citation: &Citation,
        decision_seq: u64,
        tape: Digest,
    ) -> Result<Self, String> {
        Self::bind_at(response, citation, decision_seq, decision_seq, tape)
    }
    /// The deciding evidence, not eventual persistence, must follow issuance.
    pub fn bind_at(
        response: &Responses<'_>,
        citation: &Citation,
        decision_cut: u64,
        decision_seq: u64,
        tape: Digest,
    ) -> Result<Self, String> {
        let assessment = response.assessment();
        let issue = assessment.issue();
        let m = &issue.manifest;
        if tape != issue.tape
            || issue.seq != citation.issue_seq
            || issue.manifest_sha256 != citation.issue_sha256
            || issue.seq >= decision_cut
            || decision_cut > decision_seq
            || m.cut > issue.seq
            || assessment.view().cut_u64() != m.cut
        {
            return Err("arm requires its own earlier public forecast on this tape".into());
        }
        let obs = m.observation.as_ref().ok_or("no observation protocol")?;
        let family = m.calibration.as_ref().ok_or("no registered family")?;
        if family.protocol != protocol(&obs.plan_sha256, &obs.role)
            || issue.wall_ns >= obs.before_ns
            || issue.wall_ns >= m.close_wall_ns
        {
            return Err("inconsistent or expired public issuance".into());
        }
        let mut selected = response.actions().iter().filter(|a| a.tag == citation.tag);
        let basket = selected.next().ok_or("unknown registered arm")?;
        if selected.next().is_some() || citation.tag.is_empty() {
            return Err("ambiguous arm".into());
        }
        // The immutable plan includes the ordered intervention specification,
        // act conditions, contingent activations, ordered paths and horizon.
        // A new concrete book, claim or issue does not create a new experiment.
        let id = hash(&(
            "semarb:policy-arm:v1",
            obs.plan_sha256,
            &obs.role,
            family.protocol,
            &basket.tag,
        ))?;
        let instructions = basket
            .legs
            .iter()
            .map(Instruction::from)
            .collect::<Vec<_>>();
        let rows = instructions
            .iter()
            .enumerate()
            .map(|(i, r)| {
                (
                    i,
                    &r.origin,
                    &r.listing,
                    r.buy,
                    ratio(&r.limit),
                    ratio(&r.quantity),
                    &r.condition,
                    r.reduce_only,
                    r.book_seq,
                )
            })
            .collect::<Vec<_>>();
        let realization = hash(&(
            "semarb:policy-realization:v1",
            id,
            issue.tape,
            citation,
            m.cut,
            issue.wall_ns,
            obs.before_ns,
            m.close_wall_ns,
            rows,
        ))?;
        Ok(Self {
            tape,
            decision_seq,
            id,
            realization,
            tag: citation.tag.clone(),
            instructions,
        })
    }
    /// Only after independent reconstruction and comparison of the exact decision bytes.
    pub(crate) fn recorded(&self,key:&intake::execution::DecisionKey)->Result<Self,String>{
        if !self.at(key.tape,key.cut) || key.seq<key.cut{return Err("foreign arm receipt".into());}
        let mut arm=self.clone();arm.decision_seq=key.seq;Ok(arm)
    }
    pub fn at(&self, tape: Digest, decision_seq: u64) -> bool {
        self.tape == tape && self.decision_seq == decision_seq
    }
    /// Common cohort key only. Not an authorization, settlement or cash certificate.
    pub fn id(&self) -> Digest {
        self.id
    }
    /// Issue-local audit identity, not a feature.
    pub fn realization(&self) -> Digest {
        self.realization
    }
    pub fn matches(&self, legs: &[Instruction]) -> bool {
        self.instructions == legs
    }
}
