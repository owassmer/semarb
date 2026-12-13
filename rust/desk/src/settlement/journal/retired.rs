//! Original-release replay receipts for retired aggregate scores. The issuer
//! that observed the cut verified the roster and distribution. Future decoders
//! can expose additional contracts at that cut without rewriting the score.
use super::{Desk, IssuedLaw, JointDomain, JointLaw, Mag, Prefix, Seq};
use serde::Deserialize;
use std::sync::LazyLock;
use tape::blob::digest_hex;

#[derive(Deserialize)]
struct Replay {
    release: String,
    manifest: String,
    prefix: String,
    receipt: Receipt,
}

#[derive(Deserialize)]
struct Receipt {
    tape: String,
    plan: String,
    last_issue: u64,
    last_before_ns: u64,
    cut: u64,
    reconciled: bool,
    missed: bool,
    recovered_issue: Option<u64>,
}

static REPLAYS: LazyLock<Vec<Replay>> = LazyLock::new(|| {
    serde_json::from_slice(include_bytes!(
        "../../../../../rows/evidence/retired_scores.json"
    ))
    .expect("invalid original-release replay receipts")
});

pub(super) fn contains_tape(tape: &[u8; 32]) -> bool {
    let tape = digest_hex(tape);
    REPLAYS.iter().any(|r| r.receipt.tape == tape)
}

impl Replay {
    fn verify(
        &self,
        prefix: &str,
        manifest: &str,
        plan: &str,
        deadline: u64,
    ) -> Result<(), String> {
        let r = &self.receipt;
        if self.prefix != prefix
            || self.manifest != manifest
            || r.plan != plan
            || r.last_before_ns != deadline
            || !r.reconciled
            || !r.missed
            || r.recovered_issue.is_some()
            || r.cut <= r.last_issue
        {
            return Err(format!(
                "aggregate score differs from release {}",
                self.release
            ));
        }
        Ok(())
    }
}

pub(super) fn score(
    issue: &IssuedLaw,
    prefix: Option<Prefix>,
    replay: &Desk,
) -> Result<Option<JointLaw>, String> {
    let tape = digest_hex(&issue.tape);
    let Some(pin) = REPLAYS
        .iter()
        .find(|p| p.receipt.tape == tape && p.receipt.last_issue == issue.seq)
    else {
        return Ok(None);
    };
    let m = &issue.manifest;
    let obs = m
        .observation
        .as_ref()
        .ok_or("missing original observation")?;
    pin.verify(
        &prefix.ok_or("missing score prefix")?.digest(),
        &digest_hex(&issue.manifest_sha256),
        &digest_hex(&obs.plan_sha256),
        obs.before_ns,
    )?;
    if obs
        .menu
        .as_ref()
        .and_then(|menu| menu.residual_grade)
        .is_none()
        || m.market.is_some()
        || m.reading.is_some()
    {
        return Err("original replay must be an aggregate score".into());
    }
    let bytes = replay
        .blob_store()
        .get_verified(&obs.plan_sha256)
        .map_err(|e| e.to_string())?;
    let model = replay.latent().ok_or("missing archived model")?;
    if model.digest() != &m.weights_sha256
        || u64::try_from(bytes.len()).map_err(|_| "program length")? != obs.plan_bytes
        || replay.view().cut_u64() != m.cut
    {
        return Err("different original model, plan or evidence cut".into());
    }
    let probabilities = m.validate(Seq(issue.seq), issue.wall_ns)?;
    let domain = JointDomain {
        claims: m.domain.claims().collect(),
        outcomes: m.domain.payouts()?,
    };
    let term_records = domain
        .claims
        .iter()
        .filter_map(|id| replay.view().listing(id))
        .flat_map(|l| l.records)
        .collect();
    Ok(Some(JointLaw {
        evidence: latent::JointEvidence::default(),
        domain,
        probabilities,
        cut: Mag::from_u64(m.cut),
        weights: m.weights_sha256,
        fitted_through: model.fitted_through().cloned(),
        term_records,
        conditioning: None,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn original_replay_binds_every_event_through_the_score() {
        assert!(!REPLAYS.is_empty());
        let mut keys = std::collections::BTreeSet::new();
        for pin in REPLAYS.iter() {
            let r = &pin.receipt;
            assert!(keys.insert((&r.tape, r.last_issue)));
            for sha in [&pin.release, &pin.prefix, &pin.manifest, &r.tape, &r.plan] {
                assert!(sha.len() == 64 && sha.bytes().all(|c| c.is_ascii_hexdigit()));
            }
            pin.verify(&pin.prefix, &pin.manifest, &r.plan, r.last_before_ns)
                .unwrap();
            assert!(pin
                .verify(
                    &digest_hex(&[0; 32]),
                    &pin.manifest,
                    &r.plan,
                    r.last_before_ns
                )
                .is_err());
            assert!(pin
                .verify(&pin.prefix, &r.plan, &pin.manifest, r.last_before_ns)
                .is_err());
            assert!(pin
                .verify(&pin.prefix, &pin.manifest, &r.plan, r.last_before_ns + 1)
                .is_err());
        }
    }
}
