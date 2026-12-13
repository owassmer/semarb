//! Public evidence for a whole intervention, not an assertion that a
//! counterfactual order executed. These terms are cited premises of the
//! registered risk model. Their presence is not proof of a numerical tail.
use super::*;
use exact::name::{Agreement, Scoped, Source};
use intake::forecast::{close, SourceVersion};

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Corroboration {
    /// Elapsed from issuance. Both the exchange timestamp interval and
    /// our receipt must be after arrival and within this public experiment.
    pub(super) matched_by_ns: u64,
    pub(super) allow_unsigned: bool,
    /// Per-origin applicability. A new venue never borrows another one's
    /// execution or keeper premise. Values are frozen by the plan digest.
    pub(super) terms: BTreeMap<String, Premises>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Premises {
    pub(super) execution: SourceVersion,
    pub(super) release: SourceVersion,
    /// Time allowed after the scheduled close for the whole settlement,
    /// review and keeper posting chain, not just clearing-member credit.
    pub(super) release_lag_ns: u64,
}

impl Corroboration {
    pub(super) fn check(&self, t: &Transfer, horizon: u64) -> Result<(), String> {
        if self.matched_by_ns <= t.arrival_ns
            || self.matched_by_ns >= horizon
            || self.terms.is_empty()
            || self.allow_unsigned && t.receipt_clock.is_none()
        {
            return Err("invalid public corroboration window".into());
        }
        for (name, p) in &self.terms {
            if name.is_empty() || p.release_lag_ns == 0 || p.release_lag_ns >= horizon {
                return Err("missing release allowance".into());
            }
            for source in [&p.execution, &p.release] {
                if source.registry.is_empty() || source.code.is_empty() || source.sha256 == [0; 32]
                {
                    return Err("unbound transfer premise".into());
                }
            }
        }
        Ok(())
    }

    pub(super) fn verify(
        &self,
        view: &view::View,
        legs: &[Leg],
        wall: u64,
        horizon: u64,
    ) -> Result<(), String> {
        let deadline = wall.checked_add(horizon).ok_or("recovery clock overflow")?;
        for leg in legs {
            let terms = self
                .terms
                .get(&leg.origin)
                .ok_or("no transfer premises for this origin")?;
            for (role, p) in [
                ("execution", &terms.execution),
                ("customer release", &terms.release),
            ] {
                let source = Source::of(Scoped::of(&p.registry, &p.code));
                let active = view
                    .source_lineage(&source)
                    .filter(|l| !l.has_conflict() && l.unavailable.is_none())
                    .and_then(|l| l.active());
                if p.seq >= view.cut_u64()
                    || active.is_none_or(|r| {
                        r.observed_cut != p.seq
                            || r.version.digest.bytes() != p.sha256
                            || !r.has_body()
                    })
                {
                    return Err(format!("unverified {role} premise for {}", leg.origin));
                }
            }
            let id = Agreement::of(Scoped::of(&leg.listing.0, &leg.listing.1));
            let listing = view.listing(&id).ok_or("missing execution listing")?;
            let due = if crate::economic::shadow::delivery(view, &listing)?.is_some() {
                wall.checked_add(self.matched_by_ns)
                    .ok_or("delivery clock overflow")?
            } else {
                close(view, &id)?
            };
            if due <= wall
                || due
                    .checked_add(terms.release_lag_ns)
                    .is_none_or(|t| t > deadline)
            {
                return Err("public release chain outside intervention horizon".into());
            }
        }
        Ok(())
    }
}

impl Transfer {
    pub(super) fn observation_ns(&self) -> u64 {
        match &self.corroboration {
            Some(c) => c.matched_by_ns,
            None => self.arrival_ns,
        }
    }
    /// Same policy slot is necessary, not sufficient. Do not reuse evidence
    /// from another instrument, governing basis, price, direction or quantity.
    pub(super) fn trial_id(
        &self,
        base: [u8; 32],
        orders: &[super::super::Order],
        m: &Manifest,
    ) -> Result<[u8; 32], String> {
        if self.corroboration.is_none() {
            return Ok(base);
        }
        let keys = orders
            .iter()
            .map(|o| {
                let claim = o.listing(&m.domain)?;
                Ok((
                    view::scoped_key(claim.id()),
                    &o.origin,
                    o.buy,
                    &o.limit,
                    &o.quantity,
                    &o.condition,
                    o.reduce_only,
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(sha256_bytes(
            &serde_json::to_vec(&("corroborated execution v1", base, keys, &m.domain))
                .map_err(|e| e.to_string())?,
        ))
    }
}
