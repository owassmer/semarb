//! Price one stream publication over its entire normalized guard interval.
//! The pre-armed model uses the fixing alone. It never inherits a spot or
//! option observation that could move independently before exercise.
use super::{grid_q_cached, marginal_grid_with_atoms, push_linear_laws, Group, Joint, Law, GRID};
use crate::outcome::{
    credal::CredalSet,
    observation::{ConditionalLaw, Fixings, Refusal, Series},
};
use exact::num::Q;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use view::{Key, QuoteGuard, Stamp};

type Claim = (String, Key);

pub(in crate::outcome) fn deadline(next_ms: i64, issued: Stamp, uncertainty: u64) -> Option<u64> {
    let Ok(next) = u64::try_from(next_ms) else {
        return None;
    };
    let next = next.checked_mul(1_000_000)?;
    let latest = issued.wall_ns.checked_add(uncertainty)?;
    let remaining = next.checked_sub(latest)?.checked_sub(1)?;
    issued
        .monotonic_ns
        .checked_add(remaining)
        .filter(|&t| t > issued.monotonic_ns)
}

#[derive(Default)]
struct Exposure<'a> {
    affected: BTreeSet<Claim>,
    groups: Vec<&'a Group>,
    guards: Vec<&'a QuoteGuard>,
    next: Option<i64>,
}

pub(in crate::outcome) struct Template {
    pub next: i64,
    pub claims: Vec<Claim>,
    guards: Vec<QuoteGuard>,
    pub credal: CredalSet,
}

impl Template {
    pub fn issue(&self, valid_until_ns: u64) -> ConditionalLaw {
        ConditionalLaw {
            claims: self.claims.clone(),
            guards: self.guards.clone(),
            valid_until_ns,
            credal: self.credal.clone(),
        }
    }
}

impl Joint {
    #[cfg(test)]
    pub(in crate::outcome) fn conditional(
        &self,
        fixings: &Fixings,
        issued: Stamp,
        uncertainty: Option<u64>,
        mut refuse: impl FnMut(&str),
    ) -> Vec<ConditionalLaw> {
        let mut live = Vec::new();
        for template in self.templates(fixings, &mut refuse) {
            if let Some(end) = uncertainty.and_then(|bound| deadline(template.next, issued, bound))
            {
                live.push(template.issue(end));
            }
        }
        live
    }

    pub(in crate::outcome) fn templates(
        &self,
        fixings: &Fixings,
        mut refuse: impl FnMut(&str),
    ) -> Vec<Template> {
        let mut streams = BTreeMap::<&Series, Exposure>::new();
        for ((series, ..), group) in &self.0 {
            let law = &group.calibrated.law;
            if law.n_observed == law.n_window {
                continue;
            }
            let stream = streams.entry(series).or_default();
            let mut guarded = false;
            for claim in group.readings.iter().flat_map(|r| &r.claims) {
                stream.affected.insert(claim.clone());
                if let Some(regions) = fixings.get(claim) {
                    for region in regions {
                        guarded = true;
                        if stream.next.is_none_or(|next| region.next_sample_ms < next) {
                            stream.next = Some(region.next_sample_ms);
                        }
                        if !region.contains(&region.reference)
                            && !stream.guards.contains(&&region.guard)
                        {
                            stream.guards.push(&region.guard);
                        }
                    }
                }
            }
            if guarded {
                stream.groups.push(group);
            }
        }
        let mut result = Vec::new();
        let mut q_cache = HashMap::<u64, Q>::new();
        for stream in streams.into_values() {
            let Some(next) = stream.next else { continue };
            let claims: Vec<Claim> = stream.affected.into_iter().collect();
            for guard in &stream.guards {
                let low = guard.low.as_ref();
                let high = guard.high.as_ref();
                let mut laws = Vec::new();
                for group in &stream.groups {
                    if let Err(why) = group.reprice(low, high, &mut laws, &mut q_cache) {
                        refuse(why);
                    }
                }
                if !laws.is_empty() {
                    result.push(Template {
                        next,
                        claims: claims.clone(),
                        guards: vec![(**guard).clone()],
                        credal: CredalSet { laws },
                    });
                }
            }
        }
        result
    }
}

impl Group {
    fn reprice(
        &self,
        low: Option<&Q>,
        high: Option<&Q>,
        laws: &mut Vec<Law>,
        q_cache: &mut HashMap<u64, Q>,
    ) -> Result<(), Refusal> {
        let forecast = self.calibrated.triggered(low, high)?;
        let mut priced = Vec::new();
        for reading in &self.readings {
            if let Some(linear) = &reading.regions.linear {
                push_linear_laws(
                    linear,
                    &reading.claims,
                    &forecast,
                    reading.error,
                    &mut priced,
                    q_cache,
                )?;
                continue;
            }
            for (targets, lower, upper) in marginal_grid_with_atoms(
                &reading.regions,
                reading.single_atoms(),
                &forecast,
                reading.error,
            )? {
                if lower == 0 && upper == GRID {
                    continue;
                }
                let lo = grid_q_cached(lower, q_cache);
                let hi = grid_q_cached(upper, q_cache);
                for at in targets {
                    priced.push(Law::World {
                        at: std::sync::Arc::clone(at),
                        lower: lo.clone(),
                        upper: hi.clone(),
                    });
                }
            }
        }
        if self.readings.len() > 1 {
            self.push_forward(&forecast, &mut priced, q_cache)?;
        }
        laws.extend(priced);
        Ok(())
    }
}
