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
    pub claims: std::sync::Arc<Vec<Claim>>,
    guards: std::sync::Arc<[QuoteGuard]>,
    pub credal: std::sync::Arc<CredalSet>,
}

impl Template {
    pub fn issue(&self, valid_until_ns: u64) -> ConditionalLaw {
        ConditionalLaw {
            claims: std::sync::Arc::clone(&self.claims),
            guards: std::sync::Arc::clone(&self.guards),
            valid_until_ns,
            credal: std::sync::Arc::clone(&self.credal),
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
        let workers = match std::thread::available_parallelism() {
            Ok(n) => n.get(),
            Err(_) => 1,
        };
        // classified(measured_machine): parallelize conditional guard repricing once enough guards
        // exist to amortize scoped thread dispatch
        let parallel_threshold = 4usize;
        for stream in streams.into_values() {
            let Some(next) = stream.next else { continue };
            let claims: std::sync::Arc<Vec<Claim>> =
                std::sync::Arc::new(stream.affected.into_iter().collect());
            let groups = &stream.groups;
            let claims_ref = &claims;
            let eval_guards = |slice: &[&QuoteGuard]| -> (Vec<Template>, Vec<&'static str>) {
                let mut q_cache = HashMap::<u64, Q>::new();
                let mut local_templates = Vec::new();
                let mut local_refusals = Vec::new();
                for guard in slice {
                    let low = guard.low.as_ref();
                    let high = guard.high.as_ref();
                    let mut laws = Vec::new();
                    for group in groups {
                        if let Err(why) = group.reprice(low, high, &mut laws, &mut q_cache) {
                            local_refusals.push(why);
                        }
                    }
                    if !laws.is_empty() {
                        local_templates.push(Template {
                            next,
                            claims: std::sync::Arc::clone(claims_ref),
                            guards: std::sync::Arc::from([(**guard).clone()]),
                            credal: std::sync::Arc::new(CredalSet { laws }),
                        });
                    }
                }
                (local_templates, local_refusals)
            };
            if workers > 1 && stream.guards.len() >= parallel_threshold {
                let chunk_size = stream.guards.len().div_ceil(workers);
                let chunks: Vec<&[&QuoteGuard]> = stream.guards.chunks(chunk_size).collect();
                let outputs: Vec<(Vec<Template>, Vec<&'static str>)> =
                    std::thread::scope(|scope| {
                        let handles: Vec<_> = chunks[1..]
                            .iter()
                            .map(|&chunk| scope.spawn(move || eval_guards(chunk)))
                            .collect();
                        let first = eval_guards(chunks[0]);
                        std::iter::once(first)
                            .chain(handles.into_iter().map(|h| h.join().expect("conditional guard worker")))
                            .collect()
                    });
                for (templates, refusals) in outputs {
                    for why in refusals {
                        refuse(why);
                    }
                    result.extend(templates);
                }
            } else {
                let (templates, refusals) = eval_guards(&stream.guards);
                for why in refusals {
                    refuse(why);
                }
                result.extend(templates);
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
