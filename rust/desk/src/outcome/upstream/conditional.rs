//! Price one stream publication over its entire native guard interval.
//! The pre-armed model uses the fixing alone. It never inherits a spot or
//! option observation that could move independently before exercise.
use super::{marginal, Group, Joint, Law};
use crate::outcome::{
    credal::CredalSet,
    observation::{ConditionalLaw, Fixings, Refusal, Series},
};
use exact::num::{PosQ, Sign, Q};
use std::collections::{BTreeMap, BTreeSet};
use view::{Key, QuoteGuard, Stamp};

type Claim = (String, Key);

fn deadline(next_ms: i64, issued: Stamp, uncertainty: u64) -> Option<u64> {
    let next = u64::try_from(next_ms).ok()?.checked_mul(1_000_000)?;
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

impl Joint {
    pub(in crate::outcome) fn conditional(
        &self,
        fixings: &Fixings,
        scales: &BTreeMap<Series, PosQ>,
        issued: Stamp,
        uncertainty: Option<u64>,
        mut refuse: impl FnMut(&str),
    ) -> Vec<ConditionalLaw> {
        if fixings.is_empty() {
            return Vec::new();
        }
        let Some(bound) = uncertainty else {
            refuse("conditional fixing lacks a measured clock bound");
            return Vec::new();
        };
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
                        stream.next = Some(
                            stream
                                .next
                                .map_or(region.next_sample_ms, |t| t.min(region.next_sample_ms)),
                        );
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
        for (series, stream) in streams {
            let Some(next) = stream.next else { continue };
            let Some(valid_until_ns) = deadline(next, issued, bound) else {
                refuse("conditional fixing overlaps the next sample");
                continue;
            };
            let Some(scale) = scales.get(series) else {
                refuse("conditional fixing lacks a publication unit");
                continue;
            };
            for guard in &stream.guards {
                let native = |price: &Q| price.scaled(Sign::Pos, scale);
                let low = guard.low.as_ref().map(native);
                let high = guard.high.as_ref().map(native);
                let mut laws = Vec::new();
                for group in &stream.groups {
                    if let Err(why) = group.reprice(low.as_ref(), high.as_ref(), &mut laws) {
                        refuse(why);
                    }
                }
                if !laws.is_empty() {
                    result.push(ConditionalLaw {
                        claims: stream.affected.iter().cloned().collect(),
                        guards: vec![(**guard).clone()],
                        valid_until_ns,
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
    ) -> Result<(), Refusal> {
        let forecast = self.calibrated.triggered(low, high)?;
        let mut priced = Vec::new();
        for reading in &self.readings {
            for (outcome, (lower, upper)) in marginal(&reading.regions, &forecast, reading.error)? {
                if lower.is_zero() && upper == Q::one() {
                    continue;
                }
                for (origin, key) in &reading.claims {
                    priced.push(Law::World {
                        at: vec![(origin.clone(), key.clone(), outcome.clone())],
                        lower: lower.clone(),
                        upper: upper.clone(),
                    });
                }
            }
        }
        if self.readings.len() > 1 {
            self.push_forward(&forecast, &mut priced)?;
        }
        laws.extend(priced);
        Ok(())
    }
}
