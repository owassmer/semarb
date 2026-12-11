//! Effective agreement parameters and the publisher's complete revision inventory.
//! Absence of a change carries meaning only inside the original declared inventory scope.

use exact::instant::UtcInstant;
use exact::name::{Agreement, Quantity};
use exact::schema::{Param, SourceVersion};

use crate::{View, scoped_key};

#[derive(Clone, PartialEq, Eq)]
pub struct HistoricalTermRevision {
    pub agreement: Agreement,
    pub record_id: String,
    pub effective_at: UtcInstant,
}

/// The publisher's original complete change inventory, its actual acquisition time and the
/// sources establishing the exact query, original response, and complete-inventory contract.
#[derive(Clone, PartialEq, Eq)]
pub struct AgreementTermsHistory {
    pub origin: String,
    pub declaration: String,
    pub agreement_registry: String,
    pub parameters: Vec<Quantity>,
    pub observed_at: UtcInstant,
    pub revisions: Vec<HistoricalTermRevision>,
    pub sources: Vec<SourceVersion>,
}

/// Parameters reported as current by one native response, without an issuer effective clock.
/// The original source observation is retained separately from effective-dated revisions.
#[derive(Clone, PartialEq, Eq)]
pub struct AgreementTermsObservation {
    pub params: Vec<Param>,
    pub source: SourceVersion,
}

#[derive(Clone, PartialEq, Eq)]
pub struct AgreementTermsObservationRecord {
    pub observation: AgreementTermsObservation,
    pub cut: u64,
    pub stamp: crate::Stamp,
}

pub struct AgreementTermsAt<'a> {
    pub params: &'a [Param],
    pub sources: Vec<SourceVersion>,
}

impl View {
    /// The original native parameter observation carried by the last recorded cut. An
    /// archive's enclosing receipt can have a different clock, so `current_utc` cannot
    /// supply this correspondence. Earlier observations never qualify at a later cut.
    /// Parameter values are still checked independently by the agreement resolver.
    pub fn current_parameter_observation(&self) -> Result<(u64, UtcInstant), &'static str> {
        let cut = self
            .cut_u64()
            .checked_sub(1)
            .ok_or("the View has no last recorded cut")?;
        let mut wall_ns = None;
        for record in self
            .agreement_term_observations
            .values()
            .flat_map(|records| records.iter())
            .filter(|record| record.cut == cut)
        {
            if record.stamp.wall_ns == 0 {
                return Err("the last native parameter observation has no recorded UTC");
            }
            if !self.has_retained_source(&record.observation.source) {
                return Err("the last native parameter observation has no retained original source");
            }
            if wall_ns.is_some_and(|previous| previous != record.stamp.wall_ns) {
                return Err("the last recorded cut has conflicting native parameter observation clocks");
            }
            wall_ns = Some(record.stamp.wall_ns);
        }
        let wall_ns = wall_ns
            .ok_or("the last recorded cut has no native parameter observation")?;
        Ok((cut, crate::terms::utc_from_wall_ns(wall_ns)))
    }

    /// Current parameters at the exact native response cut. There is no implied interval
    /// before or after that observation, and a later acquisition does not move its clock.
    pub fn agreement_terms_observed_at(
        &self,
        agreement: &Agreement,
        cut: u64,
    ) -> Option<AgreementTermsAt<'_>> {
        let records = self
            .agreement_term_observations
            .get(&scoped_key(agreement.id()))?;
        let mut result: Option<AgreementTermsAt<'_>> = None;
        for record in records.iter().filter(|record| record.cut == cut) {
            if record.stamp.wall_ns == 0 || !self.has_retained_source(&record.observation.source) {
                return None;
            }
            if let Some(previous) = &mut result {
                if previous.params != record.observation.params {
                    return None;
                }
                if !previous.sources.contains(&record.observation.source) {
                    previous.sources.push(record.observation.source.clone());
                }
            } else {
                result = Some(AgreementTermsAt {
                    params: &record.observation.params,
                    sources: vec![record.observation.source.clone()],
                });
            }
        }
        result
    }

    pub fn agreement_term_observations(
        &self,
        agreement: &Agreement,
    ) -> &[AgreementTermsObservationRecord] {
        match self
            .agreement_term_observations
            .get(&scoped_key(agreement.id()))
        {
            Some(records) => records,
            None => &[],
        }
    }

    /// A value stated at its effective time, or the same value in a later native snapshot
    /// connected by an original complete inventory with no intervening parameter revision.
    /// This does not fabricate an earlier revision or move the acquisition cut.
    pub fn agreement_terms_at<'a>(
        &'a self,
        agreement: &Agreement,
        at: &UtcInstant,
    ) -> Option<AgreementTermsAt<'a>> {
        let revisions = self
            .agreement_term_revisions
            .get(&scoped_key(agreement.id()))?;
        if revisions.iter().any(|revision| {
            revision.record_id.is_empty()
                || revisions.iter().any(|other| {
                    (other.record_id == revision.record_id
                        && other.effective_at != revision.effective_at)
                        || ((other.record_id == revision.record_id
                            || other.effective_at == revision.effective_at)
                            && other.params != revision.params)
                })
        }) {
            return None;
        }
        if let Some(revision) = self.agreement_terms_revision_at(agreement, at) {
            return Some(AgreementTermsAt {
                params: &revision.params,
                sources: vec![revision.source.clone()],
            });
        }
        let mut result: Option<AgreementTermsAt<'a>> = None;
        for revision in revisions {
            if !at.strictly_before(&revision.effective_at)
                || !self.has_retained_source(&revision.source)
            {
                continue;
            }
            let observed = self
                .source_lineage(&revision.source.source)?
                .revisions
                .iter()
                .filter(|source| source.version == revision.source && source.has_body())
                .map(|source| crate::terms::utc_from_wall_ns(source.observed_at.wall_ns))
                .min_by(|left, right| {
                    if left.strictly_before(right) {
                        std::cmp::Ordering::Less
                    } else if right.strictly_before(left) {
                        std::cmp::Ordering::Greater
                    } else {
                        std::cmp::Ordering::Equal
                    }
                })?;
            for history in &self.agreement_term_histories {
                if history.agreement_registry.as_bytes() != agreement.id().registry()
                    || history.observed_at.strictly_before(&observed)
                    || history.observed_at.strictly_before(&revision.effective_at)
                    || history.sources.is_empty()
                    || history
                        .sources
                        .iter()
                        .any(|source| !self.has_retained_source(source))
                    || revision.params.len() != history.parameters.len()
                    || revision
                        .params
                        .iter()
                        .any(|parameter| !history.parameters.contains(&parameter.quantity))
                {
                    continue;
                }
                let Some(declaration) = self
                    .venue_terms()
                    .get(&(history.origin.clone(), history.declaration.clone()))
                else {
                    continue;
                };
                if self.retained_governing_source(declaration).is_none() {
                    continue;
                }
                if history.revisions.iter().any(|change| {
                    change.agreement == *agreement
                        && at.strictly_before(&change.effective_at)
                        && !revision.effective_at.strictly_before(&change.effective_at)
                }) {
                    continue;
                }
                // Every listed change is still bound to its original native observation.
                if history.revisions.iter().any(|change| {
                    !self
                        .agreement_term_revisions
                        .get(&scoped_key(change.agreement.id()))
                        .is_some_and(|known| {
                            known.iter().any(|known| {
                                known.record_id == change.record_id
                                    && known.effective_at == change.effective_at
                                    && history.sources.contains(&known.source)
                            })
                        })
                }) {
                    continue;
                }
                if result
                    .as_ref()
                    .is_some_and(|previous| previous.params != revision.params)
                {
                    return None;
                }
                let mut sources = vec![revision.source.clone()];
                for source in &history.sources {
                    if !sources.contains(source) {
                        sources.push(source.clone());
                    }
                }
                result = Some(AgreementTermsAt {
                    params: &revision.params,
                    sources,
                });
            }
        }
        result
    }
}
