//! The predictive domain attached to the original native continuation.
//!
//! A realized history and a quoted protocol rule do not by themselves specify future joint
//! fill, price and occupation moments. Restrictions enter only through a conditional law
//! statement whose original information and outcome coordinates are bound here. With no
//! such restriction the family contains every compatible persistent joint law; it does not
//! become a product of separately chosen fill and recovery-time forecasts.

use exact::policy_growth::ConditionalMoments;
use serde_json::{Value, json};
use std::collections::BTreeMap;

use super::continuation::NativeContinuation;
use super::{book_observation_json, name};

/// Source-owned law data is private to the native compiler. Witnesses may choose dual
/// multipliers and a common causal realization, but cannot insert a predictive restriction.
pub(super) struct NativeLawDomain {
    cut: u64,
    /// This identity contains public source/market information only. A separate source
    /// operator digest binds private capital for admission without feeding it into K.
    conditioning: Value,
    occurrences: Vec<u64>,
    moments: Vec<ConditionalMoments>,
    predictions: Value,
}

pub(super) fn forecast_identity(forecast: &view::ForecastRecord) -> Value {
    json!({"record_cut":forecast.record_cut,"information_cut":forecast.cut,
        "model_training_cut":forecast.model_training_cut,"weights_sha256":forecast.weights_sha256,
        "listing":name(forecast.listing.id()),
        "probabilities":super::identity::vector(&forecast.probabilities),
        "stamp":{"wall_ns":forecast.stamp.wall_ns,"monotonic_ns":forecast.stamp.monotonic_ns}})
}

impl NativeLawDomain {
    pub fn compile(source: &NativeContinuation) -> Result<Self, String> {
        let operator = source
            .operator
            .as_ref()
            .ok_or("native law has no source operator")?;
        let mut observations = BTreeMap::new();
        for control in source.controls.values() {
            observations
                .entry(control.route.authoritative.clone())
                .or_insert_with(|| book_observation_json(&control.route.authoritative));
        }
        let mut versions = BTreeMap::new();
        for claim in source.source.claims.values() {
            if let Some(scope) = &claim.governing {
                for document in &scope.documents {
                    let version = document.version();
                    let key = (
                        view::scoped_key(version.source.id()),
                        version.digest.bytes().to_vec(),
                    );
                    versions.entry(key).or_insert_with(|| {
                        json!({
                            "source":name(version.source.id()),"digest":version.digest.bytes()
                        })
                    });
                }
            }
        }
        // Keep every original prediction, including the model and record identity. A payout
        // prediction is not a calibrated moment restriction merely because it was recorded
        // prospectively. The present record has no calibration receipt or bound observable;
        // in particular it supplies no execution/occupation inequality. Future terminal/path
        // restrictions must retain their own observable and conditioning, not be recast as
        // one-event moments or silently omitted from a common-law realization.
        let moments = operator
            .source
            .events
            .iter()
            .map(|_| ConditionalMoments {
                features: Vec::new(),
            })
            .collect();
        Ok(Self {
            cut: source.cut,
            conditioning: json!({
                "information_cut":source.cut,
                "book_observations":observations.into_values().collect::<Vec<_>>(),
                "governing_versions":versions.into_values().collect::<Vec<_>>()
            }),
            occurrences: operator
                .source
                .events
                .iter()
                .map(|event| event.template_id)
                .collect(),
            moments,
            predictions: Value::Array((source.forecasts.iter().map(forecast_identity)).collect()),
        })
    }

    pub fn moments(&self) -> &[ConditionalMoments] {
        &self.moments
    }

    pub fn identity(&self) -> Value {
        json!({
            "source_cut":self.cut,"conditioning":self.conditioning,
            "prospective_predictions":self.predictions,
            "conditional_moments":self.occurrences.iter().zip(&self.moments)
                .map(|(occurrence,moments)|json!({
                    "source_event_template":occurrence,
                    "features":moments.features.iter().map(super::scalar_expression_json).collect::<Vec<_>>()
                })).collect::<Vec<_>>()
        })
    }
}
