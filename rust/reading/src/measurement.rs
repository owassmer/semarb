//! Inferred equality of measurements. Equal asset names and times alone do not establish a
//! common measurement. A join here requires the publisher, series, valid instant, unit and
//! complete induced method to agree. A join is a hypothesis, not a venue-enforced constraint.

pub mod column;

use exact::num::Q;
use std::collections::BTreeMap;

/// Preserve all operations, roles and terms in the method. Byte-identical quoted evidence is
/// sufficient for this candidate index, not necessary: semantic aliases require unification.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Method {
    pub operator: String,
    pub quote: String,
    pub arguments: BTreeMap<String, Method>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Coordinate {
    pub publisher: String,
    pub series: String,
    pub valid_at: String,
    pub unit: String,
    pub method: Method,
}

/// One value with its supporting observations. Identical publications add provenance, not
/// independent samples. Competing publications stay visible and cannot supply a unique value.
pub struct Observation<P> {
    pub value: Q,
    pub witnesses: Vec<P>,
}

pub struct Evidence<P>(BTreeMap<Coordinate, Vec<Observation<P>>>);

impl<P> Default for Evidence<P> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<P: Eq + Ord> Evidence<P> {
    pub fn observe(&mut self, key: Coordinate, value: Q, witness: P) {
        let versions = self.0.entry(key).or_default();
        match versions.binary_search_by(|obs| match obs.value.compare(&value) {
            exact::num::Cmp::Less => std::cmp::Ordering::Less,
            exact::num::Cmp::Equal => std::cmp::Ordering::Equal,
            exact::num::Cmp::Greater => std::cmp::Ordering::Greater,
        }) {
            Ok(at) => {
                let witnesses = &mut versions[at].witnesses;
                if let Err(pos) = witnesses.binary_search(&witness) {
                    witnesses.insert(pos, witness);
                }
            }
            Err(at) => versions.insert(
                at,
                Observation {
                    value,
                    witnesses: vec![witness],
                },
            ),
        }
    }

    pub fn observations(&self, key: &Coordinate) -> &[Observation<P>] {
        match self.0.get(key) {
            Some(observations) => observations,
            None => &[],
        }
    }
}
