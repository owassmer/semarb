//! Bind a System One decision to its complete assignment relation. Activating a
//! guard is not a payout and teacher scores are not calibrated probabilities.
use exact::num::{Sign, Q};
use intake::forecast::{Reading, SourceVersion};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use tape::blob::{digest_hex, sha256_bytes};
type Id = [u8; 32];
type Assignment = Vec<(String, String)>;
type Rows = Vec<(Assignment, Vec<(String, bool)>)>;
type Decision = (
    String,
    String,
    Vec<(String, String, String)>,
    Rows,
    Value,
    Value,
);

fn decode(s: &str) -> Result<Id, String> {
    let d = exact::schema::Digest::from_lower_hex(s.as_bytes()).ok_or("noncanonical digest")?;
    d.bytes().try_into().map_err(|_| "digest size".into())
}
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub struct Projection {
    pub reader: Id,
    pub decision: Id,
    pub bytes: u64,
    pub effects: BTreeMap<Id, Vec<(Id, bool)>>,
    sources: Vec<(String, String, String)>,
}

/// The joint relation between the registered worlds and the guard
/// assignments on the original passages. The assignments in a row are
/// alternatives, even when they agree on the price of this portfolio.
#[derive(Default)]
pub struct Relation {
    ordinary: Option<(Id, BTreeSet<usize>)>,
    decision: Option<(Projection, Vec<Vec<Id>>)>,
}

impl Relation {
    pub(super) fn ordinary(&mut self, id: Id, rows: BTreeSet<usize>) {
        self.ordinary = Some((id, rows));
    }

    pub(super) fn attach(
        &mut self,
        projection: Projection,
        reading: &Reading,
        sources: &[SourceVersion],
    ) -> Result<(), String> {
        projection.bind(reading, sources)?;
        if self.ordinary.as_ref().is_some_and(|(key, _)| {
            projection
                .effects
                .values()
                .flatten()
                .any(|(effect, _)| effect == key)
        }) {
            return Err("aliased public effect".into());
        }
        self.decision = Some((projection, reading.row_assignments.clone()));
        Ok(())
    }

    pub fn effects(&self) -> BTreeSet<Id> {
        let mut ids = BTreeSet::new();
        if let Some((id, _)) = self.ordinary.as_ref() {
            ids.insert(*id);
        }
        if let Some((projection, _)) = self.decision.as_ref() {
            ids.extend(projection.effects.values().flatten().map(|(id, _)| *id));
        }
        ids
    }

    /// Test the whole conjunction against each *same* assignment. A
    /// missing binding is undecided. Combining marginal activation ranges
    /// would allow combinations ruled out by every joint reading.
    fn truth(&self, row: usize, event: &BTreeMap<Id, bool>) -> Result<(bool, bool), String> {
        if let Some((id, active)) = &self.ordinary {
            if event.get(id).is_some_and(|on| active.contains(&row) != *on) {
                return Ok((false, false));
            }
        }
        let Some((projection, incidence)) = &self.decision else {
            return Ok((true, true));
        };
        let assignments = incidence.get(row).ok_or("grade outside decision")?;
        let mut forced = true;
        let mut possible = false;
        for key in assignments {
            let assignment = projection.effects.get(key).ok_or("missing assignment")?;
            let mut compatible = true;
            for (id, expected) in event {
                if self.ordinary.as_ref().is_some_and(|(name, _)| name == id) {
                    continue;
                }
                match assignment.binary_search_by_key(id, |(name, _)| *name) {
                    Ok(i) if assignment[i].1 == *expected => (),
                    Ok(_) => {
                        compatible = false;
                        forced = false;
                        break;
                    }
                    Err(_) => forced = false,
                }
            }
            possible |= compatible;
        }
        Ok((forced, possible))
    }

    /// The sharp activation interval conditional on the observed grades
    /// under the issued law. Each row contributes its mass exactly once.
    /// A zero-likelihood observation has no forecast conditional law.
    pub fn bounds(
        &self,
        realized: &latent::Revelation,
        probabilities: &[Q],
        event: &BTreeMap<Id, bool>,
    ) -> Result<Option<(Q, Q)>, String> {
        let ids = self.effects();
        if event.is_empty() || event.keys().any(|id| !ids.contains(id)) {
            return Err("unbound joint effect".into());
        }
        let mass = realized.mass(probabilities).map_err(|e| e.to_string())?;
        let Q::Of {
            sign: Sign::Pos,
            size,
        } = mass
        else {
            return Ok(None);
        };
        let mut lower = Q::zero();
        let mut upper = Q::zero();
        for row in realized.rows() {
            let (forced, possible) = self.truth(row, event)?;
            if forced {
                lower = lower.add(&probabilities[row]);
            }
            if possible {
                upper = upper.add(&probabilities[row]);
            }
        }
        Ok(Some((
            lower.over(Sign::Pos, &size),
            upper.over(Sign::Pos, &size),
        )))
    }
}

impl Projection {
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        let doc: Decision = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        if doc.0 != "SemArb:decision:v1"
            || serde_json::to_vec(&doc).map_err(|e| e.to_string())? != bytes
            || doc.3.is_empty()
            || !doc.4.is_array()
            || !doc.5.is_array()
            || doc.3.windows(2).any(|w| w[0].0 >= w[1].0)
            || doc.2.windows(2).any(|w| w[0] >= w[1])
        {
            return Err("noncanonical reader projection".into());
        }
        let mut effects = BTreeMap::new();
        for (binding, guards) in doc.3 {
            if binding.windows(2).any(|w| w[0].0 >= w[1].0)
                || guards.windows(2).any(|w| w[0].0 >= w[1].0)
            {
                return Err("repeated or unsorted reader coordinate".into());
            }
            for (dep, _) in &binding {
                decode(dep)?;
            }
            let mut preimage = b"SemArb:assignment:v1\0".to_vec();
            serde_json::to_writer(&mut preimage, &binding).map_err(|e| e.to_string())?;
            let id = sha256_bytes(&preimage);
            let rows = guards
                .into_iter()
                .map(|(effect, on)| decode(&effect).map(|key| (key, on)))
                .collect::<Result<_, _>>()?;
            if effects.insert(id, rows).is_some() {
                return Err("duplicate reader assignment".into());
            }
        }
        Ok(Self {
            reader: decode(&doc.1)?,
            decision: sha256_bytes(bytes),
            bytes: u64::try_from(bytes.len()).map_err(|_| "decision size")?,
            effects,
            sources: doc.2,
        })
    }
    pub fn bind(&self, reading: &Reading, sources: &[SourceVersion]) -> Result<(), String> {
        if self.reader != reading.reader_sha256
            || self.decision != reading.decision_id
            || self.bytes != reading.decision_bytes
        {
            return Err("reader identity mismatch".into());
        }
        if reading
            .row_assignments
            .iter()
            .any(|ids| ids.is_empty() || ids.windows(2).any(|pair| pair[0] >= pair[1]))
        {
            return Err("missing, duplicated or unordered joint assignments".into());
        }
        let represented: BTreeSet<_> = reading.row_assignments.iter().flatten().copied().collect();
        if !self.effects.keys().copied().eq(represented) {
            return Err("missing or foreign reader assignment".into());
        }
        let available: BTreeSet<_> = sources
            .iter()
            .map(|s| (hex(&s.registry), hex(&s.code), digest_hex(&s.sha256)))
            .collect();
        if self.sources.iter().any(|s| !available.contains(s)) {
            return Err("decision source not in public lineage".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Scoped};
    use intake::forecast::number;

    #[test]
    fn recorded_fix_filters_whole_assignments_and_preserves_ambiguity() -> Result<(), String> {
        let raw = include_bytes!("../bin/zstar/doge_decision.json");
        let projection = Projection::parse(raw)?;
        let page: Value = serde_json::from_str(include_str!(
            "../../../reading/tests/fixtures/doge_adjacent.json"
        ))
        .unwrap();
        let decoded = |s: &str| {
            let (bytes, remainder) = s.as_bytes().as_chunks::<2>();
            assert!(remainder.is_empty(), "incomplete hex byte in source key");
            bytes.iter()
                .map(|chunk| u8::from_str_radix(std::str::from_utf8(chunk).unwrap(), 16).unwrap())
                .collect::<Vec<_>>()
        };
        let sources = projection
            .sources
            .iter()
            .map(|(registry, code, digest)| SourceVersion {
                registry: decoded(registry),
                code: decoded(code),
                sha256: decode(digest).unwrap(),
                seq: 0,
            })
            .collect::<Vec<_>>();
        assert!(sources
            .iter()
            .any(|s| digest_hex(&s.sha256) == page["packed_sha256"]));
        let markets = page["markets"].as_array().unwrap();
        let name = markets[0]["ticker"].as_str().unwrap();
        let amount = |i: usize| number(markets[i]["settlement_value_dollars"].as_str().unwrap());
        let domain = latent::JointDomain {
            claims: vec![Agreement::of(Scoped::of(b"kalshi market", name.as_bytes()))],
            outcomes: vec![vec![amount(0)?], vec![amount(1)?]],
        };
        let grades = [Some((1, amount(0)?))];
        let before = domain.revealed(&grades, 1).unwrap();
        let after = domain.revealed(&grades, 2).unwrap();
        assert!(before.release.is_none());
        assert_eq!(after.release, Some(1));
        let mut rows = vec![Vec::new(), Vec::new()];
        let effect = projection.effects.values().next().unwrap()[0].0;
        for (id, effects) in &projection.effects {
            assert_eq!(effects.len(), 1);
            assert_eq!(effects[0].0, effect);
            rows[usize::from(effects[0].1)].push(*id);
        }
        // An arithmetic control on the two published grades. Both
        // bindings that agree on a grade share its mass.
        let law = [number("1/3")?, number("2/3")?];
        let event = BTreeMap::from([(effect, true)]);
        let mut reading = Reading {
            reader_sha256: projection.reader,
            decision_id: projection.decision,
            decision_bytes: projection.bytes,
            row_assignments: rows,
        };
        let mut relation = Relation::default();
        relation.attach(projection, &reading, &sources)?;
        assert!(relation.bounds(&before, &law, &event)? == Some((law[1].clone(), law[1].clone())));
        assert!(relation.bounds(&after, &law, &event)? == Some((Q::zero(), Q::zero())));
        assert!(relation
            .bounds(&after, &[Q::zero(), Q::one()], &event)?
            .is_none());
        // Losing the distinction between two readings on this grade
        // cannot be repaired by dividing by the number of derivations.
        let shared = reading.row_assignments[1][0];
        reading.row_assignments[0].push(shared);
        reading.row_assignments[0].sort();
        let mut ambiguous = Relation::default();
        ambiguous.attach(Projection::parse(raw)?, &reading, &sources)?;
        assert!(ambiguous.bounds(&before, &law, &event)? == Some((law[1].clone(), Q::one())));
        assert!(ambiguous.bounds(&after, &law, &event)? == Some((Q::zero(), Q::one())));
        reading.row_assignments[0].clear();
        assert!(ambiguous
            .attach(Projection::parse(raw)?, &reading, &sources)
            .is_err());
        Ok(())
    }
}
