//! Bind a System One decision to its complete assignment relation. Activating a
//! guard is not a payout and teacher scores are not calibrated probabilities.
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
