//! Immutable public projection of a joint reading. A row reports which cited guards
//! activate under a whole assignment. No payoff, independence or calibration is implied.
//! The wire type is available to consumers without linking model inference.
use crate::safetensors::hex;
use crate::source_text::PassageText;
use exact::schema::SourceVersion;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

pub type Key = [u8; 32];
pub type Assignment = BTreeMap<Key, String>;
pub type Reports = BTreeMap<Key, BTreeMap<String, f64>>;
pub(crate) type Source = (String, String, String);
type Report = (String, Vec<(String, String)>);

#[derive(Clone)]
pub struct Activation<'a> {
    pub span: &'a PassageText,
    pub kind: &'a str,
    pub active: bool,
}

pub struct Decision {
    bytes: Vec<u8>,
    ids: BTreeMap<Assignment, Key>,
}

pub(crate) fn source(v: &SourceVersion) -> Result<Source, String> {
    let name = v.source.id();
    let encode = |bytes: &[u8]| -> String { bytes.iter().map(|b| format!("{b:02x}")).collect() };
    if name.registry().is_empty() || name.code().is_empty() {
        return Err("empty public source name".into());
    }
    Ok((
        encode(name.registry()),
        encode(name.code()),
        encode(v.digest.bytes()),
    ))
}

fn encoded(assignment: &Assignment) -> Vec<(String, &str)> {
    assignment
        .iter()
        .map(|(k, v)| (hex(k), v.as_str()))
        .collect()
}

fn reports(
    reports: &Reports,
    given: &Assignment,
    ids: &BTreeMap<Assignment, Key>,
) -> Result<Vec<Report>, String> {
    let mut result = Vec::new();
    for (key, law) in reports {
        if given.contains_key(key)
            || law.is_empty()
            || law
                .values()
                .any(|p| !p.is_finite() || !(0.0..=1.0).contains(p))
            || (law.values().sum::<f64>() - 1.0).abs() > 1e-5
        {
            return Err("invalid conditional distribution".into());
        }
        let mut support = BTreeSet::new();
        for row in ids
            .keys()
            .filter(|row| given.iter().all(|(k, v)| row.get(k) == Some(v)))
        {
            support.insert(row.get(key).ok_or("missing reported dependency")?);
        }
        if !law.keys().eq(support) {
            return Err("reported atoms differ from joint support".into());
        }
        result.push((
            hex(key),
            law.iter()
                .map(|(a, p)| (a.clone(), format!("{:016x}", p.to_bits())))
                .collect(),
        ));
    }
    Ok(result)
}

impl Decision {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn digest(&self) -> Key {
        Sha256::digest(&self.bytes).into()
    }
    pub fn assignments(&self) -> &BTreeMap<Assignment, Key> {
        &self.ids
    }

    /// Canonical v1 arrays. Effects refer to the original source version and byte
    /// span. For rendered layers, include the page, layer hash and local offsets too.
    pub fn assemble<'a>(
        reader: Key,
        sources: impl IntoIterator<Item = &'a SourceVersion>,
        rows: impl IntoIterator<Item = (&'a Assignment, Vec<Activation<'a>>)>,
        marginals: &Reports,
        conditional: &BTreeMap<Assignment, Reports>,
    ) -> Result<Self, String> {
        let versions = sources
            .into_iter()
            .map(source)
            .collect::<Result<BTreeSet<_>, _>>()?;
        let mut ids = BTreeMap::new();
        let mut ordered = BTreeMap::new();
        for (assignment, guards) in rows {
            if guards.is_empty() || assignment.values().any(String::is_empty) {
                return Err("empty effect row or atom".into());
            }
            let mut effects = BTreeMap::new();
            for g in guards {
                let version = source(&g.span.original().version)?;
                if !versions.contains(&version) || g.kind.is_empty() {
                    return Err("effect outside cited sources".into());
                }
                let address = crate::prefill::address(g.span).map_err(|e| e.to_string())?;
                let location = match g.span {
                    PassageText::Verbatim(_) => json!([version, address[3], address[4], g.kind]),
                    PassageText::Pdf { .. } | PassageText::Cell { .. } => json!([version, address, g.kind]),
                };
                let id: Key = Sha256::new()
                    .chain_update(b"SemArb:effect:v1\0")
                    .chain_update(location.to_string())
                    .finalize()
                    .into();
                if effects.insert(hex(&id), g.active).is_some() {
                    return Err("repeated or conflicting effect".into());
                }
            }
            let binding = encoded(assignment);
            let id = Sha256::new()
                .chain_update(b"SemArb:assignment:v1\0")
                .chain_update(serde_json::to_vec(&binding).map_err(|e| e.to_string())?)
                .finalize()
                .into();
            if ids.insert(assignment.clone(), id).is_some() {
                return Err("repeated or conflicting assignment".into());
            }
            ordered.insert(binding, effects.into_iter().collect::<Vec<_>>());
        }
        if ids.is_empty() || ids.values().collect::<BTreeSet<_>>().len() != ids.len() {
            return Err("empty or aliased joint support".into());
        }
        let prior = reports(marginals, &Assignment::new(), &ids)?;
        let mut conditioned = Vec::new();
        for (condition, laws) in conditional {
            if condition.is_empty() || laws.is_empty() {
                return Err("empty conditioning event or reports".into());
            }
            conditioned.push((encoded(condition), reports(laws, condition, &ids)?));
        }
        let bytes = serde_json::to_vec(&(
            "SemArb:decision:v1",
            hex(&reader),
            versions,
            ordered.into_iter().collect::<Vec<_>>(),
            prior,
            conditioned,
        ))
        .map_err(|e| e.to_string())?;
        Ok(Self { bytes, ids })
    }
}

#[cfg(feature = "encoder")]
impl crate::joint::Projection<'_> {
    pub fn decision<'a>(
        &'a self,
        reader: Key,
        sources: impl IntoIterator<Item = &'a SourceVersion>,
    ) -> Result<Decision, String> {
        Decision::assemble(
            reader,
            sources,
            self.effects.iter().map(|(a, guards)| {
                (
                    a,
                    guards
                        .iter()
                        .map(|(n, active)| Activation {
                            span: &n.span,
                            kind: &n.kind,
                            active: *active,
                        })
                        .collect(),
                )
            }),
            &self.marginals,
            &self.conditional,
        )
    }
}
