//! Instantiate a shared question at many declaration sites. Strikes are fixed
//! inputs of different claims, not mutually exclusive states of the world. Each
//! alternative measurement produces a whole activation vector in one evaluation.
use super::link::{exercise, quantity, Fixing, Reduction};
use super::separation::cells;
use crate::corpus::Document;
use crate::decision::{Activation, Assignment, Decision, Key, Reports};
use crate::factor::Axis;
use crate::joint::dependency;
use crate::prefill::address;
use crate::program::{Kind, Program};
use crate::safetensors::hex;
use crate::source_text::{PassageText, SourceText};
use exact::num::Q;
use exact::schema::SourceVersion;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// A cited candidate expression. The direction belongs to the reading even
/// when two readings, such as positive and negative zero, coincide today.
pub struct Alternative<'a> {
    occurrence: &'a PassageText,
    arguments: Vec<&'a PassageText>,
    operation: &'a str,
    value: Q,
}

impl<'a> From<&Fixing<'a>> for Alternative<'a> {
    fn from(f: &Fixing<'a>) -> Self {
        let operation = match f.operation {
            Some(Reduction::Least) => "min",
            Some(Reduction::Greatest) => "max",
            Some(Reduction::Mean) => "mean",
            None => match f.direction {
                exact::num::Sign::Pos => "identity",
                exact::num::Sign::Neg => "neg",
            },
        };
        Self {
            occurrence: f.occurrence,
            arguments: f.evidence.clone(),
            operation,
            value: f.value.clone(),
        }
    }
}

impl<'a> Alternative<'a> {
    pub fn column(
        definition: &'a super::link::Definition,
        reference: &'a super::column::Reference<'_>,
        date: u64,
        source: &SourceText<'_>,
    ) -> Result<Vec<Self>, String> {
        let mut alternatives = Vec::new();
        for entry in reference.latest_at(date)? {
            for (operator, mut evidence) in definition.operations() {
                evidence.extend([
                    &reference.occurrence,
                    &entry.header,
                    &entry.year,
                    &entry.row,
                    &entry.cell,
                ]);
                alternatives.push(Self {
                    occurrence: &definition.question,
                    value: entry.reduce(source, operator)?,
                    arguments: evidence,
                    operation: match operator {
                        Reduction::Least => "min",
                        Reduction::Mean => "mean",
                        Reduction::Greatest => "max",
                    },
                });
            }
        }
        if alternatives.is_empty() {
            return Err("unbound column operator".into());
        }
        Ok(alternatives)
    }
}

fn site_id(site: &PassageText) -> Result<serde_json::Value, String> {
    address(site).map_err(|e| e.to_string())
}
fn digest(value: serde_json::Value) -> String {
    hex(&Sha256::digest(value.to_string().as_bytes()).into())
}

struct Interpretation<'p> {
    program: &'p Program,
    input: Key,
    profile: [bool; 3],
}

/// A factored reading. Space is linear in programs, publications and claims.
/// The Cartesian product is never formed on a quote or amendment path.
pub struct Factor<'p> {
    reader: Key,
    sources: Vec<SourceVersion>,
    graph_key: Key,
    programs: BTreeMap<String, Interpretation<'p>>,
    slots: Vec<(PassageText, Q)>,
    axes: BTreeMap<[bool; 3], Axis>,
    alternatives: BTreeMap<String, Q>,
}

impl<'p> Factor<'p> {
    pub fn compile(
        reader: Key,
        programs: &'p [Program],
        parameters: &[Document],
        alternatives: &[Alternative<'_>],
        governing: &[&SourceVersion],
    ) -> Result<Self, String> {
        let clause = programs.first().ok_or("no programs")?.clause();
        let mut versions = BTreeMap::new();
        let mut cite = |v: &SourceVersion| -> Result<(), String> {
            versions
                .entry(crate::decision::source(v)?)
                .or_insert_with(|| v.clone());
            Ok(())
        };
        for v in governing {
            cite(v)?;
        }
        cite(&clause.original().version)?;
        let mut slots = BTreeMap::new();
        for d in parameters {
            let text = SourceText::read(d).map_err(|e| e.to_string())?;
            let site = text
                .cite(1, 0..d.bytes().len())
                .map_err(|e| e.to_string())?;
            let id = d.version().source.id();
            let literal = text.text_at(&site).map_err(|e| e.to_string())?;
            let k = quantity(literal).ok_or("invalid declared parameter")?;
            if slots
                .insert((id.registry(), id.code()), (site, k))
                .is_some()
            {
                return Err("repeated declaration occurrence".into());
            }
            cite(d.version())?;
        }
        let slots: Vec<_> = slots.into_values().collect();
        let mut values = BTreeMap::new();
        for alternative in alternatives {
            if alternative.occurrence != clause || alternative.arguments.is_empty() {
                return Err("unrelated alternative".into());
            }
            let mut operands = Vec::new();
            for arg in &alternative.arguments {
                cite(&arg.original().version)?;
                operands.push(site_id(arg)?);
            }
            let id = digest(json!([alternative.operation, operands]));
            if values.insert(id, alternative.value.clone()).is_some() {
                return Err("repeated publication".into());
            }
        }
        if values.is_empty() {
            return Err("no observations".into());
        }
        let graph_key = dependency(clause, "graph")?;
        let mut graphs = BTreeMap::new();
        let mut axes = BTreeMap::new();
        for p in programs {
            if p.clause() != clause {
                return Err("mixed declarations".into());
            }
            let graph = p
                .nodes()
                .iter()
                .map(|(i, n)| Ok(json!([i, n.kind, site_id(&n.span)?, n.arguments])))
                .collect::<Result<Vec<_>, String>>()?;
            let graph_id = digest(json!(graph));
            let input = p
                .inputs()
                .iter()
                .find(|o| o.kind == Kind::Measurement)
                .ok_or("missing measurement")?;
            let input = dependency(&input.cite, "publication")?;
            let profile = cells(p)?;
            if let std::collections::btree_map::Entry::Vacant(entry) = axes.entry(profile) {
                entry.insert(Axis::new(slots.iter().map(|(_, k)| (k.clone(), profile)))?);
            }
            if graphs
                .insert(
                    graph_id,
                    Interpretation {
                        program: p,
                        input,
                        profile,
                    },
                )
                .is_some()
            {
                return Err("repeated graph".into());
            }
        }
        Ok(Self {
            reader,
            sources: versions.into_values().collect(),
            slots,
            programs: graphs,
            axes,
            graph_key,
            alternatives: values,
        })
    }

    pub fn axes(&self) -> &BTreeMap<[bool; 3], Axis> {
        &self.axes
    }
    pub fn values(&self) -> &BTreeMap<String, Q> {
        &self.alternatives
    }
    pub fn slots(&self) -> impl Iterator<Item = &PassageText> {
        self.slots.iter().map(|(s, _)| s)
    }
    pub fn versions(&self) -> &[SourceVersion] {
        &self.sources
    }

    /// Canonical incidence representation for measuring state size. Source
    /// identities and expression digests are retained once. No probability
    /// weights or independent-world assumptions enter the structural factor.
    pub fn incidence_bytes(&self) -> Result<Vec<u8>, String> {
        let versions = self
            .sources
            .iter()
            .map(crate::decision::source)
            .collect::<Result<Vec<_>, _>>()?;
        let axis = self.axes.values().next().ok_or("no axis")?;
        let slots = self
            .slots
            .iter()
            .map(|(s, k)| {
                let id = crate::decision::source(&s.original().version)?;
                let i = versions
                    .binary_search(&id)
                    .map_err(|_| "foreign occurrence")?;
                let location = site_id(s)?;
                Ok((
                    i,
                    location[3].clone(),
                    location[4].clone(),
                    axis.at(k).boundaries().0,
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let programs = self
            .programs
            .iter()
            .map(|(g, p)| (g, hex(&p.input), p.profile))
            .collect::<Vec<_>>();
        let values = self
            .alternatives
            .iter()
            .map(|(id, x)| (id, axis.at(x).boundaries()))
            .collect::<Vec<_>>();
        serde_json::to_vec(&(
            "SemArb:order-incidence:v1",
            hex(&self.reader),
            versions,
            hex(&self.graph_key),
            slots,
            programs,
            values,
        ))
        .map_err(|e| e.to_string())
    }

    /// Optional expansion only for the decision:v1 consumer. Replay the
    /// original exact expressions independently to verify every projected cell.
    pub fn decision(&self) -> Result<Decision, String> {
        let mut rows = BTreeMap::new();
        for (graph, p) in &self.programs {
            let axis = &self.axes[&p.profile];
            for (identity, value) in &self.alternatives {
                let assignment = Assignment::from([
                    (self.graph_key, graph.clone()),
                    (p.input, identity.clone()),
                ]);
                let rank = axis.at(value);
                let mut effects = Vec::new();
                for (i, (span, k)) in self.slots.iter().enumerate() {
                    let active = rank.active(i).ok_or("unknown occurrence")?;
                    if exercise(p.program, value, k)? != active {
                        return Err("factor and exact execution disagree".into());
                    }
                    effects.push(Activation {
                        span,
                        kind: "question",
                        active,
                    });
                }
                if rows.insert(assignment, effects).is_some() {
                    return Err("repeated binding".into());
                }
            }
        }
        Decision::assemble(
            self.reader,
            &self.sources,
            rows.iter().map(|(a, v)| (a, v.clone())),
            &Reports::new(),
            &BTreeMap::new(),
        )
    }
}
