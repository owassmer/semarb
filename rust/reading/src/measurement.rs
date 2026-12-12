//! Inferred equality of measurements. Equal asset names and times alone do not establish a
//! common measurement. A join here requires the publisher, series, valid instant, unit and
//! complete induced method to agree. A join is a hypothesis, not a venue-enforced constraint.

pub(crate) mod align;
pub mod calendar;
pub mod column;
pub mod link;
pub mod projection;
pub mod separation;

use crate::program::{Kind, Operand, Program};
use crate::source_text::{PassageText, SourceText};
use exact::num::Q;
use std::collections::BTreeMap;

/// Preserve all operations, roles and terms in the method. Byte-identical quoted evidence is
/// sufficient for this candidate index, not necessary: semantic aliases require unification.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Method {
    operator: String,
    quote: String,
    arguments: BTreeMap<String, Method>,
}

impl Program {
    /// Project the method governing this occurrence, retaining the full operator graph.
    /// An observation that has no method in the graph cannot be joined by this index.
    pub fn method(
        &self,
        source: &SourceText<'_>,
        observation: &PassageText,
    ) -> Result<Method, String> {
        fn tree(program: &Program, source: &SourceText<'_>, at: usize) -> Result<Method, String> {
            let node = program.nodes().get(&at).ok_or("method operand absent")?;
            Ok(Method {
                operator: node.kind.clone(),
                quote: source
                    .text_at(&node.span)
                    .map_err(|e| e.to_string())?
                    .to_owned(),
                arguments: node
                    .arguments
                    .iter()
                    .map(|(name, child)| Ok((name.clone(), tree(program, source, *child)?)))
                    .collect::<Result<_, String>>()?,
            })
        }
        let node = self
            .nodes()
            .values()
            .find(|node| &node.span == observation)
            .ok_or("observation absent")?;
        tree(
            self,
            source,
            *node
                .arguments
                .get("method")
                .ok_or("no cited measurement method")?,
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Coordinate {
    pub publisher: String,
    pub series: String,
    pub valid_at: String,
    pub unit: String,
    pub method: Method,
}

/// Cited arguments of a measurement, before any attempted identity across occurrences.
/// Roles come from the graph, not from an external symbol guessed from the listing name.
pub struct Frame<'a> {
    pub operator: &'a str,
    pub occurrence: &'a PassageText,
    pub arguments: BTreeMap<&'a str, &'a PassageText>,
}

impl Program {
    pub fn frame<'a>(&'a self, input: &'a Operand) -> Result<Frame<'a>, String> {
        if !self.inputs().contains(input)
            || !matches!(input.kind, Kind::Measurement | Kind::Proposition)
        {
            return Err("not an observation of this program".to_owned());
        }
        let mut sites = self.nodes().iter().filter(|(_, n)| n.span == input.cite);
        let (&anchor, node) = sites.next().ok_or("observation has no cited node")?;
        if sites.next().is_some() {
            return Err("ambiguous occurrence".to_owned());
        }
        let mut arguments = BTreeMap::new();
        let root = if node.kind == "participant" {
            let mut parents = self
                .nodes()
                .values()
                .filter(|n| n.kind == "difference" && n.arguments.values().any(|&x| x == anchor));
            let parent = parents.next().ok_or("missing measurement scope")?;
            if parents.next().is_some() {
                return Err("shared occurrence has multiple scopes".to_owned());
            }
            arguments.insert("subject", &node.span);
            parent
        } else {
            node
        };
        for (role, child) in &root.arguments {
            // Direction belongs to the subtraction, not to either participant's score.
            if root.kind == "difference" && matches!(role.as_str(), "left" | "right") {
                continue;
            }
            arguments.insert(role.as_str(), &self.nodes()[child].span);
        }
        Ok(Frame {
            operator: &root.kind,
            occurrence: &root.span,
            arguments,
        })
    }
}

impl Frame<'_> {
    pub fn argument<'a>(&self, source: &'a SourceText<'_>, role: &str) -> Result<&'a str, String> {
        let cite = self
            .arguments
            .get(role)
            .ok_or_else(|| format!("uncited {role}"))?;
        source.text_at(cite).map_err(|e| e.to_string())
    }

    /// Bind by the *stated* time. The caller supplies the publisher's timestamped evidence,
    /// not a slot order. This is local to a declaration: transferring a value across claims
    /// separately requires identity of the entire defining method and series.
    pub fn at<'a, T>(
        &self,
        source: &SourceText<'_>,
        calendar: &calendar::Calendar,
        observations: &'a [(&exact::instant::UtcInstant, T)],
    ) -> Result<&'a T, String> {
        let instant = self.argument(source, "instant")?;
        if let Some(clock) = self.arguments.get("clock") {
            let stated = source.text_at(clock).map_err(|e| e.to_string())?;
            let (repeated, _) = instant.split_once(" on ").ok_or("dated clock absent")?;
            if stated != repeated {
                return Err("clock and dated instant disagree".to_owned());
            }
        }
        let times = calendar.instants(instant)?;
        let mut matches = observations
            .iter()
            .filter(|(time, _)| times.contains(time.ticks_ns()));
        let (_, v) = matches.next().ok_or("no publication at cited instant")?;
        if matches.next().is_some() {
            return Err("ambiguous publication instant".to_owned());
        }
        Ok(v)
    }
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
