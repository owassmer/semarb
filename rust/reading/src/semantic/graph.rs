//! Open-vocabulary compositional semantic graph types and exact distinction pruning.
//!
//! Pure data types with zero neural-runtime dependency so both exact execution/synthesis
//! (`--no-default-features`) and the trainable Burn encoder (`--features encoder`) share
//! one canonical representation of typed semantic edges and joint partition choices.

use std::collections::BTreeSet;
use std::ops::Range;

/// Half-open UTF-8 byte interval `[start, end)` within a content-addressed text layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ByteSpan {
    pub start: usize,
    pub end: usize,
}

impl ByteSpan {
    pub fn new(start: usize, end: usize) -> Result<Self, String> {
        if start >= end {
            return Err("empty or inverted byte span".into());
        }
        Ok(Self { start, end })
    }

    pub fn range(self) -> Range<usize> {
        self.start..self.end
    }
}

/// An open-vocabulary binding target inside a semantic choice or compositional graph.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BindingTarget {
    /// Contextual span inside a verified document or frame payload body (`layer`, `bytes`).
    Span { layer: String, bytes: ByteSpan },
    /// Open-vocabulary natural or scoped descriptor (e.g. `"term: floor_strike"`).
    Descriptor(String),
    /// Calibrated abstention: no declared field or span satisfies the relation (`none`).
    Null,
    /// A composed subgraph: an operator named by `head` over role-labelled parts, each itself
    /// a target. Parts are unordered; a part's role names its place (the order of an
    /// operator's operands is carried by the roles, never by position), and nesting is free.
    Composed {
        head: String,
        parts: Vec<(String, BindingTarget)>,
    },
}

impl BindingTarget {
    /// Every `(layer, span)` this target cites, at any depth.
    pub fn spans<'a>(&'a self, out: &mut Vec<(&'a str, ByteSpan)>) {
        match self {
            Self::Span { layer, bytes } => out.push((layer.as_str(), *bytes)),
            Self::Descriptor(_) | Self::Null => {}
            Self::Composed { parts, .. } => {
                for (_, part) in parts {
                    part.spans(out);
                }
            }
        }
    }
}

/// A directed typed semantic edge `(source_span, relation_descriptor, target)`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypedEdge {
    pub source_layer: String,
    pub source_bytes: ByteSpan,
    pub relation: String,
    pub target: BindingTarget,
}

/// A general compositional graph choice over mutually exclusive, exhaustive joint assignments
/// with an established non-empty strict compatible subset (from exact-execution synthesis
/// counterexamples, amendments, determinations, or multi-slot joint declarations).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphChoice {
    pub id: String,
    pub task: String,
    pub alternatives: Vec<Vec<TypedEdge>>,
    pub compatible: Vec<bool>,
}

impl GraphChoice {
    /// Remove edges that appear identically in EVERY alternative of this choice.
    ///
    /// In any additive energy model `S(a) = sum_{e in a} E(e)`, an edge shared identically
    /// across all alternatives adds a constant to every logit and therefore contributes zero
    /// gradient under `log_softmax`. Pruning shared edges explicitly identifies the exact
    /// semantic distinctions responsible for the economic difference and avoids redundant
    /// edge scoring.
    ///
    /// Returns `Err` if the choice is malformed or if every alternative collapses to the
    /// exact same edge set (meaning the candidate structures do not actually distinguish
    /// the alternatives).
    pub fn distinguishing(&self) -> Result<Self, String> {
        // classified(wire_fact): a partition requires at least two alternatives
        if self.alternatives.len() < 2 || self.alternatives.len() != self.compatible.len() {
            return Err(format!("malformed graph choice `{}`", self.id));
        }
        let mut shared: BTreeSet<&TypedEdge> = self.alternatives[0].iter().collect();
        for alt in &self.alternatives[1..] {
            let current: BTreeSet<&TypedEdge> = alt.iter().collect();
            shared.retain(|edge| current.contains(edge));
        }
        let mut pruned = Vec::with_capacity(self.alternatives.len());
        for alt in &self.alternatives {
            let diff: Vec<TypedEdge> = alt
                .iter()
                .filter(|edge| !shared.contains(edge))
                .cloned()
                .collect();
            if diff.is_empty() {
                return Err(format!(
                    "graph choice `{}` has an alternative indistinguishable from the shared core",
                    self.id
                ));
            }
            pruned.push(diff);
        }
        Ok(Self {
            id: self.id.clone(),
            task: self.task.clone(),
            alternatives: pruned,
            compatible: self.compatible.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edge(rel: &str, target: BindingTarget) -> TypedEdge {
        TypedEdge {
            source_layer: "layer-1".into(),
            source_bytes: ByteSpan::new(0, 4).unwrap(),
            relation: rel.into(),
            target,
        }
    }

    #[test]
    fn distinguishing_strips_only_edges_common_to_every_alternative() {
        let common = edge("asset", BindingTarget::Descriptor("currency: USD".into()));
        let a_only = edge("comparator", BindingTarget::Descriptor("gte".into()));
        let b_only = edge("comparator", BindingTarget::Descriptor("gt".into()));

        let choice = GraphChoice {
            id: "cmp-boundary".into(),
            task: "execution".into(),
            alternatives: vec![
                vec![common.clone(), a_only.clone()],
                vec![common.clone(), b_only.clone()],
            ],
            compatible: vec![true, false],
        };
        let pruned = choice.distinguishing().unwrap();
        assert_eq!(pruned.alternatives, vec![vec![a_only], vec![b_only]]);

        // Indistinguishable alternatives fail closed.
        let identical = GraphChoice {
            id: "dup".into(),
            task: "execution".into(),
            alternatives: vec![vec![common.clone()], vec![common]],
            compatible: vec![true, false],
        };
        assert!(identical.distinguishing().is_err());
    }
}
