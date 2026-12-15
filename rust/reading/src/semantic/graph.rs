//! Open-vocabulary compositional semantic graph types and exact distinction pruning.
//!
//! Pure data types with zero neural-runtime dependency so both exact execution/synthesis
//! (`--no-default-features`) and the trainable Burn encoder (`--features encoder`) share
//! one canonical representation of typed semantic edges and joint partition choices.

use std::collections::BTreeMap;
use std::ops::Range;

/// Feed `text` to `h`, its length first.
fn hash_text(h: &mut sha2::Sha256, text: &str) {
    use sha2::Digest as _;
    h.update(u64::try_from(text.len()).expect("a length").to_le_bytes());
    h.update(text.as_bytes());
}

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
    /// Feed the target to `h`, each part tagged and length-prefixed.
    fn hash(&self, h: &mut sha2::Sha256) {
        use sha2::Digest as _;
        match self {
            Self::Span { layer, bytes } => {
                h.update(b"s");
                hash_text(h, layer);
                h.update(u64::try_from(bytes.start).expect("a span's start").to_le_bytes());
                h.update(u64::try_from(bytes.end).expect("a span's end").to_le_bytes());
            }
            Self::Descriptor(text) => {
                h.update(b"d");
                hash_text(h, text);
            }
            Self::Null => h.update(b"n"),
            Self::Composed { head, parts } => {
                h.update(b"c");
                hash_text(h, head);
                h.update(u64::try_from(parts.len()).expect("a count").to_le_bytes());
                for (role, part) in parts {
                    hash_text(h, role);
                    part.hash(h);
                }
            }
        }
    }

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
    /// The choice's digest: its id, its task, every alternative's edges in order and which
    /// alternatives are compatible, each part tagged and length-prefixed, so two choices hash
    /// alike exactly when they are equal. What a lesson set states beside a lesson whose choice it
    /// renders again on reading, so a renderer that reads otherwise is refused.
    pub fn digest(&self) -> [u8; 32] {
        use sha2::Digest as _;
        let mut h = sha2::Sha256::new();
        hash_text(&mut h, &self.id);
        hash_text(&mut h, &self.task);
        h.update(u64::try_from(self.alternatives.len()).expect("a count").to_le_bytes());
        for alternative in &self.alternatives {
            h.update(u64::try_from(alternative.len()).expect("a count").to_le_bytes());
            for edge in alternative {
                hash_text(&mut h, &edge.source_layer);
                h.update(u64::try_from(edge.source_bytes.start).expect("a span's start").to_le_bytes());
                h.update(u64::try_from(edge.source_bytes.end).expect("a span's end").to_le_bytes());
                hash_text(&mut h, &edge.relation);
                edge.target.hash(&mut h);
            }
        }
        h.update(u64::try_from(self.compatible.len()).expect("a count").to_le_bytes());
        for c in &self.compatible {
            h.update([u8::from(*c)]);
        }
        h.finalize().into()
    }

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
        // Energy sums every occurrence. Only the common multiplicity cancels when one
        // program reads the same subexpression in several branches.
        let mut shared = BTreeMap::new();
        for edge in &self.alternatives[0] {
            *shared.entry(edge).or_insert(0usize) += 1;
        }
        for alt in &self.alternatives[1..] {
            let mut counts = BTreeMap::new();
            for edge in alt {
                *counts.entry(edge).or_insert(0usize) += 1;
            }
            shared.retain(|edge, n| {
                let Some(count) = counts.get(edge) else {
                    return false;
                };
                *n = (*n).min(*count);
                true
            });
        }
        let mut pruned = Vec::with_capacity(self.alternatives.len());
        for alt in &self.alternatives {
            let mut remaining = shared.clone();
            let mut diff = Vec::new();
            for edge in alt {
                if let Some(n) = remaining.get_mut(edge).filter(|n| **n > 0) {
                    *n -= 1;
                } else {
                    diff.push(edge.clone());
                }
            }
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
                vec![common.clone(), a_only.clone(), common.clone()],
                vec![common.clone(), b_only.clone()],
            ],
            compatible: vec![true, false],
        };
        let pruned = choice.distinguishing().unwrap();
        assert_eq!(pruned.alternatives, vec![vec![a_only, common.clone()], vec![b_only]]);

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
