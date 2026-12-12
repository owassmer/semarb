//! Factorized conditional support of the typed attachment graph. Given the *mentions*,
//! every signature-compatible argument has a place, even with a negative raw logit.
//! No permutation of a presentation, pairwise-independence assumption or top-k search.
//! A complete graph must still be rooted, acyclic and type-correct after lowering.
use super::{compile, signature, Fault, Node, Program, Sort};
use crate::induction::{Chart, Role};
use std::collections::{BTreeMap, BTreeSet};

pub struct Edge {
    pub parent: usize,
    pub role: &'static str,
    pub candidates: BTreeMap<usize, f32>,
}

pub struct Forest<'a, 's> {
    chart: &'a Chart<'s>,
    mentions: BTreeMap<usize, Node>,
    edges: Vec<Edge>,
    root: Option<usize>,
}

impl<'s> Chart<'s> {
    /// This conditions on span identities, never on the attachments in the seed program.
    /// Check every source address against the exact word endpoints of this chart.
    pub fn attachments<'a>(&'a self, program: &Program) -> Result<Forest<'a, 's>, Fault> {
        if self.clause() != program.clause() {
            return Err(Fault::ForeignBinding);
        }
        let root = program.proposition().and_then(|p| {
            program
                .nodes()
                .iter()
                .find_map(|(&i, v)| std::ptr::eq(v, p).then_some(i))
        });
        let mut mentions = program.nodes().clone();
        let mut sorts = BTreeMap::new();
        let mut edges = Vec::new();
        let n = self.word_count();
        for (&start, node) in &mut mentions {
            let range = self
                .source()
                .relative_range(self.clause(), &node.span)
                .map_err(|e| Fault::Citation(e.to_string()))?;
            if self.words().get(start).map(|w| w.bytes.start) != Some(range.start)
                || !self.words().iter().any(|w| w.bytes.end == range.end)
            {
                return Err(Fault::UnboundAnchor(start));
            }
            node.arguments.clear();
            sorts.insert(
                start,
                signature(&node.kind).ok_or(Fault::OperandType(start))?.0,
            );
        }
        for (&parent, node) in &mentions {
            for &(role, required) in signature(&node.kind).ok_or(Fault::OperandType(parent))?.1 {
                let channel = self
                    .roles()
                    .iter()
                    .position(|r| matches!(r,Role::Arc(k) if k==role))
                    .ok_or_else(|| Fault::Signature(parent, role.to_owned()))?;
                let mut candidates = BTreeMap::new();
                for (&at, &sort) in &sorts {
                    if super::local_argument(&node.kind, role)
                        && self
                            .source()
                            .relative_range(&node.span, &mentions[&at].span)
                            .is_err()
                    {
                        continue;
                    }
                    if parent != at && required == sort {
                        let score = self.logits()[(channel * n + parent) * n + at];
                        candidates.insert(at, score);
                    }
                }
                if candidates.is_empty() {
                    return Err(Fault::OperandType(parent));
                }
                edges.push(Edge {
                    parent,
                    role,
                    candidates,
                });
            }
        }
        edges.sort_by_key(|e| (e.candidates.len(), e.parent, e.role));
        Ok(Forest {
            chart: self,
            mentions,
            edges,
            root,
        })
    }
}

fn reaches(nodes: &BTreeMap<usize, Node>, start: usize, target: usize) -> bool {
    let mut todo = vec![start];
    let mut seen = BTreeSet::new();
    while let Some(at) = todo.pop() {
        if at == target {
            return true;
        }
        if seen.insert(at) {
            todo.extend(nodes[&at].arguments.values().copied());
        }
    }
    false
}

impl Forest<'_, '_> {
    pub fn domains(&self) -> &[Edge] {
        &self.edges
    }

    /// Enumerate only if a consumer asks for the joint support. The packed form itself
    /// is quadratic in the mention count. Work on one branch never mutates a sibling.
    pub fn visit(&self, mut emit: impl FnMut(Program)) -> Result<(), Fault> {
        let mut nodes = self.mentions.clone();
        let mut incoming = BTreeMap::new();
        for (&at, n) in &nodes {
            if self.root != Some(at)
                && signature(&n.kind).ok_or(Fault::OperandType(at))?.0 != Sort::Result
            {
                incoming.insert(at, 0usize);
            }
        }
        let mut found = false;
        self.descend(0, &mut nodes, &mut incoming, &mut |p| {
            found = true;
            emit(p)
        })?;
        if !found {
            return Err(Fault::Empty);
        }
        Ok(())
    }

    fn descend(
        &self,
        i: usize,
        nodes: &mut BTreeMap<usize, Node>,
        incoming: &mut BTreeMap<usize, usize>,
        emit: &mut impl FnMut(Program),
    ) -> Result<(), Fault> {
        let remaining = &self.edges[i..];
        let mut required = 0;
        for (at, &n) in incoming.iter() {
            if n == 0 {
                required += 1;
                if required > remaining.len()
                    || !remaining.iter().any(|e| e.candidates.contains_key(at))
                {
                    return Ok(());
                }
            }
        }
        let Some(edge) = remaining.first() else {
            // Graph topology and sort checks alone do not make malformed numerals valid.
            emit(compile(
                self.chart.source(),
                self.chart.clause().clone(),
                nodes.clone(),
            )?);
            return Ok(());
        };
        for &target in edge.candidates.keys() {
            if self.root == Some(target) || reaches(nodes, target, edge.parent) {
                continue;
            }
            let n = incoming
                .get_mut(&target)
                .ok_or(Fault::OperandType(target))?;
            *n += 1;
            nodes
                .get_mut(&edge.parent)
                .ok_or(Fault::UnboundAnchor(edge.parent))?
                .arguments
                .insert(edge.role.to_owned(), target);
            self.descend(i + 1, nodes, incoming, emit)?;
            nodes
                .get_mut(&edge.parent)
                .ok_or(Fault::UnboundAnchor(edge.parent))?
                .arguments
                .remove(edge.role);
            *incoming
                .get_mut(&target)
                .ok_or(Fault::OperandType(target))? -= 1;
        }
        Ok(())
    }
}
