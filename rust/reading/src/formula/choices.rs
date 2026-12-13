//! Traverse a packed derivation as a joint assignment, not one choice per
//! occurrence. Repeated uses with the same candidate declaration sites have
//! a single binder. An unchosen subtree introduces no latent variables.
use super::{schedule::Provision, Derivation, Forest};
use std::collections::{BTreeMap, BTreeSet};

// A flat rule and its factored derivation may implement the same stack
// program. Normalize deterministic children, stopping at any genuine
// choice. An unresolved node is an identity, not its best scoring parse.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Op<'a> {
    Node(usize),
    Code(&'a str),
}

#[derive(Clone, Default)]
struct Cursor {
    work: Vec<usize>,
    selected: BTreeMap<usize, usize>,
    definitions: BTreeMap<Vec<(usize, usize)>, (usize, usize)>,
}
impl Forest<'_> {
    fn signature<'a>(&'a self, d: &'a Derivation, out: &mut Vec<Op<'a>>) -> Result<(), String> {
        let Derivation::Apply(id, args) = d else {
            return Err("no rule".into());
        };
        for op in &self.grammar.productions[*id].action {
            if let Some(("arg", k)) = op.split_once(':') {
                let j = *args
                    .get(k.parse::<usize>().map_err(|_| "invalid argument")?)
                    .ok_or("missing argument")?;
                let children = &self.entries[j].alternatives;
                if children.len() == 1 {
                    if let Some(child @ Derivation::Apply(..)) = children.first() {
                        self.signature(child, out)?;
                        continue;
                    }
                }
                out.push(Op::Node(j));
            } else {
                out.push(Op::Code(op))
            }
        }
        Ok(())
    }
    fn location(&self, d: &Derivation) -> Option<(usize, usize)> {
        match d {
            Derivation::Relative(k) => {
                let s = &self.relative[*k].site;
                Some((s.start, s.end))
            }
            Derivation::Apply(..) | Derivation::Literal => None,
        }
    }
    /// Stream every consistent reading of the requested occurrences.
    /// A consumer may retain a complete graph as one alternative, but not
    /// select the best payment independently at each use or each date.
    pub fn readings(
        &self,
        roots: &[usize],
        mut emit: impl FnMut(Vec<Provision>) -> Result<(), String>,
    ) -> Result<(), String> {
        if roots.is_empty() || roots.iter().any(|&i| i >= self.entries.len()) {
            return Err("missing or foreign roots".into());
        }
        let mut queue = vec![Cursor {
            work: roots.to_vec(),
            ..Cursor::default()
        }];
        while let Some(mut c) = queue.pop() {
            let Some(i) = c.work.pop() else {
                let mut ps = vec![];
                for &root in roots {
                    let (expression, evidence) = self.lower(root, &c.selected)?;
                    ps.push(Provision {
                        expression,
                        evidence,
                    });
                }
                emit(ps)?;
                continue;
            };
            if c.selected.contains_key(&i) {
                queue.push(c);
                continue;
            }
            let choices = &self.entries[i].alternatives;
            let mut sites = choices
                .iter()
                .filter_map(|d| self.location(d))
                .collect::<Vec<_>>();
            sites.sort();
            sites.dedup();
            let held = c.definitions.get(&sites).copied();
            let mut programs = BTreeSet::new();
            for (j, d) in choices.iter().enumerate() {
                if choices.len() > 1 && matches!(d, Derivation::Apply(..)) {
                    let mut code = vec![];
                    self.signature(d, &mut code)?;
                    if !programs.insert(code) {
                        continue;
                    }
                }
                let mut next = c.clone();
                if let Some(site) = self.location(d) {
                    if held.is_some_and(|id| id != site) {
                        continue;
                    }
                    next.definitions.insert(sites.clone(), site);
                }
                next.selected.insert(i, j);
                if let Derivation::Apply(_, args) = d {
                    next.work.extend(args);
                }
                queue.push(next);
            }
        }
        Ok(())
    }
}
