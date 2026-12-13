//! Infer how syntactic realizations can compose. Align productions by
//! output, *entire* stack program and ordered child sorts. Prefix and
//! continuation alternatives can then recombine at constituent boundaries.
//! No substring deletion, soft match or numeric wildcard. A shared node
//! represents the suffix language, not the Cartesian array of expansions.
use super::{Position, Production, Symbol};
use std::collections::{BTreeMap, BTreeSet};

fn append(nodes: &mut Vec<Position>, mut at: usize, parts: &[Symbol]) -> usize {
    for s in parts {
        let end = nodes.len();
        at = *nodes[at].next.entry(s.clone()).or_insert(end);
        if at == end {
            nodes.push(Position::default());
        }
    }
    at
}
pub(super) fn induce(rules: &[Production]) -> Vec<Position> {
    let mut nodes = vec![Position::default()];
    let mut families = BTreeMap::new();
    for (id, r) in rules.iter().enumerate() {
        let signature = r
            .parts
            .iter()
            .filter_map(|p| match p {
                Symbol::Node(k) => Some(k),
                Symbol::Word(_) => None,
            })
            .collect::<Vec<_>>();
        // A scope opener and its closure cannot be learned as independent
        // words. Keep their relative positions across all argument slots.
        let mut arg = 0;
        let mut scopes = vec![];
        for part in &r.parts {
            match part {
                Symbol::Node(_) => arg += 1,
                Symbol::Word(t) => {
                    if matches!(t.as_str(), "(" | ")" | "[" | "]" | "{" | "}") {
                        scopes.push((arg, t));
                    }
                }
            }
        }
        let family = families
            .entry((&r.output, &r.action, signature, scopes))
            .or_insert_with(|| (id, BTreeSet::new()));
        family.1.insert(r.parts.as_slice());
    }
    for ((_, _, arguments, _), (id, forms)) in families {
        // Keep single-child coercions indivisible. Independently empty
        // left and right contexts could otherwise induce a unary cycle.
        if forms.len() == 1 || arguments.len() < 2 {
            for form in forms {
                let end = append(&mut nodes, 0, form);
                nodes[end].complete.push(id);
            }
            continue;
        }
        let mut slots = vec![BTreeSet::new(); arguments.len() + 1];
        for form in forms {
            let mut start = 0;
            let mut index = 0;
            for (i, p) in form.iter().enumerate() {
                if matches!(p, Symbol::Node(_)) {
                    slots[index].insert(&form[start..=i]);
                    start = i + 1;
                    index += 1;
                }
            }
            slots[index].insert(&form[start..]);
        }
        let mut at = 0;
        for (i, slot) in slots.into_iter().enumerate() {
            let next = nodes.len();
            if i < arguments.len() {
                nodes.push(Position::default());
            }
            for block in slot {
                let end = append(&mut nodes, at, block);
                if i == arguments.len() {
                    nodes[end].complete.push(id);
                } else {
                    nodes[end].resume.push(next);
                }
            }
            at = next;
        }
    }
    nodes
}
