//! Induction of cited conditional expressions. No label for a kind of claim.
//! Aligned trees supply the operators. A parent retains the words between
//! its children and the children's sorts, never their particular spelling,
//! magnitude or depth. The chart shares subtrees by (extent, nonterminal).
use crate::align::{tokens, Token};
use crate::quantity::quantity;
use crate::source_text::{PassageText, SourceText};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    ops::Range,
};

pub mod alternatives;
pub mod cells;
mod choices;
mod expression;
mod graph;
pub mod history;
pub mod image;
mod layout;
mod ordinal;
mod structure;
pub mod synthesis;
mod terms;
pub use layout::{Layout, Review};
pub use terms::{Site, Terms};
pub mod separate;
pub use graph::{
    Awards, Clock, Difference, Failure, Flow, Graph, Key as FlowKey, Requirement, Violation,
};
mod relative;
pub mod schedule;
pub use expression::{Bindings, Statement, ValueExpr};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Symbol {
    Word(String),
    Node(String),
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Production {
    output: String,
    action: Vec<String>,
    parts: Vec<Symbol>,
}
#[derive(Default)]
struct Position {
    next: BTreeMap<Symbol, usize>,
    complete: Vec<usize>,
    resume: Vec<usize>,
}
pub struct Grammar {
    productions: Vec<Production>,
    trie: Vec<Position>,
    version: [u8; 32],
}
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone)]
struct Key {
    start: usize,
    stop: usize,
    kind: String,
}
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone)]
enum Derivation {
    Literal,
    Relative(usize),
    Apply(usize, Vec<usize>),
}
struct Entry {
    key: Key,
    alternatives: BTreeSet<Derivation>,
}

/// The scored object is an entire derivation. Multiple analyses of the
/// same substring remain alternatives and every occurrence keeps its site.
pub struct Forest<'a> {
    grammar: &'a Grammar,
    page: usize,
    source: &'a SourceText<'a>,
    words: Vec<Range<usize>>,
    entries: Vec<Entry>,
    relative: Vec<relative::Relative>,
    index: BTreeMap<Key, usize>,
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Prefix {
    at: usize,
    state: usize,
    args: Vec<usize>,
}

// Keep the original byte span of every word. Empty layout columns
// following a label do not change its binding. Elsewhere keep a column
// boundary, even when adjacent cells in a row are unpopulated. Tables
// themselves still read unmodified rows and coordinate positions.
fn syntax(raw: &str) -> Vec<Token> {
    let mut prior = "";
    tokens(raw)
        .into_iter()
        .filter(|t| {
            let w = &raw[t.span.clone()];
            if w == "\u{200b}" || w == "|" && matches!(prior, ":" | "|") {
                return false;
            }
            prior = w;
            true
        })
        .collect()
}
fn symbol(s: &str) -> Symbol {
    Symbol::Word(s.to_lowercase())
}
fn byte_range(words: &[Range<usize>], key: &Key) -> Range<usize> {
    words[key.start].start..words[key.stop - 1].end
}

impl Grammar {
    /// Each tree row is [start byte,end byte,category,operation,child IDs].
    /// The raw text layer, declared offsets and digest are checked separately
    /// at archive intake. A literal must always be a captured operand.
    pub fn fit(training: &str) -> Result<Self, String> {
        let mut rules = BTreeSet::new();
        let mut dependencies = BTreeMap::<String, BTreeSet<String>>::new();
        let mut hashes = BTreeSet::new();
        for line in training.lines() {
            let data: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
            let text = data["text"].as_str().ok_or("no training layer")?;
            let raw = text.as_bytes();
            if data["digest"] != crate::safetensors::hex(&Sha256::digest(raw).into()) {
                return Err("changed teaching span".into());
            }
            hashes.insert(Sha256::digest(line.as_bytes()));
            let words = syntax(text);
            let mut nodes = Vec::<Key>::new();
            for row in data["tree"].as_array().ok_or("no aligned tree")? {
                let (a, b, kind, action, children): (
                    usize,
                    usize,
                    String,
                    Vec<String>,
                    Vec<usize>,
                ) = serde_json::from_value(row.clone()).map_err(|e| e.to_string())?;
                let start = words.partition_point(|t| t.span.start < a);
                let stop = words.partition_point(|t| t.span.end <= b);
                if start >= stop
                    || words[start].span.start != a
                    || words[stop - 1].span.end != b
                    || kind.is_empty()
                {
                    return Err(format!("unaddressed {kind} at {a}..{b}"));
                }
                let key = Key {
                    start,
                    stop,
                    kind: kind.clone(),
                };
                if action.as_slice() == ["subtree"] {
                    // Parent-only supervision. A subtree hole has no
                    // production of its own. A real derivation with exactly
                    // this type, including its literals, must fill it.
                    if !children.is_empty() {
                        return Err("nested subtree hole".into());
                    }
                } else if action.as_slice() == ["reference"] {
                    if !children.is_empty() || words[start..stop].iter().any(|w| w.numeric) {
                        return Err("invalid reference hole".into());
                    }
                } else if kind == "number" {
                    if !children.is_empty()
                        || !action.is_empty()
                        || start + 1 != stop
                        || quantity(&text[a..b]).is_none()
                    {
                        return Err("invalid literal mark".into());
                    }
                } else {
                    for op in &action {
                        if let Some(("arg", n)) = op.split_once(':') {
                            let k = n
                                .parse::<usize>()
                                .map_err(|_| "invalid operator argument")?;
                            if k >= children.len() {
                                return Err("argument outside production".into());
                            }
                        }
                    }
                    let mut parts = vec![];
                    let gap = |i: usize, j: usize, parts: &mut Vec<Symbol>| {
                        for t in &words[i..j] {
                            if t.numeric {
                                return Err(format!(
                                    "uncaptured literal in {kind}: {}",
                                    &text[t.span.clone()]
                                ));
                            }
                            parts.push(symbol(&text[t.span.clone()]));
                        }
                        Ok(())
                    };
                    let mut at = start;
                    for i in children {
                        let c = nodes.get(i).ok_or("non-prior child")?;
                        if c.start < at || c.stop > stop {
                            return Err("overlapping or escaping child".into());
                        }
                        gap(at, c.start, &mut parts)?;
                        parts.push(Symbol::Node(c.kind.clone()));
                        at = c.stop;
                    }
                    gap(at, stop, &mut parts)?;
                    if let [Symbol::Node(child)] = parts.as_slice() {
                        dependencies
                            .entry(kind.clone())
                            .or_default()
                            .insert(child.clone());
                    }
                    rules.insert(Production {
                        output: kind,
                        action,
                        parts,
                    });
                }
                nodes.push(key);
            }
        }
        if rules.is_empty() {
            return Err("empty grammar".into());
        }
        // Only unary cycles can fail to consume source tokens.
        for kind in dependencies.keys() {
            let mut seen = BTreeSet::new();
            let mut pending = vec![kind];
            while let Some(parent) = pending.pop() {
                if seen.insert(parent) {
                    for child in dependencies.get(parent).into_iter().flatten() {
                        if child == kind {
                            return Err("recursive derivation without source progress".into());
                        }
                        pending.push(child);
                    }
                }
            }
        }
        let productions = structure::factor(rules);
        let trie = structure::induce(&productions);
        let mut hash = Sha256::new().chain_update(b"SemArb:constituents:v1");
        for h in hashes {
            hash.update(h);
        }
        for code in [
            include_str!("formula.rs"),
            include_str!("formula/expression.rs"),
            include_str!("formula/choices.rs"),
            include_str!("formula/relative.rs"),
            include_str!("formula/cells.rs"),
            include_str!("formula/graph.rs"),
            include_str!("formula/image.rs"),
            include_str!("formula/separate.rs"),
            include_str!("formula/terms.rs"),
            include_str!("formula/structure.rs"),
            include_str!("formula/layout.rs"),
            include_str!("formula/ordinal.rs"),
            include_str!("formula/history.rs"),
            include_str!("formula/alternatives.rs"),
            include_str!("formula/schedule.rs"),
            include_str!("align.rs"),
            include_str!("quantity.rs"),
        ] {
            hash.update(Sha256::digest(code.as_bytes()));
        }
        Ok(Self {
            productions,
            trie,
            version: hash.finalize().into(),
        })
    }
    pub fn version(&self) -> [u8; 32] {
        self.version
    }
    pub fn read<'a>(
        &'a self,
        source: &'a SourceText<'a>,
        page: usize,
    ) -> Result<Forest<'a>, String> {
        let raw = source.page(page).ok_or("missing source page")?;
        let ts = syntax(raw);
        let mut aliases = relative::changes(raw, &ts, self, page);
        let mut out = Forest {
            grammar: self,
            page,
            source,
            words: ts.iter().map(|t| t.span.clone()).collect(),
            entries: vec![],
            index: BTreeMap::new(),
            relative: Vec::new(),
        };
        // Right-to-left starts mean a later constituent has already reached
        // closure. Only a newly discovered left corner can restart this row.
        let mut by_start = vec![Vec::<usize>::new(); ts.len()];
        for start in (0..ts.len()).rev() {
            let mut q = VecDeque::from([Prefix {
                at: start,
                state: 0,
                args: vec![],
            }]);
            if ts[start].numeric {
                let (id, _) = out.insert(
                    Key {
                        start,
                        stop: start + 1,
                        kind: "number".into(),
                    },
                    Derivation::Literal,
                );
                by_start[start].push(id);
            }
            if let Some(labels) = aliases.remove(&start) {
                for (stop, kind, r) in labels {
                    let k = out.relative.len();
                    out.relative.push(r);
                    let (id, fresh) =
                        out.insert(Key { start, stop, kind }, Derivation::Relative(k));
                    if fresh {
                        by_start[start].push(id);
                    }
                }
            }
            while let Some(p) = q.pop_front() {
                let here = &self.trie[p.state];
                for &state in &here.resume {
                    q.push_back(Prefix {
                        state,
                        at: p.at,
                        args: p.args.clone(),
                    });
                }
                for &id in &here.complete {
                    let name = &self.productions[id].output;
                    // A local declaration supplies the referent of a learned
                    // variable, not a second independent measurement.
                    if p.args.is_empty()
                        && out
                            .index
                            .get(&Key {
                                start,
                                stop: p.at,
                                kind: name.clone(),
                            })
                            .is_some_and(|&i| {
                                out.entries[i].alternatives.iter().any(|d| {
                                    let Derivation::Relative(k) = d else {
                                        return false;
                                    };
                                    let rel = &out.relative[*k];
                                    rel.axis.is_some()
                                        && self.productions[id]
                                            .action
                                            .iter()
                                            .map(String::as_str)
                                            .eq(rel.code.iter().map(|s| {
                                                if s.split_once(':')
                                                    .is_some_and(|(op, _)| op == "input")
                                                {
                                                    "input:return"
                                                } else {
                                                    s.as_str()
                                                }
                                            }))
                                })
                            })
                    {
                        continue;
                    }
                    let (node, fresh) = out.insert(
                        Key {
                            start,
                            stop: p.at,
                            kind: name.clone(),
                        },
                        Derivation::Apply(id, p.args.clone()),
                    );
                    if fresh {
                        by_start[start].push(node);
                        if let Some(&state) = self.trie[0].next.get(&Symbol::Node(name.clone())) {
                            q.push_back(Prefix {
                                at: p.at,
                                state,
                                args: vec![node],
                            });
                        }
                    }
                }
                if p.at == ts.len() || here.next.is_empty() {
                    continue;
                }
                if !ts[p.at].numeric {
                    if let Some(&state) = here.next.get(&symbol(&raw[ts[p.at].span.clone()])) {
                        q.push_back(Prefix {
                            at: p.at + 1,
                            state,
                            args: p.args.clone(),
                        });
                    }
                }
                for &i in &by_start[p.at] {
                    let k = &out.entries[i].key;
                    if let Some(&state) = here.next.get(&Symbol::Node(k.kind.clone())) {
                        let mut args = p.args.clone();
                        args.push(i);
                        q.push_back(Prefix {
                            at: k.stop,
                            state,
                            args,
                        });
                    }
                }
            }
        }
        Ok(out)
    }
}
impl Forest<'_> {
    fn insert(&mut self, key: Key, d: Derivation) -> (usize, bool) {
        let n = self.entries.len();
        let i = *self.index.entry(key.clone()).or_insert(n);
        if i == n {
            self.entries.push(Entry {
                key,
                alternatives: BTreeSet::new(),
            });
        }
        self.entries[i].alternatives.insert(d);
        (i, i == n)
    }
    pub fn matches<'a>(&'a self, kind: &'a str) -> impl Iterator<Item = usize> + 'a {
        self.index
            .iter()
            .filter(move |(k, _)| k.kind == kind)
            .map(|(_, i)| *i)
    }
    pub fn span(&self, i: usize) -> Range<usize> {
        byte_range(&self.words, &self.entries[i].key)
    }
    pub fn cite(&self, i: usize) -> Result<PassageText, String> {
        self.source
            .cite(self.page, self.span(i))
            .map_err(|e| e.to_string())
    }
    pub fn coverage(&self, i: usize) -> usize {
        let k = &self.entries[i].key;
        k.stop - k.start
    }
    pub fn alternatives(&self, i: usize) -> usize {
        self.entries[i].alternatives.len()
    }
    /// Maximal constituents of a requested type. Nested subexpressions
    /// remain accessible through matches/cite and the derivation forest.
    pub fn maximal(&self, kind: &str) -> Vec<usize> {
        let mut hits: Vec<_> = self.matches(kind).collect();
        hits.sort_by_key(|&i| {
            let k = &self.entries[i].key;
            (k.start, std::cmp::Reverse(k.stop))
        });
        let mut consumed = 0;
        hits.retain(|&i| {
            let stop = self.entries[i].key.stop;
            if stop <= consumed {
                false
            } else {
                consumed = stop;
                true
            }
        });
        hits
    }
    /// A parsed prefix is not a payment. This check belongs on a complete
    /// source clause (a caller with stronger layout evidence can supply that
    /// exact span to whole). Operators may start on the following line.
    pub fn complete(&self, i: usize) -> bool {
        let k = &self.entries[i].key;
        let Some(next) = self.words.get(k.stop) else {
            return true;
        };
        let raw = self.source.page(self.page).expect("addressed page");
        let previous = &self.words[k.stop - 1];
        let punctuation = |s: &str| matches!(s, "." | ";" | "!");
        let after = &raw[next.clone()];
        if matches!(
            after,
            "+" | "-" | "×" | "x" | "=" | "/" | "−" | "÷" | "," | "[" | "("
        ) {
            return false;
        }
        punctuation(&raw[previous.clone()])
            || punctuation(after)
            || raw[previous.end..next.start].split_once('\n').is_some()
    }
    pub fn whole(&self, kind: &str, span: Range<usize>) -> Result<usize, String> {
        self.matches(kind)
            .find(|&i| self.span(i) == span)
            .ok_or_else(|| format!("no complete {kind} derivation on {span:?}"))
    }
}
