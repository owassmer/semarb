//! Distil native reads into an immutable substitution index. There is no series or issuer
//! key. A substitution changes only typed leaves; all bytes between them must agree.
//! A transported graph is a model hypothesis with its own version and witnesses, NOT a
//! theorem that two clauses mean the same thing. New constructions require induction.
use crate::measurement::calendar::Calendar;
use crate::program::{compile, Node, Program};
use crate::source_text::{PassageText, SourceText};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Site {
    start: usize,
    end: usize,
    kind: String,
    args: BTreeMap<String, usize>,
}

type Graph = BTreeMap<usize, Site>;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Pattern {
    graph: Graph,
    // All lexical material not licensed by an operand stays part of the key.
    fixed: Vec<(usize, String)>,
}

pub struct Transfer {
    pub program: Program,
    pub examples: BTreeSet<[u8; 32]>,
}

/// Lexical partitions index candidates only. Equality, including every unmatched byte,
/// is checked before transporting any graph. Never fold punctuation or case.
struct Shape<'a> {
    raw: &'a str,
    starts: Vec<usize>,
    classes: Vec<u8>,
    key: [u8; 32],
}

impl<'a> Shape<'a> {
    fn of(raw: &'a str, calendar: &Calendar) -> Self {
        let mut starts = Vec::new();
        let mut classes = Vec::new();
        let mut hash = Sha256::new();
        let mut i = 0;
        while i < raw.len() {
            starts.push(i);
            let ch = raw[i..].chars().next().expect("character");
            let mut end = i + ch.len_utf8();
            let kind = if ch.is_ascii_digit() {
                while raw.as_bytes().get(end).is_some_and(u8::is_ascii_digit) {
                    end += 1;
                }
                1
            } else if ch.is_ascii_alphabetic() {
                while raw.as_bytes().get(end).is_some_and(u8::is_ascii_alphabetic) {
                    end += 1;
                }
                let word = &raw[i..end];
                if calendar.months.contains_key(word) {
                    2
                } else if matches!(word, "AM" | "PM") {
                    3
                } else if calendar.offsets.contains_key(word) {
                    4
                } else if word.bytes().all(|b| b.is_ascii_uppercase()) {
                    5
                } else {
                    0
                }
            } else {
                0
            };
            hash.update([kind]);
            if kind == 0 {
                hash.update(&raw.as_bytes()[i..end]);
            }
            classes.push(kind);
            i = end;
        }
        starts.push(i);
        Self {
            raw,
            starts,
            classes,
            key: hash.finalize().into(),
        }
    }
    fn token(&self, i: usize) -> &'a str {
        &self.raw[self.starts[i]..self.starts[i + 1]]
    }
    fn position(&self, range: Range<usize>) -> Result<(usize, usize), String> {
        let get = |at| {
            self.starts
                .binary_search(&at)
                .map_err(|_| "graph boundary splits lexical atom".to_owned())
        };
        Ok((get(range.start)?, get(range.end)?))
    }
}

pub struct Index {
    reader: [u8; 32],
    patterns: BTreeMap<[u8; 32], BTreeMap<Pattern, BTreeSet<[u8; 32]>>>,
    calendar: Calendar,
}

impl Index {
    pub fn new(reader: [u8; 32], calendar: Calendar) -> Self {
        Self {
            reader,
            calendar,
            patterns: BTreeMap::new(),
        }
    }

    pub fn digest(&self) -> [u8; 32] {
        let mut hash = Sha256::new();
        hash.update(self.reader);
        hash.update(self.calendar.digest());
        for (key, group) in &self.patterns {
            hash.update(key);
            for (pattern, sources) in group {
                for (anchor, site) in &pattern.graph {
                    hash.update(format!(
                        "{anchor}:{}:{}:{:?}:{:?};",
                        site.start, site.end, site.kind, site.args
                    ));
                }
                hash.update(format!("{:?}", pattern.fixed));
                for source in sources {
                    hash.update(source);
                }
            }
        }
        hash.finalize().into()
    }

    pub fn learn(
        &mut self,
        source: &SourceText<'_>,
        read: &crate::program::CompiledClause<'_>,
    ) -> Result<(), String> {
        if self.reader != read.version {
            return Err("mixed reader versions".to_owned());
        }
        self.insert(source, read.chart.clause(), &read.programs)
    }

    pub(crate) fn insert(
        &mut self,
        source: &SourceText<'_>,
        clause: &PassageText,
        programs: &[Program],
    ) -> Result<(), String> {
        if programs.is_empty() || programs.iter().any(|p| p.clause() != clause) {
            return Err("unbound induction example".to_owned());
        }
        let raw = source.text_at(clause).map_err(|e| e.to_string())?;
        let shape = Shape::of(raw, &self.calendar);
        let mut patterns = Vec::new();
        let mut mutable = vec![true; shape.classes.len()];
        for program in programs {
            let mut graph = Graph::new();
            let mut allowed = vec![false; shape.classes.len()];
            for (&anchor, node) in program.nodes() {
                let (start, end) = shape.position(
                    source
                        .relative_range(clause, &node.span)
                        .map_err(|e| e.to_string())?,
                )?;
                for (i, flag) in allowed.iter_mut().enumerate().take(end).skip(start) {
                    let class = shape.classes[i];
                    *flag |= match node.kind.as_str() {
                        "literal" | "bounds" => class == 1,
                        "instant" | "clock" => matches!(class, 1..=4),
                        "series" => matches!(class, 1 | 5),
                        _ => false,
                    };
                }
                graph.insert(
                    anchor,
                    Site {
                        start,
                        end,
                        kind: node.kind.clone(),
                        args: node.arguments.clone(),
                    },
                );
            }
            // If one reading treats a token as fixed, varying it cannot discard that reading.
            for (flag, permitted) in mutable.iter_mut().zip(allowed) {
                *flag &= permitted;
            }
            patterns.push(graph);
        }
        let fixed: Vec<_> = mutable
            .iter()
            .enumerate()
            .filter(|(_, variable)| !**variable)
            .map(|(i, _)| (i, shape.token(i).to_owned()))
            .collect();
        let group = self.patterns.entry(shape.key).or_default();
        for graph in patterns {
            group
                .entry(Pattern {
                    graph,
                    fixed: fixed.clone(),
                })
                .or_default()
                .insert(Sha256::digest(raw.as_bytes()).into());
        }
        Ok(())
    }

    pub fn signature(&self, raw: &str) -> [u8; 32] {
        Shape::of(raw, &self.calendar).key
    }
    pub fn candidates(&self, key: &[u8; 32]) -> bool {
        self.patterns.contains_key(key)
    }

    pub fn instantiate(
        &self,
        source: &SourceText<'_>,
        clause: &PassageText,
    ) -> Result<Vec<Transfer>, String> {
        let raw = source.text_at(clause).map_err(|e| e.to_string())?;
        let shape = Shape::of(raw, &self.calendar);
        let Some(group) = self.patterns.get(&shape.key) else {
            return Ok(Vec::new());
        };
        let mut accepted: BTreeMap<&Graph, BTreeSet<_>> = BTreeMap::new();
        for (pattern, sources) in group {
            if pattern
                .fixed
                .iter()
                .all(|(i, value)| *i < shape.classes.len() && shape.token(*i) == value)
            {
                accepted.entry(&pattern.graph).or_default().extend(sources);
            }
        }
        let mut result = Vec::new();
        for (graph, examples) in accepted {
            let mut nodes = BTreeMap::new();
            for (&anchor, site) in graph {
                let start = *shape.starts.get(site.start).ok_or("invalid anchor")?;
                let end = *shape.starts.get(site.end).ok_or("invalid span")?;
                let span = source
                    .subpassage(clause, start..end)
                    .map_err(|e| e.to_string())?;
                if site.kind == "instant" {
                    self.calendar
                        .instants(source.text_at(&span).map_err(|e| e.to_string())?)?;
                }
                nodes.insert(
                    anchor,
                    Node {
                        kind: site.kind.clone(),
                        span,
                        arguments: site.args.clone(),
                    },
                );
            }
            result.push(Transfer {
                program: compile(source, clause.clone(), nodes).map_err(|e| format!("{e:?}"))?,
                examples,
            });
        }
        Ok(result)
    }
}
