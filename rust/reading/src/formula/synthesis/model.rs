//! Learn shared parameterized subprograms and distill a sparse structural
//! classifier. The artifact contains no historical constants or answers.
//! The hot read is a sum of feature weights followed by direct instantiation.
use super::*;
use serde_json::json;
use sha2::{Digest, Sha256};
type Features = BTreeSet<String>;
type Vector = BTreeMap<String, i64>;
fn score(w: &Vector, x: &Features) -> i64 {
    if w.len() < x.len() {
        w.iter()
            .filter(|(s, _)| x.contains(*s))
            .map(|(_, v)| *v)
            .sum()
    } else {
        x.iter().filter_map(|s| w.get(s)).sum()
    }
}
fn update(w: &mut Vector, x: &Features, step: i64) {
    for f in x {
        *w.entry(f.clone()).or_default() += step
    }
}

/// Dictionary entries name complete subexpressions, never arbitrary byte
/// substrings. Argument numbers are local to a jointly bound program. No
/// issuer, asset, price, payoff family or source name occurs in the codebook.
#[derive(Default)]
struct Library {
    definitions: Vec<Vec<String>>,
}
fn arity(s: &str) -> usize {
    match s {
        "neg" => 1,
        "choose" => 3,
        "mul" | "add" | "eq" | "lt" | "le" | "min" | "max" | "pay" => 2,
        _ => 0,
    }
}
fn spans(row: &[String]) -> Vec<(usize, usize)> {
    let mut stack = vec![];
    let mut parts = vec![];
    for (i, s) in row.iter().enumerate() {
        let mut begin = i;
        for _ in 0..arity(s) {
            begin = stack.pop().expect("teacher stack");
        }
        stack.push(begin);
        if begin < i {
            parts.push((begin, i + 1))
        }
    }
    parts
}
fn substitute(row: &mut Vec<String>, expr: &[String], name: &str) {
    let mut i = 0;
    while i + expr.len() <= row.len() {
        if &row[i..i + expr.len()] == expr {
            row.splice(i..i + expr.len(), [name.to_owned()]);
        }
        i += 1;
    }
}
impl Library {
    /// Greedy two-part description length, in instruction words. Each
    /// accepted abstraction must pay for its body and its dictionary entry.
    fn learn(rows: &mut [Vec<String>]) -> Self {
        let mut lib = Self::default();
        loop {
            let mut counts = BTreeMap::<Vec<String>, usize>::new();
            for row in rows.iter() {
                for (a, b) in spans(row) {
                    *counts.entry(row[a..b].to_vec()).or_default() += 1;
                }
            }
            let Some((_, best)) = counts
                .into_iter()
                .filter_map(|(expr, n)| {
                    let saved = n * (expr.len() - 1);
                    let cost = expr.len() + 1;
                    if saved > cost {
                        Some((saved - cost, expr))
                    } else {
                        None
                    }
                })
                .max()
            else {
                break;
            };
            let name = format!("use:{}", lib.definitions.len());
            for row in rows.iter_mut() {
                substitute(row, &best, &name)
            }
            lib.definitions.push(best);
        }
        lib
    }
    fn length(&self, recipe: &Recipe) -> usize {
        let mut rows = recipe.ops.clone();
        for (i, body) in self.definitions.iter().enumerate() {
            let name = format!("use:{i}");
            for row in &mut rows {
                substitute(row, body, &name)
            }
        }
        rows.iter().map(Vec::len).sum::<usize>() + recipe.units.len()
    }
    fn expand(&self, row: &[String]) -> Result<Vec<String>, String> {
        let mut result = vec![];
        let mut pending = row
            .iter()
            .rev()
            .map(|s| (self.definitions.len(), s))
            .collect::<Vec<_>>();
        while let Some((limit, s)) = pending.pop() {
            if let Some(("use", id)) = s.split_once(':') {
                let i = id.parse::<usize>().map_err(|_| "invalid abstraction")?;
                if i >= limit {
                    return Err("cyclic or unknown abstraction".into());
                }
                pending.extend(self.definitions[i].iter().rev().map(|op| (i, op)));
            } else {
                result.push(s.clone())
            }
        }
        Ok(result)
    }
}

struct Lesson {
    source: Source,
    programs: Vec<Bound>,
    trials: Vec<Trial>,
    conflict: bool,
    keys: Vec<FlowKey>,
}
#[derive(Default)]
pub struct Training {
    lessons: BTreeMap<Vec<Vec<u8>>, Lesson>,
}
impl Training {
    /// Infer the observed inventory from the *union* of labeled awards,
    /// not a successfully parsed sentence or the first realized row.
    /// Obligations never triggered in these trials still need independent
    /// governing evidence; use add with that explicit inventory.
    pub fn induce(&mut self, source: Source, trials: &[Trial]) -> Result<Solutions, String> {
        let keys = trials
            .iter()
            .flat_map(|t| t.awards.keys().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        self.add(source, &keys, trials)
    }
    pub fn add(
        &mut self,
        source: Source,
        keys: &[FlowKey],
        trials: &[Trial],
    ) -> Result<Solutions, String> {
        if self.lessons.contains_key(&source.identity) {
            return Err("repeat source: merge or revoke its trials first".into());
        }
        self.replace(source, keys, trials)
    }
    /// Incorporate only an independently labelled history. A duplicate
    /// contributes no extra weight. A disagreement withdraws the old
    /// lesson; a refuted minimal tree must not suppress a larger solution.
    pub fn refine(&mut self, source: &Source, trial: Trial) -> Result<Solutions, String> {
        let previous = self.lessons.get(&source.identity).ok_or("unknown source")?;
        let mut keys = previous.keys.clone();
        let mut trials = previous.trials.clone();
        for k in trial.awards.keys() {
            if !keys.contains(k) {
                keys.push(k.clone())
            }
        }
        if !trials.contains(&trial) {
            trials.push(trial)
        }
        self.replace(source.clone(), &keys, &trials)
    }
    fn replace(
        &mut self,
        source: Source,
        keys: &[FlowKey],
        trials: &[Trial],
    ) -> Result<Solutions, String> {
        // A contradicted *label* cannot refute a program. Keep it in
        // the source history for revision, withdrawing both gradients.
        let conflict = trials.iter().enumerate().any(|(i, t)| {
            trials[..i]
                .iter()
                .any(|other| other.history == t.history && other.awards != t.awards)
        });
        let result = if conflict {
            Err("conflicting execution labels".into())
        } else {
            Solutions::synthesize(&source, keys, trials)
        };
        let programs = match &result {
            Ok(solution) => solution.programs.clone(),
            Err(_) => vec![],
        };
        self.lessons.insert(
            source.identity.clone(),
            Lesson {
                source,
                programs,
                trials: trials.to_vec(),
                conflict,
                keys: keys.to_vec(),
            },
        );
        result
    }
    pub fn revoke(&mut self, source: &Source) -> bool {
        self.lessons.remove(&source.identity).is_some()
    }
    pub fn fit(&self, epochs: usize) -> Result<Model, String> {
        let lessons = self
            .lessons
            .values()
            .filter(|l| !l.programs.is_empty())
            .collect::<Vec<_>>();
        if epochs == 0 || lessons.is_empty() {
            return Err("empty training schedule".into());
        }
        // Learn a structural prior across independent layers. A document
        // with thousands of equiparses counts once, not thousands of
        // times. A shared program pays its definition cost only once.
        let mut counts: BTreeMap<&Recipe, usize> = BTreeMap::new();
        for l in &lessons {
            for r in l
                .programs
                .iter()
                .map(|b| &b.recipe)
                .collect::<BTreeSet<_>>()
            {
                *counts.entry(r).or_default() += 1;
            }
        }
        let seeds = lessons
            .iter()
            .copied()
            .map(|l| {
                l.programs
                    .iter()
                    .map(|b| &b.recipe)
                    .min_by_key(|r| (std::cmp::Reverse(counts[r]), r.units.len(), *r))
                    .expect("nonempty synthesis")
            })
            .collect::<Vec<_>>();
        let mut rows = seeds
            .into_iter()
            .flat_map(|r| r.ops.clone())
            .collect::<Vec<_>>();
        let prior = Library::learn(&mut rows);
        let cost = counts
            .iter()
            .map(|(&r, &n)| {
                // Integer upper code length per use, in instruction words.
                let length = prior.length(r);
                (r, (length.div_ceil(n), length, std::cmp::Reverse(n)))
            })
            .collect::<BTreeMap<_, _>>();
        let selected = lessons
            .iter()
            .copied()
            .map(|l| {
                let r = l
                    .programs
                    .iter()
                    .map(|b| &b.recipe)
                    .min_by_key(|r| (cost[r], *r))
                    .expect("nonempty synthesis");
                (l, r)
            })
            .collect::<Vec<_>>();
        let recipes = selected
            .iter()
            .map(|(_, r)| (*r).clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let mut model = Model {
            index: Index::default(),
            heads: recipes
                .into_iter()
                .map(|recipe| Head {
                    fields: vec![Vector::new(); recipe.units.len()],
                    recipe,
                    support: vec![],
                })
                .collect(),
        };
        // A normalized support-set head for structure. Unrelated prose
        // cannot strengthen a match merely by increasing document length.
        // The binding heads learn separately, from the actual operand
        // contrasts within each of these connected programs.
        for &(l, r) in &selected {
            let i = model
                .heads
                .binary_search_by_key(&r, |h| &h.recipe)
                .expect("installed class");
            let reference = model.index.push(&l.source.context);
            model.heads[i].support.push((true, reference));
        }
        // Latent structured perceptron: credit one consistent joint parse,
        // not one vote per equivalent derivation or per repeated literal.
        for _ in 0..epochs {
            for &(l, recipe) in &selected {
                let source = &l.source;
                let (index, gold) = l
                    .programs
                    .iter()
                    .filter(|b| &b.recipe == recipe)
                    .map(|b| {
                        let i = model
                            .heads
                            .binary_search_by_key(&&b.recipe, |h| &h.recipe)
                            .expect("installed class");
                        (i, b)
                    })
                    .max_by_key(|(i, b)| {
                        let h = &model.heads[*i];
                        h.fields
                            .iter()
                            .zip(&b.slots)
                            .map(|(w, &k)| score(w, &source.fields[k].context))
                            .sum::<i64>()
                    })
                    .ok_or("empty version space")?;
                for (w, &correct) in model.heads[index].fields.iter_mut().zip(&gold.slots) {
                    let choices = source
                        .fields
                        .iter()
                        .enumerate()
                        .filter(|(_, f)| f.unit == source.fields[correct].unit);
                    let (winner, f) = choices
                        .max_by_key(|(_, f)| score(w, &f.context))
                        .expect("teaching field");
                    if winner != correct || w.is_empty() {
                        if winner != correct {
                            update(w, &f.context, -1);
                        }
                        update(w, &source.fields[correct].context, 1);
                    }
                }
            }
        }
        // Refusals with valid labels are negative examples as well.
        // Penalize only a grounded proposal actually contradicted by
        // independent observations; missing labels supply no gradient.
        for lesson in self.lessons.values().filter(|l| {
            !l.conflict
                && l.programs.is_empty()
                && !l.trials.is_empty()
                && l.trials
                    .iter()
                    .all(|t| t.awards.keys().all(|k| l.keys.contains(k)))
        }) {
            let candidates = model.read(&lesson.source, &lesson.keys)?;
            let reference = model.index.push(&lesson.source.context);
            for candidate in candidates {
                let mut contradicted = false;
                for t in &lesson.trials {
                    if candidate
                        .graph
                        .ports()
                        .iter()
                        .all(|p| t.history.contains_key(*p))
                        && candidate.graph.evaluate(&t.history)? != t.awards
                    {
                        contradicted = true;
                        break;
                    }
                }
                if contradicted {
                    model.heads[candidate.program]
                        .support
                        .push((false, reference));
                }
            }
        }
        for head in &mut model.heads {
            for row in &mut head.fields {
                row.retain(|_, v| *v != 0);
            }
        }
        Ok(model)
    }
}
struct Head {
    recipe: Recipe,
    support: Vec<(bool, usize)>,
    fields: Vec<Vector>,
}
impl Head {
    /// Compare each *whole* structural proposal with both supporting
    /// and refuting documents. Never divide a candidate's score into
    /// probabilities of its edges. Ties are returned to the caller.
    fn similarity(&self, scores: &[i64]) -> i64 {
        let mut yes = 0i64;
        let mut no = 0i64;
        for &(positive, i) in &self.support {
            if positive {
                yes = yes.max(scores[i])
            } else {
                no = no.max(scores[i])
            }
        }
        if no >= yes {
            yes - no
        } else {
            yes
        }
    }
}
// One sparse incidence pass for every prototype, independent of how many
// different readings that prototype supports or refutes.
#[derive(Default)]
struct Index {
    sizes: Vec<usize>,
    by_word: BTreeMap<String, Vec<usize>>,
}
impl Index {
    fn push(&mut self, x: &Features) -> usize {
        let i = self.sizes.len();
        self.sizes.push(x.len());
        for f in x {
            self.by_word.entry(f.clone()).or_default().push(i);
        }
        i
    }
    fn read(&self, x: &Features) -> Result<Vec<i64>, String> {
        let mut overlap = vec![0usize; self.sizes.len()];
        for f in x {
            for &i in self.by_word.get(f).into_iter().flatten() {
                overlap[i] += 1;
            }
        }
        overlap
            .iter()
            .zip(&self.sizes)
            .map(|(&hits, &size)| {
                let hits = u128::try_from(hits).map_err(|_| "overlap")?;
                let union = u128::try_from(size).map_err(|_| "training support")?
                    + u128::try_from(x.len()).map_err(|_| "query support")?
                    - hits;
                if union == 0 {
                    return Err("empty support vector".into());
                }
                i64::try_from((hits << 60) / union).map_err(|_| "similarity overflow".into())
            })
            .collect()
    }
}
pub struct Model {
    index: Index,
    heads: Vec<Head>,
}
/// A slot is one choice shared by all uses. An empty extent reports no
/// matching unit, a multi-site extent preserves a tie. Neither authorizes
/// selecting a lower-scoring site by position or calling a law unique.
pub struct Chart {
    pub predictions: Vec<Prediction>,
    pub unresolved: BTreeMap<usize, Vec<Vec<usize>>>,
}
pub struct Prediction {
    pub graph: Graph,
    pub score: i64,
    pub program: usize,
    pub bindings: Vec<usize>,
}
type Packet = (
    String,
    Vec<Vec<String>>,
    Vec<usize>,
    BTreeMap<String, Vec<usize>>,
    Vec<(
        Vec<String>,
        Vec<Vec<String>>,
        Vec<String>,
        Vec<(bool, usize)>,
        Vec<Vector>,
    )>,
);
impl Model {
    pub fn classes(&self) -> usize {
        self.heads.len()
    }
    /// Canonical dictionary plus trained heads. Decode only at artifact
    /// installation, never during valuation. Shape is part of the digest.
    pub fn bytes(&self) -> Result<Vec<u8>, String> {
        let mut rows = self
            .heads
            .iter()
            .flat_map(|h| h.recipe.ops.clone())
            .collect::<Vec<_>>();
        let lib = Library::learn(&mut rows);
        let mut rows = rows.into_iter();
        let mut heads = vec![];
        for h in &self.heads {
            let code = rows.by_ref().take(h.recipe.ops.len()).collect::<Vec<_>>();
            for (compressed, original) in code.iter().zip(&h.recipe.ops) {
                if lib.expand(compressed)? != *original {
                    return Err("lossy abstraction".into());
                }
            }
            heads.push((
                &h.recipe.ports,
                code,
                &h.recipe.units,
                &h.support,
                &h.fields,
            ));
        }
        serde_json::to_vec(&json!([
            "grounded-programs:1",
            lib.definitions,
            self.index.sizes,
            self.index.by_word,
            heads
        ]))
        .map_err(|e| e.to_string())
    }
    pub fn install(bytes: &[u8], expected: [u8; 32]) -> Result<Self, String> {
        if Sha256::digest(bytes)[..] != expected {
            return Err("wrong student digest".into());
        }
        let (schema, definitions, sizes, by_word, rows): Packet =
            serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        if schema != "grounded-programs:1" || rows.is_empty() {
            return Err("invalid student schema".into());
        }
        let mut counts = vec![0usize; sizes.len()];
        for ids in by_word.values() {
            if ids.windows(2).any(|a| a[0] >= a[1]) {
                return Err("duplicate feature incidence".into());
            }
            for &j in ids {
                *counts.get_mut(j).ok_or("foreign feature")? += 1;
            }
        }
        if counts != sizes {
            return Err("invalid support shape".into());
        }
        let lib = Library { definitions };
        let mut heads = vec![];
        for (ports, code, units, support, fields) in rows {
            if fields.len() != units.len()
                || code.is_empty()
                || code.len() != ports.len()
                || support.iter().any(|(_, i)| *i >= sizes.len())
                || !support.iter().any(|(yes, _)| *yes)
            {
                return Err("invalid binding head".into());
            }
            let ops = code
                .iter()
                .map(|c| lib.expand(c))
                .collect::<Result<Vec<_>, _>>()?;
            heads.push(Head {
                recipe: Recipe { ports, ops, units },
                support,
                fields,
            });
        }
        Ok(Model {
            heads,
            index: Index { sizes, by_word },
        })
    }
    /// Scores are discriminants, not probabilities. A head without a
    /// uniquely grounded operand is not an executable prediction.
    pub fn read(&self, source: &Source, keys: &[FlowKey]) -> Result<Vec<Prediction>, String> {
        Ok(self.chart(source, keys)?.predictions)
    }
    pub fn chart(&self, source: &Source, keys: &[FlowKey]) -> Result<Chart, String> {
        let mut keys = keys.to_vec();
        keys.sort();
        let keys = keys.as_slice();
        let ports = port_types(keys);
        let scores = self.index.read(&source.context)?;
        let mut out = vec![];
        let mut unresolved = BTreeMap::new();
        for (program, h) in self.heads.iter().enumerate() {
            if h.recipe.ports != ports {
                continue;
            }
            let mut extents = vec![];
            for (slot, unit) in h.recipe.units.iter().enumerate() {
                let mut best = None;
                let mut sites = vec![];
                for (k, f) in source
                    .fields
                    .iter()
                    .enumerate()
                    .filter(|(_, f)| &f.unit == unit)
                {
                    let s = score(&h.fields[slot], &f.context);
                    if best.is_none_or(|a| s > a) {
                        best = Some(s);
                        sites.clear()
                    }
                    if best == Some(s) {
                        sites.push(k)
                    }
                }
                extents.push(sites);
            }
            if extents.iter().any(|s| s.len() != 1) {
                unresolved.insert(program, extents);
                continue;
            }
            let slots = extents.into_iter().map(|s| s[0]).collect();
            let bound = Bound {
                recipe: h.recipe.clone(),
                slots,
            };
            let graph = bound.lower(source, keys)?;
            out.push(Prediction {
                graph,
                program,
                score: h.similarity(&scores),
                bindings: bound.slots,
            });
        }
        out.sort_by_key(|x| std::cmp::Reverse(x.score));
        Ok(Chart {
            predictions: out,
            unresolved,
        })
    }
}
