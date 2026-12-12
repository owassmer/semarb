//! Sparse, source-conditioned argument alignment. The same numeral in two sentences
//! need not denote the same quantity. Conversely a different question can select
//! another argument of the very same sentence. The feature map is the tensor product
//! of a declaration and a candidate's lexical context, not a product of probabilities.
//! No product codes, source names, dates, settlement labels or magnitudes as features.
use crate::quantity::quantity;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

#[derive(Clone)]
pub(crate) struct Token {
    pub span: Range<usize>,
    form: String,
    pub numeric: bool,
}

// Bytes of signed decimals, grouped digits and mixed fractions remain one
// address. A dash between decimal endpoints stays a separate token.
fn digits(raw: &[u8], mut i: usize) -> usize {
    while raw.get(i).is_some_and(u8::is_ascii_digit) {
        i += 1;
    }
    i
}
fn number(s: &str) -> usize {
    let bytes = s.as_bytes();
    let mut i = digits(bytes, usize::from(matches!(bytes[0], b'-' | b'+')));
    while bytes.get(i) == Some(&b',') && digits(bytes, i + 1) == i + 4 {
        i += 4;
    }
    if bytes.get(i) == Some(&b'.') && digits(bytes, i + 1) > i + 1 {
        return digits(bytes, i + 1);
    }
    let mut slash = i;
    if let Some(dash) = s[i..]
        .chars()
        .next()
        .filter(|c| matches!(c, '-' | '‑' | '‐'))
    {
        slash = digits(bytes, i + dash.len_utf8());
    }
    if bytes.get(slash) == Some(&b'/') && digits(bytes, slash + 1) > slash + 1 {
        return digits(bytes, slash + 1);
    }
    i
}

pub(crate) fn tokens(body: &str) -> Vec<Token> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < body.len() {
        let tail = &body[i..];
        let ch = tail.chars().next().expect("boundary");
        let mut stop = i + ch.len_utf8();
        if ch.is_whitespace() {
            i = stop;
            continue;
        }
        let signed =
            matches!(ch, '-' | '+') && (i == 0 || !body.as_bytes()[i - 1].is_ascii_alphanumeric());
        let numeric = ch.is_ascii_digit()
            || ((signed || ch == '.') && tail.as_bytes().get(1).is_some_and(u8::is_ascii_digit));
        if numeric {
            stop = i + number(tail);
        } else if ch.is_alphabetic() {
            for c in body[stop..].chars().take_while(|c| c.is_alphabetic()) {
                stop += c.len_utf8();
            }
        }
        let form = if numeric {
            "#".into()
        } else {
            body[i..stop].to_lowercase()
        };
        out.push(Token {
            span: i..stop,
            form,
            numeric,
        });
        i = stop;
    }
    out
}

fn fragments(raw: &str, words: &[Token]) -> Vec<Range<usize>> {
    let mut out = Vec::new();
    let mut from = 0;
    for (i, pair) in words.windows(2).enumerate() {
        let gap = &raw[pair[0].span.end..pair[1].span.start];
        if gap.split_once("\n\n").is_some()
            || (matches!(pair[0].form.as_ref(), "." | "!" | "?" | ";") && !gap.is_empty())
        {
            out.push(from..i + 1);
            from = i + 1;
        }
    }
    if from < words.len() {
        out.push(from..words.len());
    }
    out
}

fn bag(words: &[Token]) -> BTreeSet<String> {
    let mut set = BTreeSet::from([String::new()]);
    for w in words {
        set.insert(w.form.clone());
    }
    for pair in words.windows(2) {
        set.insert(format!("{} {}", pair[0].form, pair[1].form));
    }
    set
}

// The boundary is a separate symbol. Two unknown words share the class
// of words absent from training, but neither can ever be a boundary.
#[derive(Clone, Copy, Hash, PartialEq, Eq, PartialOrd, Ord)]
enum Local {
    Bias,
    Word(usize),
    Left(Option<usize>),
    Right(Option<usize>),
    Pair(Option<usize>, usize),
    Next(usize, Option<usize>),
    Triple(Option<usize>, usize, Option<usize>),
}
fn local(ids: &[usize], at: usize) -> [Local; 7] {
    let word = ids[at];
    let left = at.checked_sub(1).map(|i| ids[i]);
    let right = ids.get(at + 1).copied();
    [
        Local::Bias,
        Local::Word(word),
        Local::Left(left),
        Local::Right(right),
        Local::Pair(left, word),
        Local::Next(word, right),
        Local::Triple(left, word, right),
    ]
}
fn numeric_attributes(words: &[Token], at: usize) -> Vec<String> {
    let mut f = Vec::new();
    if words[at].numeric {
        // Include the complete connecting expression between adjacent numbers,
        // independent of the surrounding sentence or their actual values.
        for (side, part) in [("L", &words[..at]), ("R", &words[at + 1..])] {
            for token in bag(part) {
                f.push(format!("{side}:{token}"));
            }
            let between = if side == "L" {
                part.iter().rposition(|t| t.numeric).map(|i| &part[i + 1..])
            } else {
                part.iter().position(|t| t.numeric).map(|i| &part[..i])
            };
            if let Some(link) = between {
                let sequence = link
                    .iter()
                    .map(|t| t.form.as_str())
                    .collect::<Vec<_>>()
                    .join(" ");
                f.push(format!("{side}#{sequence}"));
            }
        }
    }
    f
}

/// Training marks are addressed in UTF-8 bytes. Channel 0 is the explicit null;
/// every unmarked site in the source competes against the marked sites.
pub struct Example<'a> {
    pub question: &'a str,
    pub body: &'a str,
    pub marks: Vec<(Range<usize>, usize)>,
}

const NULL: usize = 0;
struct Event {
    features: Vec<usize>,
    query: usize,
    label: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Tap {
    Left {
        distance: usize,
        token: usize,
    },
    Right {
        neighbor: usize,
        distance: usize,
        token: usize,
    },
}
impl Tap {
    fn fires(self, words: &[usize], i: usize) -> bool {
        match self {
            Self::Left { distance, token } => i >= distance && words[i - distance] == token,
            Self::Right {
                neighbor,
                distance,
                token,
            } => {
                distance < words.len() - i
                    && words[i + 1] == neighbor
                    && words[i + distance] == token
            }
        }
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Feature {
    Local(Local),
    Numeric(String),
    Distant(usize, Tap),
}

pub(crate) struct Head<const N: usize> {
    queries: Vec<BTreeSet<String>>,
    atoms: HashMap<String, usize>,
    local: HashMap<Local, usize>,
    numeric: HashMap<String, usize>,
    taps: Vec<Vec<(Tap, usize)>>,
    // One vector per distinct question. Rows that vanish identically over
    // every query are removed only AFTER learning, never by score threshold.
    coefficients: Vec<Vec<[i64; N]>>,
    numbers: bool,
}

fn contexts(raw: &str, words: &[Token], numbers: bool, mut visit: impl FnMut(Range<usize>, usize)) {
    for part in fragments(raw, words) {
        for i in part.clone() {
            if words[i].numeric == numbers {
                visit(part.clone(), i);
            }
        }
    }
}

fn training_features(words: &[Token], ids: &[usize], at: usize, antecedents: bool) -> Vec<Feature> {
    let mut out = local(ids, at)
        .into_iter()
        .map(Feature::Local)
        .collect::<Vec<_>>();
    out.extend(
        numeric_attributes(words, at)
            .into_iter()
            .map(Feature::Numeric),
    );
    if !words[at].numeric {
        for (offset, &token) in ids[at + 1..].iter().enumerate() {
            out.push(Feature::Distant(
                ids[at],
                Tap::Right {
                    neighbor: ids[at + 1],
                    distance: offset + 1,
                    token,
                },
            ));
        }
    }
    if antecedents {
        for (offset, &token) in ids[..at].iter().rev().enumerate() {
            out.push(Feature::Distant(
                ids[at],
                Tap::Left {
                    distance: offset + 1,
                    token,
                },
            ));
        }
    }
    out
}

pub(crate) struct Chart<const N: usize> {
    pub tokens: Vec<Token>,
    pub sites: Vec<(usize, [i64; N])>,
}

fn add<const N: usize>(sum: &mut [i64; N], v: &[i64; N], coefficient: i64) {
    for (s, t) in sum.iter_mut().zip(v) {
        *s += coefficient * t;
    }
}
fn overlap(a: &BTreeSet<String>, b: &BTreeSet<String>) -> i64 {
    i64::try_from(a.intersection(b).count()).expect("addressable feature count")
}

impl<const N: usize> Head<N> {
    #[cfg(feature = "encoder")]
    pub fn fit(training: &[Example<'_>], numbers: bool, epochs: usize) -> Result<Self, String> {
        Self::fit_scoped(training, numbers, false, epochs)
    }
    pub fn fit_scoped(
        training: &[Example<'_>],
        numbers: bool,
        antecedents: bool,
        epochs: usize,
    ) -> Result<Self, String> {
        let mut queries = Vec::new();
        let mut events = Vec::new();
        let mut index = BTreeMap::new();
        let mut atoms = HashMap::new();
        for example in training {
            let words = tokens(example.body);
            let features = bag(&tokens(example.question));
            let query = match queries.iter().position(|v| *v == features) {
                Some(i) => i,
                None => {
                    let i = queries.len();
                    queries.push(features);
                    i
                }
            };
            let mut marks = BTreeMap::new();
            for (span, label) in &example.marks {
                let raw = example
                    .body
                    .get(span.clone())
                    .ok_or("foreign training span")?;
                if *label == 0
                    || *label >= N
                    || marks.insert((span.start, span.end), *label).is_some()
                    || (numbers && quantity(raw).is_none())
                {
                    return Err(format!("invalid role or token {raw:?}"));
                }
            }
            let ids = words
                .iter()
                .map(|w| {
                    let id = atoms.len();
                    *atoms.entry(w.form.clone()).or_insert(id)
                })
                .collect::<Vec<_>>();
            contexts(example.body, &words, numbers, |part, i| {
                let attrs = training_features(
                    &words[part.clone()],
                    &ids[part.clone()],
                    i - part.start,
                    antecedents,
                );
                let span = &words[i].span;
                let label = match marks.remove(&(span.start, span.end)) {
                    Some(channel) => channel,
                    None => NULL,
                };
                let features = attrs
                    .into_iter()
                    .map(|name| {
                        let n = index.len();
                        *index.entry(name).or_insert(n)
                    })
                    .collect();
                events.push(Event {
                    features,
                    query,
                    label,
                });
            });
            if !marks.is_empty() {
                return Err(format!("unaddressed marks: {marks:?}"));
            }
        }
        if !(0..N).all(|label| events.iter().any(|e| e.label == label)) {
            return Err("untrained relation channel".into());
        }
        let mut coefficients = vec![vec![[0; N]; queries.len()]; index.len()];
        let gram: Vec<Vec<_>> = queries
            .iter()
            .map(|a| queries.iter().map(|b| overlap(a, b)).collect())
            .collect();
        // Margin perceptron. Sort the curriculum at the caller by evidence rather
        // than arrival. All ties, including ties with null, incur an update.
        let mut mistakes = 0;
        for _ in 0..epochs {
            mistakes = 0;
            for e in &events {
                let mut sum = [0; N];
                for &i in &e.features {
                    for (v, &weight) in coefficients[i].iter().zip(&gram[e.query]) {
                        add(&mut sum, v, weight);
                    }
                }
                let rival = (0..N)
                    .filter(|&k| k != e.label)
                    .max_by_key(|&k| sum[k])
                    .ok_or("one channel")?;
                if sum[rival] >= sum[e.label] {
                    mistakes += 1;
                    for &i in &e.features {
                        coefficients[i][e.query][e.label] += 1;
                        coefficients[i][e.query][rival] -= 1;
                    }
                }
            }
            if mistakes == 0 {
                break;
            }
        }
        if mistakes != 0 || epochs == 0 {
            return Err(format!("unseparated training sites: {mistakes}"));
        }
        // Differential control on every fitted layer. Preserve *all* scores,
        // including losing and null channels, before compiling the sparse index.
        #[cfg(test)]
        let dense: Vec<_> = events
            .iter()
            .map(|event| {
                std::array::from_fn::<_, N, _>(|k| {
                    event
                        .features
                        .iter()
                        .map(|i| {
                            coefficients[*i]
                                .iter()
                                .zip(&gram[event.query])
                                .map(|(v, w)| v[k] * w)
                                .sum::<i64>()
                        })
                        .sum::<i64>()
                })
            })
            .collect();
        let mut local = HashMap::new();
        let mut numeric = HashMap::new();
        let mut taps = vec![Vec::new(); atoms.len()];
        let mut live = Vec::new();
        for (feature, i) in index {
            if coefficients[i].iter().flatten().all(|&x| x == 0) {
                continue;
            }
            let row = live.len();
            live.push(std::mem::take(&mut coefficients[i]));
            match feature {
                Feature::Local(name) => {
                    local.insert(name, row);
                }
                Feature::Numeric(s) => {
                    numeric.insert(s, row);
                }
                Feature::Distant(at, tap) => taps[at].push((tap, row)),
            }
        }
        let model = Self {
            queries,
            atoms,
            local,
            numeric,
            taps,
            coefficients: live,
            numbers,
        };
        #[cfg(test)]
        {
            let mut expected = dense.into_iter();
            for e in training {
                for (_, score) in model.read(e.question, e.body).sites {
                    assert_eq!(expected.next(), Some(score));
                }
            }
            assert!(expected.next().is_none());
        }
        Ok(model)
    }

    pub fn read(&self, question: &str, body: &str) -> Chart<N> {
        let features = bag(&tokens(question));
        let weights: Vec<_> = self.queries.iter().map(|q| overlap(q, &features)).collect();
        let mut cache = HashMap::new();
        let words = tokens(body);
        // The class outside the learned vocabulary has no learned taps and
        // never equals a learned word. It still contributes the intercept.
        let ids = words
            .iter()
            .map(|t| match self.atoms.get(&t.form) {
                Some(&id) => id,
                None => self.atoms.len(),
            })
            .collect::<Vec<_>>();
        let mut sites = Vec::with_capacity(words.len());
        contexts(body, &words, self.numbers, |part, i| {
            let mut scores = [0; N];
            let mut apply = |row: usize| {
                let values = &self.coefficients[row];
                if let [v] = values.as_slice() {
                    add(&mut scores, v, weights[0]);
                    return;
                }
                let v = cache.entry(row).or_insert_with(|| {
                    let mut acc = [0; N];
                    for (v, &w) in values.iter().zip(&weights) {
                        add(&mut acc, v, w);
                    }
                    acc
                });
                add(&mut scores, v, 1);
            };
            let at = i - part.start;
            for key in local(&ids[part.clone()], at) {
                if let Some(&row) = self.local.get(&key) {
                    apply(row);
                }
            }
            for key in numeric_attributes(&words[part.clone()], at) {
                if let Some(&row) = self.numeric.get(&key) {
                    apply(row);
                }
            }
            if let Some(taps) = self.taps.get(ids[i]) {
                let local = &ids[part];
                for &(tap, row) in taps {
                    if tap.fires(local, at) {
                        apply(row);
                    }
                }
            }
            sites.push((i, scores));
        });
        Chart {
            tokens: words,
            sites,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn directional_filters_do_not_cross_constituents_or_infer_unknown_neighbors() {
        // The two 'day' tokens occur under the same deadline predicate.
        // Only the following reference distinguishes the two heads.
        let rows = include_str!("../tests/fixtures/combination/training.jsonl");
        let text = rows
            .lines()
            .map(|s| serde_json::from_str::<String>(s).unwrap())
            .find(|s| s.split_whitespace().any(|w| w == "conclusively"))
            .unwrap();
        let deadline = |base: &str| {
            let (_, tail) = text.split_once(base).unwrap();
            let start = text.len() - tail.len() - base.len();
            &text[start..start + base.len()]
        };
        let last = deadline("day after the last");
        let expiry = deadline("day after the\nExpiration");
        let examples = [
            Example {
                question: "",
                body: last,
                marks: vec![(0..3, 1)],
            },
            Example {
                question: "",
                body: expiry,
                marks: vec![(0..3, 2)],
            },
        ];
        let head = Head::<3>::fit_scoped(&examples, false, true, 300).unwrap();
        let scores = |body: &str| head.read("", body).sites[0].1;
        assert_ne!(scores(last), scores(expiry));
        assert_eq!(scores("day after the\n\nlast"), scores("day after the"));
        assert_eq!(
            scores("day after the Unseen"),
            scores("day after the Other")
        );
        assert_ne!(scores("day after the Unseen"), scores(last));
    }
    #[test]
    fn query_dependent_alignment_keeps_both_endpoints() {
        // Numerical example from COMBOFLEX; qualify by the argument sought.
        let body = "$1.00, $0.50, and $0.00";
        let rows = [
            Example {
                question: "highest",
                body,
                marks: vec![(1..5, 1)],
            },
            Example {
                question: "lowest",
                body,
                marks: vec![(19..23, 1)],
            },
        ];
        let head = Head::<2>::fit_scoped(&rows, true, false, 300).unwrap();
        let sites = |q: &str| {
            head.read(q, body)
                .sites
                .into_iter()
                .map(|(_, s)| s[1] > s[0])
                .collect::<Vec<_>>()
        };
        assert_eq!(sites("highest"), [true, false, false]);
        assert_eq!(sites("lowest"), [false, false, true]);
    }
}
