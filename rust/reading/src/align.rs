//! Sparse, source-conditioned argument alignment. The same numeral in two sentences
//! need not denote the same quantity. Conversely a different question can select
//! another argument of the very same sentence. The feature map is the tensor product
//! of a declaration and a candidate's lexical context, not a product of probabilities.
//! No product codes, source names, dates, settlement labels or magnitudes as features.
use crate::quantity::quantity;
use std::collections::{BTreeMap, BTreeSet};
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

// Features distinguish a direct neighbor from a distant qualifier, retaining
// qualifiers at arbitrary distance in the same constituent. Repeated evidence
// and repeated tokens do not change their weight.
fn attributes(words: &[Token], at: usize) -> Vec<String> {
    // Learn a null intercept even for a word with no lexical overlap. Zero
    // features would force every unobserved word to tie every operator.
    let mut f = vec![String::new()];
    let a = &words[at].form;
    let before = if at == 0 { "" } else { &words[at - 1].form };
    let after = if at + 1 == words.len() {
        ""
    } else {
        &words[at + 1].form
    };
    f.extend([
        format!("={a}"),
        format!("<{before}"),
        format!(">{after}"),
        format!("{before}:{a}"),
        format!("{a}/{after}"),
        format!("{before}|{a}|{after}"),
    ]);
    if !words[at].numeric {
        // A shared prefix can introduce different operators. Keep its whole
        // suffix context; no span length cap is imposed by these features.
        for (k, word) in words[at + 1..].iter().enumerate() {
            f.push(format!("prefix:{a}:{after}:{k}:{}", word.form));
        }
    }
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

pub(crate) struct Head<const N: usize> {
    queries: Vec<BTreeSet<String>>,
    index: BTreeMap<String, usize>,
    // Store the query factor in the dual: one coefficient vector per distinct
    // question, not a dense allocation over every possible feature pair.
    coefficients: Vec<Vec<[i64; N]>>,
    numbers: bool,
    antecedents: bool,
}

fn contexts(
    raw: &str,
    words: &[Token],
    numbers: bool,
    antecedents: bool,
    mut visit: impl FnMut(usize, Vec<String>),
) {
    for part in fragments(raw, words) {
        for i in part.clone() {
            if words[i].numeric == numbers {
                let mut attrs = attributes(&words[part.clone()], i - part.start);
                if antecedents {
                    // The same conclusion can follow a different antecedent.
                    // Include the complete left constituent as well as the right.
                    for (offset, token) in words[part.start..i].iter().rev().enumerate() {
                        attrs.push(format!(
                            "antecedent:{}:{offset}:{}",
                            words[i].form, token.form
                        ));
                    }
                }
                visit(i, attrs);
            }
        }
    }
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
            contexts(example.body, &words, numbers, antecedents, |i, attrs| {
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
        Ok(Self {
            queries,
            index,
            coefficients,
            numbers,
            antecedents,
        })
    }

    pub fn read(&self, question: &str, body: &str) -> Chart<N> {
        let features = bag(&tokens(question));
        let weights: Vec<_> = self.queries.iter().map(|q| overlap(q, &features)).collect();
        let mut cache = vec![None; self.coefficients.len()];
        let words = tokens(body);
        let mut sites = Vec::new();
        contexts(body, &words, self.numbers, self.antecedents, |i, attrs| {
            let mut scores = [0; N];
            for name in attrs {
                if let Some(&feat) = self.index.get(&name) {
                    let v = cache[feat].get_or_insert_with(|| {
                        let mut acc = [0; N];
                        for (v, &w) in self.coefficients[feat].iter().zip(&weights) {
                            add(&mut acc, v, w);
                        }
                        acc
                    });
                    add(&mut scores, v, 1);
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
