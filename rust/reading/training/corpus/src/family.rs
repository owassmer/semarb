//! Open-vocabulary alignment: what sibling texts share, where they differ, and which declared
//! field each difference writes.
//!
//! The issuer states which listings are siblings: the parents each is declared under (its event,
//! its series, its collection). A family is one parameter of the statements one source makes
//! under one declared parent, or under none; a text joins one family for each parent it is
//! declared under. A family's texts are read in the order they were received, each cut into
//! tokens (`tokens`), and each is matched against the family's templates:
//!
//! - A template is a sequence of literal tokens with slots between some of them. A text matches it
//!   when its tokens are the template's literal runs in order, each run at its earliest place
//!   after the run before, with one token or more in every slot and nothing outside a slot. A
//!   text takes the most specific template it matches (the most literal tokens) among the
//!   templates its family used most recently.
//! - A text that matches none is aligned (a longest common subsequence of tokens) with each of
//!   those templates, and generalizes the one it shares the most literal tokens with, where the
//!   majority rule holds: the two share more tokens than either has apart. Failing that, it is
//!   aligned with the family's recent unmatched texts, and the first with which the majority rule
//!   holds founds a template of the two: the shared tokens are its literals, and every place
//!   either text differs is a slot. A template whose founders do not match it is not founded.
//!
//! Nothing here knows what a number, a date or a name is: a slot is wherever siblings differ. A
//! site (where a text fills each slot) is usable from the text's receipt or the template's,
//! whichever is later, so no text is placed by a template later texts founded. Which declared
//! field a slot writes is a choice the evidence narrows by co-variation: a field stays compatible
//! while, across the distinct pairs of the slot's written value and the field's declared value,
//! each determines the other. That is evidence, not proof, and `none` (the slot writes no declared
//! field) is never ruled out. A choice is written when its compatible subset changes and is fewer
//! than its candidates, so every version carries a gradient. A repeated text (one body) is one
//! observation however many subjects carry it.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use serde::Serialize;

use crate::ledger::Parts;
use crate::record::{
    Alternative, Choice, DeclaredField, Families, FamilyKey, Fill, Name, Receipt, Site, Support, Template,
    ValueConflict, WrittenConflict,
};
use crate::{count, id};

// classified(estimated_band): a bound on the templates and unmatched texts one text is compared with, stated in the manifest
/// How many of a family's most recently used templates, and of its most recent unmatched texts, a
/// text is compared with. The manifest states it beside what it found.
pub const RECENT: usize = 32;

// classified(measured_machine): one alignment's table of 4-byte cells held to 256 MiB on gate-1's 94 GB
/// The most cells one alignment's table may have; a pair of texts longer than that is not aligned,
/// and the manifest counts it.
pub const ALIGNMENT_CELLS: usize = 1 << 26;

const QUESTION: &str = "Which declared field's value does this slot of the template write?";
const PARTITION: &str = "A slot writes the value of at most one declared field of its subject, so exactly one \
candidate holds; none means the slot writes no declared field's value.";
const CRITERION: &str = "A field stays compatible while, across the distinct pairs of the slot's written value and \
the field's declared value in the members that declare it, each determines the other. That is evidence, not proof; \
none is never ruled out.";

/// A text cut into tokens, each a half-open byte range. Whitespace separates tokens and is none.
/// A run of other characters is cut into the characters before its first letter or digit (one
/// token each), the stretch from its first letter or digit to its last (one token), and the
/// characters after it (one token each).
pub fn tokens(text: &str) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut chunk: Vec<(usize, char)> = Vec::new();
    for (at, c) in text.char_indices() {
        if c.is_whitespace() {
            cut(&chunk, &mut out);
            chunk.clear();
        } else {
            chunk.push((at, c));
        }
    }
    cut(&chunk, &mut out);
    out
}

/// Cut one run of non-whitespace characters into its tokens.
fn cut(chunk: &[(usize, char)], out: &mut Vec<(usize, usize)>) {
    let end_of = |i: usize| chunk.get(i).map(|(at, c)| at + c.len_utf8());
    let first = chunk.iter().position(|(_, c)| c.is_alphanumeric());
    let last = chunk.iter().rposition(|(_, c)| c.is_alphanumeric());
    let (Some(first), Some(last)) = (first, last) else {
        for (i, (at, _)) in chunk.iter().enumerate() {
            if let Some(end) = end_of(i) {
                out.push((*at, end));
            }
        }
        return;
    };
    for (i, (at, _)) in chunk.iter().enumerate().take(first) {
        if let Some(end) = end_of(i) {
            out.push((*at, end));
        }
    }
    if let (Some((start, _)), Some(end)) = (chunk.get(first), end_of(last)) {
        out.push((*start, end));
    }
    for (i, (at, _)) in chunk.iter().enumerate().skip(last + 1) {
        if let Some(end) = end_of(i) {
            out.push((*at, end));
        }
    }
}

/// One text of a family, as matching and the evidence need it.
#[derive(Clone)]
pub struct Member {
    pub text: String,
    pub statement: String,
    pub layer: String,
    pub body: String,
    pub received: Receipt,
    pub fields: Vec<DeclaredField>,
    pub source: Option<Name>,
    tokens: Vec<(usize, usize)>,
}

impl Member {
    pub fn new(
        text: String,
        statement: String,
        layer: String,
        body: String,
        received: Receipt,
        fields: Vec<DeclaredField>,
        source: Option<Name>,
    ) -> Self {
        let tokens = tokens(&body);
        Member { text, statement, layer, body, received, fields, source, tokens }
    }

    fn token(&self, i: usize) -> Option<&str> {
        self.tokens.get(i).and_then(|(s, e)| self.body.get(*s..*e))
    }

    fn words(&self) -> Vec<Option<&str>> {
        (0..self.tokens.len()).map(|i| self.token(i)).collect()
    }
}

/// Where a member fills each slot of a template: one byte range per slot, in slot order.
type Fills = Vec<(usize, usize)>;

/// A piece of a template: a literal token, or a slot.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Piece {
    Literal(String),
    Slot,
}

/// One slot's evidence about one candidate field.
#[derive(Default)]
struct Evidence {
    pairs: HashSet<(String, String)>,
    written: HashMap<String, String>,
    values: HashMap<String, String>,
    written_conflicts: u64,
    first_written_conflict: Option<WrittenConflict>,
    value_conflicts: u64,
    first_value_conflict: Option<ValueConflict>,
    /// Once refuted, the pairs are let go and the counts stand as they were then: distinct
    /// written values, distinct declared values, distinct pairs.
    refuted: Option<(u64, u64, u64)>,
}

impl Evidence {
    fn add(&mut self, written: &str, value: &str) {
        if self.refuted.is_some() || !self.pairs.insert((written.to_owned(), value.to_owned())) {
            return;
        }
        match self.written.get(written) {
            Some(other) if other != value => {
                self.written_conflicts += 1;
                if self.first_written_conflict.is_none() {
                    self.first_written_conflict =
                        Some(WrittenConflict { written: written.to_owned(), values: (other.clone(), value.to_owned()) });
                }
            }
            Some(_) => {}
            None => {
                self.written.insert(written.to_owned(), value.to_owned());
            }
        }
        match self.values.get(value) {
            Some(other) if other != written => {
                self.value_conflicts += 1;
                if self.first_value_conflict.is_none() {
                    self.first_value_conflict =
                        Some(ValueConflict { value: value.to_owned(), written: (other.clone(), written.to_owned()) });
                }
            }
            Some(_) => {}
            None => {
                self.values.insert(value.to_owned(), written.to_owned());
            }
        }
        if self.written_conflicts > 0 || self.value_conflicts > 0 {
            self.refuted = Some((count(self.written.len()), count(self.values.len()), count(self.pairs.len())));
            self.pairs = HashSet::new();
            self.written = HashMap::new();
            self.values = HashMap::new();
        }
    }

    fn support(&self) -> Support {
        let (distinct_written, distinct_values, observations) = match self.refuted {
            Some(counts) => counts,
            None => (count(self.written.len()), count(self.values.len()), count(self.pairs.len())),
        };
        Support {
            observations,
            distinct_written,
            distinct_values,
            written_conflicts: self.written_conflicts,
            first_written_conflict: self.first_written_conflict.clone(),
            value_conflicts: self.value_conflicts,
            first_value_conflict: self.first_value_conflict.clone(),
        }
    }
}

/// One slot's evidence, by candidate field, and the version of its choice last written.
#[derive(Default)]
struct Slot {
    fields: BTreeMap<Name, Evidence>,
    observations: u64,
    version: u64,
    last: Option<(Vec<Name>, Vec<Name>)>,
}

/// One template of a family, with its slots' evidence.
struct Shape {
    id: String,
    lineage: String,
    runs: Vec<Vec<String>>,
    leading: bool,
    trailing: bool,
    pieces: Vec<Piece>,
    literals: usize,
    usable_from: Receipt,
    families: Families,
    slots: Vec<Slot>,
    /// The layers observed: one observation per body.
    observed: HashSet<String>,
}

/// One family: its templates, the ones used most recently (first), and its recent unmatched
/// texts, each entry the members that carry one body.
struct Family {
    id: String,
    key: FamilyKey,
    shapes: Vec<Shape>,
    by_skeleton: HashMap<String, usize>,
    recent: VecDeque<usize>,
    pending: VecDeque<Vec<Member>>,
}

#[derive(Debug, Default, Serialize)]
pub struct Stats {
    pub families: u64,
    pub members: u64,
    /// Members that matched a template already founded.
    pub matched: u64,
    pub founded: u64,
    pub generalized: u64,
    pub templates: u64,
    pub sites: u64,
    pub choice_versions: u64,
    /// Members no template placed: pushed out of the recent unmatched texts, or still there at the
    /// end.
    pub unplaced: u64,
    /// Pairs not aligned because their table would pass `ALIGNMENT_CELLS`.
    pub too_long_to_align: u64,
}

impl Stats {
    pub fn absorb(&mut self, other: &Stats) {
        self.families += other.families;
        self.members += other.members;
        self.matched += other.matched;
        self.founded += other.founded;
        self.generalized += other.generalized;
        self.templates += other.templates;
        self.sites += other.sites;
        self.choice_versions += other.choice_versions;
        self.unplaced += other.unplaced;
        self.too_long_to_align += other.too_long_to_align;
    }
}

/// The longest common subsequence of `a` and `b`, as index pairs in order; an entry of `a` that is
/// `None` matches nothing. `None` where the table would pass `ALIGNMENT_CELLS`.
fn common(a: &[Option<&str>], b: &[Option<&str>]) -> Option<Vec<(usize, usize)>> {
    let (n, m) = (a.len(), b.len());
    let width = m + 1;
    let cells = (n + 1).checked_mul(width)?;
    if cells > ALIGNMENT_CELLS {
        return None;
    }
    // table[i * width + j]: the length of the longest common subsequence of a[i..] and b[j..].
    let mut table: Vec<u32> = vec![0; cells];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            let here = i * width + j;
            let same = matches!((a.get(i), b.get(j)), (Some(Some(x)), Some(Some(y))) if x == y);
            table[here] = if same {
                table[(i + 1) * width + j + 1] + 1
            } else {
                table[(i + 1) * width + j].max(table[i * width + j + 1])
            };
        }
    }
    let mut pairs = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < n && j < m {
        let same = matches!((a.get(i), b.get(j)), (Some(Some(x)), Some(Some(y))) if x == y);
        if same && table[i * width + j] == table[(i + 1) * width + j + 1] + 1 {
            pairs.push((i, j));
            i += 1;
            j += 1;
        } else if table[(i + 1) * width + j] >= table[i * width + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    Some(pairs)
}

/// The pieces an alignment makes: the shared tokens of `a` as literals, and a slot wherever either
/// side has something between two shared tokens, before the first or after the last.
fn pieces_of(a: &[Option<&str>], b_len: usize, pairs: &[(usize, usize)]) -> Vec<Piece> {
    let mut out = Vec::new();
    let mut previous: Option<(usize, usize)> = None;
    for &(i, j) in pairs {
        let gap = match previous {
            None => i > 0 || j > 0,
            Some((pi, pj)) => i > pi + 1 || j > pj + 1,
        };
        if gap {
            out.push(Piece::Slot);
        }
        if let Some(Some(word)) = a.get(i) {
            out.push(Piece::Literal((*word).to_owned()));
        }
        previous = Some((i, j));
    }
    let trailing = match previous {
        None => !a.is_empty() || b_len > 0,
        Some((pi, pj)) => pi + 1 < a.len() || pj + 1 < b_len,
    };
    if trailing {
        out.push(Piece::Slot);
    }
    out
}

/// The literal runs of a template's pieces, and whether a slot leads and trails them.
fn runs_of(pieces: &[Piece]) -> (Vec<Vec<String>>, bool, bool, usize) {
    let mut runs: Vec<Vec<String>> = Vec::new();
    let mut current: Vec<String> = Vec::new();
    let mut literals = 0;
    for piece in pieces {
        match piece {
            Piece::Literal(word) => {
                current.push(word.clone());
                literals += 1;
            }
            Piece::Slot => {
                if !current.is_empty() {
                    runs.push(std::mem::take(&mut current));
                }
            }
        }
    }
    if !current.is_empty() {
        runs.push(current);
    }
    let leading = matches!(pieces.first(), Some(Piece::Slot));
    let trailing = matches!(pieces.last(), Some(Piece::Slot));
    (runs, leading, trailing, literals)
}

/// A template's skeleton: its literal tokens and `{k}` for slot `k`, separated by spaces; a literal
/// brace is doubled.
fn skeleton(pieces: &[Piece]) -> String {
    let mut out: Vec<String> = Vec::new();
    let mut slot = 0;
    for piece in pieces {
        match piece {
            Piece::Literal(word) => out.push(word.replace('{', "{{").replace('}', "}}")),
            Piece::Slot => {
                out.push(format!("{{{slot}}}"));
                slot += 1;
            }
        }
    }
    out.join(" ")
}

/// Whether the member's tokens from `at` are `run`.
fn equal_at(m: &Member, at: usize, run: &[String]) -> bool {
    for (k, word) in run.iter().enumerate() {
        if m.token(at + k) != Some(word.as_str()) {
            return false;
        }
    }
    true
}

/// The earliest place at or after `from` where the member's tokens are `run`.
fn earliest(m: &Member, from: usize, run: &[String]) -> Option<usize> {
    let last = m.tokens.len().checked_sub(run.len())?;
    (from..=last).find(|&at| equal_at(m, at, run))
}

/// Where the member fills each slot of the template, as byte ranges in slot order; none where it
/// does not match.
fn fit(shape: &Shape, m: &Member) -> Option<Fills> {
    let n = m.tokens.len();
    let last_run = shape.runs.len().checked_sub(1)?;
    let mut cursor = 0;
    let mut fills = Vec::new();
    for (i, run) in shape.runs.iter().enumerate() {
        let slot_before = i > 0 || shape.leading;
        let at = if !slot_before {
            if !equal_at(m, 0, run) {
                return None;
            }
            0
        } else if i == last_run && !shape.trailing {
            let at = n.checked_sub(run.len())?;
            if at <= cursor || !equal_at(m, at, run) {
                return None;
            }
            at
        } else {
            earliest(m, cursor + 1, run)?
        };
        if slot_before {
            let start = m.tokens.get(cursor)?.0;
            let end = m.tokens.get(at.checked_sub(1)?)?.1;
            fills.push((start, end));
        }
        cursor = at + run.len();
    }
    if shape.trailing {
        if cursor >= n {
            return None;
        }
        fills.push((m.tokens.get(cursor)?.0, m.tokens.get(n.checked_sub(1)?)?.1));
    } else if cursor != n {
        return None;
    }
    Some(fills)
}

/// Whether the majority rule holds: the shared tokens outnumber what each side has apart.
fn majority(shared: usize, apart_a: usize, apart_b: usize) -> bool {
    shared > apart_a && shared > apart_b
}

/// Every family of the texts one bucket holds.
#[derive(Default)]
pub struct Alignment {
    families: HashMap<FamilyKey, Family>,
    pub stats: Stats,
}

/// What founds a template: its pieces, the template it generalizes, the texts that found it, the
/// receipt it is usable from, and the constituting source of its evidence.
struct Founding {
    pieces: Vec<Piece>,
    generalizes: Option<usize>,
    founders: Vec<String>,
    usable_from: Receipt,
    source: Option<Name>,
}

impl Alignment {
    /// Read one member of a family, in the order received.
    pub fn add(&mut self, key: &FamilyKey, m: Member, parts: &mut Parts) -> Result<(), String> {
        self.stats.members += 1;
        if !self.families.contains_key(key) {
            self.stats.families += 1;
            let parent = match &key.parent {
                Some(p) => format!("{}\u{1f}{}", p.registry, p.code),
                None => String::new(),
            };
            let family_id = id(&[
                "family",
                &key.stated_by.origin,
                &key.stated_by.grammar,
                &key.parameter.registry,
                &key.parameter.code,
                &parent,
            ]);
            self.families.insert(
                key.clone(),
                Family {
                    id: family_id,
                    key: key.clone(),
                    shapes: Vec::new(),
                    by_skeleton: HashMap::new(),
                    recent: VecDeque::new(),
                    pending: VecDeque::new(),
                },
            );
        }
        let Some(family) = self.families.get_mut(key) else {
            return Err("a family just made".to_owned());
        };
        let stats = &mut self.stats;
        if let Some((t, fills)) = best_fit(family, &m) {
            stats.matched += 1;
            touch(family, t);
            return place(family, t, &m, &fills, stats, parts);
        }
        if generalize(family, &m, stats, parts)? || pair(family, &m, stats, parts)? {
            return Ok(());
        }
        let pending = &mut family.pending;
        let same_body = pending.iter().position(|entry| entry.first().is_some_and(|first| first.layer == m.layer));
        if let Some(entry) = same_body.and_then(|at| pending.get_mut(at)) {
            entry.push(m);
            return Ok(());
        }
        if pending.len() == RECENT {
            if let Some(dropped) = pending.pop_back() {
                stats.unplaced += count(dropped.len());
            }
        }
        pending.push_front(vec![m]);
        Ok(())
    }

    /// Count the members still unplaced at the end of the bucket.
    pub fn finish(&mut self) {
        for family in self.families.values() {
            for entry in &family.pending {
                self.stats.unplaced += count(entry.len());
            }
        }
    }
}

/// Move a template to the front of its family's recent templates.
fn touch(family: &mut Family, t: usize) {
    family.recent.retain(|&r| r != t);
    family.recent.push_front(t);
    family.recent.truncate(RECENT);
}

/// The most specific recent template the member matches, and its fills.
fn best_fit(family: &Family, m: &Member) -> Option<(usize, Fills)> {
    let mut best: Option<(usize, usize, Fills)> = None;
    for &t in &family.recent {
        let Some(shape) = family.shapes.get(t) else { continue };
        let Some(fills) = fit(shape, m) else { continue };
        if best.as_ref().is_none_or(|(_, literals, _)| shape.literals > *literals) {
            best = Some((t, shape.literals, fills));
        }
    }
    best.map(|(t, _, fills)| (t, fills))
}

/// A template's pieces as an alignment reads them: a literal is its token, a slot matches nothing.
fn readings(pieces: &[Piece]) -> Vec<Option<&str>> {
    pieces
        .iter()
        .map(|p| match p {
            Piece::Literal(word) => Some(word.as_str()),
            Piece::Slot => None,
        })
        .collect()
}

/// Generalize the recent template the member shares the most literal tokens with, where the
/// majority rule holds; whether it did.
fn generalize(family: &mut Family, m: &Member, stats: &mut Stats, parts: &mut Parts) -> Result<bool, String> {
    let words = m.words();
    let mut best: Option<(usize, Vec<Piece>, usize)> = None;
    for &t in &family.recent {
        let Some(shape) = family.shapes.get(t) else { continue };
        let a = readings(&shape.pieces);
        let Some(pairs) = common(&a, &words) else {
            stats.too_long_to_align += 1;
            continue;
        };
        let shared = pairs.len();
        let (Some(lost), Some(extra)) = (shape.literals.checked_sub(shared), words.len().checked_sub(shared)) else {
            return Err("an alignment longer than what it aligns".to_owned());
        };
        if !majority(shared, lost, extra) || best.as_ref().is_some_and(|(_, _, s)| *s >= shared) {
            continue;
        }
        best = Some((t, pieces_of(&a, words.len(), &pairs), shared));
    }
    let Some((t, pieces, _)) = best else { return Ok(false) };
    let founding = Founding {
        pieces,
        generalizes: Some(t),
        founders: vec![m.text.clone()],
        usable_from: m.received.clone(),
        source: m.source.clone(),
    };
    let Some((template, new)) = found(family, founding, &[m], parts)? else { return Ok(false) };
    stats.generalized += 1;
    if new {
        stats.templates += 1;
    }
    touch(family, template);
    let fills = family.shapes.get(template).and_then(|shape| fit(shape, m)).ok_or("a member its template does not fit")?;
    place(family, template, m, &fills, stats, parts)?;
    Ok(true)
}

/// Found a template of the member and the first recent unmatched text the majority rule holds
/// with, and place both; whether it did.
fn pair(family: &mut Family, m: &Member, stats: &mut Stats, parts: &mut Parts) -> Result<bool, String> {
    let words = m.words();
    let mut chosen: Option<(usize, Vec<Piece>)> = None;
    for (at, entry) in family.pending.iter().enumerate() {
        let Some(other) = entry.first() else { continue };
        if other.layer == m.layer {
            continue;
        }
        let a = other.words();
        let Some(pairs) = common(&a, &words) else {
            stats.too_long_to_align += 1;
            continue;
        };
        let shared = pairs.len();
        let (Some(apart_a), Some(apart_b)) = (a.len().checked_sub(shared), words.len().checked_sub(shared)) else {
            return Err("an alignment longer than what it aligns".to_owned());
        };
        if majority(shared, apart_a, apart_b) {
            chosen = Some((at, pieces_of(&a, words.len(), &pairs)));
            break;
        }
    }
    let Some((at, pieces)) = chosen else { return Ok(false) };
    let Some(first) = family.pending.get(at).and_then(|entry| entry.first()).cloned() else {
        return Err("an unmatched text just chosen".to_owned());
    };
    let founding = Founding {
        pieces,
        generalizes: None,
        founders: vec![first.text.clone(), m.text.clone()],
        usable_from: m.received.clone(),
        source: first.source.clone(),
    };
    let Some((template, new)) = found(family, founding, &[&first, m], parts)? else { return Ok(false) };
    let Some(entry) = family.pending.remove(at) else { return Err("an unmatched text just chosen".to_owned()) };
    stats.founded += 1;
    if new {
        stats.templates += 1;
    }
    touch(family, template);
    for member in entry.iter().chain(std::iter::once(m)) {
        let fills =
            family.shapes.get(template).and_then(|shape| fit(shape, member)).ok_or("a founder its template does not fit")?;
        place(family, template, member, &fills, stats, parts)?;
    }
    Ok(true)
}

/// Found a template, or find the family's template of the same skeleton, if every member given
/// fits it; its index, and whether it is new.
fn found(family: &mut Family, founding: Founding, fitting: &[&Member], parts: &mut Parts) -> Result<Option<(usize, bool)>, String> {
    let (runs, leading, trailing, literals) = runs_of(&founding.pieces);
    if runs.is_empty() {
        return Ok(None);
    }
    let sk = skeleton(&founding.pieces);
    if let Some(&t) = family.by_skeleton.get(&sk) {
        let fits = family.shapes.get(t).is_some_and(|shape| fitting.iter().all(|m| fit(shape, m).is_some()));
        return Ok(if fits { Some((t, false)) } else { None });
    }
    let template_id = id(&["template", &family.id, &sk]);
    let lineage = match founding.generalizes.and_then(|g| family.shapes.get(g)) {
        Some(general) => general.lineage.clone(),
        None => template_id.clone(),
    };
    let slots = founding.pieces.iter().filter(|p| matches!(p, Piece::Slot)).count();
    let families = Families {
        sources: founding.source.iter().cloned().collect(),
        parents: family.key.parent.iter().cloned().collect(),
        construction: Some(lineage.clone()),
    };
    let shape = Shape {
        id: template_id.clone(),
        lineage: lineage.clone(),
        runs,
        leading,
        trailing,
        pieces: founding.pieces,
        literals,
        usable_from: founding.usable_from.clone(),
        families: families.clone(),
        slots: (0..slots).map(|_| Slot::default()).collect(),
        observed: HashSet::new(),
    };
    if !fitting.iter().all(|m| fit(&shape, m).is_some()) {
        return Ok(None);
    }
    let generalizes = founding.generalizes.and_then(|g| family.shapes.get(g)).map(|g| g.id.clone());
    parts.templates.put(
        "template",
        &Template {
            id: template_id,
            family: family.key.clone(),
            skeleton: sk.clone(),
            slots: u32::try_from(slots).map_err(|_| "a template of more than 2^32 slots")?,
            generalizes,
            lineage,
            founders: founding.founders,
            usable_from: founding.usable_from,
            families,
        },
    )?;
    family.shapes.push(shape);
    let t = family.shapes.len() - 1;
    family.by_skeleton.insert(sk, t);
    Ok(Some((t, true)))
}

/// Write a member's site in a template, and, for a body the template has not observed, its
/// evidence about every slot.
fn place(
    family: &mut Family,
    t: usize,
    m: &Member,
    fills: &[(usize, usize)],
    stats: &mut Stats,
    parts: &mut Parts,
) -> Result<(), String> {
    let Some(shape) = family.shapes.get_mut(t) else { return Err("a template placed that is not".to_owned()) };
    let usable = (&m.received).max(&shape.usable_from).clone();
    let mut site_fills = Vec::with_capacity(fills.len());
    for (k, &(start, end)) in fills.iter().enumerate() {
        site_fills.push(Fill {
            slot: u32::try_from(k).map_err(|_| "a slot past 2^32")?,
            start: count(start),
            end: count(end),
        });
    }
    parts.sites.put(
        "site",
        &Site {
            id: id(&["site", &m.text, &shape.id]),
            text: m.text.clone(),
            statement: m.statement.clone(),
            template: shape.id.clone(),
            layer: m.layer.clone(),
            fills: site_fills,
            usable_from: usable.clone(),
        },
    )?;
    stats.sites += 1;
    if !shape.observed.insert(m.layer.clone()) {
        return Ok(());
    }
    for (k, &(start, end)) in fills.iter().enumerate() {
        let written = m.body.get(start..end).ok_or("a fill off its body")?;
        let Some(slot) = shape.slots.get_mut(k) else { return Err("a fill of no slot".to_owned()) };
        slot.observations += 1;
        for field in &m.fields {
            slot.fields.entry(field.name.clone()).or_default().add(written, field.value.key());
        }
        choose(shape, k, &usable, stats, parts)?;
    }
    Ok(())
}

/// Write a new version of a slot's choice where its compatible subset changed and leaves a
/// gradient.
fn choose(shape: &mut Shape, k: usize, usable: &Receipt, stats: &mut Stats, parts: &mut Parts) -> Result<(), String> {
    let Some(slot) = shape.slots.get_mut(k) else { return Err("a choice of no slot".to_owned()) };
    let candidates: Vec<Name> = slot.fields.keys().cloned().collect();
    let compatible: Vec<Name> =
        slot.fields.iter().filter(|(_, evidence)| evidence.refuted.is_none()).map(|(name, _)| name.clone()).collect();
    if compatible.len() == candidates.len() {
        return Ok(());
    }
    let now = (candidates, compatible);
    if slot.last.as_ref() == Some(&now) {
        return Ok(());
    }
    slot.version += 1;
    let choice_id = id(&["choice", &shape.id, &k.to_string()]);
    let none = id(&["alternative", &choice_id]);
    let mut alternatives = Vec::with_capacity(now.0.len() + 1);
    let mut compatible_ids = Vec::with_capacity(now.1.len() + 1);
    for (name, evidence) in &slot.fields {
        let alternative = id(&["alternative", &choice_id, &name.registry, &name.code]);
        if evidence.refuted.is_none() {
            compatible_ids.push(alternative.clone());
        }
        alternatives.push(Alternative { id: alternative, states: Some(name.clone()), support: Some(evidence.support()) });
    }
    alternatives.push(Alternative { id: none.clone(), states: None, support: None });
    compatible_ids.push(none);
    parts.choices.put(
        "choice",
        &Choice {
            id: choice_id,
            version: slot.version,
            question: QUESTION.to_owned(),
            template: shape.id.clone(),
            slot: u32::try_from(k).map_err(|_| "a slot past 2^32")?,
            partition: PARTITION.to_owned(),
            criterion: CRITERION.to_owned(),
            candidates: alternatives,
            compatible: compatible_ids,
            observations: slot.observations,
            usable_from: usable.clone(),
            families: shape.families.clone(),
        },
    )?;
    stats.choice_versions += 1;
    slot.last = Some(now);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::tokens;

    fn cut(text: &str) -> Vec<&str> {
        tokens(text).into_iter().map(|(s, e)| &text[s..e]).collect()
    }

    #[test]
    fn a_text_is_cut_at_whitespace_and_at_the_punctuation_around_its_letters_and_digits() {
        assert_eq!(cut("$1,234.56, Dec 9, 2026."), ["$", "1,234.56", ",", "Dec", "9", ",", "2026", "."]);
        assert_eq!(cut("above 68\u{b0} (ET)"), ["above", "68", "\u{b0}", "(", "ET", ")"]);
        assert_eq!(cut("KXHIGHNY-26DEC09-T68 \u{2014} ok"), ["KXHIGHNY-26DEC09-T68", "\u{2014}", "ok"]);
        assert!(cut(" \n\t ").is_empty());
    }
}
