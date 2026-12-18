//! Sibling alignment: what the texts of one family share, where they differ, and which declared
//! field each difference writes, as a function of the family's members alone.
//!
//! A **family** is the set of members a caller files under one key: texts the caller holds to be
//! stated in one form (for the fold, one declared text of the listings a construction declares
//! under the same agreements). Its **representative** is the member whose text has the least
//! SHA-256 digest (between members with one text, the least id), so the set fixes it whatever
//! order the members came in. Every member is aligned to the representative's text, token by token
//! ([`crate::align::tokens`], compared by their bytes): their common head is matched token for
//! token, then their common tail, and between the two the longest common subsequence, each tie
//! broken one fixed way. Matching a common head or tail never costs a match, so an alignment keeps
//! as many matches as any, and it is a function of the two texts; siblings that differ in a few
//! places align in time near their length. Where they differ (the representative's tokens the
//! member leaves unmatched, or the member's tokens between two matches) is a **difference**,
//! placed among the representative's tokens.
//!
//! The family's **slots** are the union of its members' differences: places among the
//! representative's tokens, two that overlap or touch being one. A member **fills** each slot with
//! the bytes of its own text that its alignment places there; where it matches the representative
//! throughout a slot, those are the representative's words in the member's own bytes. Nothing here
//! knows what a number, a date or a name is: a slot is wherever members differ.
//!
//! Which declared field a slot writes is a **choice** the members narrow by co-variation. Over the
//! members that declare a field, the slot's fills and the field's values are paired, and the field
//! stays compatible while each fill goes with one value and each value with one fill. That is
//! evidence, not proof, and `none` (the slot writes no declared field) is never ruled out. A field's
//! support is how many distinct pairs it rests on.
//!
//! Every part of a family (representative, alignments, slots, fills, choices) is a function of its
//! set of members, so the same members make the same family in any order of arrival
//! (`ACCEPTANCE.md` D1). An arrival aligns one text, unless it becomes the representative, which
//! one of n members does with probability 1/n, and then every member is aligned again. A field one
//! member has paired against the one-to-one stays ruled out while members only arrive. On departure,
//! surviving incompatible pairs witness exclusion. Only a change of slots, representative or the
//! loss of an exclusion witness can require checking other members' declarations. A member
//! whose alignment table would exceed the bound its families were made with is held unaligned: it
//! fills no slot, pairs with no field, and is counted.

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

use sha2::{Digest, Sha256};

use crate::align::tokens;

// classified(estimated_band): one alignment's table held to 16 MiB of 4-byte cells, two texts of about 2,048 tokens each; Kalshi's rules texts run to a few hundred
/// The most cells one alignment's table may hold, the bound the fold makes its families with. A
/// member whose table against the representative, between their common head and tail, would hold
/// more is held unaligned.
pub const ALIGNMENT_CELLS: usize = 1 << 22;

/// One member as its caller states it: its id, its text, and the value of each field it declares,
/// by whatever key its caller names fields by. The text and the fields are shared, so a caller
/// that files one listing in several families holds each of them once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member<M, F, V> {
    pub id: M,
    pub text: Arc<str>,
    pub fields: Arc<BTreeMap<F, V>>,
}

/// A slot of a family's template: the representative's tokens it spans (none, where only other
/// members write there) and the representative's bytes there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Slot {
    pub tokens: Range<usize>,
    pub bytes: Range<usize>,
}

/// A family's template: its representative, and its slots in the representative's order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Template<M> {
    pub representative: M,
    pub slots: Vec<Slot>,
}

/// What a change did to a family's template.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TemplateChange<M> {
    /// The template is as it was: the same representative and the same slots.
    Same,
    /// The template is now this one, and the change states every member's fills and every choice.
    Now(Template<M>),
    /// The last member left, and the family is no more.
    Gone,
}

/// What one arrival or departure changed in its family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyDelta<M, F> {
    pub template: TemplateChange<M>,
    /// Each member whose fills changed, with its fill of each slot (a byte range of its own text);
    /// none for a member that left or that is held unaligned.
    pub fills: BTreeMap<M, Option<Vec<Range<usize>>>>,
    /// Each slot whose choice changed, with its compatible fields after the change and the
    /// distinct pairs each rests on.
    pub choices: BTreeMap<usize, BTreeMap<F, usize>>,
}

/// The pairs of one slot's fills and one field's values, while each fill goes with one value and
/// each value with one fill: each fill with its value and how many members state the pair, and
/// each value with its fill.
struct Pairing<V> {
    by_fill: BTreeMap<Vec<u8>, (V, usize)>,
    by_value: BTreeMap<V, Vec<u8>>,
}

impl<V: Ord + Clone> Pairing<V> {
    fn new() -> Self {
        Self {
            by_fill: BTreeMap::new(),
            by_value: BTreeMap::new(),
        }
    }

    /// State the pair once more; false where it breaks the one-to-one.
    fn add(&mut self, fill: &[u8], value: &V) -> bool {
        if let Some((held, count)) = self.by_fill.get_mut(fill) {
            if *held != *value {
                return false;
            }
            *count += 1;
            return true;
        }
        if self.by_value.contains_key(value) {
            return false;
        }
        self.by_fill.insert(fill.to_vec(), (value.clone(), 1));
        self.by_value.insert(value.clone(), fill.to_vec());
        true
    }

    /// Remove one declaration, retaining the pair until its last witness leaves.
    fn retract(&mut self, fill: &[u8], value: &V) -> Result<(), String> {
        let (held, count) = self.by_fill.get_mut(fill).ok_or("missing paired fill")?;
        if *held != *value {
            return Err("inconsistent paired value".into());
        }
        *count = count.checked_sub(1).ok_or("missing pair support")?;
        if *count == 0 {
            self.by_fill.remove(fill);
            self.by_value.remove(value);
        }
        Ok(())
    }

    /// How many distinct pairs it rests on.
    fn support(&self) -> usize {
        self.by_fill.len()
    }
}

/// One slot's pairing with each declared field: none for a field some member paired against the
/// one-to-one. A pairing is held boxed, so a field ruled out costs its key and a word.
type Pairings<F, V> = BTreeMap<F, Option<Box<Pairing<V>>>>;

/// Pair `field`'s `value` with one slot's `fill`.
fn pair<F: Ord + Clone, V: Ord + Clone>(pairings: &mut Pairings<F, V>, field: &F, fill: &[u8], value: &V) {
    if let Some(held) = pairings.get_mut(field) {
        if held.as_mut().is_some_and(|pairing| !pairing.add(fill, value)) {
            *held = None;
        }
        return;
    }
    let mut pairing = Pairing::new();
    pairing.add(fill, value);
    pairings.insert(field.clone(), Some(Box::new(pairing)));
}

/// One slot's compatible fields, with the distinct pairs each rests on.
fn choice<F: Ord + Clone, V: Ord + Clone>(pairings: &Pairings<F, V>) -> BTreeMap<F, usize> {
    pairings
        .iter()
        .filter_map(|(field, pairing)| pairing.as_ref().map(|p| (field.clone(), p.support())))
        .collect()
}

/// Take one member's statement of `key` out of `counts`, and the entry if that leaves it empty.
fn lower_count(counts: &mut BTreeMap<(usize, usize), usize>, key: (usize, usize)) -> Result<(), String> {
    let count = counts
        .get_mut(&key)
        .ok_or("a difference the family does not count")?;
    *count -= 1;
    if *count == 0 {
        counts.remove(&key);
    }
    Ok(())
}

/// A text's tokens, as their byte ranges.
fn spans(text: &str) -> Vec<Range<usize>> {
    tokens(text).into_iter().map(|token| token.span).collect()
}

/// A member's alignment to the representative: how many tokens their common head and their
/// common tail each match, token for token, and the (representative, own) token pairs matched
/// between the two.
#[derive(Clone)]
struct Alignment {
    head: usize,
    tail: usize,
    middle: Vec<(usize, usize)>,
}

impl Alignment {
    /// The representative's own: each of its `len` tokens matched to itself.
    fn itself(len: usize) -> Self {
        Self {
            head: len,
            tail: 0,
            middle: Vec::new(),
        }
    }

    /// Every matched (representative, own) token pair, in order, of a representative of
    /// `rep_len` tokens and a member of `own_len`.
    fn pairs(&self, rep_len: usize, own_len: usize) -> Vec<(usize, usize)> {
        let mut out: Vec<(usize, usize)> = (0..self.head).map(|k| (k, k)).collect();
        out.extend(self.middle.iter().copied());
        out.extend((0..self.tail).map(|k| (rep_len - self.tail + k, own_len - self.tail + k)));
        out
    }
}

/// How two texts' tokens align, compared by their bytes: their common head token for token, then
/// their common tail, and between the two the longest common subsequence, in which equal heads
/// match and, of two ways that keep as many matches, `a`'s token is passed over first. The result
/// is a function of the two texts. `None` when the table between the head and the tail would hold
/// more than `cells` cells.
fn align(
    a_text: &[u8],
    a: &[Range<usize>],
    b_text: &[u8],
    b: &[Range<usize>],
    cells: usize,
) -> Option<Alignment> {
    let same = |i: usize, j: usize| a_text[a[i].clone()] == b_text[b[j].clone()];
    let mut head = 0;
    while head < a.len() && head < b.len() && same(head, head) {
        head += 1;
    }
    let mut tail = 0;
    while head + tail < a.len()
        && head + tail < b.len()
        && same(a.len() - 1 - tail, b.len() - 1 - tail)
    {
        tail += 1;
    }
    let (n, m) = (a.len() - head - tail, b.len() - head - tail);
    let width = m.checked_add(1)?;
    let size = n.checked_add(1)?.checked_mul(width)?;
    if size > cells {
        return None;
    }
    // table[i * width + j]: how many matches a's and b's tokens from head + i and head + j keep
    // before the tail.
    let mut table: Vec<u32> = vec![0; size];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            table[i * width + j] = if same(head + i, head + j) {
                table[(i + 1) * width + j + 1] + 1
            } else {
                table[(i + 1) * width + j].max(table[i * width + j + 1])
            };
        }
    }
    let mut middle = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < n && j < m {
        if same(head + i, head + j) {
            middle.push((head + i, head + j));
            i += 1;
            j += 1;
        } else if table[(i + 1) * width + j] >= table[i * width + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    Some(Alignment { head, tail, middle })
}

/// Where a member's text differs from the representative's, as places among the representative's
/// tokens: each run between two matches (or before the first, or past the last) in which either
/// text has a token the other does not match.
fn differences(matches: &[(usize, usize)], rep_len: usize, own_len: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let (mut rep, mut own) = (0, 0);
    for (r, o) in matches
        .iter()
        .copied()
        .chain(std::iter::once((rep_len, own_len)))
    {
        if r > rep || o > own {
            out.push((rep, r));
        }
        rep = r + 1;
        own = o + 1;
    }
    out
}

/// The union of the differences counted, two that overlap or touch being one place.
fn union(differences: &BTreeMap<(usize, usize), usize>) -> Vec<(usize, usize)> {
    let mut out: Vec<(usize, usize)> = Vec::new();
    for &(start, end) in differences.keys() {
        if let Some(last) = out.last_mut() {
            if start <= last.1 {
                last.1 = last.1.max(end);
                continue;
            }
        }
        out.push((start, end));
    }
    out
}

/// The bytes of tokens `start..end`; where that is no token, the empty place after token
/// `start - 1` (or before the first).
fn span(tokens: &[Range<usize>], start: usize, end: usize) -> Range<usize> {
    if start < end {
        tokens[start].start..tokens[end - 1].end
    } else if start == 0 {
        0..0
    } else {
        tokens[start - 1].end..tokens[start - 1].end
    }
}

/// A member's fill of the slot `(start, end)`: its own tokens after the last match before the slot
/// and before the first match at or past its end.
fn fill(matches: &[(usize, usize)], own: &[Range<usize>], (start, end): (usize, usize)) -> Range<usize> {
    let before = matches.partition_point(|&(r, _)| r < start);
    let after = matches.partition_point(|&(r, _)| r < end);
    let first = if before == 0 {
        0
    } else {
        matches[before - 1].1 + 1
    };
    let last = if after < matches.len() {
        matches[after].1
    } else {
        own.len()
    };
    span(own, first, last)
}

/// The slots whose choice differs between `before` and `after`, as they are after.
fn changed<F: Clone + PartialEq>(
    before: &[BTreeMap<F, usize>],
    after: &[BTreeMap<F, usize>],
) -> BTreeMap<usize, BTreeMap<F, usize>> {
    after
        .iter()
        .enumerate()
        .filter(|(k, now)| before.get(*k) != Some(*now))
        .map(|(k, now)| (k, now.clone()))
        .collect()
}

/// A member as its family holds it.
struct Held<F, V> {
    text: Arc<str>,
    digest: [u8; 32],
    /// How many tokens its text has.
    length: usize,
    fields: Arc<BTreeMap<F, V>>,
    shared: Option<Arc<BTreeMap<F, V>>>,
    /// Its alignment to the representative; none while it is held unaligned.
    aligned: Option<Alignment>,
    /// Its fill of each slot, a byte range of its own text, while it is aligned.
    fills: Vec<Range<usize>>,
}

/// Pair each field a member declares with its fill of each slot.
fn pair_member<F: Ord + Clone, V: Ord + Clone>(
    pairings: &mut [Pairings<F, V>],
    held: &Held<F, V>,
) -> Result<(), String> {
    for (k, range) in held.fills.iter().enumerate() {
        let bytes = held
            .text
            .as_bytes()
            .get(range.clone())
            .ok_or("a fill outside its member's text")?;
        let slot = pairings.get_mut(k).ok_or("a slot the family does not have")?;
        for (field, value) in held.fields.iter().chain(held.shared.iter().flat_map(|m| m.iter())) {
            pair(slot, field, bytes, value);
        }
    }
    Ok(())
}

/// One family: its members, its template and its choices.
pub struct Family<M, F, V> {
    members: BTreeMap<M, Held<F, V>>,
    /// Every member by its text's digest; the first is the representative.
    order: BTreeSet<([u8; 32], M)>,
    /// Every aligned member's differences from the representative, each with how many members
    /// have it.
    differences: BTreeMap<(usize, usize), usize>,
    /// The union of the differences.
    slots: Vec<(usize, usize)>,
    /// For each slot, its pairing with each declared field.
    pairings: Vec<Pairings<F, V>>,
    /// After a withdrawal, two surviving members can certify a disagreement.
    /// Their fills and fields are immutable until they leave or the template moves.
    conflicts: BTreeMap<usize, BTreeMap<F, (M, M)>>,
    /// For each slot, how many aligned fills lack a numeric token. This
    /// statistic never participates in alignment or field compatibility.
    nonnumeric: Vec<usize>,
}

impl<M: Ord + Clone, F: Ord + Clone, V: Ord + Clone> Family<M, F, V> {
    fn new() -> Self {
        Self {
            members: BTreeMap::new(),
            order: BTreeSet::new(),
            differences: BTreeMap::new(),
            slots: Vec::new(),
            pairings: Vec::new(),
            conflicts: BTreeMap::new(),
            nonnumeric: Vec::new(),
        }
    }

    /// The representative's id.
    pub fn representative(&self) -> Option<&M> {
        self.order.first().map(|(_, id)| id)
    }

    /// Every member's id, in order.
    pub fn ids(&self) -> impl Iterator<Item = &M> {
        self.members.keys()
    }

    /// A member's text.
    pub fn text<Q: Ord + ?Sized>(&self, id: &Q) -> Option<&str>
    where
        M: Borrow<Q>,
    {
        self.members.get(id).map(|held| &*held.text)
    }

    /// The template: the representative, and its tokens and bytes at each slot.
    pub fn template(&self) -> Option<Template<M>> {
        let id = self.representative()?;
        let rep = self.members.get(id)?;
        let tokens = spans(&rep.text);
        Some(Template {
            representative: id.clone(),
            slots: self
                .slots
                .iter()
                .map(|&(start, end)| Slot {
                    tokens: start..end,
                    bytes: span(&tokens, start, end),
                })
                .collect(),
        })
    }

    /// A member's fill of each slot, while it is held aligned.
    pub fn fills<Q: Ord + ?Sized>(&self, id: &Q) -> Option<&[Range<usize>]>
    where
        M: Borrow<Q>,
    {
        let held = self.members.get(id)?;
        held.aligned.as_ref().map(|_| held.fills.as_slice())
    }

    /// Each slot's compatible fields, with the distinct pairs each rests on. `none` is always a
    /// candidate and is not listed.
    pub fn choices(&self) -> Vec<BTreeMap<F, usize>> {
        self.pairings.iter().map(choice).collect()
    }

    pub(super) fn nonnumeric(&self) -> &[usize] {
        &self.nonnumeric
    }

    /// How many members the family holds.
    pub fn members(&self) -> usize {
        self.members.len()
    }

    pub fn member_ids(&self) -> impl Iterator<Item = &M> {
        self.members.keys()
    }

    /// How many of its members are held unaligned.
    pub fn unaligned(&self) -> usize {
        self.members
            .values()
            .filter(|held| held.aligned.is_none())
            .count()
    }

    /// The whole family, stated as one change from no family.
    pub fn whole(&self) -> Result<FamilyDelta<M, F>, String> {
        let template = self.template().ok_or("a family with no members")?;
        Ok(FamilyDelta {
            template: TemplateChange::Now(template),
            fills: self
                .members
                .iter()
                .map(|(id, held)| (id.clone(), held.aligned.as_ref().map(|_| held.fills.clone())))
                .collect(),
            choices: self.choices().into_iter().enumerate().collect(),
        })
    }

    /// The representative's token count.
    fn rep_len(&self) -> Result<usize, String> {
        let id = self.representative().ok_or("a family with no members")?;
        let rep = self
            .members
            .get(id)
            .ok_or("a representative the family does not hold")?;
        Ok(rep.length)
    }

    /// The representative's tokens.
    fn rep_tokens(&self) -> Result<Vec<Range<usize>>, String> {
        let id = self.representative().ok_or("a family with no members")?;
        let rep = self
            .members
            .get(id)
            .ok_or("a representative the family does not hold")?;
        Ok(spans(&rep.text))
    }

    /// Member `id`'s alignment to the representative, whose tokens are `rep_tokens`; none past the
    /// bound. The representative matches itself token for token.
    fn aligned_to(
        &self,
        rep_tokens: &[Range<usize>],
        id: &M,
        cells: usize,
    ) -> Result<Option<Alignment>, String> {
        let rep_id = self.representative().ok_or("a family with no members")?;
        let rep = self
            .members
            .get(rep_id)
            .ok_or("a representative the family does not hold")?;
        let own = self
            .members
            .get(id)
            .ok_or("a member the family does not hold")?;
        if rep_id == id {
            return Ok(Some(Alignment::itself(own.length)));
        }
        Ok(align(
            rep.text.as_bytes(),
            rep_tokens,
            own.text.as_bytes(),
            &spans(&own.text),
            cells,
        ))
    }

    /// Hold `member`, which the family does not hold yet.
    fn arrive(&mut self, member: Member<M, F, V>, shared: Option<Arc<BTreeMap<F, V>>>, cells: usize) -> Result<FamilyDelta<M, F>, String> {
        let Member { id, text, fields } = member;
        let digest: [u8; 32] = Sha256::digest(text.as_bytes()).into();
        let length = spans(&text).len();
        self.order.insert((digest, id.clone()));
        self.members.insert(
            id.clone(),
            Held {
                text,
                digest,
                length,
                fields,
                shared,
                aligned: None,
                fills: Vec::new(),
            },
        );
        if self.representative() == Some(&id) {
            return self.realign(cells);
        }
        let aligned = self.aligned_to(&self.rep_tokens()?, &id, cells)?;
        let rep_len = self.rep_len()?;
        let held = self
            .members
            .get_mut(&id)
            .ok_or("a member the family does not hold")?;
        if let Some(alignment) = &aligned {
            let own_len = held.length;
            for place in differences(&alignment.pairs(rep_len, own_len), rep_len, own_len) {
                *self.differences.entry(place).or_insert(0) += 1;
            }
        }
        held.aligned = aligned;
        let slots = union(&self.differences);
        if slots != self.slots {
            self.slots = slots;
            return self.refill();
        }
        let before = self.choices();
        let fills = self.fill_one(&id)?;
        let mut stated = BTreeMap::new();
        stated.insert(id, fills);
        Ok(FamilyDelta {
            template: TemplateChange::Same,
            fills: stated,
            choices: changed(&before, &self.choices()),
        })
    }

    /// Let member `id` go; none when the family does not hold it.
    fn depart(&mut self, id: &M, cells: usize) -> Result<Option<FamilyDelta<M, F>>, String> {
        let was_representative = self.representative() == Some(id);
        let rep_len = self.rep_len();
        let Some(held) = self.members.remove(id) else {
            return Ok(None);
        };
        self.order.remove(&(held.digest, id.clone()));
        let mut gone = BTreeMap::new();
        gone.insert(id.clone(), None);
        if self.members.is_empty() {
            self.differences.clear();
            self.slots.clear();
            self.pairings.clear();
            self.conflicts.clear();
            self.nonnumeric.clear();
            return Ok(Some(FamilyDelta {
                template: TemplateChange::Gone,
                fills: gone,
                choices: BTreeMap::new(),
            }));
        }
        if was_representative {
            let mut delta = self.realign(cells)?;
            delta.fills.insert(id.clone(), None);
            return Ok(Some(delta));
        }
        if let Some(alignment) = &held.aligned {
            let rep_len = rep_len?;
            for place in differences(&alignment.pairs(rep_len, held.length), rep_len, held.length) {
                lower_count(&mut self.differences, place)?;
            }
        }
        let slots = union(&self.differences);
        if slots != self.slots {
            self.slots = slots;
            let mut delta = self.refill()?;
            delta.fills.insert(id.clone(), None);
            return Ok(Some(delta));
        }
        // The slots and every surviving member's fills stand. Only the
        // departing member's fields can lose support or regain compatibility.
        let before = self.choices();
        for (n, range) in self.nonnumeric.iter_mut().zip(&held.fills) {
            if !tokens(&held.text[range.clone()]).iter().any(|t| t.numeric) {
                *n = n.checked_sub(1).ok_or("missing nonnumeric fill")?;
            }
        }
        self.retract(id, &held)?;
        Ok(Some(FamilyDelta {
            template: TemplateChange::Same,
            fills: gone,
            choices: changed(&before, &self.choices()),
        }))
    }

    /// Member `id`'s fills under the slots as they are, and its pairs with each declared field.
    fn fill_one(&mut self, id: &M) -> Result<Option<Vec<Range<usize>>>, String> {
        let rep_len = self.rep_len()?;
        let held = self
            .members
            .get_mut(id)
            .ok_or("a member the family does not hold")?;
        let Some(alignment) = &held.aligned else {
            held.fills = Vec::new();
            return Ok(None);
        };
        let matches = alignment.pairs(rep_len, held.length);
        let own = spans(&held.text);
        held.fills = self
            .slots
            .iter()
            .map(|&slot| fill(&matches, &own, slot))
            .collect();
        for (n, range) in self.nonnumeric.iter_mut().zip(&held.fills) {
            *n += usize::from(!tokens(&held.text[range.clone()]).iter().any(|t| t.numeric));
        }
        pair_member(&mut self.pairings, held)?;
        Ok(Some(held.fills.clone()))
    }

    fn retract(&mut self, id: &M, held: &Held<F, V>) -> Result<(), String> {
        for (k, range) in held.fills.iter().enumerate() {
            let fill = held.text.as_bytes().get(range.clone()).ok_or("a fill outside its text")?;
            let slot = self.pairings.get_mut(k).ok_or("missing slot")?;
            for (field, value) in held.fields.iter().chain(held.shared.iter().flat_map(|m| m.iter())) {
                if let Some(pairing) = slot.get_mut(field).ok_or("missing paired field")? {
                    pairing.retract(fill, value)?;
                    if pairing.support() == 0 {
                        slot.remove(field);
                    }
                    continue;
                }
                let excluded = self.conflicts.entry(k).or_default();
                if excluded.get(field).is_some_and(|(a, b)| a != id && b != id) {
                    continue;
                }
                excluded.remove(field);
                // First withdrawal since exclusion, or a witness itself left.
                // Stop at the first surviving counterexample in this column.
                let mut remaining = Pairing::new();
                let statements = self.members.iter().rev().filter_map(|(other, member)| {
                    let span = member.fills.get(k)?;
                    Some((other, &member.text.as_bytes()[span.clone()], member.fields.get(field).or_else(|| member.shared.as_ref()?.get(field))?))
                });
                for (other, bytes, stated) in statements.clone() {
                    if !remaining.add(bytes, stated) {
                        let (rival, _, _) = statements.clone().find(|(_, b, v)| {
                            (*b == bytes) != (*v == stated)
                        }).ok_or("a conflict without a witness")?;
                        excluded.insert(field.clone(), (other.clone(), rival.clone()));
                        break;
                    }
                }
                if !excluded.contains_key(field) {
                    if remaining.support() == 0 {
                        slot.remove(field);
                    } else {
                        slot.insert(field.clone(), Some(Box::new(remaining)));
                    }
                }
            }
        }
        Ok(())
    }

    /// Every member's fills and every slot's pairs, derived again from the alignments held; the
    /// whole family is stated.
    fn refill(&mut self) -> Result<FamilyDelta<M, F>, String> {
        self.conflicts.clear();
        self.pairings = self.slots.iter().map(|_| BTreeMap::new()).collect();
        self.nonnumeric = vec![0; self.slots.len()];
        let ids: Vec<M> = self.members.keys().cloned().collect();
        for id in &ids {
            self.fill_one(id)?;
        }
        self.whole()
    }

    /// Every member aligned to the representative again, as when the representative changes.
    fn realign(&mut self, cells: usize) -> Result<FamilyDelta<M, F>, String> {
        let rep_len = self.rep_len()?;
        let rep_tokens = self.rep_tokens()?;
        let ids: Vec<M> = self.members.keys().cloned().collect();
        let mut counted = BTreeMap::new();
        for id in &ids {
            let aligned = self.aligned_to(&rep_tokens, id, cells)?;
            let held = self
                .members
                .get_mut(id)
                .ok_or("a member the family does not hold")?;
            if let Some(alignment) = &aligned {
                let own_len = held.length;
                for place in differences(&alignment.pairs(rep_len, own_len), rep_len, own_len) {
                    *counted.entry(place).or_insert(0) += 1;
                }
            }
            held.aligned = aligned;
        }
        self.differences = counted;
        self.slots = union(&self.differences);
        self.refill()
    }
}

/// Every family a caller files members under, by key.
pub struct Families<K, M, F, V> {
    cells: usize,
    families: BTreeMap<K, Family<M, F, V>>,
}

impl<K: Ord + Clone, M: Ord + Clone, F: Ord + Clone, V: Ord + Clone> Families<K, M, F, V> {
    /// No families yet. Each alignment may hold at most `cells` cells ([`ALIGNMENT_CELLS`] in the
    /// fold).
    pub fn new(cells: usize) -> Self {
        Self {
            cells,
            families: BTreeMap::new(),
        }
    }

    /// The family under `key`, while it holds a member.
    pub fn family(&self, key: &K) -> Option<&Family<M, F, V>> {
        self.families.get(key)
    }

    /// File `member` under `key`. A member the family already holds under that id is stated again:
    /// it leaves, and arrives as it is now stated.
    pub fn add(&mut self, key: K, member: Member<M, F, V>) -> Result<FamilyDelta<M, F>, String> {
        self.add_shared(key, member, None)
    }

    /// Additional fields are disjoint from the local ones. Each field still
    /// contributes independently on arrival, realignment and departure.
    pub(super) fn add_shared(
        &mut self, key: K, member: Member<M, F, V>, shared: Option<Arc<BTreeMap<F, V>>>,
    ) -> Result<FamilyDelta<M, F>, String> {
        let cells = self.cells;
        let family = self.families.entry(key).or_insert_with(Family::new);
        if !family.members.contains_key(&member.id) {
            return family.arrive(member, shared, cells);
        }
        let template = family.template();
        let before = family.choices();
        let id = member.id.clone();
        family.depart(&id, cells)?.ok_or("the family does not hold this member")?;
        family.arrive(member, shared, cells)?;
        if family.template() != template {
            return family.whole();
        }
        let mut stated = BTreeMap::new();
        stated.insert(id.clone(), family.fills(&id).map(<[Range<usize>]>::to_vec));
        Ok(FamilyDelta {
            template: TemplateChange::Same,
            fills: stated,
            choices: changed(&before, &family.choices()),
        })
    }

    /// Let member `id` of the family under `key` go. Refused when that family does not hold it.
    pub fn remove<Q: Ord + ?Sized>(&mut self, key: &K, id: &Q) -> Result<FamilyDelta<M, F>, String>
    where
        M: Borrow<Q>,
    {
        let cells = self.cells;
        let family = self
            .families
            .get_mut(key)
            .ok_or("no family is filed under this key")?;
        let member = family
            .members
            .get_key_value(id)
            .map(|(member, _)| member.clone())
            .ok_or("the family does not hold this member")?;
        let delta = family
            .depart(&member, cells)?
            .ok_or("the family does not hold this member")?;
        if family.members() == 0 {
            self.families.remove(key);
        }
        Ok(delta)
    }
}

#[path = "root/family.rs"]
mod root;

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use super::{FamilyDelta, Families, Member, TemplateChange, ALIGNMENT_CELLS};

    fn member(id: &str, text: &str, fields: &[(&str, &str)]) -> Member<String, String, String> {
        Member {
            id: id.to_owned(),
            text: Arc::from(text),
            fields: Arc::new(
                fields
                    .iter()
                    .map(|(field, value)| ((*field).to_owned(), (*value).to_owned()))
                    .collect(),
            ),
        }
    }

    fn props() -> Vec<Member<String, String, String>> {
        vec![
            member(
                "a",
                "Will Caleb Williams throw for over 200 yards on Dec 14?",
                &[("player", "caleb"), ("line", "200"), ("stat", "passing")],
            ),
            member(
                "b",
                "Will Kyle Monangai rush for over 50 yards on Dec 14?",
                &[("player", "kyle"), ("line", "50"), ("stat", "rushing")],
            ),
            member(
                "c",
                "Will Caleb Williams throw for over 250 yards on Dec 14?",
                &[("player", "caleb"), ("line", "250"), ("stat", "passing")],
            ),
            member(
                "d",
                "Will D'Andre Swift rush for over 60 yards on Dec 14?",
                &[("player", "dandre"), ("line", "60"), ("stat", "rushing")],
            ),
            member(
                "e",
                "Will Kyle Monangai rush for over 1,000 yards on Dec 14?",
                &[("player", "kyle"), ("line", "1000"), ("stat", "rushing")],
            ),
            member(
                "f",
                "Will Caleb Williams throw for over 200 yards on Dec 14, overtime included?",
                &[("player", "caleb"), ("line", "200"), ("stat", "passing")],
            ),
        ]
    }

    fn key() -> String {
        "family".to_owned()
    }

    fn built(members: &[Member<String, String, String>], cells: usize) -> Families<String, String, String, String> {
        let mut families = Families::new(cells);
        for m in members {
            families.add(key(), m.clone()).expect("a member is filed");
        }
        families
    }

    fn whole(families: &Families<String, String, String, String>) -> FamilyDelta<String, String> {
        let family = families.family(&key()).expect("the family holds members");
        let mut cold = vec![0usize; family.choices().len()];
        for id in family.ids() {
            if let Some(fills) = family.fills(id) {
                let text = family.text(id).expect("a held text");
                for (count, fill) in cold.iter_mut().zip(fills) {
                    *count += usize::from(!crate::align::tokens(&text[fill.clone()]).iter().any(|t| t.numeric));
                }
            }
        }
        assert_eq!(cold, family.nonnumeric());
        family.whole().expect("the family is stated whole")
    }

    /// Every order of `n` indices.
    fn permutations(n: usize) -> Vec<Vec<usize>> {
        if n == 0 {
            return vec![Vec::new()];
        }
        let mut out = Vec::new();
        for shorter in permutations(n - 1) {
            for at in 0..=shorter.len() {
                let mut order = shorter.clone();
                order.insert(at, n - 1);
                out.push(order);
            }
        }
        out
    }

    #[test]
    fn recorded_ladder_keeps_numeric_evidence_across_reshapes_and_departures() {
        let reply: serde_json::Value = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_kxhighny_markets_reply.json"
        )).unwrap();
        let mut members = Vec::new();
        let mut families = Families::new(ALIGNMENT_CELLS);
        for row in reply["markets"].as_array().unwrap() {
            let next = member(
                row["ticker"].as_str().unwrap(),
                row["title"].as_str().unwrap(),
                &[("label", row["yes_sub_title"].as_str().unwrap())],
            );
            families.add(key(), next.clone()).unwrap();
            members.push(next);
            whole(&families);
        }
        let mut saw_stable = false;
        let mut saw_reshape = false;
        while members.len() > 1 {
            let departing = members.pop().unwrap();
            let delta = families.remove(&key(), &departing.id).unwrap();
            saw_stable |= delta.template == TemplateChange::Same;
            saw_reshape |= matches!(delta.template, TemplateChange::Now(_));
            let current = whole(&families);
            if saw_reshape && saw_stable || members.len() == 1 {
                assert_eq!(current, whole(&built(&members, ALIGNMENT_CELLS)));
                if saw_reshape && saw_stable {
                    break;
                }
            }
        }
        assert!(saw_stable && saw_reshape);
    }

    #[test]
    fn recorded_departures_recheck_lost_witnesses_and_keep_duplicate_support() {
        let reply: serde_json::Value = serde_json::from_str(include_str!(
            "../../tests/fixtures/kalshi_kxhighny_markets_reply.json"
        )).unwrap();
        let mut members: Vec<_> = reply["markets"].as_array().unwrap().iter().map(|row| {
            let label = row["yes_sub_title"].as_str().unwrap();
            let event = row["event_ticker"].as_str().unwrap();
            member(row["ticker"].as_str().unwrap(), label, &[("label", label), ("event", event)])
        }).collect();
        let mut held = Families::new(ALIGNMENT_CELLS);
        for member in members.clone() {
            let mut fields = member.fields.as_ref().clone();
            let shared = fields.split_off("label");
            held.add_shared(key(), Member { fields: Arc::new(fields), ..member }, Some(Arc::new(shared))).unwrap();
        }
        assert_eq!(whole(&held), whole(&built(&members, ALIGNMENT_CELLS)));
        let mut saw_conflict = false;
        let mut lost_witness = false;
        while members.len() > 1 {
            let family = held.family(&key()).unwrap();
            let witness = family.conflicts.values().flat_map(|fields| fields.values()).next();
            let index = match witness {
                Some((a, b)) => {
                    saw_conflict = true;
                    let id = if family.representative() == Some(a) { b } else { a };
                    members.iter().position(|m| &m.id == id).unwrap()
                }
                None => members.iter().position(|m| Some(&m.id) != family.representative()).unwrap(),
            };
            let removed_witness = witness.is_some();
            let departing = members.remove(index);
            let delta = held.remove(&key(), &departing.id).unwrap();
            lost_witness |= removed_witness && delta.template == TemplateChange::Same;
            assert_eq!(whole(&held), whole(&built(&members, ALIGNMENT_CELLS)));
        }
        assert!(saw_conflict && lost_witness);
    }

    #[test]
    fn the_same_members_make_the_same_family_in_any_order() {
        let all = props();
        let expected = whole(&built(&all, ALIGNMENT_CELLS));
        let orders = permutations(all.len());
        assert_eq!(orders.len(), 720);
        for order in orders {
            let members: Vec<Member<String, String, String>> =
                order.iter().map(|&k| all[k].clone()).collect();
            assert_eq!(whole(&built(&members, ALIGNMENT_CELLS)), expected, "order {order:?}");
        }
    }

    #[test]
    fn a_departure_leaves_the_family_its_other_members_make() {
        let all = props();
        for (gone, leaving) in all.iter().enumerate() {
            let mut families = built(&all, ALIGNMENT_CELLS);
            families
                .remove(&key(), &leaving.id)
                .expect("a held member leaves");
            let rest: Vec<Member<String, String, String>> = all
                .iter()
                .enumerate()
                .filter(|(k, _)| *k != gone)
                .map(|(_, m)| m.clone())
                .collect();
            assert_eq!(
                whole(&families),
                whole(&built(&rest, ALIGNMENT_CELLS)),
                "without {}",
                leaving.id
            );
        }
    }

    #[test]
    fn a_member_stated_again_is_the_member_as_it_is_now_stated() {
        let all = props();
        let mut families = built(&all, ALIGNMENT_CELLS);
        let amended = member(
            "b",
            "Will Kyle Monangai rush for over 75 yards on Dec 14?",
            &[("player", "kyle"), ("line", "75"), ("stat", "rushing")],
        );
        families
            .add(key(), amended.clone())
            .expect("a member is stated again");
        let now: Vec<Member<String, String, String>> = all
            .iter()
            .map(|m| if m.id == amended.id { amended.clone() } else { m.clone() })
            .collect();
        assert_eq!(whole(&families), whole(&built(&now, ALIGNMENT_CELLS)));
    }

    #[test]
    fn a_slot_narrows_to_the_field_that_covaries_with_it() {
        let members: Vec<Member<String, String, String>> = ["59", "61", "63", "65"]
            .iter()
            .map(|&strike| {
                member(
                    strike,
                    &format!("Will the high in Central Park on Dec 10 be above {strike}° fahrenheit?"),
                    &[("floor strike", strike), ("unit", "fahrenheit"), ("event", "KXHIGHNY-26DEC10")],
                )
            })
            .collect();
        let families = built(&members, ALIGNMENT_CELLS);
        let family = families.family(&key()).expect("the family holds members");
        let template = family.template().expect("a template");
        assert_eq!(template.slots.len(), 1);
        let mut expected = BTreeMap::new();
        expected.insert("floor strike".to_owned(), 4);
        assert_eq!(family.choices(), vec![expected]);
    }

    #[test]
    fn values_that_do_not_covary_rule_the_field_out() {
        let members = vec![
            member("t59", "Will the high be above 59° on Dec 10?", &[("floor strike", "59")]),
            member("t61", "Will the high be above 61° on Dec 10?", &[("floor strike", "59")]),
            member("t63", "Will the high be above 63° on Dec 10?", &[("floor strike", "63")]),
        ];
        let families = built(&members, ALIGNMENT_CELLS);
        let family = families.family(&key()).expect("the family holds members");
        assert_eq!(family.choices(), vec![BTreeMap::new()]);
    }

    #[test]
    fn a_field_one_member_ruled_out_is_compatible_again_when_it_leaves() {
        let members = vec![
            member("t59", "Will the high be above 59° on Dec 10?", &[("floor strike", "59")]),
            member("t61", "Will the high be above 61° on Dec 10?", &[("floor strike", "59")]),
            member("t63", "Will the high be above 63° on Dec 10?", &[("floor strike", "63")]),
        ];
        let mut families = built(&members, ALIGNMENT_CELLS);
        families
            .remove(&key(), &"t61".to_owned())
            .expect("a held member leaves");
        let family = families.family(&key()).expect("the family holds members");
        let mut expected = BTreeMap::new();
        expected.insert("floor strike".to_owned(), 2);
        assert_eq!(family.choices(), vec![expected]);
    }

    #[test]
    fn a_number_written_otherwise_than_declared_still_covaries() {
        let members = vec![
            member("a", "Will Kyle Monangai rush for over 1,000 yards this season?", &[("line", "1000")]),
            member("b", "Will Kyle Monangai rush for over 850 yards this season?", &[("line", "850")]),
            member("c", "Will Kyle Monangai rush for over 1,200 yards this season?", &[("line", "1200")]),
        ];
        let families = built(&members, ALIGNMENT_CELLS);
        let family = families.family(&key()).expect("the family holds members");
        let mut expected = BTreeMap::new();
        expected.insert("line".to_owned(), 3);
        assert_eq!(family.choices(), vec![expected]);
    }

    #[test]
    fn a_name_fills_a_slot_with_no_grammar_of_names() {
        let members = vec![
            member("a", "Will Caleb Williams win the MVP?", &[("player", "caleb")]),
            member("b", "Will Kyle Monangai win the MVP?", &[("player", "kyle")]),
            member("c", "Will D'Andre Swift win the MVP?", &[("player", "dandre")]),
        ];
        let families = built(&members, ALIGNMENT_CELLS);
        let family = families.family(&key()).expect("the family holds members");
        let template = family.template().expect("a template");
        assert_eq!(template.slots.len(), 1);
        let text = "Will D'Andre Swift win the MVP?";
        let fills = family.fills(&"c".to_owned()).expect("an aligned member");
        assert_eq!(&text[fills[0].clone()], "D'Andre Swift");
        let mut expected = BTreeMap::new();
        expected.insert("player".to_owned(), 3);
        assert_eq!(family.choices(), vec![expected]);
    }

    #[test]
    fn a_shared_head_and_tail_align_without_the_table() {
        // Three long texts that differ in one word: the table between their common head and tail
        // is one token by one, so a bound of four cells aligns all three.
        let words: Vec<String> = (0..300).map(|k| format!("clause{k}")).collect();
        let text = |word: &str| format!("{} {word} {}", words[..150].join(" "), words[150..].join(" "));
        let members = vec![
            member("a", &text("alpha"), &[("line", "1")]),
            member("b", &text("beta"), &[("line", "2")]),
            member("c", &text("gamma"), &[("line", "3")]),
        ];
        let families = built(&members, 4);
        let family = families.family(&key()).expect("the family holds members");
        assert_eq!(family.unaligned(), 0);
        let template = family.template().expect("a template");
        assert_eq!(template.slots.len(), 1);
        let gamma = text("gamma");
        let fills = family.fills(&"c".to_owned()).expect("an aligned member");
        assert_eq!(&gamma[fills[0].clone()], "gamma");
        let mut expected = BTreeMap::new();
        expected.insert("line".to_owned(), 3);
        assert_eq!(family.choices(), vec![expected]);
    }

    #[test]
    fn a_member_past_the_bound_is_held_unaligned_and_counted() {
        let members = vec![
            member("a", "a b c", &[("x", "1")]),
            member("b", "d b e", &[("x", "2")]),
        ];
        let families = built(&members, 4);
        let family = families.family(&key()).expect("the family holds members");
        assert_eq!(family.unaligned(), 1);
        let rep = family
            .representative()
            .expect("a representative")
            .clone();
        let other = if rep == "a" { "b" } else { "a" }.to_owned();
        assert!(family.fills(&other).is_none());
        assert!(family.fills(&rep).is_some());
        assert_eq!(family.template().expect("a template").slots, Vec::new());
    }

    #[test]
    fn the_last_departure_ends_the_family() {
        let mut families = built(&[member("a", "one text", &[])], ALIGNMENT_CELLS);
        let delta = families.remove(&key(), &"a".to_owned()).expect("a held member leaves");
        assert_eq!(delta.template, TemplateChange::Gone);
        assert!(families.family(&key()).is_none());
        assert!(families.remove(&key(), &"a".to_owned()).is_err());
    }
}
