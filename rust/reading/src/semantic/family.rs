//! Sibling alignment: what the texts of one family share, where they differ, and which declared
//! field each difference writes, as a function of the family's members alone.
//!
//! A **family** is the set of members a caller files under one key: texts the caller holds to be
//! stated in one form (for the fold, the listings its construction finder groups). Its
//! **representative** is the member whose text has the least SHA-256 digest (between members with
//! one text, the least id), so the set fixes it whatever order the members came in. Every member
//! is aligned to the representative's text: the longest common subsequence of their tokens
//! ([`crate::align::tokens`], compared by their bytes), each tie broken one fixed way, so an
//! alignment is a function of the two texts. Where they differ (the representative's tokens the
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
//! members that declare a field, the distinct pairs of the slot's fill and the field's value are
//! compared, and the field stays compatible while each fill goes with one value and each value
//! with one fill. That is evidence, not proof, and `none` (the slot writes no declared field) is
//! never ruled out. A field's support is how many distinct pairs it rests on.
//!
//! Every part of a family (representative, alignments, slots, fills, choices) is a function of its
//! set of members, so the same members make the same family in any order of arrival
//! (`ACCEPTANCE.md` D1). An arrival aligns one text, unless it becomes the representative, which
//! one of n members does with probability 1/n, and then every member is aligned again. Fills and
//! pairs are derived again for every member only when the slots change, and otherwise for the
//! member that came or went. A member whose alignment table would exceed the bound its families
//! were made with is held unaligned: it fills no slot, pairs with no field, and is counted.

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use sha2::{Digest, Sha256};

use crate::align::tokens;

// classified(estimated_band): one alignment's table held to 16 MiB of 4-byte cells, two texts of about 2,048 tokens each; Kalshi's rules texts run to a few hundred
/// The most cells one alignment's table may hold, the bound the fold makes its families with. A
/// member whose table against the representative would hold more is held unaligned.
pub const ALIGNMENT_CELLS: usize = 1 << 22;

/// One member as its caller states it: its id, its text, and the value of each field it declares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member<M, V> {
    pub id: M,
    pub text: String,
    pub fields: BTreeMap<String, V>,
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
pub struct FamilyDelta<M> {
    pub template: TemplateChange<M>,
    /// Each member whose fills changed, with its fill of each slot (a byte range of its own text);
    /// none for a member that left or that is held unaligned.
    pub fills: BTreeMap<M, Option<Vec<Range<usize>>>>,
    /// Each slot whose choice changed, with its compatible fields after the change and the
    /// distinct pairs each rests on.
    pub choices: BTreeMap<usize, BTreeMap<String, usize>>,
}

/// The distinct pairs of one slot's fill and one field's value, each with how many members state
/// it.
struct Relation<V> {
    by_fill: BTreeMap<Vec<u8>, BTreeMap<V, usize>>,
    by_value: BTreeMap<V, BTreeMap<Vec<u8>, usize>>,
}

impl<V: Ord + Clone> Relation<V> {
    fn new() -> Self {
        Self {
            by_fill: BTreeMap::new(),
            by_value: BTreeMap::new(),
        }
    }

    fn add(&mut self, fill: &[u8], value: &V) {
        *self
            .by_fill
            .entry(fill.to_vec())
            .or_insert_with(BTreeMap::new)
            .entry(value.clone())
            .or_insert(0) += 1;
        *self
            .by_value
            .entry(value.clone())
            .or_insert_with(BTreeMap::new)
            .entry(fill.to_vec())
            .or_insert(0) += 1;
    }

    fn remove(&mut self, fill: &[u8], value: &V) -> Result<(), String> {
        lower(&mut self.by_fill, fill, value)?;
        lower(&mut self.by_value, value, fill)
    }

    /// Each fill goes with one value, and each value with one fill.
    fn one_to_one(&self) -> bool {
        self.by_fill.values().all(|values| values.len() == 1)
            && self.by_value.values().all(|fills| fills.len() == 1)
    }

    /// How many distinct pairs it holds.
    fn support(&self) -> usize {
        self.by_fill.values().map(BTreeMap::len).sum()
    }

    fn is_empty(&self) -> bool {
        self.by_fill.is_empty()
    }
}

/// Take one statement of the pair `(a, b)` out of `map`, and every entry that leaves empty.
fn lower<A, B, KA, KB>(
    map: &mut BTreeMap<A, BTreeMap<B, usize>>,
    a: &KA,
    b: &KB,
) -> Result<(), String>
where
    A: Ord + Borrow<KA>,
    B: Ord + Borrow<KB>,
    KA: Ord + ?Sized,
    KB: Ord + ?Sized,
{
    let inner = map.get_mut(a).ok_or("a pair the relation does not hold")?;
    let count = inner.get_mut(b).ok_or("a pair the relation does not hold")?;
    *count -= 1;
    if *count == 0 {
        inner.remove(b);
    }
    if inner.is_empty() {
        map.remove(a);
    }
    Ok(())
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

/// The longest common subsequence of two texts' tokens, compared by their bytes, as the matched
/// (`a`, `b`) token pairs in order. Equal heads match, and of two ways that keep as many matches,
/// `a`'s token is passed over first, so the result is a function of the two texts. `None` when its
/// table would hold more than `cells` cells.
fn align(
    a_text: &[u8],
    a: &[Range<usize>],
    b_text: &[u8],
    b: &[Range<usize>],
    cells: usize,
) -> Option<Vec<(usize, usize)>> {
    let width = b.len().checked_add(1)?;
    let size = a.len().checked_add(1)?.checked_mul(width)?;
    if size > cells {
        return None;
    }
    // table[i * width + j]: how many matches the tokens a[i..] and b[j..] keep.
    let mut table: Vec<u32> = vec![0; size];
    for (i, ai) in a.iter().enumerate().rev() {
        for (j, bj) in b.iter().enumerate().rev() {
            table[i * width + j] = if a_text[ai.clone()] == b_text[bj.clone()] {
                table[(i + 1) * width + j + 1] + 1
            } else {
                table[(i + 1) * width + j].max(table[i * width + j + 1])
            };
        }
    }
    let mut out = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a_text[a[i].clone()] == b_text[b[j].clone()] {
            out.push((i, j));
            i += 1;
            j += 1;
        } else if table[(i + 1) * width + j] >= table[i * width + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    Some(out)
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

/// Each slot's compatible fields, with the distinct pairs each rests on.
fn choice<V: Ord + Clone>(relations: &BTreeMap<String, Relation<V>>) -> BTreeMap<String, usize> {
    relations
        .iter()
        .filter(|(_, relation)| relation.one_to_one())
        .map(|(field, relation)| (field.clone(), relation.support()))
        .collect()
}

/// The slots whose choice differs between `before` and `after`, as they are after.
fn changed(
    before: &[BTreeMap<String, usize>],
    after: &[BTreeMap<String, usize>],
) -> BTreeMap<usize, BTreeMap<String, usize>> {
    after
        .iter()
        .enumerate()
        .filter(|(k, now)| before.get(*k) != Some(*now))
        .map(|(k, now)| (k, now.clone()))
        .collect()
}

/// A member as its family holds it.
struct Held<V> {
    text: String,
    digest: [u8; 32],
    tokens: Vec<Range<usize>>,
    fields: BTreeMap<String, V>,
    /// Its alignment to the representative: the (representative, own) token pairs it matches, in
    /// order. None while it is held unaligned.
    matches: Option<Vec<(usize, usize)>>,
    /// Its fill of each slot, a byte range of its own text, while it is aligned.
    fills: Vec<Range<usize>>,
}

/// One family: its members, its template and its choices.
pub struct Family<M, V> {
    members: BTreeMap<M, Held<V>>,
    /// Every member by its text's digest; the first is the representative.
    order: BTreeSet<([u8; 32], M)>,
    /// Every aligned member's differences from the representative, each with how many members
    /// have it.
    differences: BTreeMap<(usize, usize), usize>,
    /// The union of the differences.
    slots: Vec<(usize, usize)>,
    /// For each slot, each declared field's pairs with its fills.
    relations: Vec<BTreeMap<String, Relation<V>>>,
}

impl<M: Ord + Clone, V: Ord + Clone> Family<M, V> {
    fn new() -> Self {
        Self {
            members: BTreeMap::new(),
            order: BTreeSet::new(),
            differences: BTreeMap::new(),
            slots: Vec::new(),
            relations: Vec::new(),
        }
    }

    /// The representative's id.
    pub fn representative(&self) -> Option<&M> {
        self.order.first().map(|(_, id)| id)
    }

    /// The template: the representative, and its tokens and bytes at each slot.
    pub fn template(&self) -> Option<Template<M>> {
        let id = self.representative()?;
        let rep = self.members.get(id)?;
        Some(Template {
            representative: id.clone(),
            slots: self
                .slots
                .iter()
                .map(|&(start, end)| Slot {
                    tokens: start..end,
                    bytes: span(&rep.tokens, start, end),
                })
                .collect(),
        })
    }

    /// A member's fill of each slot, while it is held aligned.
    pub fn fills(&self, id: &M) -> Option<&[Range<usize>]> {
        let held = self.members.get(id)?;
        held.matches.as_ref().map(|_| held.fills.as_slice())
    }

    /// Each slot's compatible fields, with the distinct pairs each rests on. `none` is always a
    /// candidate and is not listed.
    pub fn choices(&self) -> Vec<BTreeMap<String, usize>> {
        self.relations.iter().map(choice).collect()
    }

    /// How many members the family holds.
    pub fn members(&self) -> usize {
        self.members.len()
    }

    /// How many of its members are held unaligned.
    pub fn unaligned(&self) -> usize {
        self.members
            .values()
            .filter(|held| held.matches.is_none())
            .count()
    }

    /// The whole family, stated as one change from no family.
    pub fn whole(&self) -> Result<FamilyDelta<M>, String> {
        let template = self.template().ok_or("a family with no members")?;
        Ok(FamilyDelta {
            template: TemplateChange::Now(template),
            fills: self
                .members
                .iter()
                .map(|(id, held)| (id.clone(), held.matches.as_ref().map(|_| held.fills.clone())))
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
        Ok(rep.tokens.len())
    }

    /// Member `id`'s matches against the representative; none past the bound. The representative
    /// matches itself token for token.
    fn alignment(&self, id: &M, cells: usize) -> Result<Option<Vec<(usize, usize)>>, String> {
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
            return Ok(Some((0..own.tokens.len()).map(|k| (k, k)).collect()));
        }
        Ok(align(
            rep.text.as_bytes(),
            &rep.tokens,
            own.text.as_bytes(),
            &own.tokens,
            cells,
        ))
    }

    /// Hold `member`, which the family does not hold yet.
    fn arrive(&mut self, member: Member<M, V>, cells: usize) -> Result<FamilyDelta<M>, String> {
        let Member { id, text, fields } = member;
        let digest: [u8; 32] = Sha256::digest(text.as_bytes()).into();
        let spans = tokens(&text).into_iter().map(|token| token.span).collect();
        self.order.insert((digest, id.clone()));
        self.members.insert(
            id.clone(),
            Held {
                text,
                digest,
                tokens: spans,
                fields,
                matches: None,
                fills: Vec::new(),
            },
        );
        if self.representative() == Some(&id) {
            return self.realign(cells);
        }
        let matches = self.alignment(&id, cells)?;
        let rep_len = self.rep_len()?;
        let held = self
            .members
            .get_mut(&id)
            .ok_or("a member the family does not hold")?;
        if let Some(matches) = &matches {
            for place in differences(matches, rep_len, held.tokens.len()) {
                *self.differences.entry(place).or_insert(0) += 1;
            }
        }
        held.matches = matches;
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
    fn depart(&mut self, id: &M, cells: usize) -> Result<Option<FamilyDelta<M>>, String> {
        let was_representative = self.representative() == Some(id);
        let rep_len = self.rep_len();
        let Some(held) = self.members.remove(id) else {
            return Ok(None);
        };
        self.order.remove(&(held.digest, id.clone()));
        if self.members.is_empty() {
            self.differences.clear();
            self.slots.clear();
            self.relations.clear();
            let mut gone = BTreeMap::new();
            gone.insert(id.clone(), None);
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
        if let Some(matches) = &held.matches {
            for place in differences(matches, rep_len?, held.tokens.len()) {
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
        let before = self.choices();
        if held.matches.is_some() {
            for (k, range) in held.fills.iter().enumerate() {
                let bytes = &held.text.as_bytes()[range.clone()];
                let relations = self
                    .relations
                    .get_mut(k)
                    .ok_or("a slot the family does not have")?;
                for (field, value) in &held.fields {
                    let relation = relations
                        .get_mut(field)
                        .ok_or("a field the slot does not pair")?;
                    relation.remove(bytes, value)?;
                    if relation.is_empty() {
                        relations.remove(field);
                    }
                }
            }
        }
        let mut gone = BTreeMap::new();
        gone.insert(id.clone(), None);
        Ok(Some(FamilyDelta {
            template: TemplateChange::Same,
            fills: gone,
            choices: changed(&before, &self.choices()),
        }))
    }

    /// Member `id`'s fills under the slots as they are, and its pairs with each declared field.
    fn fill_one(&mut self, id: &M) -> Result<Option<Vec<Range<usize>>>, String> {
        let held = self
            .members
            .get_mut(id)
            .ok_or("a member the family does not hold")?;
        let Some(matches) = &held.matches else {
            held.fills = Vec::new();
            return Ok(None);
        };
        held.fills = self
            .slots
            .iter()
            .map(|&slot| fill(matches, &held.tokens, slot))
            .collect();
        for (k, range) in held.fills.iter().enumerate() {
            let bytes = &held.text.as_bytes()[range.clone()];
            let relations = self
                .relations
                .get_mut(k)
                .ok_or("a slot the family does not have")?;
            for (field, value) in &held.fields {
                relations
                    .entry(field.clone())
                    .or_insert_with(Relation::new)
                    .add(bytes, value);
            }
        }
        Ok(Some(held.fills.clone()))
    }

    /// Every member's fills and every slot's pairs, derived again from the alignments held; the
    /// whole family is stated.
    fn refill(&mut self) -> Result<FamilyDelta<M>, String> {
        self.relations = self.slots.iter().map(|_| BTreeMap::new()).collect();
        let ids: Vec<M> = self.members.keys().cloned().collect();
        for id in &ids {
            self.fill_one(id)?;
        }
        self.whole()
    }

    /// Every member aligned to the representative again, as when the representative changes.
    fn realign(&mut self, cells: usize) -> Result<FamilyDelta<M>, String> {
        let rep_len = self.rep_len()?;
        let ids: Vec<M> = self.members.keys().cloned().collect();
        let mut counted = BTreeMap::new();
        for id in &ids {
            let matches = self.alignment(id, cells)?;
            let held = self
                .members
                .get_mut(id)
                .ok_or("a member the family does not hold")?;
            if let Some(matches) = &matches {
                for place in differences(matches, rep_len, held.tokens.len()) {
                    *counted.entry(place).or_insert(0) += 1;
                }
            }
            held.matches = matches;
        }
        self.differences = counted;
        self.slots = union(&self.differences);
        self.refill()
    }
}

/// Every family a caller files members under, by key.
pub struct Families<K, M, V> {
    cells: usize,
    families: BTreeMap<K, Family<M, V>>,
}

impl<K: Ord + Clone, M: Ord + Clone, V: Ord + Clone> Families<K, M, V> {
    /// No families yet. Each alignment may hold at most `cells` cells ([`ALIGNMENT_CELLS`] in the
    /// fold).
    pub fn new(cells: usize) -> Self {
        Self {
            cells,
            families: BTreeMap::new(),
        }
    }

    /// The family under `key`, while it holds a member.
    pub fn family(&self, key: &K) -> Option<&Family<M, V>> {
        self.families.get(key)
    }

    /// File `member` under `key`. A member the family already holds under that id is stated again:
    /// it leaves, and arrives as it is now stated.
    pub fn add(&mut self, key: K, member: Member<M, V>) -> Result<FamilyDelta<M>, String> {
        let cells = self.cells;
        let family = self.families.entry(key).or_insert_with(Family::new);
        let template = family.template();
        let before = family.choices();
        let id = member.id.clone();
        let left = family.depart(&id, cells)?;
        let arrived = family.arrive(member, cells)?;
        if left.is_none() {
            return Ok(arrived);
        }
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
    pub fn remove(&mut self, key: &K, id: &M) -> Result<FamilyDelta<M>, String> {
        let cells = self.cells;
        let family = self
            .families
            .get_mut(key)
            .ok_or("no family is filed under this key")?;
        let delta = family
            .depart(id, cells)?
            .ok_or("the family does not hold this member")?;
        if family.members() == 0 {
            self.families.remove(key);
        }
        Ok(delta)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::{FamilyDelta, Families, Member, TemplateChange, ALIGNMENT_CELLS};

    fn member(id: &str, text: &str, fields: &[(&str, &str)]) -> Member<String, String> {
        Member {
            id: id.to_owned(),
            text: text.to_owned(),
            fields: fields
                .iter()
                .map(|(field, value)| ((*field).to_owned(), (*value).to_owned()))
                .collect(),
        }
    }

    fn props() -> Vec<Member<String, String>> {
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

    fn built(members: &[Member<String, String>], cells: usize) -> Families<String, String, String> {
        let mut families = Families::new(cells);
        for m in members {
            families.add(key(), m.clone()).expect("a member is filed");
        }
        families
    }

    fn whole(families: &Families<String, String, String>) -> FamilyDelta<String> {
        families
            .family(&key())
            .expect("the family holds members")
            .whole()
            .expect("the family is stated whole")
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
    fn the_same_members_make_the_same_family_in_any_order() {
        let all = props();
        let expected = whole(&built(&all, ALIGNMENT_CELLS));
        let orders = permutations(all.len());
        assert_eq!(orders.len(), 720);
        for order in orders {
            let members: Vec<Member<String, String>> =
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
            let rest: Vec<Member<String, String>> = all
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
        let now: Vec<Member<String, String>> = all
            .iter()
            .map(|m| if m.id == amended.id { amended.clone() } else { m.clone() })
            .collect();
        assert_eq!(whole(&families), whole(&built(&now, ALIGNMENT_CELLS)));
    }

    #[test]
    fn a_slot_narrows_to_the_field_that_covaries_with_it() {
        let members: Vec<Member<String, String>> = ["59", "61", "63", "65"]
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
    fn a_member_past_the_bound_is_held_unaligned_and_counted() {
        let members = vec![
            member("a", "a b c", &[("x", "1")]),
            member("b", "a b d", &[("x", "2")]),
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
