//! Evidence on entire assignments of mentions to declared arguments.
//! A member of the partition is one *joint* binding, not an independent
//! vote for every edge. The alternatives are supplied by the evidence graph,
//! not an output vocabulary. A source receipt must precede every use of it.
use super::Reader;
use crate::{
    prefill::address,
    processor::Processor,
    source_text::{PassageText, SourceText},
};
use burn::prelude::*;
use burn::tensor::{Int, TensorData};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

/// Canonical hash of an immutable passage, including the scope of the
/// publisher's name. Never an input to the neural network.
pub type Site = [u8; 32];
pub type Assignment = BTreeMap<Site, Site>;
pub type Losses = BTreeMap<String, Loss>;
pub struct Loss {
    pub sum: Tensor<1>,
    pub observed: usize,
}

struct Page {
    tokens: Vec<u32>,
    offsets: Vec<Range<usize>>,
}
struct Mention {
    page: Site,
    tokens: Range<usize>,
    seq: u64,
    cite: PassageText,
}
#[derive(Clone, PartialEq, Eq)]
struct Choice {
    task: String,
    alternatives: BTreeSet<Assignment>,
    compatible: BTreeSet<Assignment>,
}

/// All receipts in a batch belong to one tape. `through` is inclusive,
/// consistent with the training run. A View with cut C ends at seq C-1.
pub struct Batch {
    tape: String,
    through: u64,
    tokenizer: Option<Site>,
    pages: BTreeMap<Site, Page>,
    mentions: BTreeMap<Site, Mention>,
    choices: BTreeMap<String, Choice>,
}
impl Batch {
    pub fn new(tape: String, through: u64) -> Result<Self, String> {
        if tape.is_empty() {
            return Err("missing tape identity".into());
        }
        Ok(Self {
            tape,
            through,
            tokenizer: None,
            pages: BTreeMap::new(),
            mentions: BTreeMap::new(),
            choices: BTreeMap::new(),
        })
    }
    pub fn tape(&self) -> &str {
        &self.tape
    }
    pub fn through(&self) -> u64 {
        self.through
    }
    pub fn tokenizer(&self) -> Option<Site> {
        self.tokenizer
    }
    pub fn citation(&self, site: &Site) -> Option<&PassageText> {
        self.mentions.get(site).map(|m| &m.cite)
    }
    pub fn informative(&self) -> usize {
        self.choices
            .values()
            .filter(|c| c.compatible != c.alternatives)
            .count()
    }

    /// Bind an occurrence to its actual page. Pooling is over contextual
    /// token states intersecting the occurrence; the exact byte address is
    /// retained separately even for different parts of a single subword.
    pub fn cite(
        &mut self,
        processor: &Processor,
        source: &SourceText<'_>,
        page: usize,
        bytes: Range<usize>,
        quote: &str,
        seq: u64,
    ) -> Result<Site, String> {
        if seq > self.through {
            return Err("future source".into());
        }
        if self.tokenizer.is_some_and(|id| &id != processor.digest()) {
            return Err("mixed tokenizer versions".into());
        }
        let body = source.page(page).ok_or("absent source page")?;
        if quote.trim().is_empty() || body.get(bytes.clone()) != Some(quote) {
            return Err("quote does not match the source".into());
        }
        let cite = source
            .cite(page, bytes.clone())
            .map_err(|e| e.to_string())?;
        let id: Site = Sha256::digest(
            address(&cite)
                .map_err(|e| e.to_string())?
                .to_string()
                .as_bytes(),
        )
        .into();
        if let Some(prior) = self.mentions.get_mut(&id) {
            if prior.cite != cite {
                return Err("aliased occurrence".into());
            }
            prior.seq = prior.seq.min(seq);
            return Ok(id);
        }
        let key: Site = Sha256::digest(body.as_bytes()).into();
        if let std::collections::btree_map::Entry::Vacant(e) = self.pages.entry(key) {
            let (tokens, offsets) = processor.aligned(body)?.into_iter().unzip();
            e.insert(Page { tokens, offsets });
            self.tokenizer = Some(*processor.digest());
        }
        let offsets = &self.pages[&key].offsets;
        let overlaps =
            |r: &Range<usize>| !r.is_empty() && r.start < bytes.end && bytes.start < r.end;
        let start = offsets
            .iter()
            .position(overlaps)
            .ok_or("occurrence has no token")?;
        let end = offsets
            .iter()
            .rposition(overlaps)
            .ok_or("occurrence has no terminal token")?
            + 1;
        self.mentions.insert(
            id,
            Mention {
                page: key,
                tokens: start..end,
                seq,
                cite,
            },
        );
        Ok(id)
    }

    /// Add the part of a choice that was independently observed. Repeated
    /// evidence intersects support once. A contradiction cannot silently
    /// resurrect an old label: rebuild on the corrected receipt prefix.
    pub fn observe(
        &mut self,
        id: String,
        task: String,
        seq: u64,
        alternatives: BTreeSet<Assignment>,
        compatible: BTreeSet<Assignment>,
    ) -> Result<(), String> {
        if id.is_empty()
            || task.is_empty()
            || seq > self.through
            || compatible.is_empty()
            || !compatible.is_subset(&alternatives)
        {
            return Err("invalid choice or evidence cut".into());
        }
        let first = alternatives.first().ok_or("empty choice")?;
        for a in &alternatives {
            if a.is_empty() || !a.keys().eq(first.keys()) {
                return Err("assignments do not bind the same arguments".into());
            }
            for site in a.keys().chain(a.values()) {
                if self.mentions.get(site).is_none_or(|m| m.seq > seq) {
                    return Err("unobserved or future mention".into());
                }
            }
        }
        if let Some(old) = self.choices.get_mut(&id) {
            if old.task != task || old.alternatives != alternatives {
                return Err("shared choice changed identity".into());
            }
            old.compatible.retain(|a| compatible.contains(a));
            if old.compatible.is_empty() {
                return Err("contradictory choice evidence".into());
            }
        } else {
            self.choices.insert(
                id,
                Choice {
                    task,
                    alternatives,
                    compatible,
                },
            );
        }
        Ok(())
    }
}

/// Negative log probability of the observed event. Normalize across whole
/// assignments, and sum mass, not log mass, over compatible alternatives.
/// A vacuous observation contributes neither a gradient nor a denominator.
pub fn event_loss(scores: Tensor<1>, compatible: &[bool]) -> Result<Option<Tensor<1>>, String> {
    if scores.dims() != [compatible.len()] || !compatible.contains(&true) {
        return Err("invalid observed support".into());
    }
    if !compatible.contains(&false) {
        return Ok(None);
    }
    let selected = compatible
        .iter()
        .enumerate()
        .filter(|(_, b)| **b)
        .map(|(i, _)| i64::try_from(i).map_err(|_| "alternative index overflow"))
        .collect::<Result<Vec<_>, _>>()?;
    let len = selected.len();
    let indices = Tensor::<1, Int>::from_data(TensorData::new(selected, [len]), &scores.device());
    let lp = burn::tensor::activation::log_softmax(scores, 0).select(0, indices);
    let peak = lp.clone().max();
    Ok(Some(((lp - peak.clone()).exp().sum().log() + peak).neg()))
}

impl Reader {
    /// Contextual alignment between actual cited passages. The two sides
    /// can be in different layers, documents, or windows. Score each edge
    /// once and each legal joint assignment once, in canonical order.
    pub fn supervise(&self, batch: &Batch) -> Result<Losses, String> {
        let mut needed_pages = BTreeSet::<Site>::new();
        for choice in batch.choices.values() {
            if choice.compatible.is_empty() {
                return Err("contradictory choice evidence".into());
            }
            if choice.compatible == choice.alternatives {
                continue;
            }
            for a in &choice.alternatives {
                for (&from, &to) in a {
                    needed_pages.insert(batch.mentions[&from].page);
                    needed_pages.insert(batch.mentions[&to].page);
                }
            }
        }
        let mut pages = BTreeMap::<Site, Tensor<2>>::new();
        if !needed_pages.is_empty() {
            let ordered: Vec<Site> = needed_pages.into_iter().collect();
            let slices: Vec<&[u32]> = ordered
                .iter()
                .map(|key| batch.pages[key].tokens.as_slice())
                .collect();
            let encoded = self.states_batch(&slices)?;
            for (key, states) in ordered.into_iter().zip(encoded) {
                pages.insert(key, states);
            }
        }
        let mut mentions = BTreeMap::<Site, Tensor<2>>::new();
        let mut edges = BTreeMap::<(Site, Site), Tensor<1>>::new();
        let mut losses = Losses::new();
        for choice in batch.choices.values() {
            if choice.compatible == choice.alternatives {
                continue;
            }
            let mut scores = Vec::new();
            let mut compatible = Vec::new();
            for a in &choice.alternatives {
                let mut terms = Vec::new();
                for (&from, &to) in a {
                    for id in [from, to] {
                        if let std::collections::btree_map::Entry::Vacant(entry) =
                            mentions.entry(id)
                        {
                            let site = &batch.mentions[&id];
                            let v = pages[&site.page]
                                .clone()
                                .narrow(0, site.tokens.start, site.tokens.len())
                                .mean_dim(0);
                            entry.insert(v);
                        }
                    }
                    let score = edges.entry((from, to)).or_insert_with(|| {
                        self.encoder
                            .binding(mentions[&from].clone(), mentions[&to].clone())
                    });
                    terms.push(score.clone());
                }
                scores.push(Tensor::cat(terms, 0).sum());
                compatible.push(choice.compatible.contains(a));
            }
            if let Some(sum) = event_loss(Tensor::cat(scores, 0), &compatible)? {
                losses
                    .entry(choice.task.clone())
                    .and_modify(|t| {
                        t.sum = t.sum.clone() + sum.clone();
                        t.observed += 1;
                    })
                    .or_insert(Loss { sum, observed: 1 });
            }
        }
        Ok(losses)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compatible_support_is_a_single_event_not_a_target_per_alternative() {
        let d = Device::flex().autodiff();
        let x = Tensor::<1>::zeros([4], &d).require_grad();
        assert!(event_loss(x.clone(), &[true; 4]).unwrap().is_none());
        assert!(event_loss(x.clone(), &[false; 4]).is_err());
        assert!(event_loss(x.clone(), &[true, false]).is_err());
        let loss = event_loss(x.clone(), &[true, false, false, true])
            .unwrap()
            .unwrap();
        let g = x
            .grad(&loss.backward())
            .unwrap()
            .try_into_vec_as::<f32>()
            .unwrap();
        assert_eq!(g, [-0.25, 0.25, 0.25, -0.25]);
        let y = Tensor::<1>::from_data(TensorData::new(vec![-1000.0f32, 1000.0], [2]), &d);
        let z = event_loss(y, &[true, false])
            .unwrap()
            .unwrap()
            .try_into_vec_as::<f32>()
            .unwrap();
        assert_eq!(z, [2000.0]);
    }
}
