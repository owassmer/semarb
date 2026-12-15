//! The compositional heads fitted on a frozen reader: every distinct page and descriptor the
//! choices cite is read once, off any graph ([`Frozen`]), and the heads alone train on those states
//! epoch after epoch. A choice is scored and trained on by one computation
//! ([`SemanticHeads::choice_scores`]), whichever states it reads.
//!
//! What it measures is whether the heads can tell a listing's readings apart from what the reader
//! already says of its texts. Choices the heads trained on show whether they can fit at all, and
//! choices of constructions they never saw show whether what they fit carries to a sentence form
//! read for the first time, which is what a reading at tick zero is.

use std::collections::BTreeMap;

use burn::optim::{AdamConfig, GradientsParams, ModuleOptimizer};
use burn::prelude::*;
use sha2::{Digest, Sha256};

use crate::processor::Processor;
use crate::semantic::graph::GraphChoice;
use crate::semantic::model::{count_f64, Bodies, SemanticHeads, States};

/// One choice to fit or score: the texts it is read over, and the choice.
#[derive(Clone, Copy)]
pub struct Case<'a> {
    pub bodies: &'a BTreeMap<String, String>,
    pub choice: &'a GraphChoice,
}

/// A task's figures over choices read with the weights as they stand, counting those whose
/// evidence found some alternative incompatible, which is where the objective takes a choice.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Figures {
    /// The choices counted.
    pub choices: usize,
    /// Their summed negative log mass on the alternatives found compatible.
    pub nll: f64,
    /// Their summed ln(n/k), for n alternatives of which k are compatible: what a reader that
    /// weighs every alternative alike scores, against which `nll` is read.
    pub uniform: f64,
    /// Each choice's energy spread, its largest alternative energy less its smallest: a spread
    /// of s weighs no alternative more than e^s times another.
    pub spreads: Vec<f32>,
    /// Each choice's energies, one per alternative, in the order the choices were given.
    pub energies: Vec<Vec<f32>>,
}

/// How the heads are fitted: passes over the training choices, choices to a step, the Adam
/// rate, and the seed each pass's order is drawn from.
#[derive(Clone, Copy, Debug)]
pub struct Fit {
    pub epochs: usize,
    pub batch: usize,
    pub rate: f64,
    pub seed: u64,
}

/// One pass: its steps and their mean loss, each task's figures over the training and the
/// held-out choices after it, and the seconds it took. Pass 0 is the heads as initialized.
#[derive(Clone, Debug)]
pub struct Epoch {
    pub epoch: usize,
    pub steps: usize,
    pub loss: Option<f64>,
    pub train: BTreeMap<String, Figures>,
    pub held: BTreeMap<String, Figures>,
    pub seconds: f64,
}

/// Every text layer of `cases`, by name. A layer is named by its text's digest, so two cases
/// that share a name share the text.
fn merged<'a>(cases: impl IntoIterator<Item = &'a Case<'a>>) -> BTreeMap<&'a str, &'a str> {
    let mut out = BTreeMap::new();
    for case in cases {
        for (layer, text) in case.bodies {
            out.entry(layer.as_str()).or_insert(text.as_str());
        }
    }
    out
}

fn read<const D: usize>(x: Tensor<D>) -> Result<Vec<f32>, String> {
    x.try_into_vec_as::<f32>()
        .map_err(|e| format!("a figure's readback: {e:?}"))
}

/// Each task's figures over `cases`, read by `heads` without a graph on `states`, `batch` choices
/// at a time.
pub fn figures(
    heads: &SemanticHeads,
    states: &dyn States,
    processor: &Processor,
    cases: &[Case<'_>],
    batch: usize,
) -> Result<BTreeMap<String, Figures>, String> {
    if batch == 0 {
        return Err("figures read no choice at a time".into());
    }
    let model = heads.valid();
    let mut out = BTreeMap::<String, Figures>::new();
    for group in cases.chunks(batch) {
        let bodies = merged(group);
        let choices: Vec<GraphChoice> = group.iter().map(|c| c.choice.clone()).collect();
        let mut losses = Vec::with_capacity(choices.len());
        let mut energies = Vec::with_capacity(choices.len());
        let mut counted = Vec::with_capacity(choices.len());
        for scored in model.choice_scores(states, processor, &bodies, &choices)? {
            let Some(loss) = scored.loss else {
                continue;
            };
            losses.push(loss);
            energies.push(scored.energies);
            counted.push((scored.task, scored.compatible));
        }
        if counted.is_empty() {
            continue;
        }
        // Read back once a batch: every choice's loss, then every choice's energies end to end.
        let losses = read(Tensor::cat(losses, 0))?;
        let energies = read(Tensor::cat(energies, 0))?;
        if losses.len() != counted.len() {
            return Err("a choice's loss is not one number".into());
        }
        let mut at = 0usize;
        for ((task, compatible), loss) in counted.into_iter().zip(losses) {
            let end = at
                .checked_add(compatible.len())
                .ok_or("an energy index past usize")?;
            let own = energies.get(at..end).ok_or("fewer energies than alternatives")?;
            at = end;
            let (Some(high), Some(low)) = (
                own.iter().copied().reduce(f32::max),
                own.iter().copied().reduce(f32::min),
            ) else {
                return Err("a scored choice with no alternative".into());
            };
            if !loss.is_finite() || !high.is_finite() || !low.is_finite() {
                return Err(format!("task `{task}`: a choice's loss or energies are not finite"));
            }
            let alternatives = count_f64(compatible.len())?;
            let fitting = count_f64(compatible.iter().filter(|c| **c).count())?;
            let entry = out.entry(task).or_default();
            entry.choices += 1;
            entry.nll += f64::from(loss);
            entry.uniform += (alternatives / fitting).ln();
            entry.spreads.push(high - low);
            entry.energies.push(own.to_vec());
        }
        if at != energies.len() {
            return Err("more energies than the choices' alternatives".into());
        }
    }
    Ok(out)
}

/// The order of one pass over `n` choices: each index by the digest of the seed, the pass and
/// the index, so a pass's batches are drawn from all of them and a run is reproduced by its seed.
fn order(n: usize, seed: u64, epoch: usize) -> Vec<usize> {
    let mut keyed: Vec<([u8; 32], usize)> = (0..n)
        .map(|i| {
            let mut h = Sha256::new();
            h.update(seed.to_le_bytes());
            h.update(epoch.to_le_bytes());
            h.update(i.to_le_bytes());
            (h.finalize().into(), i)
        })
        .collect();
    keyed.sort_unstable();
    keyed.into_iter().map(|(_, i)| i).collect()
}

/// Fit `heads` on `train` for `fit.epochs` passes, reading `states`, and state each pass to
/// `each` (pass 0 first, the heads as given). A step's loss is each task's mean loss over the
/// step's choices, averaged over tasks, as the reader's own training step takes it.
pub fn fit(
    heads: SemanticHeads,
    states: &dyn States,
    processor: &Processor,
    train: &[Case<'_>],
    held: &[Case<'_>],
    fit: Fit,
    mut each: impl FnMut(&Epoch) -> Result<(), String>,
) -> Result<SemanticHeads, String> {
    if fit.batch == 0 || !(fit.rate > 0. && fit.rate.is_finite()) {
        return Err("a fit with no choice to a step or no rate".into());
    }
    let mut heads = heads.train();
    let mut opt: ModuleOptimizer = AdamConfig::new().init();
    let start = std::time::Instant::now();
    each(&Epoch {
        epoch: 0,
        steps: 0,
        loss: None,
        train: figures(&heads, states, processor, train, fit.batch)?,
        held: figures(&heads, states, processor, held, fit.batch)?,
        seconds: start.elapsed().as_secs_f64(),
    })?;
    for epoch in 1..=fit.epochs {
        let start = std::time::Instant::now();
        let mut steps = 0usize;
        let mut total = 0f64;
        for group in order(train.len(), fit.seed, epoch).chunks(fit.batch) {
            let cases: Vec<Case<'_>> = group.iter().map(|&i| train[i]).collect();
            let bodies = merged(&cases);
            let choices: Vec<GraphChoice> = cases.iter().map(|c| c.choice.clone()).collect();
            let mut terms = Vec::new();
            for task in heads
                .choice_losses(states, processor, &bodies, &choices)?
                .into_values()
            {
                if task.observed == 0 {
                    continue;
                }
                terms.push(task.sum.div_scalar(count_f64(task.observed)?));
            }
            if terms.is_empty() {
                continue;
            }
            let count = count_f64(terms.len())?;
            let loss = Tensor::cat(terms, 0).sum().div_scalar(count);
            let value = read(loss.clone())?
                .first()
                .copied()
                .ok_or("a step's loss with no value")?;
            if !value.is_finite() {
                return Err(format!("pass {epoch}: a step's loss is not finite"));
            }
            let grads = GradientsParams::from_grads(loss.backward(), &heads);
            heads = opt.step(fit.rate, heads, grads);
            steps += 1;
            total += f64::from(value);
        }
        let loss = if steps == 0 {
            None
        } else {
            Some(total / count_f64(steps)?)
        };
        each(&Epoch {
            epoch,
            steps,
            loss,
            train: figures(&heads, states, processor, train, fit.batch)?,
            held: figures(&heads, states, processor, held, fit.batch)?,
            seconds: start.elapsed().as_secs_f64(),
        })?;
    }
    Ok(heads)
}

/// Text layers borrowed from the cases they come from.
impl Bodies for BTreeMap<&str, &str> {
    fn text(&self, layer: &str) -> Option<&str> {
        self.get(layer).copied()
    }
}
