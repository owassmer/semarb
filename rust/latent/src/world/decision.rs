//! Decision scoring for a common, finite partition of successor histories.
//!
//! Let b_i(w) be the log-gain advantage of feasible policy i over waiting,
//! including continuation bias, at their common next decision epoch t(w).
//! For a forecast p let r_i = E_p[b_i] / E_p[t]. The score on event w is
//! (b_i(w)-r_i*t(w))²/t(w). Its excess risk is E[t]*(r_i-r_i*)².
//! This elicits the renewal rate, not the average of per-path rates. The
//! regret of selecting the wrong policy is at most twice the largest rate
//! error. Score the whole vector once per menu; never train on the winner
//! chosen in hindsight. All money and funding checks precede this projection.
//! The network sees only public outcomes. The decision matrix is loss-only.
use super::{network::floats, Native};
use crate::number::float_of_usize;
use burn::{
    prelude::*,
    tensor::{activation::softmax, TensorData},
};

use exact::{
    certificate::Verdict,
    num::{Sign, Q},
    policy_certificate::{bellman_excess, derive_path_gains, PolicyCoordinates, PolicyModel},
};
use std::collections::BTreeSet;

/// For each public world, the outcome of each policy in the exact model.
/// Multiple public worlds can map to one local outcome. A policy's outcome
/// index is *not* a world index. In particular hold may have only one row.
pub struct PolicyRows<'a> {
    pub model: &'a PolicyModel,
    pub menu: [u8; 32],
    pub cut: u64,
    pub hold: usize,
    pub action_id: &'a [u64],
    pub worlds: &'a [Vec<usize>],
    pub terms: u64,
}
/// A dated continuation value must be fixed without using its own future
/// realization. Never assume zero future value for an unresolved holding.
pub enum Continuation<'a> {
    Terminal,
    Relative { through: u64, values: &'a [Q] },
}
impl PolicyRows<'_> {
    pub fn bind(
        &self,
        menu: [u8; 32],
        domain: Native,
        through: u64,
        compatible: Vec<bool>,
        continuation: Continuation<'_>,
    ) -> Result<Comparison, String> {
        let model = self.model;
        if self.menu != menu
            || domain.cut()? != self.cut
            || self.hold >= model.actions.len()
            || self.action_id.len() != model.actions.len()
            || self.worlds.len() != domain.outcomes.len()
            || model.coordinates != PolicyCoordinates::NativeBalances
        {
            return Err("foreign menu or opening state".into());
        }
        let n = model.actions.len();
        let root = model.actions[self.hold].from_state;
        let distinct: BTreeSet<_> = self.action_id.iter().collect();
        if self.worlds.iter().collect::<BTreeSet<_>>().len() != self.worlds.len() {
            return Err("repeated world assignment".into());
        }
        if distinct.len() != n
            || model
                .actions
                .iter()
                .zip(self.action_id)
                .any(|(a, id)| a.decision_id != *id || a.from_state != root)
        {
            return Err("policies do not share the same decision".into());
        }
        let zero = Q::zero();
        let bias = match continuation {
            Continuation::Terminal => None,
            Continuation::Relative { through, values } => {
                if through > self.cut || values.len() != model.states.len() {
                    return Err("foreign continuation or future teacher".into());
                }
                Some(values)
            }
        };
        let Verdict::Established { checked: gains } = derive_path_gains(model, self.terms) else {
            return Err("unverified path funding or postings".into());
        };
        let mut covered: Vec<Vec<bool>> = model
            .actions
            .iter()
            .map(|a| vec![false; a.outcomes.len()])
            .collect();
        let mut elapsed = Vec::new();
        let mut contrast = vec![Vec::new(); n];
        let gain = |a: usize, j: usize| -> Result<Q, String> {
            let g = gains
                .get(a)
                .and_then(|r| r.get(j))
                .ok_or("outcome not in support")?;
            let next = model.actions[a].outcomes[j].next_state;
            // `g` encloses one exact log-gain: a logarithm of a rational is irrational, so the
            // exact core states it as [lower, upper] at the series order `terms` the caller
            // binds. Its centre is the midpoint of that ball around one number, within half its
            // width of it, not an average of two prices or two outcomes. The selector keeps both
            // bounds; only this loss takes the centre, and no cash is predicted.
            let center = g.lower.add(&g.upper).over(
                Sign::Pos,
                &exact::num::PosQ::whole(exact::num::PosMag::from_u64(2).expect("positive two")),
            );
            Ok(match bias {
                Some(v) => bellman_excess(
                    &center,
                    &v[next],
                    &v[root],
                    &zero,
                    &model.actions[a].outcomes[j].elapsed,
                ),
                None => center,
            })
        };
        for world in self.worlds {
            if world.len() != n {
                return Err("world missing an alternative".into());
            }
            let h = world[self.hold];
            let reference = gain(self.hold, h)?;
            let time = &model.actions[self.hold].outcomes[h].elapsed;
            elapsed.push(super::value(time)?);
            for (i, &j) in world.iter().enumerate() {
                let g = gain(i, j)?;
                if model.actions[i].outcomes[j].elapsed != *time {
                    return Err("not a paired decision epoch".into());
                }
                covered[i][j] = true;
                contrast[i].push(super::value(&g.sub(&reference))?);
            }
        }
        if covered.iter().any(|row| row.contains(&false)) {
            return Err("dropped structural outcome".into());
        }
        contrast.remove(self.hold);
        Comparison::new(menu, through, domain, compatible, elapsed, contrast)
    }
}

#[derive(Clone)]
pub struct Comparison {
    pub(super) menu: [u8; 32],
    pub(super) observed_through: u64,
    pub(super) domain: Native,
    // One true realized row or a coarsening of the complete partition.
    // A censored path does not identify a rate label.
    pub(super) compatible: Vec<bool>,
    pub(super) contrast: Vec<f32>,
    pub(super) elapsed: Vec<f32>,
    pub(super) actions: usize,
}
impl Comparison {
    fn new(
        menu: [u8; 32],
        observed_through: u64,
        domain: Native,
        compatible: Vec<bool>,
        elapsed: Vec<f32>,
        advantages: Vec<Vec<f32>>,
    ) -> Result<Self, String> {
        let n = domain.outcomes.len();
        if domain.cut()? >= observed_through
            || compatible.len() != n
            || !compatible.contains(&true)
            || elapsed.len() != n
            || elapsed.iter().any(|s| !s.is_finite() || *s <= 0.)
        {
            return Err("noncausal, empty or inconsistent decision event".into());
        }
        let actions = advantages.len();
        if actions == 0
            || advantages
                .iter()
                .any(|row| row.len() != n || row.iter().any(|a| !a.is_finite()))
        {
            return Err("missing or misaligned policy contrasts".into());
        }
        let mut contrast = Vec::new();
        for i in 0..n {
            for row in &advantages {
                contrast.push(row[i]);
            }
        }
        Ok(Self {
            menu,
            observed_through,
            domain,
            compatible,
            contrast,
            elapsed,
            actions,
        })
    }
    pub fn domain(&self) -> &Native {
        &self.domain
    }
    pub fn identified(&self) -> bool {
        self.observed().is_some()
    }
    fn observed(&self) -> Option<usize> {
        let mut possible = self.compatible.iter().enumerate().filter(|(_, yes)| **yes);
        let (first, _) = possible.next()?;
        possible.next().is_none().then_some(first)
    }
    pub(super) fn score(&self, logits: Tensor<2>) -> Result<Option<Tensor<1>>, String> {
        let Some(index) = self.observed() else {
            return Ok(None);
        };
        let n = self.elapsed.len();
        if logits.dims() != [1, n] {
            return Err("foreign row partition".into());
        }
        let d = logits.device();
        let p = softmax(logits, 1);
        let times = Tensor::<2>::from_data(TensorData::new(self.elapsed.clone(), [n, 1]), &d);
        let utility = Tensor::<2>::from_data(
            TensorData::new(self.contrast.clone(), [n, self.actions]),
            &d,
        );
        let rates = p.clone().matmul(utility.clone()) / p.matmul(times);
        let residual = utility.narrow(0, index, 1) - rates.mul_scalar(self.elapsed[index]);
        Ok(Some(residual.square().sum().div_scalar(
            self.elapsed[index] * float_of_usize(self.actions),
        )))
    }
    /// Score the forecast without touching parameters. Includes a check on
    /// logits and returns the same differentiable scalar used in the trainer.
    pub fn loss_at(&self, logits: &[f32]) -> Result<Option<f32>, String> {
        if logits.len() != self.elapsed.len() || logits.iter().any(|s| !s.is_finite()) {
            return Err("invalid decision logits".into());
        }
        let x = Tensor::<2>::from_data(
            TensorData::new(logits.to_vec(), [1, logits.len()]),
            &Device::flex(),
        );
        self.score(x)?.map(|v| floats(v).map(|x| x[0])).transpose()
    }
}
#[cfg(test)]
mod tests;
