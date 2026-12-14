//! One checkpoint: source encoder, temporal filters, shared world representation,
//! action-conditional reads and optimizer. A query never changes the history.
//! Numeric outputs are estimates, not settlement programs or certified cash.
mod checkpoint;
pub mod decision;
mod history;
mod network;
mod train;
use crate::number::{count, rational};
use burn::prelude::*;
pub use checkpoint::Lineage;
use exact::num::{Mag, Q};
use exact::schema::Side;
pub use history::{value, History, Observation, Text};
pub use network::Architecture;
pub use reading::processor::Processor;
use std::sync::Arc;
pub use train::{Example, Trainer, TrainingStats};

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Basis {
    Displayed,
    TradedThrough,
    Venue,
}
#[derive(Clone)]
pub struct Intervention {
    pub side: Side,
    pub price: Q,
    pub quantity: Q,
    pub arrival_ns: Option<u64>,
    pub immediate: bool,
    pub post_only: bool,
    pub basis: Basis,
}
/// These are measurement coordinates, not lists of instruments, possible
/// outcomes, or probabilities. Horizon is a covariate, not a separate model.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Measure {
    Bid,
    Ask,
    Print,
    Settlement,
    Fill,
    Entry,
    Exit,
    /// Conditional response surface, evaluated before the outcome at each
    /// hypothesized fill. Never pass a realized fraction to an unconditional read.
    ConditionalMid {
        fraction: f32,
    },
}
pub const MEASURES: usize = Measure::ConditionalMid { fraction: 0.0 }.index() + 1;
impl Measure {
    pub const fn index(self) -> usize {
        match self {
            Measure::Bid => 0,
            Measure::Ask => 1,
            Measure::Print => 2,
            Measure::Settlement => 3,
            Measure::Fill => 4,
            Measure::Entry => 5,
            Measure::Exit => 6,
            Measure::ConditionalMid { .. } => 7,
        }
    }
}
#[derive(Clone)]
pub struct Query {
    pub observation: Arc<Observation>,
    pub measure: Measure,
    pub horizon_ns: u64,
    pub action: Option<Intervention>,
}
// classified(measured_machine): fixed query feature vector width (27 slots in Query::encode)
const QUERY: usize = 27;
impl Query {
    pub fn bounded(&self) -> Option<f32> {
        if self.measure == Measure::Settlement {
            self.observation.payout_limit
        } else {
            None
        }
    }
    pub fn base_fraction(&self) -> Result<Option<f32>, String> {
        let Some(limit) = self.bounded() else {
            return Ok(None);
        };
        if !limit.is_finite() || limit <= 0. {
            return Err("invalid public award bound".into());
        }
        Ok(Some(match self.center() {
            Some(c) => (c / limit).clamp(0., 1.),
            None => 0.5,
        }))
    }
    fn encode(&self) -> Result<[f32; QUERY], String> {
        let mut x = [0.; QUERY];
        let i = match self.measure {
            Measure::Bid => 0,
            Measure::Ask => 1,
            Measure::Print => 2,
            Measure::Settlement => 3,
            Measure::Fill => 4,
            Measure::Exit => 5,
            Measure::Entry => 26,
            Measure::ConditionalMid { fraction } => {
                if !(0.0..=1.0).contains(&fraction) {
                    return Err("invalid hypothetical fill".into());
                }
                x[7] = fraction;
                6
            }
        };
        x[i] = 1.;
        x[8] = count(&Mag::from_u64(self.horizon_ns));
        if let Some(a) = &self.action {
            if !a.quantity.is_positive() || self.measure == Measure::Settlement {
                return Err("illegal intervention on public read".into());
            }
            x[9] = 1.;
            x[10] = if a.side == Side::Buy { 1. } else { -1. };
            x[11..14].copy_from_slice(&rational(&a.price));
            x[14..17].copy_from_slice(&rational(&a.quantity));
            if let Some(ns) = a.arrival_ns {
                x[17] = count(&Mag::from_u64(ns));
                x[25] = 1.;
            }
            x[18] = f32::from(a.immediate);
            x[19] = f32::from(a.post_only);
            x[match a.basis {
                Basis::Displayed => 20,
                Basis::TradedThrough => 21,
                Basis::Venue => 22,
            }] = 1.;
        } else if matches!(
            self.measure,
            Measure::Fill | Measure::Entry | Measure::Exit | Measure::ConditionalMid { .. }
        ) {
            return Err("action required".into());
        }
        if let Some(center) = self.center() {
            x[23] = 1.;
            x[24] = center / self.scale()?;
        }
        Ok(x)
    }
    pub fn center(&self) -> Option<f32> {
        match self.measure {
            Measure::Bid => self.observation.bid,
            Measure::Ask => self.observation.ask,
            Measure::Entry | Measure::Exit | Measure::Fill => None,
            Measure::Print => self.observation.last_print,
            Measure::Settlement | Measure::ConditionalMid { .. } => self.observation.midpoint(),
        }
    }
    pub fn scale(&self) -> Result<f32, String> {
        if let Some(full) = self.bounded() {
            return Ok(full);
        }
        if self.measure == Measure::Fill {
            return Ok(1.);
        }
        let s = match self.measure {
            Measure::Print => {
                let reference = self
                    .observation
                    .last_print
                    .ok_or("next-print read lacks its own anchor")?;
                if reference != 0. {
                    reference.abs()
                } else {
                    self.observation
                        .scale()
                        .ok_or("next-print read lacks positive scale")?
                }
            }
            Measure::Entry | Measure::Exit => {
                let act = self.action.as_ref().ok_or("exit without order")?;
                let qty = value(&act.quantity)?;
                let price = value(&act.price)?.abs();
                let unit = if price > 0. {
                    price
                } else {
                    self.observation
                        .scale()
                        .ok_or("order read lacks positive scale")?
                };
                unit * qty
            }
            Measure::Settlement => self
                .observation
                .settlement_scale
                .ok_or("settlement read lacks compiled outcome scale")?,
            Measure::Bid | Measure::Ask | Measure::ConditionalMid { .. } => self
                .observation
                .scale()
                .ok_or("continuous read lacks compiled or observed quotation scale")?,
            Measure::Fill => 1.,
        };
        if !s.is_finite() || s <= 0. {
            return Err("invalid target scale".into());
        }
        Ok(s)
    }
}
#[derive(Debug, Clone, Copy)]
pub struct Estimate {
    /// Conditional location in the target's own units (for Fill, expected fill fraction).
    pub mean: f32,
    /// Conditional Student-t scale parameter in the target's own units (always finite for
    /// all df > 0, never assuming finite variance); for Fill, mixture standard deviation.
    pub deviation: f32,
    /// For continuous targets, learned Student-t degrees of freedom (> 0).
    pub df: Option<f32>,
    /// For Fill only, probability of zero, partial, full in that order.
    pub fill: Option<[f32; 3]>,
}
/// Each native row is one joint alternative for the *entire* scope. The
/// compiler supplies all rows and any distinguished noncash coordinates;
/// neither independence nor a Cartesian product is inferred here.
#[derive(Clone)]
pub struct Native {
    pub scope: Vec<Arc<Observation>>,
    pub outcomes: Vec<Vec<Award>>,
}
#[derive(Clone)]
pub struct Award {
    pub amount: Option<Q>,
    pub due_after_ns: Option<u64>,
    pub asset_matches_quote: bool,
    /// Typed observed attributes of the governing branch, for example refund
    /// or review. No meaning is assigned to the ordinal of an outcome.
    pub terms: Vec<Q>,
}
#[derive(Clone)]
pub enum Target {
    Decision(Arc<decision::Comparison>),
    Scalar {
        query: Query,
        value: f32,
    },
    /// Fraction is conditional on the physical observation named in query.
    Fill {
        query: Query,
        filled: Q,
    },
    Native {
        domain: Native,
        compatible: Vec<bool>,
    },
}
impl Target {
    pub fn cut(&self) -> Result<u64, String> {
        match self {
            Self::Scalar { query, .. } | Self::Fill { query, .. } => Ok(query.observation.cut),
            Self::Native { domain, .. } => domain.cut(),
            Self::Decision(row) => row.domain().cut(),
        }
    }
}
impl Native {
    pub fn cut(&self) -> Result<u64, String> {
        let cut = self.scope.first().ok_or("empty native scope")?.cut;
        if self.scope.iter().any(|s| s.cut != cut)
            || self.outcomes.is_empty()
            || self.outcomes.iter().any(|r| r.len() != self.scope.len())
        {
            return Err("misaligned native outcomes".into());
        }
        Ok(cut)
    }
}
/// Never silently switch to CPU if a CUDA deployment is missing its feature.
pub fn device(name: &str) -> Result<Device, String> {
    if name == "flex" {
        return Ok(Device::flex().autodiff());
    }
    #[cfg(feature = "cuda")]
    if let Some(("cuda", index)) = name.split_once(':') {
        return Ok(
            Device::cuda(index.parse::<usize>().map_err(|_| "invalid CUDA device")?).autodiff(),
        );
    }
    Err(format!("unsupported device {name} in this build"))
}
