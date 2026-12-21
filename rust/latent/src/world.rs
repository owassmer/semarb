//! One checkpoint: source encoder, dual-clock physical filters, shared world representation,
//! action-conditional reads, continuous-time monotone survival fills, epistemic novelty, and
//! optimizer. A query never changes the history.
//! Numeric outputs are estimates, not settlement programs or certified cash.
mod checkpoint;
#[cfg(test)]
mod controls_v6;
pub mod dataset;
pub mod decision;
pub mod epistemic;
mod history;
mod memory;
mod network;
mod physical;
mod readings;
pub(crate) mod survival;
pub mod tick;
mod train;

use crate::number::{count, rational};
use burn::prelude::*;
use burn::tensor::ElementConversion;
pub use checkpoint::Lineage;
pub use epistemic::Epistemic;
use exact::num::{Cmp, Mag, Q};
use exact::schema::Side;
pub use history::{
    inline_tokens, reported_summary_text, value, History, Learned, Observation, SeriesDescriptor,
    Text,
};
pub use memory::{Code, Recall, RecallCensus};
pub use network::{Architecture, Coder, Kept, SWEEP_TOKENS};
pub use physical::q_to_f64;
pub use reading::governance::FloatDType;
pub use reading::processor::Processor;
pub use reading::semantic::live::Lesson;
pub use readings::{compute_store_whitening, CorpusWhitening};
use std::sync::Arc;
pub use train::{Example, LessonScore, Rates, Trainer, TrainingStats};

/// A quoted price, exactly, and the venue's step at it: a read of a price is a law over the
/// venue's grid, stated in these steps from this price (`HORIZONS.md`, section 3).
#[derive(Clone, PartialEq)]
pub struct Quote {
    pub price: Q,
    pub tick: exact::num::PosQ,
}

/// The cell of the venue's grid a read's value came to, in its read's frame: steps from the
/// read's quote. The value, and from the midpoint to the grid's point below it to the midpoint to
/// its point above, each side open where the grid ends.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Cell {
    pub value: f32,
    pub lo: Option<f32>,
    pub hi: Option<f32>,
}

/// A read of a price, as a law over its grid in its frame: the location and the log scale of an
/// `asinh`-logistic of tail index `alpha` (`tick.rs`), and, where the frame is the read's own quote,
/// the logit of the chance the price stays at it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Law {
    pub location: f32,
    pub log_scale: f32,
    pub alpha: f32,
    pub stays: Option<f32>,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Basis {
    Displayed,
    TradedThrough,
    Venue,
}

// classified(measured_machine): relative 1-bp fallback step when an instrument has no discrete tick grid
const RELATIVE_BP_FALLBACK: f64 = 1e-4;
// classified(measured_machine): upper magnitude clamp on extreme tick distances before asinh compression
const MAX_OFFSET_MAG: f64 = 1e12;

/// Pillar 3: Exact order-relative execution coordinates computed in exact `Q`/`f64` from the live
/// book at issue (preserving 1-tick resolution on $100,000+ instruments and separating crossing,
/// joining touch, inside-spread, and deep passive limits on any price scale).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct OrderContext {
    pub has_same_touch: bool,
    pub has_opp_touch: bool,
    pub has_full_depth: bool,
    /// Signed tick offset vs same-side best touch (`> 0` improves touch, `0` joins, `< 0` behind).
    pub limit_vs_same_touch_ticks: f32,
    /// Signed tick offset vs opposite-side best touch (`>= 0` crosses/marketable, `< 0` passive).
    pub limit_vs_opp_touch_ticks: f32,
    /// Resting quantity ahead of + at our limit on our side.
    pub queue_ahead_qty: f32,
    /// `queue_ahead_qty / order_qty`.
    pub queue_ahead_ratio: f32,
    /// Opposite-side resting quantity at or better than our limit.
    pub executable_opp_qty: f32,
    /// `min(1, executable_opp_qty / order_qty)`.
    pub executable_ratio: f32,
    /// `order_qty / same_touch_qty` (`0` when same-side touch is absent).
    pub order_vs_touch_ratio: f32,
    /// `order_qty / recent_flow_rate` (`0` when recent flow is zero).
    pub order_vs_flow_ratio: f32,
}

/// Book snapshot inputs for [`OrderContext::from_book`].
#[derive(Clone, Copy, Default)]
pub struct OrderBookSnapshot<'a> {
    pub bids: Option<&'a view::Ladder>,
    pub asks: Option<&'a view::Ladder>,
    pub is_full: bool,
    pub tick_step: Option<f64>,
    pub recent_flow_rate: f32,
}

impl OrderContext {
    /// Compute exact order-relative execution coordinates from the live book ladders at issue.
    pub fn from_book(
        side: Side,
        limit: &Q,
        order_qty: &Q,
        book: &OrderBookSnapshot<'_>,
    ) -> Self {
        let OrderBookSnapshot {
            bids,
            asks,
            is_full,
            tick_step,
            recent_flow_rate,
        } = *book;
        let Some(limit_f) = q_to_f64(limit) else {
            return Self::default();
        };
        let Some(qty_f) = q_to_f64(order_qty).filter(|v| *v > 0.0) else {
            return Self::default();
        };
        let (same_ladder, opp_ladder) = match side {
            Side::Buy => (bids, asks),
            Side::Sell => (asks, bids),
        };
        let best_same = same_ladder.and_then(|l| l.first());
        let best_opp = opp_ladder.and_then(|l| l.first());
        let same_px = best_same.as_ref().and_then(|l| q_to_f64(&l.price));
        let opp_px = best_opp.as_ref().and_then(|l| q_to_f64(&l.price));
        let same_touch_qty = match best_same.as_ref().and_then(|l| q_to_f64(&l.qty)) {
            Some(v) if v > 0.0 => v,
            Some(_) | None => 0.0,
        };
        let ref_px = match (same_px, opp_px) {
            (Some(a), Some(b)) => a.abs().max(b.abs()),
            (Some(a), None) | (None, Some(a)) => a.abs(),
            (None, None) => limit_f.abs(),
        };
        let step = match tick_step {
            Some(t) if t.is_finite() && t > 0.0 => t,
            Some(_) | None => (ref_px * RELATIVE_BP_FALLBACK).max(f64::MIN_POSITIVE),
        };
        let (limit_vs_same, limit_vs_opp) = match side {
            Side::Buy => (
                match same_px {
                    Some(b) => ((limit_f - b) / step).clamp(-MAX_OFFSET_MAG, MAX_OFFSET_MAG),
                    None => 0.0,
                },
                match opp_px {
                    Some(a) => ((limit_f - a) / step).clamp(-MAX_OFFSET_MAG, MAX_OFFSET_MAG),
                    None => 0.0,
                },
            ),
            Side::Sell => (
                match same_px {
                    Some(a) => ((a - limit_f) / step).clamp(-MAX_OFFSET_MAG, MAX_OFFSET_MAG),
                    None => 0.0,
                },
                match opp_px {
                    Some(b) => ((b - limit_f) / step).clamp(-MAX_OFFSET_MAG, MAX_OFFSET_MAG),
                    None => 0.0,
                },
            ),
        };
        let mut queue_ahead_q = Q::zero();
        if let Some(ladder) = same_ladder {
            for lvl in ladder.iter() {
                let ahead = match side {
                    Side::Buy => lvl.price.compare(limit) != Cmp::Less,
                    Side::Sell => lvl.price.compare(limit) != Cmp::Greater,
                };
                if ahead {
                    queue_ahead_q = queue_ahead_q.add(&lvl.qty);
                }
            }
        }
        let mut exec_opp_q = Q::zero();
        if let Some(ladder) = opp_ladder {
            for lvl in ladder.iter() {
                let crossing = match side {
                    Side::Buy => lvl.price.compare(limit) != Cmp::Greater,
                    Side::Sell => lvl.price.compare(limit) != Cmp::Less,
                };
                if crossing {
                    exec_opp_q = exec_opp_q.add(&lvl.qty);
                }
            }
        }
        let queue_ahead = match q_to_f64(&queue_ahead_q) {
            Some(v) if v.is_finite() && v >= 0.0 => v,
            Some(_) | None => 0.0,
        };
        let exec_opp = match q_to_f64(&exec_opp_q) {
            Some(v) if v.is_finite() && v >= 0.0 => v,
            Some(_) | None => 0.0,
        };
        let exec_ratio = (exec_opp / qty_f).clamp(0.0, 1.0);
        let queue_ratio = (queue_ahead / qty_f).min(MAX_OFFSET_MAG);
        let touch_ratio = if same_touch_qty > 0.0 {
            (qty_f / same_touch_qty).min(MAX_OFFSET_MAG)
        } else {
            0.0
        };
        let flow = f64::from(recent_flow_rate);
        let flow_ratio = if flow.is_finite() && flow > 0.0 {
            (qty_f / flow).min(MAX_OFFSET_MAG)
        } else {
            0.0
        };
        Self {
            has_same_touch: same_px.is_some(),
            has_opp_touch: opp_px.is_some(),
            has_full_depth: is_full && (same_ladder.is_some() || opp_ladder.is_some()),
            limit_vs_same_touch_ticks: limit_vs_same.elem::<f32>(),
            limit_vs_opp_touch_ticks: limit_vs_opp.elem::<f32>(),
            queue_ahead_qty: queue_ahead.min(MAX_OFFSET_MAG).elem::<f32>(),
            queue_ahead_ratio: queue_ratio.elem::<f32>(),
            executable_opp_qty: exec_opp.min(MAX_OFFSET_MAG).elem::<f32>(),
            executable_ratio: exec_ratio.elem::<f32>(),
            order_vs_touch_ratio: touch_ratio.elem::<f32>(),
            order_vs_flow_ratio: flow_ratio.elem::<f32>(),
        }
    }
}

#[derive(Clone, PartialEq)]
pub struct Intervention {
    pub side: Side,
    pub price: Q,
    pub quantity: Q,
    pub arrival_ns: Option<u64>,
    pub immediate: bool,
    pub post_only: bool,
    pub basis: Basis,
    /// The chance this order was issued with, one in this many: 1 for an order issued with
    /// certainty, and the stated draw for a counterfactual limit behind it.
    pub one_in: u64,
    /// Exact order-relative execution coordinates computed from the live book at issue (Pillar 3).
    pub context: OrderContext,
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
    /// The bid at the horizon given a hypothesized fill of the order, evaluated before the
    /// outcome. Never pass a realized fraction to an unconditional read.
    BidGiven {
        fraction: f32,
    },
    /// The ask at the horizon given a hypothesized fill of the order. The two sides of the
    /// conditional response are read separately; neither is collapsed onto their midpoint.
    AskGiven {
        fraction: f32,
    },
}

pub const MEASURES: usize = Measure::AskGiven { fraction: 0.0 }.index() + 1;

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
            Measure::BidGiven { .. } => 7,
            Measure::AskGiven { .. } => 8,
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

// classified(measured_machine): fixed query feature vector width (30 base slots + 11 Pillar-3 OrderContext slots)
const QUERY: usize = 41;

fn smooth_asinh_f32(x: f32) -> f32 {
    if x.is_finite() {
        x.asinh()
    } else {
        0.0
    }
}

fn smooth_ln1p_f32(x: f32) -> f32 {
    if x.is_finite() && x > 0.0 {
        x.ln_1p()
    } else {
        0.0
    }
}

impl Query {
    /// The quote a read of a price is stated from, and whether it is the read's own.
    pub fn frame(&self) -> Option<(&Quote, bool)> {
        let [bid, ask, print] = &self.observation.quotes;
        let order = match self.measure {
            Measure::Bid | Measure::BidGiven { .. } => [bid, ask, print],
            Measure::Ask | Measure::AskGiven { .. } => [ask, bid, print],
            Measure::Print => [print, bid, ask],
            Measure::Settlement | Measure::Fill | Measure::Entry | Measure::Exit => return None,
        };
        order
            .iter()
            .enumerate()
            .find_map(|(place, quote)| quote.as_ref().map(|quote| (quote, place == 0)))
    }

    pub fn bounded(&self) -> Option<f32> {
        if self.measure == Measure::Settlement {
            self.observation.payout_limit
        } else {
            None
        }
    }

    /// Bounded grid tick interval `(lo_tick, hi_tick)` relative to the frame quote when the read's
    /// price lives on a bounded `[0, payout_limit]` venue grid.
    pub fn price_grid_bounds(&self) -> Result<Option<(f64, f64)>, String> {
        let Some(limit) = self.observation.payout_limit else {
            return Ok(None);
        };
        let Some((quote, _)) = self.frame() else {
            return Ok(None);
        };
        let Some(px) = q_to_f64(&quote.price) else {
            return Ok(None);
        };
        let Some(tick) = q_to_f64(&quote.tick.to_q()).filter(|t| *t > 0.0) else {
            return Ok(None);
        };
        let cap = f64::from(limit);
        if !cap.is_finite() || cap <= 0.0 {
            return Ok(None);
        }
        let lo = (0.0 - px) / tick;
        let hi = (cap - px) / tick;
        if lo <= hi && lo.is_finite() && hi.is_finite() {
            Ok(Some((lo, hi)))
        } else {
            Ok(None)
        }
    }

    /// What the market states now on this read's own terms: the read's own side of the quote,
    /// or for a settlement both sides, each as stated. No read is centred on their midpoint.
    pub fn anchors(&self) -> [Option<f32>; 2] {
        match self.measure {
            Measure::Bid | Measure::BidGiven { .. } => [self.observation.bid, None],
            Measure::Ask | Measure::AskGiven { .. } => [self.observation.ask, None],
            Measure::Print => [self.observation.last_print, None],
            Measure::Settlement => [self.observation.bid, self.observation.ask],
            Measure::Entry | Measure::Exit | Measure::Fill => [None, None],
        }
    }

    /// Each anchor in the units the head adds it in: log-odds of its share of a bounded award,
    /// or the read's own scale.
    pub fn anchor_terms(&self) -> Result<[Option<f32>; 2], String> {
        let [first, second] = self.anchors();
        if first.is_none() && second.is_none() {
            return Ok([None, None]);
        }
        let scale = self.scale()?;
        let bounded = self.bounded();
        let term = |anchor: Option<f32>| {
            anchor.map(|a| match bounded {
                Some(limit) => {
                    let p = (a / limit).clamp(f32::EPSILON, 1. - f32::EPSILON);
                    (p / (1. - p)).ln()
                }
                None => a / scale,
            })
        };
        Ok([term(first), term(second)])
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
            Measure::BidGiven { fraction } => {
                if !(0.0..=1.0).contains(&fraction) {
                    return Err("invalid hypothetical fill".into());
                }
                x[7] = fraction;
                6
            }
            Measure::AskGiven { fraction } => {
                if !(0.0..=1.0).contains(&fraction) {
                    return Err("invalid hypothetical fill".into());
                }
                x[7] = fraction;
                27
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
            // Pillar 3: exact order-relative execution coordinates [30..41).
            let ctx = &a.context;
            x[30] = f32::from(ctx.has_same_touch);
            x[31] = f32::from(ctx.has_opp_touch);
            x[32] = f32::from(ctx.has_full_depth);
            x[33] = smooth_asinh_f32(ctx.limit_vs_same_touch_ticks);
            x[34] = smooth_asinh_f32(ctx.limit_vs_opp_touch_ticks);
            x[35] = smooth_ln1p_f32(ctx.queue_ahead_qty);
            x[36] = smooth_ln1p_f32(ctx.queue_ahead_ratio);
            x[37] = smooth_ln1p_f32(ctx.executable_opp_qty);
            x[38] = ctx.executable_ratio.clamp(0.0, 1.0);
            x[39] = smooth_ln1p_f32(ctx.order_vs_touch_ratio);
            x[40] = smooth_ln1p_f32(ctx.order_vs_flow_ratio);
        } else if matches!(
            self.measure,
            Measure::Fill
                | Measure::Entry
                | Measure::Exit
                | Measure::BidGiven { .. }
                | Measure::AskGiven { .. }
        ) {
            return Err("action required".into());
        }
        let [first, second] = self.anchors();
        if let Some(anchor) = first {
            x[23] = 1.;
            x[24] = anchor / self.scale()?;
        }
        if let Some(anchor) = second {
            x[28] = 1.;
            x[29] = anchor / self.scale()?;
        }
        Ok(x)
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
            Measure::Bid
            | Measure::Ask
            | Measure::BidGiven { .. }
            | Measure::AskGiven { .. } => self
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
    /// True expected value in the target's own units (for a price read: `quote + E_mix[Delta_k] * tick`,
    /// where `E_mix[Delta_k] = (1 - p_stay) * E_cont[Delta_k]`; for Fill: expected fill fraction).
    pub mean: f64,
    /// Whether the theoretical first moment is finite (`false` only for unbounded price reads with
    /// `alpha <= 1.0`, per `CONSTITUTION.md` §5.2).
    pub mean_is_finite: bool,
    /// The read's scale in the target's own units (for Fill, the mixture's standard deviation).
    pub deviation: f64,
    /// For a read of a price, the law's tail index (> 0, no variance floor).
    pub df: Option<f32>,
    /// For Fill only, probability of zero, partial, full in that order from the monotone survival law.
    pub fill: Option<[f32; 3]>,
    /// For a read of a price, its law over the grid in its frame (`Query::frame`).
    pub law: Option<Law>,
    /// Explicit out-of-support epistemic novelty diagnostics (Pillar 6 / ACCEPTANCE §E1).
    pub epistemic: Epistemic,
}

/// Pillar 5: Structured marginal anchor linking an outcome cell in `Native` to the shared
/// continuous-time survival fill law and anchored settlement law so `scores_with_states`
/// decomposes as `sum_i log P_marginal_i + psi_theta - log Z`.
#[derive(Clone, PartialEq)]
pub enum MarginalAnchor {
    /// Joint `(whole, paid)` cell for one order on a bounded claim.
    OrderPayoff {
        intervention: Intervention,
        horizon_ns: u64,
        whole: bool,
        paid: bool,
    },
    /// Settlement payoff cell on a bounded claim.
    Settlement { paid: bool },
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
    /// Typed observed attributes of the governing branch, for example refund or review.
    pub terms: Vec<Q>,
    /// Optional structured marginal anchor for Pillar 5 unified joint decomposition.
    pub marginal: Option<MarginalAnchor>,
}

/// Pillar 4: Observed, right-censored, or interval-censored fill outcome for continuous-time
/// monotone survival supervision.
#[derive(Clone, PartialEq, Eq)]
pub enum FillObservation {
    /// Uncensored fill quantity at `query.horizon_ns` (also covers terminal market end with `0`
    /// filled and complete fills `filled == order_qty` realized before any stream gap).
    Observed { filled: Q },
    /// Exogenous censoring (stream gap / disconnect / end-of-tape) at `elapsed_ns < horizon_ns`
    /// with `covered == true` and `filled == 0`: exact `-log S_any(elapsed_ns)`.
    RightCensoredEmpty { elapsed_ns: u64 },
    /// Exogenous censoring at `elapsed_ns < horizon_ns` with `covered == true` and
    /// `0 < filled < order_qty`: exact `-log(1 - S_any(elapsed_ns)) - log P(T_whole > elapsed_ns | T_any <= elapsed_ns)`.
    RightCensoredPartial { elapsed_ns: u64, filled: Q },
    /// Exact fill-time interval `[lo_ns, hi_ns]` from `markout::Label { change: true }`:
    /// supervises exact arrival timing of first fill (`whole == false`) or complete fill (`whole == true`).
    Interval {
        lo_ns: u64,
        hi_ns: u64,
        whole: bool,
    },
}

#[derive(Clone)]
pub enum Target {
    Decision(Arc<decision::Comparison>),
    Scalar {
        query: Query,
        value: f32,
        /// Where the read is of a price: the cell its value came to, in its frame. None for a
        /// settlement, which is a bounded award scored on its own terms.
        cell: Option<Cell>,
    },
    /// Continuous-time survival fill observation (uncensored, right-censored, or interval-censored).
    Fill {
        query: Query,
        outcome: FillObservation,
    },
    Native {
        domain: Native,
        compatible: Vec<bool>,
    },
    /// A lesson a settlement teaches the reader: a choice among readings of a listing's
    /// governing text, scored by the reader's compositional heads.
    Reading(Arc<Lesson>),
}

impl Target {
    pub fn cut(&self) -> Result<u64, String> {
        match self {
            Self::Scalar { query, .. } | Self::Fill { query, .. } => Ok(query.observation.cut),
            Self::Native { domain, .. } => domain.cut(),
            Self::Decision(row) => row.domain().cut(),
            Self::Reading(lesson) => record_seq(&lesson.evidence),
        }
    }

    /// Maximum observation wall-clock timestamp carried by this target (for Pillar 6 cross-tape
    /// wall-clock causality tracking).
    pub fn observation_wall_ns(&self) -> Option<u64> {
        match self {
            Self::Scalar { query, .. } | Self::Fill { query, .. } => {
                Some(query.observation.at.wall_ns)
            }
            Self::Native { domain, .. } => domain.scope.iter().map(|o| o.at.wall_ns).max(),
            Self::Decision(row) => row.domain().scope.iter().map(|o| o.at.wall_ns).max(),
            Self::Reading(_) => None,
        }
    }

    /// Tape digest of the target's observations, when present.
    pub fn tape(&self) -> Option<[u8; 32]> {
        match self {
            Self::Scalar { query, .. } | Self::Fill { query, .. } => Some(query.observation.tape),
            Self::Native { domain, .. } => domain.scope.first().map(|o| o.tape),
            Self::Decision(row) => row.domain().scope.first().map(|o| o.tape),
            Self::Reading(_) => None,
        }
    }
}

/// A tape record's sequence number.
pub fn record_seq(record: &Mag) -> Result<u64, String> {
    match record {
        Mag::Small { value } => Ok(*value),
        Mag::Wide { .. } => Err("a record past 64 bits".into()),
    }
}

/// When a lesson may train: once the determination that settles it is on the tape, and strictly
/// after the record its texts were last stated at.
pub fn lesson_usable(lesson: &Lesson) -> Result<u64, String> {
    let evidence = record_seq(&lesson.evidence)?;
    let settled = record_seq(&lesson.record)?;
    Ok(settled.max(
        evidence
            .checked_add(1)
            .ok_or("a record at the end of the tape")?,
    ))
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

/// Parse CLI `--reader-dtype` value (`f32` or `f16`).
pub fn parse_reader_dtype(name: &str) -> Result<FloatDType, String> {
    match name {
        "f32" => Ok(FloatDType::F32),
        "f16" => Ok(FloatDType::F16),
        other => Err(format!("unsupported --reader-dtype {other}; expected f32 or f16")),
    }
}

/// Whether `device` is a non-CPU accelerator (CUDA), where bucketing variable batch dimensions
/// avoids CubeCL shape-recompilation churn.
pub(super) fn is_cuda_device(d: &Device) -> bool {
    *d != Device::flex().autodiff() && *d != Device::flex()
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

#[cfg(test)]
mod tests {
    use super::history::{F, TOUCH};
    use super::physical::P;
    use super::*;
    use exact::num::{PosMag, Sign};
    use exact::schema::BookLevel;
    use view::{Ladder, Stamp};

    fn observation(
        bid: Option<f32>,
        ask: Option<f32>,
        payout_limit: Option<f32>,
    ) -> Arc<Observation> {
        Arc::new(Observation {
            tape: [0u8; 32],
            cut: 1,
            at: Stamp {
                wall_ns: 1,
                monotonic_ns: 1,
            },
            listing: (b"test".to_vec(), b"anchors".to_vec()),
            origin: "test".into(),
            book_seq: Some(1),
            sources: Vec::new(),
            missing_sources: 0,
            one_in: 1,
            bid,
            ask,
            last_print: None,
            payout_limit,
            settlement_scale: payout_limit,
            reference_scale: None,
            quotes: [None, None, None],
            realized_vol_ticks: 0.0,
            recent_flow_rate: 0.0,
            recall_max_sim: 0.0,
            latest: Arc::new([0.; P]),
            neighbors: Arc::new(Vec::new()),
            statements: Vec::new(),
            declaration: Arc::new([0.; F]),
            filtered: Arc::new(Vec::new()),
            filtered_std: Arc::new(Vec::new()),
            filtered_grad: Arc::new(Vec::new()),
            filter_rates: Arc::new(Vec::new()),
            event_filtered: Arc::new([0.; P]),
            event_filtered_std: Arc::new([0.; P]),
            event_filtered_grad: Arc::new([0.; P]),
            event_rate: 0.5,
            own: Arc::new([0.; F]),
            touch: [0.; TOUCH],
        })
    }

    fn read(observation: &Arc<Observation>, measure: Measure) -> Query {
        Query {
            observation: observation.clone(),
            measure,
            horizon_ns: 1,
            action: None,
        }
    }

    #[test]
    fn a_read_is_anchored_on_its_own_side_and_a_settlement_on_both() {
        let quoted = observation(Some(0.40), Some(0.46), Some(1.));
        let wider = observation(Some(0.40), Some(0.60), Some(1.));
        assert_eq!(read(&quoted, Measure::Bid).anchors(), [Some(0.40), None]);
        assert_eq!(read(&quoted, Measure::Ask).anchors(), [Some(0.46), None]);
        assert_eq!(
            read(&quoted, Measure::Settlement).anchors(),
            [Some(0.40), Some(0.46)]
        );
        assert_eq!(
            read(&quoted, Measure::Bid).anchors(),
            read(&wider, Measure::Bid).anchors()
        );
        assert_ne!(
            read(&quoted, Measure::Ask).anchors(),
            read(&wider, Measure::Ask).anchors()
        );
        for observation in [&quoted, &wider] {
            let bid = read(observation, Measure::BidGiven { fraction: 1. });
            let [Some(term), None] = bid.anchor_terms().expect("terms") else {
                panic!("a bid read has one anchor");
            };
            assert!((term * bid.scale().expect("scale") - 0.40).abs() < 1e-6);
        }
        let [Some(bid), Some(ask)] = read(&quoted, Measure::Settlement)
            .anchor_terms()
            .expect("terms")
        else {
            panic!("a two-sided quote anchors a settlement on both sides");
        };
        assert!((bid - (0.40f32 / 0.60).ln()).abs() < 1e-6);
        assert!((ask - (0.46f32 / 0.54).ln()).abs() < 1e-6);
        let one_sided = observation(None, Some(0.46), Some(1.));
        assert_eq!(
            read(&one_sided, Measure::Settlement).anchors(),
            [None, Some(0.46)]
        );
        assert_eq!(read(&one_sided, Measure::Bid).anchors(), [None, None]);
        assert_eq!(
            read(&one_sided, Measure::Bid).anchor_terms(),
            Ok([None, None])
        );
    }

    /// Pillar 3 Precision Control: Two BTC limit orders 1 tick apart (`$95,000.00` vs `$95,000.01`)
    /// produce strictly distinct order-relative offsets, queue ahead, and executable ratio in `f64`
    /// before entering `f32` query tensors.
    #[test]
    fn order_context_distinguishes_one_tick_on_high_price_btc() {
        let cents = |n: u64| {
            Q::from_ratio(
                Sign::Pos,
                Mag::from_u64(n),
                PosMag::from_u64(100).expect("100"),
            )
        };
        let bids = Ladder::from_wire(
            &[BookLevel {
                price: cents(9_500_000),
                qty: Q::from_u64(4),
            }],
            true,
        );
        let asks = Ladder::from_wire(
            &[BookLevel {
                price: cents(9_500_001),
                qty: Q::from_u64(2),
            }],
            false,
        );
        let snap = OrderBookSnapshot {
            bids: Some(&bids),
            asks: Some(&asks),
            is_full: true,
            tick_step: Some(0.01),
            recent_flow_rate: 10.0,
        };
        let passive = OrderContext::from_book(Side::Buy, &cents(9_500_000), &Q::from_u64(2), &snap);
        let crossing = OrderContext::from_book(Side::Buy, &cents(9_500_001), &Q::from_u64(2), &snap);
        assert!((passive.limit_vs_same_touch_ticks - 0.0).abs() < 1e-5);
        assert!((passive.limit_vs_opp_touch_ticks + 1.0).abs() < 1e-5);
        assert!((passive.queue_ahead_qty - 4.0).abs() < 1e-5);
        assert!((passive.executable_ratio - 0.0).abs() < 1e-5);

        assert!((crossing.limit_vs_same_touch_ticks - 1.0).abs() < 1e-5);
        assert!((crossing.limit_vs_opp_touch_ticks - 0.0).abs() < 1e-5);
        assert!((crossing.queue_ahead_qty - 0.0).abs() < 1e-5);
        assert!((crossing.executable_ratio - 1.0).abs() < 1e-5);
    }
}
