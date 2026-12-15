//! One checkpoint: source encoder, temporal filters, shared world representation,
//! action-conditional reads and optimizer. A query never changes the history.
//! Numeric outputs are estimates, not settlement programs or certified cash.
mod checkpoint;
pub mod dataset;
pub mod decision;
mod history;
mod memory;
mod network;
mod readings;
mod train;
use crate::number::{count, rational};
use burn::prelude::*;
pub use checkpoint::Lineage;
use exact::num::{Mag, Q};
pub use reading::semantic::live::Lesson;
use exact::schema::Side;
pub use history::{inline_tokens, value, History, Learned, Observation, Text};
pub use memory::{Recall, RecallCensus};
pub use network::{Architecture, Coder, Kept, SWEEP_TOKENS};
pub use reading::processor::Processor;
use std::sync::Arc;
pub use train::{Example, LessonScore, Rates, Trainer, TrainingStats};
pub mod tick;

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
#[derive(Clone)]
pub struct Intervention {
    pub side: Side,
    pub price: Q,
    pub quantity: Q,
    pub arrival_ns: Option<u64>,
    pub immediate: bool,
    pub post_only: bool,
    pub basis: Basis,
    /// The chance this order was issued with, one in this many: 1 for an order issued with
    /// certainty (the desk's own, the best limit of its side), and the stated draw for a
    /// counterfactual limit behind it. Within its family a trial weighs in proportion to it.
    pub one_in: u64,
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
// classified(measured_machine): fixed query feature vector width (30 slots in Query::encode)
const QUERY: usize = 30;
impl Query {
    /// The quote a read of a price is stated from, and whether it is the read's own: a bid read's
    /// own is the bid, an ask read's the ask, a print read's the last print; where its own does not
    /// stand, the first that does of the other side and the last print. None for a read that is not
    /// of a price.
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
    /// What the market states now on this read's own terms: the read's own side of the quote,
    /// or for a settlement both sides, each as stated. No read is centred on their midpoint,
    /// and a read with no quote has no anchor.
    pub fn anchors(&self) -> [Option<f32>; 2] {
        match self.measure {
            Measure::Bid | Measure::BidGiven { .. } => [self.observation.bid, None],
            Measure::Ask | Measure::AskGiven { .. } => [self.observation.ask, None],
            Measure::Print => [self.observation.last_print, None],
            Measure::Settlement => [self.observation.bid, self.observation.ask],
            Measure::Entry | Measure::Exit | Measure::Fill => [None, None],
        }
    }
    /// Each anchor in the units the head adds it in: the log-odds of its share of a bounded
    /// award (an endpoint quote is not a logical certainty), or the read's own scale.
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
    /// The read's location in the target's own units, as a float to show: a price read's law is in
    /// `law`, exactly in its frame (for Fill, the expected fill fraction).
    pub mean: f64,
    /// The read's scale in the target's own units (for Fill, the mixture's standard deviation).
    pub deviation: f64,
    /// For a read of a price, the law's tail index (> 0, no variance floor).
    pub df: Option<f32>,
    /// For Fill only, probability of zero, partial, full in that order.
    pub fill: Option<[f32; 3]>,
    /// For a read of a price, its law over the grid in its frame (`Query::frame`).
    pub law: Option<Law>,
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
        /// Where the read is of a price: the cell its value came to, in its frame. None for a
        /// settlement, which is a bounded award scored on its own terms.
        cell: Option<Cell>,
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
    /// A lesson a settlement teaches the reader: a choice among readings of a listing's
    /// governing text, scored by the reader's compositional heads. Its cut is the record its
    /// texts were last stated at.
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
    Ok(settled.max(evidence.checked_add(1).ok_or("a record at the end of the tape")?))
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
#[cfg(test)]
mod tests {
    use super::history::{F, TOUCH};
    use super::*;
    use view::Stamp;

    fn observation(bid: Option<f32>, ask: Option<f32>, payout_limit: Option<f32>) -> Arc<Observation> {
        Arc::new(Observation {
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
            latest: Arc::new([0.; F]),
            neighbors: Arc::new(Vec::new()),
            statements: Vec::new(),
            declaration: Arc::new([0.; F]),
            variance: Arc::new([0.; F]),
            filtered: Arc::new(Vec::new()),
            filtered_grad: Arc::new(Vec::new()),
            filter_rates: Arc::new(Vec::new()),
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

    /// Each read is anchored on what the market states for that read: a bid read on the bid,
    /// an ask read on the ask, a settlement on both sides as stated. No read is anchored on
    /// their midpoint, so a move of one side moves only the reads on that side.
    #[test]
    fn a_read_is_anchored_on_its_own_side_and_a_settlement_on_both() {
        let quoted = observation(Some(0.40), Some(0.46), Some(1.));
        let wider = observation(Some(0.40), Some(0.60), Some(1.));
        assert_eq!(read(&quoted, Measure::Bid).anchors(), [Some(0.40), None]);
        assert_eq!(read(&quoted, Measure::Ask).anchors(), [Some(0.46), None]);
        assert_eq!(read(&quoted, Measure::Settlement).anchors(), [Some(0.40), Some(0.46)]);
        assert_eq!(read(&quoted, Measure::Bid).anchors(), read(&wider, Measure::Bid).anchors());
        assert_ne!(read(&quoted, Measure::Ask).anchors(), read(&wider, Measure::Ask).anchors());
        // An unbounded read's anchor is stated in the read's own scale, and in price it is the
        // side itself whatever that scale is: the ask moving rescales a bid read's term, and
        // moves its anchor not at all.
        for observation in [&quoted, &wider] {
            let bid = read(observation, Measure::BidGiven { fraction: 1. });
            let [Some(term), None] = bid.anchor_terms().expect("terms") else {
                panic!("a bid read has one anchor");
            };
            assert!((term * bid.scale().expect("scale") - 0.40).abs() < 1e-6);
        }
        // A bounded settlement takes each side as the log-odds of its share of the award.
        let [Some(bid), Some(ask)] = read(&quoted, Measure::Settlement)
            .anchor_terms()
            .expect("terms")
        else {
            panic!("a two-sided quote anchors a settlement on both sides");
        };
        assert!((bid - (0.40f32 / 0.60).ln()).abs() < 1e-6);
        assert!((ask - (0.46f32 / 0.54).ln()).abs() < 1e-6);
        // One side stated is one anchor, and no quote is no anchor: nothing stands in for it.
        let one_sided = observation(None, Some(0.46), Some(1.));
        assert_eq!(read(&one_sided, Measure::Settlement).anchors(), [None, Some(0.46)]);
        assert_eq!(read(&one_sided, Measure::Bid).anchors(), [None, None]);
        assert_eq!(read(&one_sided, Measure::Bid).anchor_terms(), Ok([None, None]));
    }
}
