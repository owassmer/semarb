//! Examples on disk: every label a recording matured, written once, so that a step reads rows
//! at the speed of the device and not at the speed of the fold that made them.
//!
//! Settlement disputes append withdrawals naming the exact rows in the
//! writer's original order. A training cut sees just the withdrawals
//! already recorded at that cut. Independent examples retain their place.
//!
//! A row is an [`Example`] exactly as the trainer takes it (its target, with every observation
//! the target reads, and the cut it may train at) and, where available, the count table's forecast
//! for the same order at issue. Nothing is derived on the way in or out:
//! the bytes of a row decode to an example the step computes the same loss on.
//!
//! Rows are written in the order their labels matured, in segments. A segment is one file,
//! whole in itself: a header naming the weights whose recall and codes its observations carry,
//! then each text's tokens once, each observation once, each row, and a seal over all of it. A segment
//! exists under its name only once sealed, so a run that stops leaves a prefix of whole
//! segments and says so; [`Writer::finish`] states the set complete.
//!
//! A segment ends between two records of the recording, never inside one, and states where: the
//! last cut its writer had read, and the digest of the recording through that cut. Every label
//! usable by that cut is in it or before it, so the segments up to any one of them are exactly
//! what weights trained through its cut may have learned from, and a checkpoint of them is bound
//! to the recording as one trained in the fold's own loop is.
//!
//! An observation's neighbours and their codes are those the weights named in the header
//! recalled and coded at the observation's cut, as they are for a row trained in the fold's own
//! loop. A set is rewritten under newer weights to refresh them.
use super::{
    decision::Comparison,
    history::{Features, Neighbor, Observation, Text, F, TOUCH},
    memory::{Code, CODE},
    physical::{NeighborDynamics, Physical, P},
    Award, Basis, Cell, Example, FillObservation, Intervention, Lesson, MarginalAnchor, Measure,
    Native, OrderContext, Query, Quote, Target,
};
use crate::number::NUMBER;
use exact::{
    name::{Scoped, Source},
    num::{Mag, PosMag, Q, Sign},
    schema::{Digest, Side, SourceVersion},
};
use reading::formula::{Graph, Program};
use reading::semantic::graph::ByteSpan;
use view::encoding::{decode_all, Encoded as _};
use sha2::{Digest as _, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    path::{Path, PathBuf},
    sync::Arc,
};
use view::Stamp;

const MAGIC: &[u8] = b"semarb examples 6\n";
const COMPLETE: &str = "complete";
const SEALED: &str = "examples";
const OPEN: &str = "partial";

/// The weights whose recall and codes a set's observations carry, and the tokenizer its texts
/// were tokenized by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Origin {
    /// The reader's weights file the lineage began from.
    pub initial: [u8; 32],
    pub tokenizer: [u8; 32],
    pub config: [u8; 32],
    /// The checkpoint the weights were resumed from, where they were; otherwise they are the
    /// lineage's first, as initialized.
    pub checkpoint: Option<[u8; 32]>,
    pub steps: u64,
    /// The last cut whose labels those weights have trained on, where they have trained. A row
    /// observed at or before it is not out of sample for them, nor for any weights that came of
    /// them: its neighbours were recalled and coded with what later labels taught.
    pub through: Option<u64>,
}

/// The table's forecast when the order was issued, before its outcome was observed.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Reference {
    /// Filled quantity divided by submitted quantity. A fraction alone cannot recover
    /// the frequency of any or complete fills.
    Fraction(f32),
    /// The same fraction and the counts of orders observed, filled at least in part,
    /// and filled in full, respectively.
    Fill {
        fraction: f32,
        labels: u64,
        filled: u64,
        whole: u64,
    },
    /// Mean change in the bid or ask given the specified fill outcome, in ticks
    /// of that side's initial quote, and the number of labels behind it.
    Price { steps: f64, labels: u64 },
    /// Empirical 4-cell `(whole, paid)` joint probabilities from the count table at issue,
    /// in `CELLS` order (`[(T,T), (T,F), (F,T), (F,F)]`), together with determinations behind them.
    Joint { probs: [f32; 4], determinations: u64 },
}
impl Reference {
    fn check(self, target: &Target) -> Result<(), String> {
        match self {
            Self::Fraction(fraction) | Self::Fill { fraction, .. } => {
                let Target::Fill { query, .. } = target else {
                    return Err("a fill reference on a different target".into());
                };
                if query.measure != Measure::Fill
                    || query.action.as_ref().is_none_or(|a| !a.quantity.is_positive())
                {
                    return Err("a fill reference without a fill query on an order".into());
                }
                if !(0.0..=1.0).contains(&fraction) {
                    return Err("a reference fraction outside the unit interval".into());
                }
                if let Self::Fill { labels, filled, whole, .. } = self {
                    if labels == 0
                        || filled > labels
                        || whole > filled
                        || ((filled == 0) != (fraction == 0.))
                        || (whole == labels && fraction != 1.)
                    {
                        return Err("inconsistent reference fill counts".into());
                    }
                }
            }
            Self::Price { steps, labels } => {
                let Target::Scalar { query, cell: Some(_), .. } = target else {
                    return Err("a price reference without a price cell".into());
                };
                let (Measure::BidGiven { fraction } | Measure::AskGiven { fraction }) = query.measure
                else {
                    return Err("a price reference without a conditional quote".into());
                };
                if query.action.as_ref().is_none_or(|a| !a.quantity.is_positive())
                    || !matches!(query.frame(), Some((_, true)))
                    || (fraction != 0. && fraction != 1.)
                {
                    return Err("a price reference without its order, quote or fill outcome".into());
                }
                if !steps.is_finite() || labels == 0 {
                    return Err("invalid reference price change or count".into());
                }
            }
            Self::Joint { probs, determinations } => {
                let Target::Native { domain, .. } = target else {
                    return Err("a joint reference on a non-native target".into());
                };
                // classified(wire_fact): 4-cell (whole, paid) order-payoff domain has 4 joint outcomes
                const JOINT_CELLS: usize = 4;
                // classified(measured_machine): binary32 normalization tolerance across 4 simplex entries
                const SIMPLEX_TOL: f32 = 1e-4;
                let sum: f32 = probs.iter().sum();
                if domain.outcomes.len() != JOINT_CELLS
                    || determinations == 0
                    || probs.iter().any(|p| !p.is_finite() || !(0.0..=1.0).contains(p))
                    || (sum - 1.0).abs() > SIMPLEX_TOL
                {
                    return Err("invalid 4-cell joint reference".into());
                }
            }
        }
        Ok(())
    }
}

/// One label and any matching forecast from the count table.
pub struct Row {
    pub example: Example,
    pub table: Option<Reference>,
}

/// Where a segment ends in its recording: the last cut its writer had read when it sealed it,
/// and the digest of the recording's envelopes through that cut.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Boundary {
    pub through: u64,
    pub prefix: [u8; 32],
}

/// What a set holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extent {
    pub segments: u64,
    /// Physical labels, including any withdrawn in a subsequent record.
    pub rows: u64,
    /// Whether its writer finished: the rows are every label of the recording it read, to the
    /// cut it read through. A set without this is a prefix a writer was still extending or
    /// stopped in.
    pub complete: Option<u64>,
}

fn io(path: &Path, e: std::io::Error) -> String {
    format!("{}: {e}", path.display())
}
fn len(n: usize) -> Result<u64, String> {
    u64::try_from(n).map_err(|_| "a length past 64 bits".to_owned())
}

// ---- writing a value ----

fn put_u64(out: &mut Vec<u8>, x: u64) {
    out.extend_from_slice(&x.to_le_bytes());
}
fn put_len(out: &mut Vec<u8>, n: usize) -> Result<(), String> {
    put_u64(out, len(n)?);
    Ok(())
}
fn put_bool(out: &mut Vec<u8>, x: bool) {
    out.push(u8::from(x));
}
fn put_f32(out: &mut Vec<u8>, x: f32) {
    out.extend_from_slice(&x.to_bits().to_le_bytes());
}
fn put_floats(out: &mut Vec<u8>, xs: &[f32]) {
    for x in xs {
        put_f32(out, *x);
    }
}
fn put_bytes(out: &mut Vec<u8>, x: &[u8]) -> Result<(), String> {
    put_len(out, x.len())?;
    out.extend_from_slice(x);
    Ok(())
}
fn put_opt<T>(
    out: &mut Vec<u8>,
    x: Option<&T>,
    put: impl FnOnce(&mut Vec<u8>, &T) -> Result<(), String>,
) -> Result<(), String> {
    match x {
        None => {
            out.push(0);
            Ok(())
        }
        Some(x) => {
            out.push(1);
            put(out, x)
        }
    }
}
fn put_opt_u64(out: &mut Vec<u8>, x: Option<u64>) -> Result<(), String> {
    put_opt(out, x.as_ref(), |out, x| {
        put_u64(out, *x);
        Ok(())
    })
}
fn put_opt_f32(out: &mut Vec<u8>, x: Option<f32>) -> Result<(), String> {
    put_opt(out, x.as_ref(), |out, x| {
        put_f32(out, *x);
        Ok(())
    })
}
/// Tags 0 and 1 retain the exact encoding of the optional quantity fraction.
fn put_reference(out: &mut Vec<u8>, table: Option<Reference>) {
    match table {
        None => out.push(0),
        Some(Reference::Fraction(fraction)) => {
            out.push(1);
            put_f32(out, fraction);
        }
        Some(Reference::Fill { fraction, labels, filled, whole }) => {
            out.push(2);
            put_f32(out, fraction);
            put_u64(out, labels);
            put_u64(out, filled);
            put_u64(out, whole);
        }
        Some(Reference::Price { steps, labels }) => {
            out.push(3);
            out.extend_from_slice(&steps.to_le_bytes());
            put_u64(out, labels);
        }
        Some(Reference::Joint { probs, determinations }) => {
            out.push(4);
            put_floats(out, &probs);
            put_u64(out, determinations);
        }
    }
}
fn put_bools(out: &mut Vec<u8>, xs: &[bool]) -> Result<(), String> {
    put_len(out, xs.len())?;
    for x in xs {
        put_bool(out, *x);
    }
    Ok(())
}
fn put_float_list(out: &mut Vec<u8>, xs: &[f32]) -> Result<(), String> {
    put_len(out, xs.len())?;
    put_floats(out, xs);
    Ok(())
}
fn put_mag(out: &mut Vec<u8>, x: &Mag) -> Result<(), String> {
    let limbs = x.limb_len();
    put_len(out, limbs)?;
    for i in 0..limbs {
        put_u64(out, x.limb_at(i));
    }
    Ok(())
}
fn put_q(out: &mut Vec<u8>, x: &Q) -> Result<(), String> {
    match x {
        Q::Zero => {
            out.push(0);
            Ok(())
        }
        Q::Of { sign, size } => {
            out.push(match sign {
                Sign::Pos => 1,
                Sign::Neg => 2,
            });
            put_mag(out, size.numer().as_mag())?;
            put_mag(out, size.denom().as_mag())
        }
    }
}
fn put_span(out: &mut Vec<u8>, x: &ByteSpan) -> Result<(), String> {
    put_len(out, x.start)?;
    put_len(out, x.end)
}
/// A lesson as its programs' places in the segment, its compatible flags, and the listing's
/// layers and slots its choice is read over: the choice itself is those programs rendered
/// ([`Lesson::rendered`]), so it is not written.
fn put_lesson(out: &mut Vec<u8>, x: &Lesson, places: &[u64]) -> Result<(), String> {
    if places.len() != x.choice.alternatives.len() || places.len() != x.programs.len() {
        return Err("a lesson whose programs and alternatives differ in number".into());
    }
    put_mag(out, &x.evidence)?;
    put_mag(out, &x.record)?;
    put_bytes(out, x.choice.id.as_bytes())?;
    put_bytes(out, x.choice.task.as_bytes())?;
    put_len(out, places.len())?;
    for place in places {
        put_u64(out, *place);
    }
    out.extend_from_slice(&x.choice.digest());
    put_bools(out, &x.choice.compatible)?;
    put_len(out, x.layers.len())?;
    for (layer, length) in &x.layers {
        put_bytes(out, layer.as_bytes())?;
        put_len(out, *length)?;
    }
    put_len(out, x.slots.len())?;
    for (layer, span) in &x.slots {
        put_bytes(out, layer.as_bytes())?;
        put_span(out, span)?;
    }
    put_len(out, x.bodies.len())?;
    for (layer, body) in &x.bodies {
        put_bytes(out, layer.as_bytes())?;
        put_bytes(out, body.as_bytes())?;
    }
    put_bytes(out, x.construction.as_bytes())?;
    Ok(())
}
fn put_award(out: &mut Vec<u8>, x: &Award) -> Result<(), String> {
    put_opt(out, x.amount.as_ref(), put_q)?;
    put_opt_u64(out, x.due_after_ns)?;
    put_bool(out, x.asset_matches_quote);
    put_len(out, x.terms.len())?;
    for term in &x.terms {
        put_q(out, term)?;
    }
    put_opt(out, x.marginal.as_ref(), put_marginal_anchor)?;
    Ok(())
}
fn put_marginal_anchor(out: &mut Vec<u8>, m: &MarginalAnchor) -> Result<(), String> {
    match m {
        MarginalAnchor::OrderPayoff {
            intervention,
            horizon_ns,
            whole,
            paid,
        } => {
            out.push(0);
            put_intervention(out, intervention)?;
            put_u64(out, *horizon_ns);
            put_bool(out, *whole);
            put_bool(out, *paid);
        }
        MarginalAnchor::Settlement { paid } => {
            out.push(1);
            put_bool(out, *paid);
        }
    }
    Ok(())
}
fn put_order_context(out: &mut Vec<u8>, c: &OrderContext) {
    put_bool(out, c.has_same_touch);
    put_bool(out, c.has_opp_touch);
    put_bool(out, c.has_full_depth);
    put_f32(out, c.limit_vs_same_touch_ticks);
    put_f32(out, c.limit_vs_opp_touch_ticks);
    put_f32(out, c.queue_ahead_qty);
    put_f32(out, c.queue_ahead_ratio);
    put_f32(out, c.executable_opp_qty);
    put_f32(out, c.executable_ratio);
    put_f32(out, c.order_vs_touch_ratio);
    put_f32(out, c.order_vs_flow_ratio);
}
fn put_fill_observation(out: &mut Vec<u8>, f: &FillObservation) -> Result<(), String> {
    match f {
        FillObservation::Observed { filled } => {
            out.push(0);
            put_q(out, filled)?;
        }
        FillObservation::RightCensoredEmpty { elapsed_ns } => {
            out.push(1);
            put_u64(out, *elapsed_ns);
        }
        FillObservation::RightCensoredPartial { elapsed_ns, filled } => {
            out.push(2);
            put_u64(out, *elapsed_ns);
            put_q(out, filled)?;
        }
        FillObservation::Interval {
            lo_ns,
            hi_ns,
            whole,
        } => {
            out.push(3);
            put_u64(out, *lo_ns);
            put_u64(out, *hi_ns);
            put_bool(out, *whole);
        }
    }
    Ok(())
}
fn put_measure(out: &mut Vec<u8>, x: Measure) {
    match x {
        Measure::Bid => out.push(0),
        Measure::Ask => out.push(1),
        Measure::Print => out.push(2),
        Measure::Settlement => out.push(3),
        Measure::Fill => out.push(4),
        Measure::Entry => out.push(5),
        Measure::Exit => out.push(6),
        Measure::BidGiven { fraction } => {
            out.push(7);
            put_f32(out, fraction);
        }
        Measure::AskGiven { fraction } => {
            out.push(8);
            put_f32(out, fraction);
        }
    }
}
fn put_intervention(out: &mut Vec<u8>, x: &Intervention) -> Result<(), String> {
    put_bool(out, x.side == Side::Buy);
    put_q(out, &x.price)?;
    put_q(out, &x.quantity)?;
    put_opt_u64(out, x.arrival_ns)?;
    put_bool(out, x.immediate);
    put_bool(out, x.post_only);
    out.push(match x.basis {
        Basis::Displayed => 0,
        Basis::TradedThrough => 1,
        Basis::Venue => 2,
    });
    put_u64(out, x.one_in);
    put_order_context(out, &x.context);
    Ok(())
}

// ---- reading a value ----

struct Cursor<'a> {
    bytes: &'a [u8],
}
impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (head, rest) = self
            .bytes
            .split_at_checked(n)
            .ok_or("a segment shorter than its records")?;
        self.bytes = rest;
        Ok(head)
    }
    fn array<const N: usize>(&mut self) -> Result<[u8; N], String> {
        self.take(N)?
            .try_into()
            .map_err(|_| "a field of the wrong width".to_owned())
    }
    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.array::<1>()?[0])
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(self.array()?))
    }
    /// A count of things each at least one byte wide: never more than the bytes left, so a
    /// corrupt count cannot ask for memory the segment does not hold.
    fn count(&mut self) -> Result<usize, String> {
        let n = usize::try_from(self.u64()?).map_err(|_| "a count past this machine's")?;
        if n > self.bytes.len() {
            return Err("a count past the segment's end".into());
        }
        Ok(n)
    }
    fn usize(&mut self) -> Result<usize, String> {
        usize::try_from(self.u64()?).map_err(|_| "a number past this machine's".to_owned())
    }
    fn bool(&mut self) -> Result<bool, String> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(format!("{other} where a truth value stands")),
        }
    }
    fn f32(&mut self) -> Result<f32, String> {
        Ok(f32::from_bits(u32::from_le_bytes(self.array()?)))
    }
    fn reference(&mut self) -> Result<Option<Reference>, String> {
        match self.u8()? {
            0 => Ok(None),
            1 => Ok(Some(Reference::Fraction(self.f32()?))),
            2 => Ok(Some(Reference::Fill {
                fraction: self.f32()?,
                labels: self.u64()?,
                filled: self.u64()?,
                whole: self.u64()?,
            })),
            3 => Ok(Some(Reference::Price {
                steps: f64::from_le_bytes(self.array()?),
                labels: self.u64()?,
            })),
            4 => Ok(Some(Reference::Joint {
                probs: self.floats::<4>()?,
                determinations: self.u64()?,
            })),
            other => Err(format!("{other} where a table reference stands")),
        }
    }
    fn floats<const N: usize>(&mut self) -> Result<[f32; N], String> {
        let mut xs = [0.; N];
        for x in &mut xs {
            *x = self.f32()?;
        }
        Ok(xs)
    }
    fn bytes(&mut self) -> Result<&'a [u8], String> {
        let n = self.count()?;
        self.take(n)
    }
    fn string(&mut self) -> Result<String, String> {
        String::from_utf8(self.bytes()?.to_vec()).map_err(|_| "text that is not UTF-8".to_owned())
    }
    fn opt<T>(
        &mut self,
        take: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        match self.u8()? {
            0 => Ok(None),
            1 => take(self).map(Some),
            other => Err(format!("{other} where presence stands")),
        }
    }
    fn list<T>(
        &mut self,
        mut take: impl FnMut(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        let n = self.count()?;
        let mut xs = Vec::with_capacity(n);
        for _ in 0..n {
            xs.push(take(self)?);
        }
        Ok(xs)
    }
    fn mag(&mut self) -> Result<Mag, String> {
        let limbs = self.list(Self::u64)?;
        let n = limbs.len();
        let mag = Mag::from_limbs(limbs);
        if mag.limb_len() != n {
            return Err("a number written with zero limbs at its top".into());
        }
        Ok(mag)
    }
    fn q(&mut self) -> Result<Q, String> {
        let sign = match self.u8()? {
            0 => return Ok(Q::Zero),
            1 => Sign::Pos,
            2 => Sign::Neg,
            other => return Err(format!("{other} where a sign stands")),
        };
        let numer = self.mag()?;
        let denom = PosMag::from_mag(self.mag()?).ok_or("a ratio over zero")?;
        match Q::from_ratio(sign, numer, denom) {
            Q::Zero => Err("a signed ratio that is zero".into()),
            q @ Q::Of { .. } => Ok(q),
        }
    }
    fn span(&mut self) -> Result<ByteSpan, String> {
        let start = self.usize()?;
        let end = self.usize()?;
        ByteSpan::new(start, end)
    }
    fn lesson(&mut self, held: &[Program]) -> Result<Lesson, String> {
        let evidence = self.mag()?;
        let record = self.mag()?;
        let id = self.string()?;
        let task = self.string()?;
        let mut programs = Vec::new();
        for _ in 0..self.count()? {
            programs.push(place(held, self, "a program")?);
        }
        let stated: [u8; 32] = self.array()?;
        let compatible = self.list(Self::bool)?;
        let layers = self.list(|c| Ok((c.string()?, c.usize()?)))?;
        let slots = self.list(|c| Ok((c.string()?, c.span()?)))?;
        let mut bodies = BTreeMap::new();
        for _ in 0..self.count()? {
            let layer = self.string()?;
            if bodies.insert(layer, self.string()?).is_some() {
                return Err("a lesson with one layer twice".into());
            }
        }
        let construction = self.string()?;
        let choice = Lesson::rendered(id, task, &programs, compatible, &layers, &slots)?;
        if choice.digest() != stated {
            return Err("a lesson whose rendering is not the choice it was written with".into());
        }
        Ok(Lesson {
            evidence,
            record,
            choice,
            programs,
            layers,
            slots,
            bodies,
            construction,
        })
    }
    fn award(&mut self) -> Result<Award, String> {
        Ok(Award {
            amount: self.opt(Self::q)?,
            due_after_ns: self.opt(Self::u64)?,
            asset_matches_quote: self.bool()?,
            terms: self.list(Self::q)?,
            marginal: self.opt(Self::marginal_anchor)?,
        })
    }
    fn marginal_anchor(&mut self) -> Result<MarginalAnchor, String> {
        match self.u8()? {
            0 => Ok(MarginalAnchor::OrderPayoff {
                intervention: self.intervention()?,
                horizon_ns: self.u64()?,
                whole: self.bool()?,
                paid: self.bool()?,
            }),
            1 => Ok(MarginalAnchor::Settlement { paid: self.bool()? }),
            other => Err(format!("{other} where a marginal anchor stands")),
        }
    }
    fn order_context(&mut self) -> Result<OrderContext, String> {
        Ok(OrderContext {
            has_same_touch: self.bool()?,
            has_opp_touch: self.bool()?,
            has_full_depth: self.bool()?,
            limit_vs_same_touch_ticks: self.f32()?,
            limit_vs_opp_touch_ticks: self.f32()?,
            queue_ahead_qty: self.f32()?,
            queue_ahead_ratio: self.f32()?,
            executable_opp_qty: self.f32()?,
            executable_ratio: self.f32()?,
            order_vs_touch_ratio: self.f32()?,
            order_vs_flow_ratio: self.f32()?,
        })
    }
    fn fill_observation(&mut self) -> Result<FillObservation, String> {
        match self.u8()? {
            0 => Ok(FillObservation::Observed { filled: self.q()? }),
            1 => Ok(FillObservation::RightCensoredEmpty {
                elapsed_ns: self.u64()?,
            }),
            2 => Ok(FillObservation::RightCensoredPartial {
                elapsed_ns: self.u64()?,
                filled: self.q()?,
            }),
            3 => Ok(FillObservation::Interval {
                lo_ns: self.u64()?,
                hi_ns: self.u64()?,
                whole: self.bool()?,
            }),
            other => Err(format!("{other} where a fill observation stands")),
        }
    }
    fn measure(&mut self) -> Result<Measure, String> {
        match self.u8()? {
            0 => Ok(Measure::Bid),
            1 => Ok(Measure::Ask),
            2 => Ok(Measure::Print),
            3 => Ok(Measure::Settlement),
            4 => Ok(Measure::Fill),
            5 => Ok(Measure::Entry),
            6 => Ok(Measure::Exit),
            7 => Ok(Measure::BidGiven {
                fraction: self.f32()?,
            }),
            8 => Ok(Measure::AskGiven {
                fraction: self.f32()?,
            }),
            other => Err(format!("{other} where a measure stands")),
        }
    }
    fn intervention(&mut self) -> Result<Intervention, String> {
        Ok(Intervention {
            side: if self.bool()? { Side::Buy } else { Side::Sell },
            price: self.q()?,
            quantity: self.q()?,
            arrival_ns: self.opt(Self::u64)?,
            immediate: self.bool()?,
            post_only: self.bool()?,
            basis: match self.u8()? {
                0 => Basis::Displayed,
                1 => Basis::TradedThrough,
                2 => Basis::Venue,
                other => return Err(format!("{other} where a fill's basis stands")),
            },
            one_in: self.u64()?,
            context: self.order_context()?,
        })
    }
}

// ---- a segment ----

fn put_origin(out: &mut Vec<u8>, origin: &Origin, segment: u64) -> Result<(), String> {
    out.extend_from_slice(MAGIC);
    // The widths every observation is written at: a build with other widths reads none of it.
    for width in [P, F, TOUCH, NUMBER, CODE] {
        put_len(out, width)?;
    }
    out.extend_from_slice(&origin.initial);
    out.extend_from_slice(&origin.tokenizer);
    out.extend_from_slice(&origin.config);
    put_opt(out, origin.checkpoint.as_ref(), |out, digest| {
        out.extend_from_slice(digest);
        Ok(())
    })?;
    put_u64(out, origin.steps);
    put_opt_u64(out, origin.through)?;
    put_u64(out, segment);
    Ok(())
}
/// The format a segment or a set's statement is written in, from its first line (`semarb examples
/// N`): one of another format is refused by its number, not misread.
fn take_format(c: &mut Cursor<'_>, what: &str) -> Result<(), String> {
    let head = c.take(MAGIC.len())?;
    if head == MAGIC {
        return Ok(());
    }
    let format_of = |bytes: &[u8]| match std::str::from_utf8(bytes) {
        Ok(line) => line
            .split_once('\n')
            .and_then(|(first, _)| first.rsplit_once(' '))
            .map(|(name, n)| (name.to_owned(), n.to_owned())),
        Err(_) => None,
    };
    match (format_of(head), format_of(MAGIC)) {
        (Some((name, theirs)), Some((ours_name, ours))) if name == ours_name => Err(format!(
            "{what} of format {theirs}, and this build reads format {ours}"
        )),
        _ => Err(format!("not {what}")),
    }
}
fn take_origin(c: &mut Cursor<'_>) -> Result<(Origin, u64), String> {
    take_format(c, "a segment of examples")?;
    for width in [P, F, TOUCH, NUMBER, CODE] {
        if c.usize()? != width {
            return Err("a segment written at other widths than this build's".into());
        }
    }
    let origin = Origin {
        initial: c.array()?,
        tokenizer: c.array()?,
        config: c.array()?,
        checkpoint: c.opt(Cursor::array)?,
        steps: c.u64()?,
        through: c.opt(Cursor::u64)?,
    };
    Ok((origin, c.u64()?))
}

// A correction names the original physical label ordinal, its first
// usable receipt and the later receipt withdrawing it. The row stays
// sealed in place. No reordering of unrelated examples is possible.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Withdrawal {
    row: u64,
    usable: u64,
    at: u64,
}
impl Withdrawal {
    fn put(&self, out: &mut Vec<u8>) {
        put_u64(out, self.row);
        put_u64(out, self.usable);
        put_u64(out, self.at);
    }
    fn take(c: &mut Cursor<'_>) -> Result<Self, String> {
        let item = Self {
            row: c.u64()?,
            usable: c.u64()?,
            at: c.u64()?,
        };
        if item.usable >= item.at {
            return Err("withdrawal before a matured label".into());
        }
        Ok(item)
    }
}

/// A segment being written: each text and each observation once, by the place it first came.
struct Open {
    body: Vec<u8>,
    /// A text's tokens by its key, which is its content's: many sources state the same words,
    /// so the tokens are written once and each use states its own source version.
    texts: BTreeMap<[u8; 32], (u64, Arc<Vec<u32>>)>,
    /// By address. Each observation is held here while the segment is open, so no other can
    /// come to stand at its address.
    observations: BTreeMap<usize, (u64, Arc<Observation>)>,
    /// A program's place by its digest: each is written once, at its first use.
    programs: BTreeMap<[u8; 32], u64>,
    rows: u64,
}
impl Open {
    fn new(origin: &Origin, segment: u64) -> Result<Self, String> {
        let mut body = Vec::new();
        put_origin(&mut body, origin, segment)?;
        Ok(Self {
            body,
            texts: BTreeMap::new(),
            observations: BTreeMap::new(),
            programs: BTreeMap::new(),
            rows: 0,
        })
    }
    /// The place of a program in the segment, written at its first use: its digest, then its
    /// graph's bytes in `view::encoding`'s form.
    fn program(&mut self, p: &Program) -> Result<u64, String> {
        if let Some(place) = self.programs.get(p.id()) {
            return Ok(*place);
        }
        let place = len(self.programs.len())?;
        let mut bytes = Vec::new();
        p.graph().encode(&mut bytes);
        self.body.push(4);
        self.body.extend_from_slice(p.id());
        put_bytes(&mut self.body, &bytes)?;
        self.programs.insert(*p.id(), place);
        Ok(place)
    }
    /// The place of the text's tokens in the segment, written at their first use. One key is
    /// one run of tokens: other tokens under a key already written are refused.
    fn text(&mut self, text: &Text) -> Result<u64, String> {
        if let Some((place, held)) = self.texts.get(&text.key) {
            if held != &text.tokens {
                return Err("two texts under one key".into());
            }
            return Ok(*place);
        }
        let place = len(self.texts.len())?;
        self.body.push(1);
        self.body.extend_from_slice(&text.key);
        put_len(&mut self.body, text.tokens.len())?;
        for token in text.tokens.iter() {
            self.body.extend_from_slice(&token.to_le_bytes());
        }
        self.texts.insert(text.key, (place, Arc::clone(&text.tokens)));
        Ok(place)
    }
    /// Each text as an observation uses it: the place of its tokens, and the source version
    /// this use states them of.
    fn texts(&mut self, texts: &[Text]) -> Result<Vec<u8>, String> {
        let mut out = Vec::new();
        put_len(&mut out, texts.len())?;
        for text in texts {
            put_u64(&mut out, self.text(text)?);
            let id = text.version.source.id();
            put_bytes(&mut out, id.registry())?;
            put_bytes(&mut out, id.code())?;
            out.extend_from_slice(text.version.digest.bytes());
        }
        Ok(out)
    }
    /// The observation's place in the segment, written at its first use.
    fn observation(&mut self, o: &Arc<Observation>) -> Result<u64, String> {
        let address = Arc::as_ptr(o).addr();
        if let Some((place, _)) = self.observations.get(&address) {
            return Ok(*place);
        }
        let sources = self.texts(&o.sources)?;
        let statements = self.texts(&o.statements)?;
        let place = len(self.observations.len())?;
        let out = &mut self.body;
        out.push(2);
        out.extend_from_slice(&o.tape);
        put_u64(out, o.cut);
        put_u64(out, o.at.wall_ns);
        put_u64(out, o.at.monotonic_ns);
        put_bytes(out, &o.listing.0)?;
        put_bytes(out, &o.listing.1)?;
        put_bytes(out, o.origin.as_bytes())?;
        put_opt_u64(out, o.book_seq)?;
        out.extend(sources);
        out.extend(statements);
        put_len(out, o.missing_sources)?;
        put_u64(out, o.one_in);
        for quote in [
            o.bid,
            o.ask,
            o.last_print,
            o.payout_limit,
            o.settlement_scale,
            o.reference_scale,
        ] {
            put_opt_f32(out, quote)?;
        }
        for quote in &o.quotes {
            put_opt(out, quote.as_ref(), |out, quote| {
                put_q(out, &quote.price)?;
                put_q(out, &quote.tick.to_q())
            })?;
        }
        put_f32(out, o.realized_vol_ticks);
        put_f32(out, o.recent_flow_rate);
        put_f32(out, o.recall_max_sim);
        put_floats(out, o.latest.as_slice());
        put_floats(out, o.declaration.as_slice());
        put_floats(out, o.own.as_slice());
        put_floats(out, &o.touch);
        for filter in [&o.filtered, &o.filtered_std, &o.filtered_grad] {
            put_len(out, filter.len())?;
            for phys in filter.iter() {
                put_floats(out, phys);
            }
        }
        put_float_list(out, &o.filter_rates)?;
        put_floats(out, o.event_filtered.as_slice());
        put_floats(out, o.event_filtered_std.as_slice());
        put_floats(out, o.event_filtered_grad.as_slice());
        put_f32(out, o.event_rate);
        put_len(out, o.neighbors.len())?;
        for neighbor in o.neighbors.iter() {
            put_len(out, neighbor.kind)?;
            put_opt(out, neighbor.code.as_ref(), |out, code| {
                put_floats(out, code);
                Ok(())
            })?;
            put_bool(out, neighbor.declared);
            put_bool(out, neighbor.ended);
            out.push(neighbor.leg_sign.to_le_bytes()[0]);
            put_floats(out, &neighbor.latest);
            put_floats(out, &neighbor.dynamics.innov_fast);
            put_floats(out, &neighbor.dynamics.innov_med);
            put_floats(out, &neighbor.dynamics.innov_slow);
            put_floats(out, &neighbor.dynamics.vol);
            put_floats(out, &neighbor.dynamics.flow);
            put_floats(out, &neighbor.age);
            put_f32(out, neighbor.age_log_s);
            put_f32(out, neighbor.age_is_neg);
        }
        self.observations.insert(address, (place, Arc::clone(o)));
        Ok(place)
    }
    fn query(&mut self, query: &Query) -> Result<Vec<u8>, String> {
        let mut out = Vec::new();
        put_u64(&mut out, self.observation(&query.observation)?);
        put_measure(&mut out, query.measure);
        put_u64(&mut out, query.horizon_ns);
        put_opt(&mut out, query.action.as_ref(), put_intervention)?;
        Ok(out)
    }
    fn native(&mut self, domain: &Native) -> Result<Vec<u8>, String> {
        let mut out = Vec::new();
        put_len(&mut out, domain.scope.len())?;
        for o in &domain.scope {
            put_u64(&mut out, self.observation(o)?);
        }
        put_len(&mut out, domain.outcomes.len())?;
        for outcome in &domain.outcomes {
            put_len(&mut out, outcome.len())?;
            for award in outcome {
                put_award(&mut out, award)?;
            }
        }
        Ok(out)
    }
    /// Everything the row reads is written before the row, so a reader meets no place it has
    /// not been given.
    fn row(&mut self, example: &Example, table: Option<Reference>) -> Result<(), String> {
        if let Some(reference) = table {
            reference.check(&example.target)?;
        }
        let mut row = Vec::new();
        put_u64(&mut row, example.usable);
        put_reference(&mut row, table);
        match &example.target {
            Target::Decision(comparison) => {
                row.push(0);
                row.extend_from_slice(&comparison.menu);
                put_u64(&mut row, comparison.observed_through);
                row.extend(self.native(&comparison.domain)?);
                put_bools(&mut row, &comparison.compatible)?;
                put_float_list(&mut row, &comparison.contrast)?;
                put_float_list(&mut row, &comparison.elapsed)?;
                put_len(&mut row, comparison.actions)?;
            }
            Target::Scalar { query, value, cell } => {
                row.push(1);
                row.extend(self.query(query)?);
                put_f32(&mut row, *value);
                put_opt(&mut row, cell.as_ref(), |out, cell| {
                    put_f32(out, cell.value);
                    put_opt_f32(out, cell.lo)?;
                    put_opt_f32(out, cell.hi)
                })?;
            }
            Target::Fill { query, outcome } => {
                row.push(2);
                row.extend(self.query(query)?);
                put_fill_observation(&mut row, outcome)?;
            }
            Target::Native { domain, compatible } => {
                row.push(3);
                row.extend(self.native(domain)?);
                put_bools(&mut row, compatible)?;
            }
            Target::Reading(lesson) => {
                let mut places = Vec::with_capacity(lesson.programs.len());
                for p in &lesson.programs {
                    places.push(self.program(p)?);
                }
                row.push(4);
                put_lesson(&mut row, lesson, &places)?;
            }
        }
        self.body.push(3);
        self.body.extend(row);
        self.rows += 1;
        Ok(())
    }
    /// The segment's bytes, sealed: an end mark, its row count, where it ends in the recording,
    /// and the digest of all before it.
    fn seal(mut self, end: &Boundary) -> ([u8; 32], Vec<u8>) {
        self.body.push(0);
        put_u64(&mut self.body, self.rows);
        put_u64(&mut self.body, end.through);
        self.body.extend_from_slice(&end.prefix);
        let digest: [u8; 32] = Sha256::digest(&self.body).into();
        self.body.extend_from_slice(&digest);
        (digest, self.body)
    }
}

/// A program record: its digest, then its graph's bytes, refused unless they hash to it.
fn take_program(c: &mut Cursor<'_>) -> Result<Program, String> {
    let id: [u8; 32] = c.array()?;
    let graph: Graph = decode_all(c.bytes()?).map_err(|e| format!("a program's bytes: {e}"))?;
    let program = Program::new(graph);
    if *program.id() != id {
        return Err("a program whose bytes are not its digest".into());
    }
    Ok(program)
}

fn take_floats_list<const N: usize>(c: &mut Cursor<'_>) -> Result<Vec<[f32; N]>, String> {
    c.list(Cursor::floats::<N>)
}
fn place<T: Clone>(held: &[T], c: &mut Cursor<'_>, what: &str) -> Result<T, String> {
    let at = c.usize()?;
    held.get(at)
        .cloned()
        .ok_or_else(|| format!("{what} the segment has not given"))
}
type Tokens = ([u8; 32], Arc<Vec<u32>>);
fn take_tokens(c: &mut Cursor<'_>) -> Result<Tokens, String> {
    let key = c.array()?;
    let tokens = c.list(|c| Ok(u32::from_le_bytes(c.array()?)))?;
    Ok((key, Arc::new(tokens)))
}
fn take_texts(c: &mut Cursor<'_>, held: &[Tokens]) -> Result<Vec<Text>, String> {
    c.list(|c| {
        let (key, tokens) = place(held, c, "a text")?;
        let registry = c.bytes()?;
        let code = c.bytes()?;
        let digest =
            Digest::from_bytes(&c.array::<32>()?).ok_or("a digest of the wrong width")?;
        Ok(Text {
            version: SourceVersion {
                source: Source::of(Scoped::of(registry, code)),
                digest,
            },
            key,
            tokens,
        })
    })
}
fn take_observation(c: &mut Cursor<'_>, texts: &[Tokens]) -> Result<Observation, String> {
    let tape: [u8; 32] = c.array()?;
    let cut = c.u64()?;
    let at = Stamp {
        wall_ns: c.u64()?,
        monotonic_ns: c.u64()?,
    };
    let listing = (c.bytes()?.to_vec(), c.bytes()?.to_vec());
    let origin = c.string()?;
    let book_seq = c.opt(Cursor::u64)?;
    let sources = take_texts(c, texts)?;
    let statements = take_texts(c, texts)?;
    let missing_sources = c.usize()?;
    let one_in = c.u64()?;
    if one_in == 0 {
        return Err("an observation drawn with no chance".into());
    }
    let bid = c.opt(Cursor::f32)?;
    let ask = c.opt(Cursor::f32)?;
    let last_print = c.opt(Cursor::f32)?;
    let payout_limit = c.opt(Cursor::f32)?;
    let settlement_scale = c.opt(Cursor::f32)?;
    let reference_scale = c.opt(Cursor::f32)?;
    let mut quotes = [None, None, None];
    for slot in &mut quotes {
        *slot = c.opt(|c| {
            let price = c.q()?;
            let tick = match c.q()? {
                Q::Of {
                    sign: Sign::Pos,
                    size,
                } => size,
                Q::Zero | Q::Of { .. } => return Err("a quote's step that is not positive".into()),
            };
            Ok(Quote { price, tick })
        })?;
    }
    let realized_vol_ticks = c.f32()?;
    let recent_flow_rate = c.f32()?;
    let recall_max_sim = c.f32()?;
    let latest: Physical = c.floats()?;
    let declaration: Features = c.floats()?;
    let own: Features = c.floats()?;
    let touch = c.floats()?;
    let filtered = take_floats_list::<P>(c)?;
    let filtered_std = take_floats_list::<P>(c)?;
    let filtered_grad = take_floats_list::<P>(c)?;
    let filter_rates = c.list(Cursor::f32)?;
    let event_filtered: Physical = c.floats()?;
    let event_filtered_std: Physical = c.floats()?;
    let event_filtered_grad: Physical = c.floats()?;
    let event_rate = c.f32()?;
    let neighbors = c.list(|c| {
        let kind = c.usize()?;
        let code = c.opt(|c| -> Result<Code, String> { c.floats() })?;
        let declared = c.bool()?;
        let ended = c.bool()?;
        let leg_sign = i8::from_le_bytes([c.u8()?]);
        let latest: Physical = c.floats()?;
        let dynamics = NeighborDynamics {
            innov_fast: c.floats()?,
            innov_med: c.floats()?,
            innov_slow: c.floats()?,
            vol: c.floats()?,
            flow: c.floats()?,
        };
        let age = c.floats()?;
        let age_log_s = c.f32()?;
        let age_is_neg = c.f32()?;
        Ok(Neighbor {
            kind,
            code,
            declared,
            ended,
            leg_sign,
            latest,
            dynamics,
            age,
            age_log_s,
            age_is_neg,
        })
    })?;
    Ok(Observation {
        tape,
        cut,
        at,
        listing,
        origin,
        book_seq,
        sources,
        missing_sources,
        one_in,
        bid,
        ask,
        last_print,
        payout_limit,
        settlement_scale,
        reference_scale,
        quotes,
        realized_vol_ticks,
        recent_flow_rate,
        recall_max_sim,
        latest: Arc::new(latest),
        neighbors: Arc::new(neighbors),
        statements,
        declaration: Arc::new(declaration),
        filtered: Arc::new(filtered),
        filtered_std: Arc::new(filtered_std),
        filtered_grad: Arc::new(filtered_grad),
        filter_rates: Arc::new(filter_rates),
        event_filtered: Arc::new(event_filtered),
        event_filtered_std: Arc::new(event_filtered_std),
        event_filtered_grad: Arc::new(event_filtered_grad),
        event_rate,
        own: Arc::new(own),
        touch,
    })
}
fn take_query(c: &mut Cursor<'_>, observations: &[Arc<Observation>]) -> Result<Query, String> {
    Ok(Query {
        observation: place(observations, c, "an observation")?,
        measure: c.measure()?,
        horizon_ns: c.u64()?,
        action: c.opt(Cursor::intervention)?,
    })
}
fn take_native(c: &mut Cursor<'_>, observations: &[Arc<Observation>]) -> Result<Native, String> {
    Ok(Native {
        scope: c.list(|c| place(observations, c, "an observation"))?,
        outcomes: c.list(|c| c.list(Cursor::award))?,
    })
}
fn take_row(
    c: &mut Cursor<'_>,
    observations: &[Arc<Observation>],
    programs: &[Program],
) -> Result<Row, String> {
    let usable = c.u64()?;
    let table = c.reference()?;
    let target = match c.u8()? {
        0 => Target::Decision(Arc::new(Comparison {
            menu: c.array()?,
            observed_through: c.u64()?,
            domain: take_native(c, observations)?,
            compatible: c.list(Cursor::bool)?,
            contrast: c.list(Cursor::f32)?,
            elapsed: c.list(Cursor::f32)?,
            actions: c.usize()?,
        })),
        1 => Target::Scalar {
            query: take_query(c, observations)?,
            value: c.f32()?,
            cell: c.opt(|c| {
                Ok(Cell {
                    value: c.f32()?,
                    lo: c.opt(Cursor::f32)?,
                    hi: c.opt(Cursor::f32)?,
                })
            })?,
        },
        2 => Target::Fill {
            query: take_query(c, observations)?,
            outcome: c.fill_observation()?,
        },
        3 => Target::Native {
            domain: take_native(c, observations)?,
            compatible: c.list(Cursor::bool)?,
        },
        4 => Target::Reading(Arc::new(c.lesson(programs)?)),
        other => return Err(format!("{other} where a target's kind stands")),
    };
    if let Some(reference) = table {
        reference.check(&target)?;
    }
    Ok(Row {
        example: Example { usable, target },
        table,
    })
}

/// A sealed segment, once its seal is checked: its origin, its place in its set, its digest,
/// where it ends in the recording, and its rows.
struct Sealed {
    origin: Origin,
    segment: u64,
    digest: [u8; 32],
    end: Boundary,
    rows: Vec<Row>,
    withdrawals: Vec<Withdrawal>,
}
fn open_segment(bytes: &[u8]) -> Result<Sealed, String> {
    let (body, seal) = bytes
        .split_last_chunk::<32>()
        .ok_or("a segment shorter than its seal")?;
    let digest: [u8; 32] = Sha256::digest(body).into();
    if &digest != seal {
        return Err("a segment that is not what its seal says".into());
    }
    let mut c = Cursor { bytes: body };
    let (origin, segment) = take_origin(&mut c)?;
    let mut texts = Vec::new();
    let mut observations = Vec::new();
    let mut programs = Vec::new();
    let mut rows = Vec::new();
    let mut withdrawals = Vec::new();
    loop {
        match c.u8()? {
            0 => break,
            1 => texts.push(take_tokens(&mut c)?),
            2 => observations.push(Arc::new(take_observation(&mut c, &texts)?)),
            3 => rows.push(take_row(&mut c, &observations, &programs)?),
            4 => programs.push(take_program(&mut c)?),
            5 => withdrawals.push(Withdrawal::take(&mut c)?),
            other => return Err(format!("{other} where a record's kind stands")),
        }
    }
    if c.u64()? != len(rows.len())? {
        return Err("a segment whose end does not state its rows".into());
    }
    let end = Boundary {
        through: c.u64()?,
        prefix: c.array()?,
    };
    if !c.bytes.is_empty() {
        return Err("a segment with bytes past its end".into());
    }
    Ok(Sealed {
        origin,
        segment,
        digest,
        end,
        rows,
        withdrawals,
    })
}

fn segment_name(segment: u64, extension: &str) -> String {
    format!("{segment:012}.{extension}")
}
/// One sealed segment as its set knows it: its digest, where it ends, how many rows it holds.
#[derive(Clone)]
struct Stated {
    digest: [u8; 32],
    end: Boundary,
    rows: u64,
    withdrawals: Vec<Withdrawal>,
}
/// What a finished set states: its segments in order, its rows, the cut it read through.
fn complete_bytes(segments: &[Stated], rows: u64, through: u64) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    put_u64(&mut out, rows);
    put_u64(&mut out, through);
    put_len(&mut out, segments.len())?;
    for segment in segments {
        out.extend_from_slice(&segment.digest);
        put_u64(&mut out, segment.end.through);
        out.extend_from_slice(&segment.end.prefix);
        put_u64(&mut out, segment.rows);
    }
    // The optional stream of withdrawal records is inside the seal.
    // A reader that cannot interpret such a record rejects trailing bytes.
    for (index, segment) in segments.iter().enumerate() {
        for item in &segment.withdrawals {
            put_u64(&mut out, len(index)?);
            item.put(&mut out);
        }
    }
    let seal: [u8; 32] = Sha256::digest(&out).into();
    out.extend_from_slice(&seal);
    Ok(out)
}
/// Write `bytes` under `name` in `dir` so that the name holds all of them or does not exist.
fn publish(dir: &Path, name: &str, bytes: &[u8]) -> Result<(), String> {
    let partial = dir.join(format!("{name}.{OPEN}"));
    let path = dir.join(name);
    let mut file = fs::File::create(&partial).map_err(|e| io(&partial, e))?;
    file.write_all(bytes)
        .and_then(|()| file.sync_all())
        .map_err(|e| io(&partial, e))?;
    fs::rename(&partial, &path).map_err(|e| io(&path, e))
}

/// Writes a set of examples into a directory it makes.
pub struct Writer {
    dir: PathBuf,
    origin: Origin,
    rows_per_segment: u64,
    open: Open,
    sealed: Vec<Stated>,
    claims: BTreeMap<view::Key, Vec<(u64, u64)>>,
    revoked: std::collections::BTreeSet<u64>,
    withdrawals: Vec<Withdrawal>,
    rows: u64,
    /// Time spent writing rows and sealing segments.
    spent_ns: u128,
}
impl Writer {
    /// A set in `dir`, which must not exist: a set is written once, by one writer.
    pub fn create(dir: &Path, origin: Origin, rows_per_segment: u64) -> Result<Self, String> {
        if rows_per_segment == 0 {
            return Err("a segment of no rows".into());
        }
        fs::create_dir(dir).map_err(|e| io(dir, e))?;
        Ok(Self {
            dir: dir.to_path_buf(),
            open: Open::new(&origin, 0)?,
            origin,
            rows_per_segment,
            sealed: Vec::new(),
            claims: BTreeMap::new(),
            revoked: std::collections::BTreeSet::new(),
            withdrawals: Vec::new(),
            rows: 0,
            spent_ns: 0,
        })
    }
    /// Time spent writing rows and sealing segments so far.
    pub fn spent_ns(&self) -> u128 {
        self.spent_ns
    }
    pub fn rows(&self) -> u64 {
        self.rows
    }
    /// The segments sealed so far.
    pub fn segments(&self) -> Result<u64, String> {
        len(self.sealed.len())
    }
    pub fn write(&mut self, example: &Example, table: Option<Reference>) -> Result<(), String> {
        let started = std::time::Instant::now();
        self.open.row(example, table)?;
        self.rows += 1;
        self.spent_ns += started.elapsed().as_nanos();
        Ok(())
    }
    /// Keep the exact settlement dependencies of an example until a
    /// correction arrives. An award never withdraws the independent fill.
    pub fn write_scoped(
        &mut self,
        example: &Example,
        table: Option<Reference>,
        claims: &[view::Key],
    ) -> Result<(), String> {
        let scoped = match &example.target {
            Target::Reading(_) => claims.len() == 1,
            Target::Native { domain, .. } => domain.scope.iter().map(|o| &o.listing).eq(claims),
            Target::Scalar { query, .. } => {
                query.measure == Measure::Settlement
                    && claims == std::slice::from_ref(&query.observation.listing)
            }
            Target::Fill { .. } | Target::Decision(_) => false,
        };
        if claims.is_empty() || !scoped {
            return Err("a settlement dependency requires a scoped settlement target".into());
        }
        let row = self.rows;
        self.write(example, table)?;
        for claim in claims {
            self.claims
                .entry(claim.clone())
                .or_default()
                .push((row, example.usable));
        }
        Ok(())
    }

    /// Record a claim withdrawal at the receipt that revealed it. Several
    /// claims of the same joint question can withdraw that question only once.
    pub fn withdraw(&mut self, claim: &view::Key, at: u64) -> Result<u64, String> {
        if self.sealed.last().is_some_and(|s| s.end.through >= at)
            || self
                .claims
                .get(claim)
                .is_some_and(|rows| rows.iter().any(|(_, u)| *u >= at))
        {
            return Err("withdrawal outside the open evidence interval".into());
        }
        let mut n = 0;
        if let Some(rows) = self.claims.remove(claim) {
            for (row, usable) in rows {
                if self.revoked.insert(row) {
                    let item = Withdrawal { row, usable, at };
                    self.open.body.push(5);
                    item.put(&mut self.open.body);
                    self.withdrawals.push(item);
                    n += 1;
                }
            }
        }
        Ok(n)
    }

    /// The writer has read the recording through `through` and written every label usable by
    /// it: where the open segment has its rows, it ends here. `prefix` gives the digest of the
    /// recording through that cut, and is asked only when a segment is sealed.
    /// Whether calling [`Self::cut`] at the next cut will seal the open segment.
    pub fn will_seal(&self) -> bool {
        self.open.rows >= self.rows_per_segment || !self.withdrawals.is_empty()
    }
    pub fn cut(&mut self, through: u64, prefix: impl FnOnce() -> [u8; 32]) -> Result<(), String> {
        if self.open.rows >= self.rows_per_segment || !self.withdrawals.is_empty() {
            let started = std::time::Instant::now();
            self.seal(Boundary {
                through,
                prefix: prefix(),
            })?;
            self.spent_ns += started.elapsed().as_nanos();
        }
        Ok(())
    }
    fn seal(&mut self, end: Boundary) -> Result<(), String> {
        if self.sealed.last().is_some_and(|last| last.end.through >= end.through) {
            return Err("a segment ending at or before the one before it".into());
        }
        if self.withdrawals.iter().any(|item| item.at > end.through) {
            return Err("a withdrawal past the segment end".into());
        }
        let segment = len(self.sealed.len())?;
        let next = Open::new(&self.origin, segment + 1)?;
        let open = std::mem::replace(&mut self.open, next);
        let rows = open.rows;
        let (digest, bytes) = open.seal(&end);
        publish(&self.dir, &segment_name(segment, SEALED), &bytes)?;
        let withdrawals = std::mem::take(&mut self.withdrawals);
        self.sealed.push(Stated {
            digest,
            end,
            rows,
            withdrawals,
        });
        Ok(())
    }
    /// Seal what is open and state the set complete through `through`, the last cut its
    /// writer read, where the recording's digest is `prefix`.
    pub fn finish(mut self, through: u64, prefix: [u8; 32]) -> Result<Extent, String> {
        if self
            .sealed
            .last()
            .is_some_and(|last| last.end.through > through)
        {
            return Err("a set ending before a sealed segment".into());
        }
        if self.open.rows > 0 || !self.withdrawals.is_empty() {
            self.seal(Boundary { through, prefix })?;
        }
        publish(
            &self.dir,
            COMPLETE,
            &complete_bytes(&self.sealed, self.rows, through)?,
        )?;
        Ok(Extent {
            segments: len(self.sealed.len())?,
            rows: self.rows,
            complete: Some(through),
        })
    }
}

/// A set of examples on disk, read a segment at a time in the order written.
pub struct Reader {
    dir: PathBuf,
    origin: Origin,
    extent: Extent,
    segments: Vec<Stated>,
    offsets: Vec<u64>,
    withdrawn: BTreeMap<u64, Withdrawal>,
}
impl Reader {
    /// The set in `dir`: its sealed segments, numbered from zero with none missing, and whether
    /// its writer finished. A finished set is held to what its writer stated of it; a prefix is
    /// read whole here, each segment held to its own seal.
    pub fn open(dir: &Path) -> Result<Self, String> {
        let mut count = 0u64;
        while dir.join(segment_name(count, SEALED)).is_file() {
            count += 1;
        }
        let named = fs::read_dir(dir)
            .map_err(|e| io(dir, e))?
            .map(|entry| entry.map(|e| e.file_name()).map_err(|e| io(dir, e)))
            .collect::<Result<Vec<_>, _>>()?;
        let sealed = named
            .iter()
            .filter(|name| Path::new(name).extension().is_some_and(|x| x == SEALED))
            .count();
        if len(sealed)? != count {
            return Err("a set with a segment missing from its order".into());
        }
        if count == 0 {
            return Err("a set with no sealed segment".into());
        }
        let read = |segment: u64| -> Result<Sealed, String> {
            let path = dir.join(segment_name(segment, SEALED));
            let bytes = fs::read(&path).map_err(|e| io(&path, e))?;
            open_segment(&bytes).map_err(|why| format!("{}: {why}", path.display()))
        };
        let origin = read(0)?.origin;
        let stated = dir.join(COMPLETE);
        let (complete, segments) = if stated.is_file() {
            let bytes = fs::read(&stated).map_err(|e| io(&stated, e))?;
            let (body, seal) = bytes
                .split_last_chunk::<32>()
                .ok_or("a statement shorter than its seal")?;
            let digest: [u8; 32] = Sha256::digest(body).into();
            if &digest != seal {
                return Err("a statement that is not what its seal says".into());
            }
            let mut c = Cursor { bytes: body };
            take_format(&mut c, "a statement of a set of examples")?;
            let rows = c.u64()?;
            let through = c.u64()?;
            let mut segments = c.list(|c| {
                Ok(Stated {
                    digest: c.array()?,
                    end: Boundary {
                        through: c.u64()?,
                        prefix: c.array()?,
                    },
                    rows: c.u64()?,
                    withdrawals: Vec::new(),
                })
            })?;
            while !c.bytes.is_empty() {
                let index = c.usize()?;
                let segment = segments.get_mut(index).ok_or("withdrawal outside the set")?;
                segment.withdrawals.push(Withdrawal::take(&mut c)?);
            }
            if len(segments.len())? != count
                || segments.last().is_some_and(|segment| segment.end.through > through)
                || segments.iter().try_fold(0u64, |n, s| n.checked_add(s.rows)) != Some(rows)
            {
                return Err("a finished set that is not the segments its writer stated".into());
            }
            (Some(through), segments)
        } else {
            let mut segments = Vec::new();
            for segment in 0..count {
                let sealed = read(segment)?;
                if sealed.origin != origin || sealed.segment != segment {
                    return Err("a set with a segment of another set".into());
                }
                segments.push(Stated {
                    digest: sealed.digest,
                    end: sealed.end,
                    rows: len(sealed.rows.len())?,
                    withdrawals: sealed.withdrawals,
                });
            }
            (None, segments)
        };
        if !segments.is_sorted_by(|before, after| before.end.through < after.end.through) {
            return Err("a set whose segments do not end in order".into());
        }
        let mut withdrawn = BTreeMap::new();
        let mut offsets = Vec::with_capacity(segments.len());
        let mut start = 0u64;
        let mut previous = None;
        for (i, segment) in segments.iter().enumerate() {
            offsets.push(start);
            start = start
                .checked_add(segment.rows)
                .ok_or("example ordinal overflow")?;
            if complete.is_some() && !segment.withdrawals.is_empty() {
                let part = read(len(i)?)?;
                if part.origin != origin
                    || part.segment != len(i)?
                    || part.end != segment.end
                    || part.digest != segment.digest
                    || part.withdrawals != segment.withdrawals
                {
                    return Err("withdrawals disagree with their sealed segment".into());
                }
            }
            for item in &segment.withdrawals {
                if item.row >= start
                    || item.at > segment.end.through
                    || previous.is_some_and(|cut| item.at <= cut)
                    || withdrawn.insert(item.row, *item).is_some()
                {
                    return Err("out-of-order or repeated withdrawal".into());
                }
            }
            previous = Some(segment.end.through);
        }
        Ok(Self {
            dir: dir.to_path_buf(),
            origin,
            offsets,
            withdrawn,
            extent: Extent {
                segments: count,
                rows: segments.iter().map(|s| s.rows).sum(),
                complete,
            },
            segments,
        })
    }
    pub fn origin(&self) -> &Origin {
        &self.origin
    }
    pub fn extent(&self) -> &Extent {
        &self.extent
    }
    fn stated(&self, segment: u64) -> Result<&Stated, String> {
        let at = usize::try_from(segment).map_err(|_| "a segment past this machine's")?;
        self.segments
            .get(at)
            .ok_or_else(|| format!("segment {segment} of a set of {}", self.extent.segments))
    }
    /// Where one segment ends in the recording.
    pub fn boundary(&self, segment: u64) -> Result<&Boundary, String> {
        self.stated(segment).map(|s| &s.end)
    }
    /// Number of physical rows in `segment`.
    pub fn segment_rows(&self, segment: u64) -> Result<u64, String> {
        self.stated(segment).map(|s| s.rows)
    }
    /// Inspect the tape identity and earliest observation wall-clock timestamp across the set
    /// (for strict cross-tape chronological transition validation in multi-tape `fit`).
    pub fn tape_and_min_wall_ns(&self, segment_count: u64) -> Result<Option<([u8; 32], u64)>, String> {
        let mut tape: Option<[u8; 32]> = None;
        let mut min_wall: Option<u64> = None;
        for seg in 0..segment_count.min(self.extent.segments) {
            for row in self.segment(seg)? {
                if let Some(obs_tape) = row.example.target.tape() {
                    match tape {
                        None => tape = Some(obs_tape),
                        Some(prev) if prev == obs_tape => {}
                        Some(_) => return Err("example set mixes observations from distinct tapes".into()),
                    }
                }
                if let Some(wall) = row.example.target.observation_wall_ns() {
                    min_wall = Some(match min_wall {
                        Some(prev) => prev.min(wall),
                        None => wall,
                    });
                }
            }
        }
        match (tape, min_wall) {
            (Some(t), Some(w)) => Ok(Some((t, w))),
            (None, None) | (Some(_), None) | (None, Some(_)) => Ok(None),
        }
    }
    /// Two recordings can reach the same receipt number. Match the publisher's
    /// chain there. Between sealed boundaries the only checkpoint the writer
    /// identified and checked against the recording is its own starting one.
    pub fn check_prefix(
        &self,
        checkpoint: [u8; 32],
        through: u64,
        prefix: [u8; 32],
    ) -> Result<(), String> {
        match self.segments.binary_search_by_key(&through, |s| s.end.through) {
            Ok(i) if self.segments[i].end.prefix == prefix => Ok(()),
            Ok(_) => Err("checkpoint belongs to another evidence prefix".into()),
            Err(_) if self.origin.checkpoint == Some(checkpoint)
                && self.origin.through == Some(through) => Ok(()),
            Err(_) => Err(format!(
                "no evidence prefix for checkpoint at cut {through} in this set"
            )),
        }
    }
    /// An inherited checkpoint that learned a subsequently withdrawn label
    /// requires a new fit from an unaffected ancestor.
    pub fn first_revision(&self, trained: u64) -> Option<u64> {
        self.withdrawn
            .values()
            .filter(|w| w.usable <= trained && trained < w.at)
            .map(|w| w.at)
            .min()
    }

    /// Whether a correction had arrived by the requested training cut.
    pub fn revises(&self, trained: u64, through: u64) -> bool {
        self.first_revision(trained).is_some_and(|at| at <= through)
    }

    /// Physical rows removed by recorded corrections.
    pub fn withdrawals(&self) -> Result<u64, String> {
        len(self.withdrawn.len())
    }

    /// The rows still supported at the end of this set, in the order written.
    pub fn segment(&self, segment: u64) -> Result<Vec<Row>, String> {
        self.segment_at(
            segment,
            self.segments.last().ok_or("empty set")?.end.through,
        )
    }

    /// Read a segment under exactly the determinations known at a cut.
    /// A later correction cannot revise the evidence used for an earlier fit.
    pub fn segment_at(&self, segment: u64, through: u64) -> Result<Vec<Row>, String> {
        let stated = self.stated(segment)?;
        let known = match self.extent.complete {
            Some(cut) => cut,
            None => self.segments.last().ok_or("empty set")?.end.through,
        };
        if through > known || stated.end.through > through {
            return Err("segment or fit cut outside the recorded prefix".into());
        }
        let path = self.dir.join(segment_name(segment, SEALED));
        let bytes = fs::read(&path).map_err(|e| io(&path, e))?;
        let sealed = open_segment(&bytes).map_err(|why| format!("{}: {why}", path.display()))?;
        if sealed.origin != self.origin || sealed.segment != segment {
            return Err(format!("{}: a segment of another set", path.display()));
        }
        if sealed.digest != stated.digest || sealed.end != stated.end || len(sealed.rows.len())? != stated.rows {
            return Err(format!("{}: not the segment its set states", path.display()));
        }
        if sealed.withdrawals != stated.withdrawals {
            return Err("withdrawal history differs from the set".into());
        }
        if self.withdrawn.is_empty() {
            return Ok(sealed.rows);
        }
        let start = self.offsets[usize::try_from(segment).map_err(|_| "segment index")?];
        let mut rows = Vec::with_capacity(sealed.rows.len());
        for (place, row) in sealed.rows.into_iter().enumerate() {
            if let Some(w) = self.withdrawn.get(&(start + len(place)?)) {
                if row.example.usable != w.usable
                    || !matches!(
                        row.example.target,
                        Target::Reading(_)
                            | Target::Native { .. }
                            | Target::Scalar {
                                query: Query {
                                    measure: Measure::Settlement,
                                    ..
                                },
                                ..
                            }
                    )
                {
                    return Err(
                        "withdrawal references a different maturity or independent row".into(),
                    );
                }
                if w.at <= through {
                    continue;
                }
            }
            rows.push(row);
        }
        Ok(rows)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn origin() -> Origin {
        Origin {
            initial: [1; 32],
            tokenizer: [2; 32],
            config: [3; 32],
            checkpoint: Some([4; 32]),
            steps: 7,
            through: Some(2),
        }
    }
    fn text(key: u8, tokens: &[u32]) -> Text {
        stated_by(b"code", key, tokens)
    }
    fn stated_by(source: &[u8], key: u8, tokens: &[u32]) -> Text {
        Text {
            version: SourceVersion {
                source: Source::of(Scoped::of(b"registry", source)),
                digest: Digest::from_bytes(&[key; 32]).expect("32 bytes"),
            },
            key: [key; 32],
            tokens: Arc::new(tokens.to_vec()),
        }
    }
    fn features(seed: f32) -> Features {
        let mut x = [0.; F];
        let mut value = seed;
        for slot in &mut x {
            *slot = value;
            value += 0.25;
        }
        x
    }
    fn physical(seed: f32) -> Physical {
        let mut x = [0.; P];
        let mut value = seed;
        for slot in &mut x {
            *slot = value;
            value += 0.25;
        }
        x
    }
    fn observation(cut: u64, sources: Vec<Text>, statements: Vec<Text>) -> Arc<Observation> {
        Arc::new(Observation {
            tape: [7u8; 32],
            cut,
            at: Stamp {
                wall_ns: 10 + cut,
                monotonic_ns: 20 + cut,
            },
            listing: (b"venue".to_vec(), b"listing".to_vec()),
            origin: "venue".into(),
            book_seq: Some(cut),
            sources,
            missing_sources: 2,
            one_in: 3,
            bid: Some(0.40),
            ask: None,
            last_print: Some(-0.0),
            payout_limit: Some(1.),
            settlement_scale: Some(1.),
            reference_scale: None,
            quotes: [
                Some(Quote {
                    price: Q::from_u64_ratio(Sign::Pos, 41, PosMag::from_u64(100).expect("not zero")),
                    tick: exact::num::PosQ::unit_fraction(PosMag::from_u64(100).expect("not zero")),
                }),
                None,
                Some(Quote {
                    price: Q::from_ratio(Sign::Pos, Mag::from_limbs(vec![5, 9]), PosMag::from_u64(7).expect("not zero")),
                    tick: exact::num::PosQ::unit_fraction(PosMag::from_u64(7).expect("not zero")),
                }),
            ],
            realized_vol_ticks: 0.4,
            recent_flow_rate: 12.5,
            recall_max_sim: 0.85,
            latest: Arc::new(physical(1.)),
            neighbors: Arc::new(vec![
                Neighbor {
                    kind: 3,
                    code: Some([0.5; CODE]),
                    declared: true,
                    ended: false,
                    leg_sign: 1,
                    latest: physical(2.),
                    dynamics: NeighborDynamics {
                        innov_fast: physical(0.5),
                        innov_med: physical(0.25),
                        innov_slow: physical(0.125),
                        vol: [0.1, 0.2, 0.3, 0.4],
                        flow: [1.0, -0.5, 2.0, -1.0],
                    },
                    age: [1., -2., f32::NAN],
                    age_log_s: 0.5,
                    age_is_neg: 0.0,
                },
                Neighbor {
                    kind: 0,
                    code: None,
                    declared: false,
                    ended: true,
                    leg_sign: -1,
                    latest: physical(3.),
                    dynamics: NeighborDynamics::default(),
                    age: [0.; NUMBER],
                    age_log_s: 0.0,
                    age_is_neg: 0.0,
                },
            ]),
            statements,
            declaration: Arc::new(features(4.)),
            filtered: Arc::new(vec![physical(6.), physical(7.)]),
            filtered_std: Arc::new(vec![physical(0.5), physical(0.25)]),
            filtered_grad: Arc::new(vec![physical(8.), physical(9.)]),
            filter_rates: Arc::new(vec![0.1, 0.01]),
            event_filtered: Arc::new(physical(1.5)),
            event_filtered_std: Arc::new(physical(0.2)),
            event_filtered_grad: Arc::new(physical(0.3)),
            event_rate: 0.5,
            own: Arc::new(features(10.)),
            touch: [0.125; TOUCH],
        })
    }
    fn wide() -> Q {
        // A ratio whose numerator needs more than one limb.
        Q::from_ratio(
            Sign::Neg,
            Mag::from_limbs(vec![5, 9]),
            PosMag::from_u64(7).expect("seven is not zero"),
        )
    }
    fn order(basis: Basis) -> Intervention {
        Intervention {
            side: Side::Sell,
            price: Q::from_u64_ratio(Sign::Pos, 41, PosMag::from_u64(100).expect("not zero")),
            quantity: Q::from_u64(3),
            arrival_ns: Some(1_000),
            immediate: false,
            post_only: true,
            basis,
            one_in: 6,
            context: OrderContext {
                has_same_touch: true,
                has_opp_touch: true,
                has_full_depth: true,
                limit_vs_same_touch_ticks: 0.0,
                limit_vs_opp_touch_ticks: -2.0,
                queue_ahead_qty: 10.0,
                queue_ahead_ratio: 3.333,
                executable_opp_qty: 0.0,
                executable_ratio: 0.0,
                order_vs_touch_ratio: 0.3,
                order_vs_flow_ratio: 0.24,
            },
        }
    }
    /// Two programs that pay alike but for their amount, the one the lesson's determination
    /// paid and the one it did not, read over one page and one slot.
    fn lesson() -> Lesson {
        use exact::amount::ScalarExpr;
        use reading::formula::{Clock, Flow, FlowKey};
        let pays = |amount: u64| {
            Program::new(Graph {
                requirements: Vec::new(),
                flows: vec![Flow {
                    key: FlowKey {
                        obligation: "settlement".into(),
                        asset: (b"currency".to_vec(), b"USD".to_vec()),
                        observation: Clock::Event("determination".into()),
                        due: Clock::Event("payment".into()),
                    },
                    when: ScalarExpr::Const { value: Q::one() },
                    amount: ScalarExpr::Const {
                        value: Q::from_u64(amount),
                    },
                    evidence: Vec::new(),
                }],
            })
        };
        let body = "Pays above the floor.";
        let programs = vec![pays(1), pays(0)];
        let layers = vec![("rules".to_owned(), body.len())];
        let slots = vec![("rules".to_owned(), ByteSpan::new(5, 10).expect("a span"))];
        let choice = Lesson::rendered(
            "choice".into(),
            "determination reading".into(),
            &programs,
            vec![true, false],
            &layers,
            &slots,
        )
        .expect("the programs render over the page");
        Lesson {
            evidence: Mag::from_u64(5),
            record: Mag::from_u64(9),
            choice,
            programs,
            layers,
            slots,
            bodies: BTreeMap::from([("rules".to_owned(), body.to_owned())]),
            construction: "pays above the floor".into(),
        }
    }
    /// One example of every kind of target, over two observations that share a text.
    fn examples() -> Vec<(Example, Option<Reference>)> {
        let shared = text(1, &[7, 8, 9]);
        let first = observation(3, vec![shared.clone(), text(2, &[1])], vec![shared.clone()]);
        // Another source stating the same words: the same key and tokens, its own version.
        let second = observation(4, vec![stated_by(b"another", 1, &[7, 8, 9])], Vec::new());
        let query = |o: &Arc<Observation>, measure, action| Query {
            observation: Arc::clone(o),
            measure,
            horizon_ns: 1_000_000_000,
            action,
        };
        let domain = Native {
            scope: vec![Arc::clone(&first), Arc::clone(&first)],
            outcomes: vec![
                vec![
                    Award {
                        amount: Some(wide()),
                        due_after_ns: Some(5),
                        asset_matches_quote: true,
                        terms: vec![Q::Zero, Q::from_u64(2)],
                        marginal: Some(MarginalAnchor::OrderPayoff {
                            intervention: order(Basis::Displayed),
                            horizon_ns: 1_000_000_000,
                            whole: true,
                            paid: true,
                        }),
                    },
                    Award {
                        amount: None,
                        due_after_ns: None,
                        asset_matches_quote: false,
                        terms: Vec::new(),
                        marginal: Some(MarginalAnchor::Settlement { paid: false }),
                    },
                ],
                vec![
                    Award {
                        amount: Some(Q::Zero),
                        due_after_ns: None,
                        asset_matches_quote: true,
                        terms: Vec::new(),
                        marginal: None,
                    },
                    Award {
                        amount: Some(Q::from_u64(1)),
                        due_after_ns: None,
                        asset_matches_quote: true,
                        terms: Vec::new(),
                        marginal: None,
                    },
                ],
            ],
        };
        let targets = vec![
            (
                Target::Scalar {
                    query: query(&first, Measure::Bid, None),
                    value: 0.41,
                    cell: Some(Cell {
                        value: 0.,
                        lo: Some(-0.5),
                        hi: Some(0.5),
                    }),
                },
                None,
            ),
            (
                Target::Scalar {
                    query: query(
                        &first,
                        Measure::AskGiven { fraction: 0.5 },
                        Some(order(Basis::TradedThrough)),
                    ),
                    value: 0.47,
                    cell: Some(Cell {
                        value: 6.,
                        lo: Some(5.5),
                        hi: None,
                    }),
                },
                None,
            ),
            (
                Target::Fill {
                    query: query(&second, Measure::Fill, Some(order(Basis::Displayed))),
                    outcome: FillObservation::Observed {
                        filled: Q::from_u64(2),
                    },
                },
                Some(Reference::Fraction(0.25)),
            ),
            (
                Target::Native {
                    domain: domain.clone(),
                    compatible: vec![true, false],
                },
                None,
            ),
            (Target::Reading(Arc::new(lesson())), None),
            (
                Target::Decision(Arc::new(Comparison {
                    menu: [9; 32],
                    observed_through: 8,
                    domain,
                    compatible: vec![false, true],
                    contrast: vec![0.5, -0.5, 0.25, 0.75],
                    elapsed: vec![1., 2.],
                    actions: 2,
                })),
                None,
            ),
        ];
        let mut usable = 5;
        targets
            .into_iter()
            .map(|(target, table)| {
                usable += 1;
                (Example { usable, target }, table)
            })
            .collect()
    }
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("semarb-examples-{name}-{}", std::process::id()));
        if dir.exists() {
            fs::remove_dir_all(&dir).expect("clear scratch");
        }
        dir
    }
    fn written(dir: &Path, rows_per_segment: u64, finish: bool) -> Vec<(Example, Option<Reference>)> {
        let all = examples();
        let mut writer = Writer::create(dir, origin(), rows_per_segment).expect("create");
        // The writer reads a record a row: each cut may end the open segment.
        let mut through = 10;
        for (example, table) in &all {
            writer.write(example, *table).expect("write");
            through += 1;
            writer.cut(through, || [5; 32]).expect("cut");
        }
        if finish {
            writer.finish(99, [6; 32]).expect("finish");
        }
        all
    }
    /// One segment's bytes of the given rows, as a writer seals them.
    fn sealed(rows: &[(Example, Option<Reference>)]) -> Vec<u8> {
        let mut open = Open::new(&origin(), 0).expect("open");
        for (example, table) in rows {
            open.row(example, *table).expect("row");
        }
        open.seal(&end()).1
    }
    fn end() -> Boundary {
        Boundary {
            through: 50,
            prefix: [8; 32],
        }
    }

    fn quote_given(measure: Measure) -> Example {
        Example {
            usable: 7,
            target: Target::Scalar {
                query: Query {
                    observation: observation(3, vec![], vec![]),
                    measure,
                    horizon_ns: 60_000_000_000,
                    action: Some(order(Basis::TradedThrough)),
                },
                value: 0.40,
                cell: Some(Cell {
                    value: -1.,
                    lo: Some(-1.5),
                    hi: Some(-0.5),
                }),
            },
        }
    }

    #[test]
    fn reference_preserves_the_observed_counts_and_the_fraction_only_encoding() {
        for fraction in [None, Some(0.), Some(0.375), Some(1.)] {
            let mut original = Vec::new();
            put_opt_f32(&mut original, fraction).expect("optional fraction");
            let mut encoded = Vec::new();
            put_reference(&mut encoded, fraction.map(Reference::Fraction));
            assert_eq!(encoded, original);
            let mut cursor = Cursor { bytes: &original };
            assert_eq!(cursor.reference().expect("read"), fraction.map(Reference::Fraction));
            assert!(cursor.bytes.is_empty());
        }
        let fill = Reference::Fill { fraction: 0.25, labels: 5, filled: 3, whole: 1 };
        let price = Reference::Price { steps: -1. / 3., labels: 3 };
        let rows = [
            (examples().remove(2).0, Some(fill)),
            (quote_given(Measure::BidGiven { fraction: 1. }), Some(price)),
            (quote_given(Measure::BidGiven { fraction: 0. }), Some(price)),
        ];
        let read = open_segment(&sealed(&rows)).expect("sealed forecasts");
        assert_eq!(read.rows.len(), rows.len());
        for (row, (_, expected)) in read.rows.iter().zip(rows) {
            assert_eq!(row.table, expected);
        }
    }

    #[test]
    fn a_valid_seal_does_not_make_a_reference_valid_for_the_order() {
        let reject = |example: &Example, reference| {
            let mut open = Open::new(&origin(), 0).expect("open");
            assert!(open.row(example, Some(reference)).is_err());
            // Write the same row without a forecast, then replace its absence tag
            // before sealing. The reader must check the forecast for itself.
            let obs = match &example.target {
                Target::Fill { query, .. } | Target::Scalar { query, .. } => &query.observation,
                Target::Native { .. } | Target::Decision(_) | Target::Reading(_) => {
                    panic!("a row with an order")
                }
            };
            open.observation(obs).expect("observation");
            let tag = open.body.len() + 1 + std::mem::size_of::<u64>();
            open.row(example, None).expect("row alone");
            assert_eq!(open.body[tag], 0);
            let mut replacement = Vec::new();
            put_reference(&mut replacement, Some(reference));
            open.body.splice(tag..=tag, replacement);
            assert!(open_segment(&open.seal(&end()).1).is_err());
        };
        let order = examples().remove(2).0;
        let bid = quote_given(Measure::BidGiven { fraction: 1. });
        let price = Reference::Price { steps: 1., labels: 2 };
        reject(&order, price);
        reject(&order, Reference::Fraction(f32::NAN));
        reject(&bid, Reference::Fraction(0.25));
        reject(&bid, Reference::Price { steps: f64::INFINITY, labels: 1 });
        reject(&bid, Reference::Price { steps: 0., labels: 0 });
        reject(&quote_given(Measure::Bid), price);
        reject(&quote_given(Measure::BidGiven { fraction: 0.5 }), price);
        // Only the bid stood at issue. An ask expressed from that bid has no own anchor.
        reject(&quote_given(Measure::AskGiven { fraction: 1. }), price);
        for (fraction, labels, filled, whole) in [
            (0., 0, 0, 0),
            (0.5, 2, 3, 1),
            (0.5, 2, 1, 2),
            (0.5, 2, 0, 0),
            (0., 2, 1, 0),
            (0.5, 2, 2, 2),
            (1.1, 2, 1, 1),
        ] {
            reject(&order, Reference::Fill { fraction, labels, filled, whole });
        }
        for bytes in [&[4][..], &[2, 0, 0, 0, 0], &[3, 0]] {
            assert!(Cursor { bytes }.reference().is_err());
        }
    }

    /// Every kind of target, read back, writes the bytes it was read from: nothing the row
    /// holds is lost or altered on the way through, a not-a-number and a negative zero included.
    /// And an observation or a text many rows read is written once and read back as one.
    #[test]
    fn a_row_read_back_writes_the_bytes_it_was_read_from() {
        let all = examples();
        let bytes = sealed(&all);
        let read = open_segment(&bytes).expect("sealed segment opens");
        assert_eq!((read.origin, read.segment, read.end), (origin(), 0, end()));
        assert_eq!(read.rows.len(), all.len());
        let again: Vec<(Example, Option<Reference>)> =
            read.rows.into_iter().map(|row| (row.example, row.table)).collect();
        assert_eq!(sealed(&again), bytes);
        let observation_of = |example: &Example| match &example.target {
            Target::Scalar { query, .. } | Target::Fill { query, .. } => {
                Arc::clone(&query.observation)
            }
            Target::Native { domain, .. } => Arc::clone(&domain.scope[0]),
            Target::Decision(_) | Target::Reading(_) => panic!("a row with one observation"),
        };
        // The first, second and fourth rows read one observation; it comes back as one.
        assert!(Arc::ptr_eq(&observation_of(&again[0].0), &observation_of(&again[1].0)));
        assert!(Arc::ptr_eq(&observation_of(&again[0].0), &observation_of(&again[3].0)));
        assert!(!Arc::ptr_eq(&observation_of(&again[0].0), &observation_of(&again[2].0)));
        // The same words are used three times, by two sources: the segment holds their tokens
        // once, and each use comes back under the source that stated it.
        let texts = bytes.windows(12).filter(|w| *w == [7, 0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 0]).count();
        assert_eq!(texts, 1);
        let stated = |example: &Example| {
            let o = observation_of(example);
            assert_eq!(o.sources[0].tokens.as_slice(), [7, 8, 9]);
            o.sources[0].version.source.id().code().to_vec()
        };
        assert_eq!(stated(&again[0].0), b"code");
        assert_eq!(stated(&again[2].0), b"another");
    }

    /// A set is its sealed segments in order; finishing states it complete, and the rows come
    /// back in the order written whatever the segment size.
    #[test]
    fn a_set_reads_back_in_order_and_says_whether_it_was_finished() {
        // Row by row, each sealed alone: a segment is whole in itself, so an observation two
        // segments' rows read is written in both and comes back as two.
        let alone = |rows: Vec<(Example, Option<Reference>)>| -> Vec<Vec<u8>> {
            rows.into_iter().map(|row| sealed(&[row])).collect()
        };
        let whole = alone(examples());
        for (rows_per_segment, segments) in [(1, 6), (4, 2), (6, 1), (100, 1)] {
            let dir = scratch(&format!("order-{rows_per_segment}"));
            let all = written(&dir, rows_per_segment, true);
            let reader = Reader::open(&dir).expect("open");
            assert_eq!(reader.origin(), &origin());
            assert_eq!(
                reader.extent(),
                &Extent {
                    segments,
                    rows: 6,
                    complete: Some(99)
                }
            );
            let mut read = Vec::new();
            for segment in 0..segments {
                read.extend(
                    reader
                        .segment(segment)
                        .expect("segment")
                        .into_iter()
                        .map(|row| (row.example, row.table)),
                );
            }
            assert_eq!(read.len(), all.len());
            assert!(alone(read) == whole, "rows of {rows_per_segment} to a segment");
            // Each segment states where it ended: the cut after its last row, and the last at
            // the cut the writer finished at when rows were still open then.
            let ends: Vec<u64> = (0..segments)
                .map(|segment| reader.boundary(segment).expect("boundary").through)
                .collect();
            let expected: Vec<u64> = match rows_per_segment {
                1 => vec![11, 12, 13, 14, 15, 16],
                4 => vec![14, 99],
                6 => vec![16],
                _ => vec![99],
            };
            assert_eq!(ends, expected);
            assert!(reader.boundary(segments).is_err());
            fs::remove_dir_all(&dir).expect("clear");
        }
        // A writer that stopped leaves the segments it sealed, as a prefix: four of six rows.
        let dir = scratch("prefix");
        written(&dir, 4, false);
        let reader = Reader::open(&dir).expect("open a prefix");
        assert_eq!(
            reader.extent(),
            &Extent {
                segments: 1,
                rows: 4,
                complete: None
            }
        );
        // And a set is written once: a second writer on its directory is refused.
        assert!(Writer::create(&dir, origin(), 4).is_err());
        fs::remove_dir_all(&dir).expect("clear");
    }

    #[test]
    fn withdrawals_preserve_as_of_reads_and_only_remove_dependent_targets() {
        let dir = scratch("withdrawals");
        let all = examples();
        let (a, b) = (
            (b"venue".to_vec(), b"a".to_vec()),
            (b"venue".to_vec(), b"b".to_vec()),
        );
        let mut writer = Writer::create(&dir, origin(), 1).expect("create");
        let (fill, reference) = &all[2];
        assert!(writer
            .write_scoped(fill, *reference, std::slice::from_ref(&a))
            .is_err());
        writer.write(fill, *reference).expect("independent fill");
        let mut joint = examples().remove(3).0;
        let Target::Native { domain, .. } = &mut joint.target else {
            panic!("expected native")
        };
        Arc::make_mut(&mut domain.scope[0]).listing.clone_from(&a);
        Arc::make_mut(&mut domain.scope[1]).listing.clone_from(&b);
        let (reading, _) = &all[4];
        assert!(writer
            .write_scoped(&joint, None, std::slice::from_ref(&a))
            .is_err());
        writer
            .write_scoped(&joint, None, &[a.clone(), b.clone()])
            .unwrap();
        writer
            .write_scoped(reading, None, std::slice::from_ref(&a))
            .unwrap();
        writer
            .write_scoped(reading, None, std::slice::from_ref(&b))
            .unwrap();
        assert!(writer.withdraw(&a, reading.usable).is_err());
        writer.cut(11, || [1; 32]).unwrap();
        let before = Reader::open(&dir).unwrap();
        assert_eq!(writer.withdraw(&a, 12).unwrap(), 2);
        assert_eq!(writer.withdraw(&a, 12).unwrap(), 0);
        writer.cut(12, || [2; 32]).unwrap();
        let incomplete = Reader::open(&dir).unwrap();
        assert_eq!(incomplete.extent().complete, None);
        assert_eq!(incomplete.segment(0).unwrap().len(), 2);
        assert!(incomplete.segment(1).unwrap().is_empty());
        assert_eq!(before.segment(0).unwrap().len(), 4);
        assert!(before.segment_at(0, 12).is_err());
        let mut replacement = examples().remove(4).0;
        replacement.usable = 13;
        writer
            .write_scoped(&replacement, None, std::slice::from_ref(&a))
            .unwrap();
        assert_eq!(writer.withdraw(&b, 14).unwrap(), 1);
        writer.finish(14, [3; 32]).unwrap();
        let after = Reader::open(&dir).unwrap();
        assert!(after.segment_at(0, 10).is_err());
        assert_eq!(after.segment_at(0, 11).unwrap().len(), 4);
        assert_eq!(after.segment_at(0, 12).unwrap().len(), 2);
        let kept = after.segment(0).unwrap();
        assert_eq!(kept.len(), 1);
        assert!(matches!(kept[0].example.target, Target::Fill { .. }));
        assert_eq!(kept[0].table, *reference);
        assert_eq!(after.segment(2).unwrap()[0].example.usable, 13);
        assert_eq!(after.first_revision(11), Some(12));
        assert_eq!(after.first_revision(12), Some(14));
        assert_eq!(after.first_revision(14), None);
        assert!(after.revises(11, 12));
        assert!(!after.revises(8, 14));
        assert!(!after.revises(11, 11));
        assert!(!after.revises(12, 13));
        assert!(after.revises(12, 14));
        assert!(!after.revises(14, 14));
        assert_eq!(after.extent().rows, 5);
        let path = dir.join(segment_name(1, SEALED));
        let mut data = fs::read(&path).unwrap();
        data.pop();
        fs::write(&path, data).unwrap();
        assert!(Reader::open(&dir).is_err());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_checkpoint_needs_the_same_evidence_at_the_same_cut() {
        let dir = scratch("ancestry");
        written(&dir, 2, true);
        let mut reader = Reader::open(&dir).expect("open");
        let cut = reader.boundary(0).expect("first").clone();
        let mut other = cut.prefix;
        other[0] ^= 1;
        assert!(reader.check_prefix([9; 32], cut.through, cut.prefix).is_ok());
        assert!(reader.check_prefix([9; 32], cut.through, other).is_err());
        assert!(reader.check_prefix([9; 32], cut.through - 1, cut.prefix).is_err());
        // A checkpoint the writer itself resumed need not coincide with a segment end.
        assert!(reader.check_prefix([4; 32], 2, other).is_ok());
        assert!(reader.check_prefix([9; 32], 2, other).is_err());
        assert!(reader.check_prefix([4; 32], 3, other).is_err());
        // A manifest cannot move the boundary of an otherwise intact segment.
        reader.segments[0].end.prefix = other;
        assert!(reader.segment(0).is_err());
        fs::remove_dir_all(&dir).expect("clear");
    }

    /// Whatever is not the bytes a writer sealed is refused: a changed byte, a cut-short file,
    /// a segment moved to another place, a missing segment, a finished set with a segment
    /// replaced by another sealed one.
    #[test]
    fn altered_cut_short_misplaced_and_missing_segments_are_refused() {
        let dir = scratch("refused");
        written(&dir, 2, true);
        let path = |segment| dir.join(segment_name(segment, SEALED));
        let original = fs::read(path(1)).expect("read");
        let reader = Reader::open(&dir).expect("open");
        assert!(reader.segment(1).is_ok());

        let mut changed = original.clone();
        let middle = changed.len() / 2;
        changed[middle] ^= 1;
        fs::write(path(1), &changed).expect("write");
        assert!(reader.segment(1).is_err());

        fs::write(path(1), &original[..original.len() - 1]).expect("write");
        assert!(reader.segment(1).is_err());

        // Segment 0's bytes, whole and sealed, standing where segment 1 belongs.
        fs::copy(path(0), path(1)).expect("copy");
        assert!(reader.segment(1).is_err());

        // A sealed segment of other rows in segment 1's place: its own seal holds, and the
        // finished set's statement refuses it.
        let mut other = Open::new(&origin(), 1).expect("open");
        let rows = examples();
        other.row(&rows[0].0, None).expect("row");
        fs::write(path(1), other.seal(&end()).1).expect("write");
        assert!(reader.segment(1).is_err());

        fs::write(path(1), &original).expect("restore");
        assert!(reader.segment(1).is_ok());
        fs::remove_file(path(1)).expect("remove");
        assert!(Reader::open(&dir).is_err());
        fs::remove_dir_all(&dir).expect("clear");
    }

    /// One key names one run of tokens: other tokens under a key the segment already holds are
    /// refused, never written over or silently taken as the first.
    /// A segment of another format is refused by its number, sealed or not: a set written before
    /// lessons stated their construction is never read as one of this build's.
    #[test]
    fn a_segment_of_another_format_is_refused_by_its_number() {
        let bytes = sealed(&examples());
        let (body, _) = bytes.split_last_chunk::<32>().expect("a seal");
        let mut former = body.to_vec();
        let at = MAGIC.len() - 2;
        former[at] = b'5';
        let digest: [u8; 32] = Sha256::digest(&former).into();
        former.extend_from_slice(&digest);
        let refused = match open_segment(&former) {
            Err(why) => why,
            Ok(_) => panic!("a segment of a former format was read"),
        };
        assert_eq!(refused, "a segment of examples of format 5, and this build reads format 6");
        let mut other = body.to_vec();
        other[0] = b'X';
        let digest: [u8; 32] = Sha256::digest(&other).into();
        other.extend_from_slice(&digest);
        let refused = match open_segment(&other) {
            Err(why) => why,
            Ok(_) => panic!("a segment of no format was read"),
        };
        assert_eq!(refused, "not a segment of examples");
    }

    #[test]
    fn a_second_text_under_one_key_is_refused() {
        let mut open = Open::new(&origin(), 0).expect("open");
        let first = observation(1, vec![text(1, &[1, 2])], Vec::new());
        let second = observation(2, vec![text(1, &[1, 3])], Vec::new());
        let row = |o: &Arc<Observation>| Example {
            usable: 9,
            target: Target::Scalar {
                query: Query {
                    observation: Arc::clone(o),
                    measure: Measure::Bid,
                    horizon_ns: 0,
                    action: None,
                },
                value: 0.,
                cell: None,
            },
        };
        open.row(&row(&first), None).expect("first");
        assert!(open.row(&row(&second), None).is_err());
    }

    fn reading_rows(n: usize) -> Vec<(Example, Option<Reference>)> {
        (0..n)
            .map(|_| {
                (
                    Example {
                        usable: 9,
                        target: Target::Reading(Arc::new(lesson())),
                    },
                    None,
                )
            })
            .collect()
    }

    /// A segment holds each program once however many lessons choose among it, and a lesson
    /// read back is the lesson written: its programs by digest, and its choice rendered from
    /// them, edge for edge.
    #[test]
    fn a_program_is_written_once_and_a_lesson_reads_back_whole() {
        let rows = reading_rows(3);
        let bytes = sealed(&rows);
        let written = lesson();
        for p in &written.programs {
            assert_eq!(bytes.windows(32).filter(|w| *w == p.id()).count(), 1);
        }
        let read = open_segment(&bytes).expect("sealed segment opens");
        assert_eq!(read.rows.len(), rows.len());
        for row in &read.rows {
            let Target::Reading(back) = &row.example.target else {
                panic!("a reading row");
            };
            assert_eq!(back.choice, written.choice);
            assert_eq!(back.programs, written.programs);
            assert_eq!((&back.layers, &back.slots), (&written.layers, &written.slots));
            assert_eq!(back.bodies, written.bodies);
        }
        let again: Vec<(Example, Option<Reference>)> =
            read.rows.into_iter().map(|row| (row.example, row.table)).collect();
        assert_eq!(sealed(&again), bytes);
    }

    /// Adversarial: a program record whose digest is not its bytes', a lesson naming a program
    /// the segment has not given, and a lesson whose programs render otherwise than the choice it
    /// was written with, are each refused by name.
    #[test]
    fn a_misnamed_program_and_an_ungiven_place_are_refused() {
        let bytes = sealed(&reading_rows(1));
        let (body, _) = bytes.split_last_chunk::<32>().expect("a seal");
        let id = *lesson().programs[0].id();
        let at = body
            .windows(32)
            .position(|w| *w == id)
            .expect("the program's record");
        let mut misnamed = body.to_vec();
        misnamed[at] ^= 1;
        let digest: [u8; 32] = Sha256::digest(&misnamed).into();
        misnamed.extend_from_slice(&digest);
        match open_segment(&misnamed) {
            Err(why) => assert_eq!(why, "a program whose bytes are not its digest"),
            Ok(_) => panic!("a misnamed program was read"),
        }
        let mut row = Vec::new();
        put_lesson(&mut row, &lesson(), &[0, 2]).expect("a row");
        let held = lesson().programs;
        match (Cursor { bytes: &row }).lesson(&held) {
            Err(why) => assert_eq!(why, "a program the segment has not given"),
            Ok(_) => panic!("a lesson naming an ungiven program was read"),
        }
        // A choice the renderer no longer reads its programs as is refused, not read otherwise.
        let mut row = Vec::new();
        put_lesson(&mut row, &lesson(), &[0, 1]).expect("a row");
        let digest = lesson().choice.digest();
        let at = row.windows(32).position(|w| *w == digest).expect("the choice's digest");
        row[at] ^= 1;
        match (Cursor { bytes: &row }).lesson(&held) {
            Err(why) => assert_eq!(why, "a lesson whose rendering is not the choice it was written with"),
            Ok(_) => panic!("a lesson whose rendering differs from its choice was read"),
        }
    }
}
