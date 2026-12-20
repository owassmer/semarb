//! The market as the venues state it: one cell per listing.
//!
//! A cell holds a listing's full book as one socket states it (with any other socket's book of
//! the same listing as an alternate), its top of book, and the cut of the last op that changed
//! it. Published series' ticks and the count of trade prints sit beside the cells. Nothing
//! here is ledger state: the ledger [`View`](crate::View) holds none of it.
//!
//! A ladder holds every figure a venue states, exactly. Where each price and size of a side is
//! a decimal that 64 bits hold, its levels are integers in the ladder's own units (a power of
//! ten for its prices and one for its sizes, widened when an update states a finer figure), so
//! a level is two machine words and a book update is a binary search over integers. A side with
//! a figure that is no such decimal is kept as the rationals stated. Nothing is rounded and no
//! book is refused for its figures; a reader takes levels as exact rationals from either form.
//!
//! What a book is evidence of is named by its observation (origin, stream, epoch, sequence and
//! cut), which the tape re-derives exactly; the cell keeps no lineage of the deltas behind it.

mod clocks;
pub(crate) mod pages;
pub use clocks::{MarketClockIndex, MarketClocks};

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::{Arc, OnceLock};

use exact::name::Agreement;
use exact::num::{Cmp, Mag, PosMag, Q, Sign};
use exact::schema::{BookExtent, BookLevel, Side};

use crate::event::{scoped_key, Event, LevelOp, LevelUpdate, Stamp};
use crate::state::{StreamTickKey, StreamTickState};
use crate::transition::{Op, Transition};
use crate::View;

// classified(wire_fact): venues state prices and sizes in decimal notation; these are the powers of ten below 2^63
/// The powers of ten a ladder's units can be.
const POW10: [i64; 19] = [
    1,
    10,
    100,
    1_000,
    10_000,
    100_000,
    1_000_000,
    10_000_000,
    100_000_000,
    1_000_000_000,
    10_000_000_000,
    100_000_000_000,
    1_000_000_000_000,
    10_000_000_000_000,
    100_000_000_000_000,
    1_000_000_000_000_000,
    10_000_000_000_000_000,
    100_000_000_000_000_000,
    1_000_000_000_000_000_000,
];

// classified(measured_machine): 10^18 is the largest power of ten a signed 64-bit integer holds
/// The finest units a ladder states integers in: 10⁻¹⁸.
const FINEST: u8 = 18;

/// One level in its ladder's units: the price a whole number of 10^-`price_scale`, the size a
/// whole number of 10^-`qty_scale`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Units {
    price: i64,
    qty: i64,
}

/// `q` as a whole number of 10^-`scale`, where it is one and fits 64 bits.
fn at_scale(q: &Q, scale: u8) -> Option<i64> {
    let Q::Of { sign, size } = q else {
        return Some(0);
    };
    let (Mag::Small { value: numer }, Mag::Small { value: denom }) = (size.numer().as_mag(), size.denom().as_mag())
    else {
        return None;
    };
    let unit = POW10.get(usize::from(scale))?.unsigned_abs();
    if !unit.is_multiple_of(*denom) {
        return None;
    }
    let Ok(units) = i64::try_from(u128::from(*numer).checked_mul(u128::from(unit.checked_div(*denom)?))?) else {
        return None;
    };
    match sign {
        Sign::Pos => Some(units),
        Sign::Neg => units.checked_neg(),
    }
}

/// The coarsest units, no coarser than 10^-`from`, in which `q` is a whole number that fits 64
/// bits, where there are such units.
fn scale_for(q: &Q, from: u8) -> Option<u8> {
    (from..=FINEST).find(|scale| at_scale(q, *scale).is_some())
}

/// `q` as a whole number of the coarsest decimal units that hold it exactly in 64 bits, with
/// those units' scale (`q` is the number times 10^-scale): the form a shared-memory cell carries.
/// `None` where `q` is no such decimal.
pub fn decimal_units(q: &Q) -> Option<(i64, u8)> {
    let scale = scale_for(q, 0)?;
    Some((at_scale(q, scale)?, scale))
}

/// A decimal a venue states, as a whole number of its finest units: the value is `units` times
/// 10^-`scale`, and `scale` is the fewest places after the point that state it. Every figure of a
/// ladder in its integer form is one, whether it came from a rational or straight from the
/// venue's digits, so both are kept by the one integer law below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Decimal64 {
    pub units: i64,
    pub scale: u8,
}

impl Figure {
    /// A figure a binary venue writes as a whole number of 10^-`scale` (a price of 10,000 units per
    /// dollar is `units` at scale 4), as [`Figure::of`] gives the same value: its decimal in the
    /// fewest places that state it, and its sign.
    pub fn from_units(units: i64, scale: u8) -> Self {
        let ten = POW10[1].unsigned_abs();
        let (mut mantissa, mut trailing) = (u128::from(units.unsigned_abs()), 0usize);
        while mantissa != 0 && mantissa % u128::from(ten) == 0 {
            mantissa /= u128::from(ten);
            trailing += 1;
        }
        Self { decimal: Decimal64::from_digits(units < 0, mantissa, trailing, usize::from(scale)), sign: units.cmp(&0) }
    }

    /// An exact figure, as its integer form and its sign.
    pub fn of(q: &Q) -> Self {
        let sign = match q {
            Q::Zero => Ordering::Equal,
            Q::Of { sign: Sign::Pos, .. } => Ordering::Greater,
            Q::Of { sign: Sign::Neg, .. } => Ordering::Less,
        };
        Self { decimal: Decimal64::of(q), sign }
    }
}

impl Decimal64 {
    /// `q` as such a decimal, where it is one that 64 bits hold in units no finer than 10^-18.
    pub fn of(q: &Q) -> Option<Self> {
        let (units, scale) = decimal_units(q)?;
        Some(Self { units, scale })
    }

    /// The decimal a numeral writes with the digits `mantissa` (no zero after its last other
    /// digit), then `trailing` zeros, `fraction` of all those digits after the point, negative
    /// where `negative`: where it is one that 64 bits hold in units no finer than 10^-18. A
    /// numeral of no other digit than zeros writes zero, whatever its sign.
    pub fn from_digits(negative: bool, mantissa: u128, trailing: usize, fraction: usize) -> Option<Self> {
        if mantissa == 0 {
            return Some(Self { units: 0, scale: 0 });
        }
        let (magnitude, places) = match fraction.checked_sub(trailing) {
            Some(places) => (mantissa, places),
            None => {
                let whole = POW10.get(trailing.checked_sub(fraction)?)?.unsigned_abs();
                (mantissa.checked_mul(u128::from(whole))?, 0)
            }
        };
        let Ok(scale) = u8::try_from(places) else {
            return None;
        };
        let Ok(units) = i64::try_from(magnitude) else {
            return None;
        };
        if scale > FINEST {
            return None;
        }
        Some(Self { units: if negative { -units } else { units }, scale })
    }

    /// This decimal as a whole number of 10^-`scale`, where it is one and 64 bits hold it as a
    /// rational's magnitude does (so never `i64::MIN`).
    fn at(self, scale: u8) -> Option<i64> {
        if scale > FINEST {
            return None;
        }
        let finer = scale.checked_sub(self.scale)?;
        self.units.checked_mul(*POW10.get(usize::from(finer))?).filter(|units| *units != i64::MIN)
    }

    /// The coarsest units, no coarser than 10^-`from`, in which this decimal is a whole number
    /// that 64 bits hold.
    fn scale_from(self, from: u8) -> Option<u8> {
        let scale = from.max(self.scale);
        self.at(scale).map(|_| scale)
    }
}

/// A figure as a venue's digits state it, read without a rational: the decimal 64 bits hold,
/// where it is one, and its sign, which is all a ladder needs of any other number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Figure {
    pub decimal: Option<Decimal64>,
    pub sign: Ordering,
}

/// A side's levels as whole numbers of the coarsest units that hold every one of them (each a
/// price and a size, in the order `stated` gives them), best first; of levels at one price, the
/// first given stands. `None` where a figure is no decimal 64 bits hold in those units, and
/// `levels` is left empty.
fn scaled_side(
    stated: impl Iterator<Item = Option<(Decimal64, Decimal64)>> + Clone,
    descending: bool,
    levels: &mut Vec<Units>,
) -> Option<(u8, u8)> {
    levels.clear();
    let (price_scale, qty_scale) = stated.clone().try_fold((0, 0), |(price, qty), level| {
        let (p, q) = level?;
        Some((p.scale_from(price)?, q.scale_from(qty)?))
    })?;
    let filled = stated.into_iter().try_for_each(|level| {
        let (price, qty) = level?;
        levels.push(Units { price: price.at(price_scale)?, qty: qty.at(qty_scale)? });
        Some(())
    });
    if filled.is_none() {
        levels.clear();
        return None;
    }
    if descending {
        levels.sort_by_key(|l| std::cmp::Reverse(l.price));
    } else {
        levels.sort_by_key(|l| l.price);
    }
    levels.dedup_by(|a, b| a.price == b.price);
    Some((price_scale, qty_scale))
}

/// A whole number of 10^-`scale` as the exact rational it stands for.
pub fn q_at(units: i64, scale: u8) -> Q {
    let quantum = POW10[usize::from(scale)].unsigned_abs();
    if units.unsigned_abs().is_multiple_of(quantum) {
        let whole = Q::from_u64(units.unsigned_abs() / quantum);
        return if units < 0 { whole.neg() } else { whole };
    }
    let sign = if units < 0 { Sign::Neg } else { Sign::Pos };
    let denom = PosMag::from_u64(quantum).expect("a power of ten is positive");
    Q::from_u64_ratio(sign, units.unsigned_abs(), denom)
}

/// Side order of two prices, best first: bids by descending price, asks by ascending.
fn in_order(a: &Q, b: &Q, descending: bool) -> Ordering {
    let order = if descending { b.compare(a) } else { a.compare(b) };
    match order {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}

/// `levels` in units finer by 10^`price_by` and 10^`qty_by`, where every figure still fits.
fn rescaled(levels: &[Units], price_by: u8, qty_by: u8) -> Option<Vec<Units>> {
    let (price_by, qty_by) = (*POW10.get(usize::from(price_by))?, *POW10.get(usize::from(qty_by))?);
    levels
        .iter()
        .map(|l| {
            Some(Units {
                price: l.price.checked_mul(price_by)?,
                qty: l.qty.checked_mul(qty_by)?,
            })
        })
        .collect()
}

/// One update stated in decimals, on integer levels in units `scales` (price, size): applied in
/// those units where both figures are whole numbers of them, else in the coarsest units no
/// coarser that hold them, to which the levels widen. `Some(true)` applied, `Some(false)` a level
/// would go negative (the batch is bad), `None` where no such units hold every figure.
fn update_decimal(
    levels: &mut Vec<Units>,
    scales: &mut (u8, u8),
    price: Decimal64,
    qty: Decimal64,
    op: LevelOp,
    descending: bool,
) -> Option<bool> {
    if let (Some(at_price), Some(at_qty)) = (price.at(scales.0), qty.at(scales.1)) {
        if let Some(applied) = apply_units(levels, at_price, at_qty, op, descending) {
            return Some(applied);
        }
    }
    let wider = (price.scale_from(scales.0)?, qty.scale_from(scales.1)?);
    let mut wide = rescaled(levels, wider.0.checked_sub(scales.0)?, wider.1.checked_sub(scales.1)?)?;
    let applied = apply_units(&mut wide, price.at(wider.0)?, qty.at(wider.1)?, op, descending)?;
    (*scales, *levels) = (wider, wide);
    Some(applied)
}

/// One update on integer levels, its figures in their units: `Some(true)` applied, `Some(false)`
/// a level would go negative (the batch is bad), `None` a sum is past what 64 bits hold.
fn apply_units(levels: &mut Vec<Units>, price: i64, amount: i64, op: LevelOp, descending: bool) -> Option<bool> {
    let at = if descending {
        levels.binary_search_by(|l| price.cmp(&l.price))
    } else {
        levels.binary_search_by(|l| l.price.cmp(&price))
    };
    let qty = match (at, op) {
        (Ok(i), LevelOp::AddDelta) => levels[i].qty.checked_add(amount)?,
        (Err(_), LevelOp::AddDelta) | (_, LevelOp::SetLevel) => amount,
    };
    if qty < 0 {
        return Some(false);
    }
    match at {
        Ok(i) if qty == 0 => {
            levels.remove(i);
        }
        Ok(i) => levels[i].qty = qty,
        Err(i) if qty > 0 => levels.insert(i, Units { price, qty }),
        Err(_) => {}
    }
    Some(true)
}

/// One update on stated levels: `false` where a level would go negative.
fn update_stated(levels: &mut Vec<BookLevel>, u: &LevelUpdate, descending: bool) -> bool {
    let at = levels.binary_search_by(|l| in_order(&l.price, &u.price, descending));
    let qty = match (at, u.op) {
        (Ok(i), LevelOp::AddDelta) => levels[i].qty.add(&u.qty),
        (Err(_), LevelOp::AddDelta) | (_, LevelOp::SetLevel) => u.qty.clone(),
    };
    if qty.is_negative() {
        return false;
    }
    match at {
        Ok(i) if qty.is_zero() => {
            levels.remove(i);
        }
        Ok(i) => levels[i].qty = qty,
        Err(i) if qty.is_positive() => levels.insert(i, BookLevel { price: u.price.clone(), qty }),
        Err(_) => {}
    }
    true
}

/// The two forms a ladder keeps its levels in. Both state the same figures exactly.
#[derive(Clone)]
enum Levels {
    /// Every figure a decimal 64 bits hold: prices in units of 10^-`price_scale`, sizes in units
    /// of 10^-`qty_scale`.
    Scaled { price_scale: u8, qty_scale: u8, levels: Vec<Units> },
    /// The figures as the venue stated them, where one of them is no such decimal.
    Stated(Vec<BookLevel>),
}

/// One side of a book, best level first: bids by descending price, asks by ascending price.
/// It holds whatever figures the venue states; which form holds them is not a reader's concern.
#[derive(Clone)]
pub struct Ladder {
    levels: Levels,
    /// Every level as exact figures, built by the first reader of the whole side after a change
    /// and shared by every reader, and every copy, until the next change.
    exact: OnceLock<Arc<[BookLevel]>>,
}

impl Default for Ladder {
    fn default() -> Self {
        Self::of(Levels::Scaled { price_scale: 0, qty_scale: 0, levels: Vec::new() })
    }
}

impl std::fmt::Debug for Ladder {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.levels {
            Levels::Scaled { price_scale, qty_scale, levels } => f
                .debug_struct("Ladder")
                .field("price_scale", price_scale)
                .field("qty_scale", qty_scale)
                .field("levels", levels)
                .finish(),
            Levels::Stated(levels) => f.debug_struct("Ladder").field("stated_levels", &levels.len()).finish(),
        }
    }
}

/// Two ladders are equal where they state the same figures, whichever form each is in. Two
/// decimal sides compare their whole numbers at the finer of their units, with no rational
/// formed; a side with stated figures compares them exactly.
impl PartialEq for Ladder {
    fn eq(&self, other: &Self) -> bool {
        match (&self.levels, &other.levels) {
            (
                Levels::Scaled { price_scale: ours_p, qty_scale: ours_q, levels: ours },
                Levels::Scaled { price_scale: theirs_p, qty_scale: theirs_q, levels: theirs },
            ) => {
                ours.len() == theirs.len()
                    && ours.iter().zip(theirs).all(|(a, b)| {
                        same_figure(a.price, *ours_p, b.price, *theirs_p) && same_figure(a.qty, *ours_q, b.qty, *theirs_q)
                    })
            }
            (Levels::Scaled { .. } | Levels::Stated(_), Levels::Scaled { .. } | Levels::Stated(_)) => {
                self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a == b)
            }
        }
    }
}

/// Whether `a` units of 10^-`a_scale` and `b` units of 10^-`b_scale` are one figure: each widened
/// to the finer unit. Both scales are at most [`FINEST`], so an `i64` widened by at most 10^18
/// stays far inside `i128`.
fn same_figure(a: i64, a_scale: u8, b: i64, b_scale: u8) -> bool {
    let finest = a_scale.max(b_scale);
    let widen = |units: i64, scale: u8| i128::from(units) * i128::from(POW10[usize::from(finest - scale)]);
    widen(a, a_scale) == widen(b, b_scale)
}

impl Eq for Ladder {}

impl Ladder {
    /// Reconstitute the whole side emitted by `units`. A cell already carries
    /// positive sizes in strict best-first order, one level per price. Check
    /// that contract before admitting the side as executable depth.
    pub fn from_units(raw: &[(i64, i64)], scales: (u8, u8), descending: bool) -> Option<Self> {
        let (price_scale, qty_scale) = scales;
        if price_scale > FINEST || qty_scale > FINEST {
            return None;
        }
        let order = if descending { Ordering::Greater } else { Ordering::Less };
        let mut levels = Vec::with_capacity(raw.len());
        let mut previous: Option<i64> = None;
        for &(price, qty) in raw {
            if qty <= 0 || previous.is_some_and(|p| p.cmp(&price) != order) {
                return None;
            }
            levels.push(Units { price, qty });
            previous = Some(price);
        }
        Some(Self::of(Levels::Scaled { price_scale, qty_scale, levels }))
    }

    /// The levels a venue states, in its order: each price's last positive statement stands.
    pub fn from_wire(raw: &[BookLevel], descending: bool) -> Self {
        let stated = || raw.iter().rev().filter(|l| l.qty.is_positive());
        let mut scaled = Vec::new();
        let decimals = stated().map(|l| Some((Decimal64::of(&l.price)?, Decimal64::of(&l.qty)?)));
        let levels = match scaled_side(decimals, descending, &mut scaled) {
            Some((price_scale, qty_scale)) => Levels::Scaled { price_scale, qty_scale, levels: scaled },
            None => {
                let mut levels: Vec<BookLevel> = stated().cloned().collect();
                levels.sort_by(|a, b| in_order(&a.price, &b.price, descending));
                levels.dedup_by(|a, b| a.price == b.price);
                Levels::Stated(levels)
            }
        };
        Self::of(levels)
    }

    fn of(levels: Levels) -> Self {
        Self { levels, exact: OnceLock::new() }
    }

    /// Every level as exact figures, converted once per change of the side.
    fn exact(&self) -> &[BookLevel] {
        self.exact.get_or_init(|| match &self.levels {
            Levels::Scaled { price_scale, qty_scale, levels } => levels
                .iter()
                .map(|l| BookLevel { price: q_at(l.price, *price_scale), qty: q_at(l.qty, *qty_scale) })
                .collect(),
            Levels::Stated(levels) => levels.as_slice().into(),
        })
    }

    pub fn len(&self) -> usize {
        match &self.levels {
            Levels::Scaled { levels, .. } => levels.len(),
            Levels::Stated(levels) => levels.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The level `i` places from the best, as the exact figures it states. A reader of a few
    /// levels converts just those, unless a reader of the whole side already has.
    pub fn get(&self, i: usize) -> Option<BookLevel> {
        if let Some(exact) = self.exact.get() {
            return exact.get(i).cloned();
        }
        match &self.levels {
            Levels::Scaled { price_scale, qty_scale, levels } => levels.get(i).map(|l| BookLevel {
                price: q_at(l.price, *price_scale),
                qty: q_at(l.qty, *qty_scale),
            }),
            Levels::Stated(levels) => levels.get(i).cloned(),
        }
    }

    /// The best level.
    /// Every level as whole numbers of the ladder's own decimal units, best first, with those
    /// units' scales (price, quantity). `None` where a figure is no 64-bit decimal: the ladder then
    /// keeps the venue's stated figures, which no integer cell carries.
    pub fn units(&self) -> Option<(u8, u8, impl Iterator<Item = (i64, i64)> + '_)> {
        match &self.levels {
            Levels::Scaled { price_scale, qty_scale, levels } => {
                Some((*price_scale, *qty_scale, levels.iter().map(|units| (units.price, units.qty))))
            }
            Levels::Stated(_) => None,
        }
    }

    pub fn first(&self) -> Option<BookLevel> {
        self.get(0)
    }

    /// Every level, best first, as the exact figures it states.
    pub fn iter(&self) -> impl Iterator<Item = BookLevel> + '_ {
        self.exact().iter().cloned()
    }

    /// One update: `false` where a level would go negative (the batch is bad). A figure outside
    /// the ladder's units widens them to hold it, and one no units hold moves the ladder to its
    /// stated form; the update is applied either way.
    fn update(&mut self, u: &LevelUpdate, descending: bool) -> bool {
        self.exact = OnceLock::new();
        if let Levels::Scaled { price_scale, qty_scale, levels } = &mut self.levels {
            if let (Some(price), Some(qty)) = (Decimal64::of(&u.price), Decimal64::of(&u.qty)) {
                let mut scales = (*price_scale, *qty_scale);
                if let Some(applied) = update_decimal(levels, &mut scales, price, qty, u.op, descending) {
                    (*price_scale, *qty_scale) = scales;
                    return applied;
                }
            }
            let stated = levels
                .iter()
                .map(|l| BookLevel {
                    price: q_at(l.price, *price_scale),
                    qty: q_at(l.qty, *qty_scale),
                })
                .collect();
            self.levels = Levels::Stated(stated);
        }
        match &mut self.levels {
            Levels::Stated(levels) => update_stated(levels, u, descending),
            Levels::Scaled { .. } => unreachable!("a ladder whose units cannot hold an update states its figures"),
        }
    }
}

// classified(estimated_band): 2^20 receipts is 30 to 52 s of tape at the 20,000 to 35,000 receipts a second measured live on tapes 0536Z and 0615Z; a forecast older than that at its receipt is refused, not misjudged
/// How many receipts back a book keeps the cuts of its own changes. A question about a book at
/// an earlier cut than it retains is refused, never answered from what it holds now. The window
/// bounds what the whole market keeps of this: at most one cut per receipt inside it.
pub const CHANGE_WINDOW: u64 = 1 << 20;

/// Scope bytes of authoritative fixing publisher streams, never evicted by listing retirement.
const PUBLISHER_SCOPE: &[u8] = b"publisher";

/// A full book as one socket states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SocketBook {
    pub stream_id: u64,
    /// The cut of the snapshot this book is built on: what its deltas rest on.
    pub base: u64,
    /// The cuts of the deltas applied since `base`, oldest first, within [`CHANGE_WINDOW`].
    changes: VecDeque<u64>,
    /// The newest delta cut no longer kept in `changes`.
    dropped: Option<u64>,
    pub bids: Ladder,
    pub asks: Ladder,
    pub last_sequence: Option<u64>,
    /// The cut of the snapshot a verified delivery sequence runs from.
    pub sequence_run: Option<u64>,
    pub sending_wall_ns: Option<u64>,
    pub epoch: u64,
    pub updated_at: Stamp,
    pub cut: u64,
}

impl SocketBook {
    /// The cut of this book's last change strictly before `cut`: the state a reader at `cut`
    /// saw. `None` where that lies before what the book retains, or before the book itself.
    pub fn change_before(&self, cut: u64) -> Option<u64> {
        if let Some(last) = self.changes.iter().rev().find(|change| **change < cut) {
            return Some(*last);
        }
        match self.dropped {
            Some(dropped) => (dropped < cut).then_some(dropped),
            None => (self.base < cut).then_some(self.base),
        }
    }

    fn changed(&mut self, cut: u64) {
        if self.changes.back().is_none_or(|last| *last < cut) {
            self.changes.push_back(cut);
        }
        while self.changes.front().is_some_and(|oldest| cut.checked_sub(*oldest).is_some_and(|age| age > CHANGE_WINDOW)) {
            self.dropped = self.changes.pop_front();
        }
    }
}

/// Whether a full snapshot numbered `sequence` replaces a socket's book `current` (its epoch and
/// last sequence): always where the socket holds none, or held it in an earlier epoch; else
/// unless the snapshot's number goes back, or it states none where the book was numbered.
fn takes_snapshot(current: Option<(u64, Option<u64>)>, at: OriginState, sequence: Option<u64>) -> bool {
    match current {
        Some((epoch, last)) if epoch == at.epoch => match (last, sequence) {
            (Some(old), Some(new)) => new >= old,
            (Some(_), None) => false,
            (None, _) => true,
        },
        Some(_) | None => true,
    }
}

/// Whether a socket's book of `epoch`, last numbered `last`, passes over updates numbered
/// `sequence`: in its own epoch, where it was numbered and they are not numbered past it.
fn passes_over(epoch: u64, last: Option<u64>, at: OriginState, sequence: Option<u64>) -> bool {
    epoch == at.epoch && last.is_some_and(|old| sequence.is_none_or(|new| new <= old))
}

/// One side of a book as integers alone: what [`Ladder::units`] gives of the ladder the same
/// statements build, read from the venue's digits with no rational in between. Where a figure
/// is no decimal 64 bits hold, the ladder keeps rationals, which no integer cell carries; this
/// side then holds no levels until a snapshot states it whole again, as the ladder's integer
/// form does.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct UnitsLadder {
    scales: (u8, u8),
    levels: Vec<Units>,
    not_integer: bool,
}

impl UnitsLadder {
    /// The side as a snapshot states it, `wire` its levels in the venue's order, as
    /// [`Ladder::from_wire`] builds it.
    pub fn restate(&mut self, wire: &[(Figure, Figure)], descending: bool) {
        let stated = wire
            .iter()
            .rev()
            .filter(|(_, qty)| qty.sign == Ordering::Greater)
            .map(|(price, qty)| Some((price.decimal?, qty.decimal?)));
        match scaled_side(stated, descending, &mut self.levels) {
            Some(scales) => (self.scales, self.not_integer) = (scales, false),
            None => self.not_integer = true,
        }
    }

    /// One update to a level, as the ladder applies it: setting its resting size, or adding to
    /// it. `false` where the size it leaves is negative, which makes the batch bad. A side that
    /// holds no integers knows a set size's sign but not what an addition leaves, which only its
    /// rationals state; the next snapshot states the side whole again.
    pub fn update(&mut self, op: LevelOp, price: Figure, qty: Figure, descending: bool) -> bool {
        if !self.not_integer {
            if let (Some(p), Some(q)) = (price.decimal, qty.decimal) {
                if let Some(applied) = update_decimal(&mut self.levels, &mut self.scales, p, q, op, descending) {
                    return applied;
                }
            }
            self.not_integer = true;
            self.levels.clear();
        }
        match op {
            LevelOp::SetLevel => qty.sign != Ordering::Less,
            LevelOp::AddDelta => true,
        }
    }

    /// Every level as whole numbers of the side's units, best first, with the units' scales
    /// (price, size), as [`Ladder::units`] gives them. `None` where a figure is no 64-bit decimal.
    pub fn units(&self) -> Option<(u8, u8, impl Iterator<Item = (i64, i64)> + '_)> {
        if self.not_integer {
            return None;
        }
        Some((self.scales.0, self.scales.1, self.levels.iter().map(|units| (units.price, units.qty))))
    }

    pub fn len(&self) -> usize {
        self.levels.len()
    }

    pub fn is_empty(&self) -> bool {
        self.levels.is_empty()
    }

    fn clear(&mut self) {
        (self.scales, self.not_integer) = ((0, 0), false);
        self.levels.clear();
    }
}

/// One listing's full book as one socket's frames state it, as integers alone: what the fold's
/// [`SocketBook`] of that socket holds, by the same rules of what a frame changes, kept apart
/// from the fold by the connection's own reader.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StreamBook {
    pub bids: UnitsLadder,
    pub asks: UnitsLadder,
    pub last_sequence: Option<u64>,
    pub epoch: u64,
    /// Whether the socket holds the book: a snapshot it took, and no bad batch or retirement
    /// since.
    pub held: bool,
}

impl StreamBook {
    /// A full snapshot, its sides' levels in the venue's order, as [`Market::snapshot`] takes one
    /// from this socket. Whether the book changed.
    pub fn snapshot(&mut self, bids: &[(Figure, Figure)], asks: &[(Figure, Figure)], sequence: Option<u64>, at: OriginState) -> bool {
        if at.in_maintenance || !takes_snapshot(self.held.then_some((self.epoch, self.last_sequence)), at, sequence) {
            return false;
        }
        self.bids.restate(bids, true);
        self.asks.restate(asks, false);
        (self.last_sequence, self.epoch, self.held) = (sequence, at.epoch, true);
        true
    }

    /// One atomic batch of updates setting levels' sizes, as [`Market::updates`] applies it to
    /// this socket's book: a bad batch, or one from an earlier epoch, retires the book. Whether
    /// the book changed.
    pub fn updates(
        &mut self,
        mut updates: impl Iterator<Item = (Side, LevelOp, Figure, Figure)>,
        sequence: Option<u64>,
        at: OriginState,
    ) -> bool {
        if at.in_maintenance || !self.held || passes_over(self.epoch, self.last_sequence, at, sequence) {
            return false;
        }
        let applied = self.epoch == at.epoch
            && updates.all(|(side, op, price, qty)| match side {
                Side::Buy => self.bids.update(op, price, qty, true),
                Side::Sell => self.asks.update(op, price, qty, false),
            });
        if applied {
            self.last_sequence = sequence;
        } else {
            self.retire();
        }
        true
    }

    /// The socket no longer holds the book: it closed, its subscription ended, its listing ended.
    pub fn retire(&mut self) {
        self.bids.clear();
        self.asks.clear();
        (self.last_sequence, self.held) = (None, false);
    }
}

/// Every listing's full book as one socket's frames state it, by listing, found by borrowed
/// names so a frame allocates nothing to find its book.
#[derive(Default)]
pub struct StreamBooks {
    slots: HashMap<Vec<u8>, HashMap<Vec<u8>, usize>>,
    books: Vec<(Agreement, StreamBook)>,
}

impl StreamBooks {
    /// The place of the book of the listing `code` in `registry`, entered the first time it is
    /// named.
    pub fn enter(&mut self, registry: &[u8], code: &[u8]) -> usize {
        if let Some(at) = self.find(registry, code) {
            return at;
        }
        let at = self.books.len();
        self.books.push((Agreement::of(exact::name::Scoped::of(registry, code)), StreamBook::default()));
        self.slots.entry(registry.to_vec()).or_default().insert(code.to_vec(), at);
        at
    }

    pub fn find(&self, registry: &[u8], code: &[u8]) -> Option<usize> {
        self.slots.get(registry)?.get(code).copied()
    }

    pub fn get(&self, at: usize) -> Option<&(Agreement, StreamBook)> {
        self.books.get(at)
    }

    pub fn book_mut(&mut self, at: usize) -> Option<&mut StreamBook> {
        self.books.get_mut(at).map(|(_, book)| book)
    }

    pub fn len(&self) -> usize {
        self.books.len()
    }

    pub fn is_empty(&self) -> bool {
        self.books.is_empty()
    }

    /// The socket closed or its run ended: it holds no book.
    pub fn retire_all(&mut self) {
        for (_, book) in &mut self.books {
            book.retire();
        }
    }
}

/// Top of book from a ticker feed, kept apart from the full book so a ticker never overwrites
/// a depth ladder or its sequence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Top {
    pub stream_id: u64,
    pub bids: Ladder,
    pub asks: Ladder,
    pub sequence: Option<u64>,
    pub epoch: u64,
    pub updated_at: Stamp,
    pub cut: u64,
}

/// One listing's market.
#[derive(Clone, PartialEq, Eq)]
pub struct Cell {
    pub origin: String,
    pub listing: Agreement,
    pub book: Option<SocketBook>,
    alternates: Vec<SocketBook>,
    pub top: Option<Top>,
}

impl Cell {
    pub fn alternates(&self) -> &[SocketBook] {
        &self.alternates
    }
}

/// What the fold knows of an origin when it applies one of its market events.
#[derive(Debug, Clone, Copy)]
pub struct OriginState {
    pub epoch: u64,
    pub in_maintenance: bool,
}

/// Each listing's slot, by origin, then registry, then code.
type Slots = HashMap<String, HashMap<Vec<u8>, HashMap<Vec<u8>, usize>>>;

/// A slot enters the queue once per freeze, even for a burst of deltas.
/// Receipt application only sets a bit and appends to a reusable vector.
#[derive(Clone, Default)]
struct ChangedSlots {
    series: BTreeSet<(crate::Key, crate::Key)>,
    marked: Vec<bool>,
    pending: Vec<usize>,
}

impl ChangedSlots {
    fn insert(&mut self, slot: usize) {
        if slot >= self.marked.len() {
            self.marked.resize(slot + 1, false);
        }
        if !self.marked[slot] {
            self.marked[slot] = true;
            self.pending.push(slot);
        }
    }
}

/// The market: every listing's cell, by slot, and what sits beside the cells.
#[derive(Clone, Default)]
pub struct Market {
    /// Each listing's slot, by origin, then registry, then code. It is found by borrowed names,
    /// so a book update allocates nothing to find its cell.
    slots: Slots,
    changed: ChangedSlots,
    /// Each origin's slots, so an origin's maintenance reaches only its cells.
    by_origin: HashMap<String, Vec<usize>>,
    cells: Vec<Cell>,
    /// Which cells each socket carries a book in, so a socket's retirement reaches only them.
    sockets: BTreeSet<(String, u64, usize)>,
    /// Which cells each socket carries the top of book of.
    top_sockets: BTreeSet<(String, u64, usize)>,
    ticks: BTreeMap<StreamTickKey, StreamTickState>,
    /// Live cell count per listing code (O(1) inc on open, O(1) dec on retire), rebuilt on decode.
    live_code_counts: HashMap<Vec<u8>, usize>,
    /// Listing codes that have at least one retired listing (O(1) lookup in `tick`), rebuilt on decode.
    retired_codes: HashSet<Vec<u8>>,
    /// Reverse index from live listing code to its non-publisher stream ticks, rebuilt on decode.
    ticks_by_listing: HashMap<Vec<u8>, Vec<StreamTickKey>>,
    trade_prints: u64,
    /// Listings that ended, and those whose cells retired ([`Market::retire_ended`]).
    ending: Ending,
    /// The market is held elsewhere ([`Market::apart`]): this one takes no op. It is a mode of
    /// the holder, never written and never read back, so a market decoded from bytes is not one.
    apart: bool,
}

/// What the market keeps of ended listings. A listing has ended when a final determination, a
/// settlement's finality or a finalized lifecycle says so ([`Event::ends`]): nothing is traded on
/// it after, whoever holds a position in it, so its book means nothing. At the first receipt
/// after the one that ended it its cell retires ([`Market::retire_listing`]), and its later book
/// frames change nothing. The market learns this from the events it is given, as every
/// op's market half, so a lane, an inline fold and a replica retire the same cells at the same
/// receipt without reading the ledger.
#[derive(Clone, Default)]
struct Ending {
    /// Ended listings whose cells have not yet retired, by the receipt that ended them.
    ended: BTreeSet<(u64, crate::state::Key)>,
    /// The receipt the market last retired cells at.
    swept: u64,
    retired: BTreeSet<crate::state::Key>,
}
crate::encoding::record!(Ending { ended, swept, retired });

impl Market {
    /// Published full books and tops changed since the previous drain.
    /// One freeze drains once and shares the result across all consumers.
    /// A restored market publishes every slot on its first freeze.
    pub fn take_changed_slots(&mut self) -> BTreeSet<usize> {
        for &slot in &self.changed.pending {
            self.changed.marked[slot] = false;
        }
        self.changed.pending.drain(..).collect()
    }

    /// The market of a fold whose market a lane holds ([`Lane`]): it takes no op, so the fold
    /// applies every op's ledger half alone, and every read of the market is the lane's.
    pub fn apart() -> Market {
        Market { apart: true, ..Market::default() }
    }

    /// Whether this market takes no op, its holder's market being held elsewhere.
    pub fn is_apart(&self) -> bool {
        self.apart
    }

    /// The market half of one event, after its transport sequence was resolved at session
    /// scope: a market event on its cell, an origin entering maintenance retiring its books, and
    /// nothing for any other event. `at` is each origin's state as the ledger holds it once the
    /// ledger half of this event is applied.
    #[allow(clippy::too_many_arguments)]
    pub fn apply_delivery(
        &mut self,
        cut: u64,
        stamp: Stamp,
        event: &Event,
        sequenced: bool,
        sending_wall_ns: Option<u64>,
        at: impl Fn(&str) -> OriginState,
    ) {
        if self.apart {
            return;
        }
        self.retire_ended(cut);
        if let Some(listing) = event.ends() {
            self.ending.ended.insert((cut, scoped_key(listing.id())));
        }
        if let Event::BookUpdates { listing, .. } = event {
            if self.is_retired(listing) {
                return;
            }
        }
        match event {
            Event::BookSnapshot { origin, stream_id, listing, extent, bids, asks, sequence } => self.snapshot(
                origin, *stream_id, listing, *extent, bids, asks, *sequence, at(origin), sequenced, sending_wall_ns, cut, stamp,
                None,
            ),
            Event::BookUpdates { origin, stream_id, listing, updates, sequence } => {
                self.updates(origin, *stream_id, listing, updates, *sequence, at(origin), sequenced, sending_wall_ns, cut, stamp)
            }
            Event::TradePrint { .. } => self.print(),
            Event::StreamTick { party, quantity, stream_label, value, unit, valid_at } => self.tick(
                (scoped_key(party.id()), scoped_key(quantity.id()), stream_label.clone()),
                StreamTickState {
                    party: party.clone(),
                    quantity: quantity.clone(),
                    stream_label: stream_label.clone(),
                    value: value.clone(),
                    unit: unit.clone(),
                    valid_at: valid_at.clone(),
                    stamp,
                    cut,
                },
            ),
            Event::Maintenance { origin, active: true } => self.retire_origin(origin),
            Event::Maintenance { active: false, .. }
            | Event::RfqSignal { .. }
            | Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::VenueTermDeclared(_)
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => {}
        }
    }

    /// The market half of the call `op` records, with `at` each origin's state as the ledger holds
    /// it once the op's ledger half is applied.
    pub fn apply_op(&mut self, cut: u64, stamp: Stamp, op: &Op, at: impl Fn(&str) -> OriginState) {
        if self.apart {
            return;
        }
        match op {
            Op::Apply { event, sequenced, sending_wall_ns } => {
                self.apply_delivery(cut, stamp, event, *sequenced, *sending_wall_ns, at)
            }
            Op::RetireSubscription { origin, stream_id, listing, extent } => {
                self.retire_subscription(origin, *stream_id, listing, *extent, at(origin).epoch)
            }
            Op::RetireStreamBooks { origin, stream_id } => {
                let _ = self.retire_stream_books(origin, *stream_id, at(origin).epoch);
            }
            Op::RetireSessionBooks => {
                let _ = self.retire_all();
            }
            Op::Advance
            | Op::DesignateAccount { .. }
            | Op::Observation(_)
            | Op::DecisionReceipt { .. }
            | Op::OrderEntered { .. }
            | Op::LiquidityReservation { .. }
            | Op::BindEntry { .. }
            | Op::RetireKeeperStream { .. }
            | Op::KeeperDelivery(_)
            | Op::HistoryRevision { .. }
            | Op::HistoryCoverage { .. }
            | Op::CatalogRetention { .. }
            | Op::PinListing { .. }
            | Op::OpenSet { .. } => {}
        }
    }

    /// Retire the cells of the listings that ended at receipts before `cut`, once per receipt.
    pub(crate) fn retire_ended(&mut self, cut: u64) {
        if cut <= self.ending.swept {
            return;
        }
        self.ending.swept = cut;
        while let Some((at, key)) = self.ending.ended.first().cloned() {
            if at >= cut {
                break;
            }
            self.ending.ended.remove(&(at, key.clone()));
            let first_retire = self.ending.retired.insert(key.clone());
            self.retire_listing(&key, first_retire);
        }
    }

    /// `listing` ended, as a market kept from the cells learns it (the lane's mark that the
    /// listing's cells retired, [`Event::ends`] as the fold read it): its cell retires at once,
    /// under every origin, and its later book frames change nothing.
    pub fn retire_ended_listing(&mut self, listing: &Agreement) {
        let key = scoped_key(listing.id());
        let first_retire = self.ending.retired.insert(key.clone());
        self.retire_listing(&key, first_retire);
    }

    /// Whether `listing`'s cell retired: its book frames change nothing.
    pub fn is_retired(&self, listing: &Agreement) -> bool {
        self.ending.retired.contains(&scoped_key(listing.id()))
    }

    /// Whether this market takes `listing`'s book at `cut`: its cell has not retired, once the
    /// cells due to retire by then have.
    pub(crate) fn takes(&mut self, cut: u64, listing: &Agreement) -> bool {
        self.retire_ended(cut);
        !self.is_retired(listing)
    }

    /// The ended listing `key`'s cell, under every origin: it holds no book, alternate or top of
    /// book, and no socket carries it. The slot stays, as across runs.
    fn retire_listing(&mut self, key: &crate::state::Key, first_retire: bool) {
        let slots: Vec<(String, usize)> = self
            .slots
            .iter()
            .filter_map(|(origin, registries)| registries.get(&key.0)?.get(&key.1).map(|slot| (origin.clone(), *slot)))
            .collect();
        let retired_slots = slots.len();
        for (origin, slot) in slots {
            self.changed.insert(slot);
            let cell = &mut self.cells[slot];
            let mut streams: Vec<u64> = cell.alternates.drain(..).map(|book| book.stream_id).collect();
            if let Some(book) = cell.book.take() {
                streams.push(book.stream_id);
            }
            let top = cell.top.take();
            for stream in streams {
                self.sockets.remove(&(origin.clone(), stream, slot));
            }
            if let Some(top) = top {
                self.top_sockets.remove(&(origin, top.stream_id, slot));
            }
        }
        if !first_retire {
            return;
        }
        self.retired_codes.insert(key.1.clone());
        // Only drop listing-scoped ticks once no non-retired listing across any origin shares
        // this code; authoritative publisher fixings are never indexed here (O(1) count check).
        let mut still_live = false;
        if let Some(count) = self.live_code_counts.get_mut(&key.1) {
            if *count > retired_slots {
                *count -= retired_slots;
                still_live = true;
            } else {
                self.live_code_counts.remove(&key.1);
            }
        }
        if !still_live {
            if let Some(tick_keys) = self.ticks_by_listing.remove(&key.1) {
                for tk in tick_keys {
                    if self.ticks.remove(&tk).is_some() {
                        self.changed.series.insert((tk.0, tk.1));
                    }
                }
            }
        }
    }

    /// The slot of `(origin, listing)`, if any market event has named it.
    pub fn slot(&self, origin: &str, listing: &Agreement) -> Option<usize> {
        let id = listing.id();
        self.slots.get(origin)?.get(id.registry())?.get(id.code()).copied()
    }

    pub fn cell(&self, slot: usize) -> Option<&Cell> {
        self.cells.get(slot)
    }

    /// The cell of `(origin, listing)`.
    pub fn cell_of(&self, origin: &str, listing: &Agreement) -> Option<&Cell> {
        self.cell(self.slot(origin, listing)?)
    }

    /// The full book of `(origin, listing)`.
    pub fn book(&self, origin: &str, listing: &Agreement) -> Option<&SocketBook> {
        self.cell_of(origin, listing)?.book.as_ref()
    }

    /// The top of book of `(origin, listing)`.
    pub fn top(&self, origin: &str, listing: &Agreement) -> Option<&Top> {
        self.cell_of(origin, listing)?.top.as_ref()
    }

    pub fn cells(&self) -> &[Cell] {
        &self.cells
    }

    /// Stable slot order within this market epoch, including retired cells.
    pub fn slots_at(&self, origin: &str) -> &[usize] {
        match self.by_origin.get(origin) {
            Some(slots) => slots,
            None => &[],
        }
    }

    /// Every cell in the order of (origin, listing): an order that is the same for the same
    /// market whatever order its listings first appeared in.
    pub fn cells_by_listing(&self) -> Vec<&Cell> {
        let mut cells: Vec<&Cell> = self.cells.iter().collect();
        cells.sort_unstable_by_key(|cell| (cell.origin.as_str(), cell.listing.id().registry(), cell.listing.id().code()));
        cells
    }

    /// Every published full book, cell by cell.
    pub fn books(&self) -> impl Iterator<Item = &SocketBook> {
        self.cells.iter().filter_map(|c| c.book.as_ref())
    }

    /// Every top of book, cell by cell.
    pub fn tops(&self) -> impl Iterator<Item = &Top> {
        self.cells.iter().filter_map(|c| c.top.as_ref())
    }

    /// How many cells hold a full book.
    pub fn book_count(&self) -> usize {
        self.cells.iter().filter(|c| c.book.is_some()).count()
    }

    /// How many cells hold a top of book.
    pub fn top_count(&self) -> usize {
        self.cells.iter().filter(|c| c.top.is_some()).count()
    }

    pub fn stream_ticks(&self) -> &BTreeMap<StreamTickKey, StreamTickState> {
        &self.ticks
    }

    pub fn trade_print_count(&self) -> u64 {
        self.trade_prints
    }

    /// The ticks of every published series of `quantity`, one per publisher and label.
    pub fn stream_ticks_of(&self, quantity: &exact::name::Quantity) -> Vec<&StreamTickState> {
        let key = scoped_key(quantity.id());
        self.ticks.iter().filter(|((_, q, _), _)| *q == key).map(|(_, state)| state).collect()
    }

    /// How many (socket, listing) books the sockets carry, published or alternate.
    pub fn socket_count(&self) -> usize {
        self.sockets.len()
    }

    fn slot_for(&mut self, origin: &str, listing: &Agreement) -> usize {
        if let Some(slot) = self.slot(origin, listing) {
            return slot;
        }
        let slot = self.cells.len();
        self.cells.push(Cell {
            origin: origin.to_owned(),
            listing: listing.clone(),
            book: None,
            alternates: Vec::new(),
            top: None,
        });
        let id = listing.id();
        self.slots
            .entry(origin.to_owned())
            .or_default()
            .entry(id.registry().to_vec())
            .or_default()
            .insert(id.code().to_vec(), slot);
        *self.live_code_counts.entry(id.code().to_vec()).or_default() += 1;
        self.by_origin.entry(origin.to_owned()).or_default().push(slot);
        slot
    }

    /// Publish `book` as its cell's full book; the socket it replaces becomes an alternate.
    fn publish(&mut self, slot: usize, book: SocketBook) {
        self.changed.insert(slot);
        let cell = &mut self.cells[slot];
        let stream_id = book.stream_id;
        cell.alternates.retain(|b| b.stream_id != stream_id);
        if let Some(old) = cell.book.replace(book) {
            if old.stream_id != stream_id {
                cell.alternates.retain(|b| b.stream_id != old.stream_id);
                cell.alternates.push(old);
            }
        }
    }

    /// Retire socket `stream_id`'s book in `slot`. Where it was the full book, the freshest
    /// alternate of the same epoch takes its place: on a bad batch the largest stream among
    /// equal cuts, on a disconnect the smallest.
    fn drop_socket(&mut self, slot: usize, stream_id: u64, underflow: bool, epoch: u64) {
        let cell = &mut self.cells[slot];
        self.sockets.remove(&(cell.origin.clone(), stream_id, slot));
        if !cell.book.as_ref().is_some_and(|b| b.stream_id == stream_id) {
            // Retiring a shadow socket leaves both published ladders intact.
            cell.alternates.retain(|b| b.stream_id != stream_id);
            return;
        }
        self.changed.insert(slot);
        cell.book = None;
        let next = cell
            .alternates
            .iter()
            .enumerate()
            .filter(|(_, b)| b.epoch == epoch)
            .max_by_key(|(_, b)| (b.cut, if underflow { b.stream_id } else { !b.stream_id }))
            .map(|(i, _)| i);
        if let Some(i) = next {
            cell.book = Some(cell.alternates.swap_remove(i));
        }
    }

    /// A full or top snapshot of one listing from one socket.
    #[allow(clippy::too_many_arguments)]
    pub fn snapshot(
        &mut self,
        origin: &str,
        stream_id: u64,
        listing: &Agreement,
        extent: BookExtent,
        bids: &[BookLevel],
        asks: &[BookLevel],
        sequence: Option<u64>,
        at: OriginState,
        sequenced: bool,
        sending_wall_ns: Option<u64>,
        cut: u64,
        stamp: Stamp,
        prepared: Option<(Ladder, Ladder)>,
    ) {
        if self.is_apart() || !self.takes(cut, listing) || at.in_maintenance {
            return;
        }
        let slot = self.slot_for(origin, listing);
        match extent {
            BookExtent::Full => {
                let cell = &self.cells[slot];
                let current = cell
                    .book
                    .as_ref()
                    .filter(|b| b.stream_id == stream_id)
                    .or_else(|| cell.alternates.iter().find(|b| b.stream_id == stream_id));
                if !takes_snapshot(current.map(|cur| (cur.epoch, cur.last_sequence)), at, sequence) {
                    return;
                }
                let (bids, asks) = match prepared {
                    Some(ladders) => ladders,
                    None => (Ladder::from_wire(bids, true), Ladder::from_wire(asks, false)),
                };
                let book = SocketBook {
                    stream_id,
                    base: cut,
                    changes: VecDeque::new(),
                    dropped: None,
                    bids,
                    asks,
                    last_sequence: sequence,
                    sequence_run: (sequenced && sequence.is_some()).then_some(cut),
                    sending_wall_ns,
                    epoch: at.epoch,
                    updated_at: stamp,
                    cut,
                };
                self.sockets.insert((origin.to_owned(), stream_id, slot));
                self.publish(slot, book);
            }
            BookExtent::Top => {
                let cell = &mut self.cells[slot];
                let accept = match &cell.top {
                    Some(cur) if cur.epoch == at.epoch => match (cur.sequence, sequence) {
                        (Some(old), Some(new)) => new >= old,
                        (Some(_), None) | (None, _) => true,
                    },
                    Some(_) | None => true,
                };
                if !accept {
                    return;
                }
                if let Some(old) = cell.top.as_ref().filter(|t| t.stream_id != stream_id) {
                    self.top_sockets.remove(&(origin.to_owned(), old.stream_id, slot));
                }
                self.top_sockets.insert((origin.to_owned(), stream_id, slot));
                self.changed.insert(slot);
                cell.top = Some(Top {
                    stream_id,
                    bids: Ladder::from_wire(bids, true),
                    asks: Ladder::from_wire(asks, false),
                    sequence,
                    epoch: at.epoch,
                    updated_at: stamp,
                    cut,
                });
            }
        }
    }

    /// Updates to one listing's full book from one socket. Updating an alternate socket's book
    /// publishes it; a batch that would leave a level negative retires that socket's book.
    #[allow(clippy::too_many_arguments)]
    pub fn updates(
        &mut self,
        origin: &str,
        stream_id: u64,
        listing: &Agreement,
        updates: &[LevelUpdate],
        sequence: Option<u64>,
        at: OriginState,
        sequenced: bool,
        sending_wall_ns: Option<u64>,
        cut: u64,
        stamp: Stamp,
    ) {
        if at.in_maintenance {
            return;
        }
        let Some(slot) = self.slot(origin, listing) else {
            return;
        };
        let cell = &mut self.cells[slot];
        let (book, alternate) = match cell.book.as_mut().filter(|b| b.stream_id == stream_id) {
            Some(book) => (book, None),
            None => match cell.alternates.iter_mut().position(|b| b.stream_id == stream_id) {
                Some(i) => (&mut cell.alternates[i], Some(i)),
                None => return,
            },
        };
        if passes_over(book.epoch, book.last_sequence, at, sequence) {
            return;
        }
        let applied = book.epoch == at.epoch
            && updates.iter().all(|u| match u.side {
                Side::Buy => book.bids.update(u, true),
                Side::Sell => book.asks.update(u, false),
            });
        if !applied {
            self.drop_socket(slot, stream_id, true, at.epoch);
            return;
        }
        if !sequenced {
            book.sequence_run = None;
        }
        book.sending_wall_ns = sending_wall_ns;
        book.last_sequence = sequence;
        book.updated_at = stamp;
        book.cut = cut;
        book.changed(cut);
        self.changed.insert(slot);
        if let Some(i) = alternate {
            let promoted = cell.alternates.swap_remove(i);
            self.publish(slot, promoted);
        }
    }

    /// One trade print.
    pub fn print(&mut self) {
        if let Some(next) = self.trade_prints.checked_add(1) {
            self.trade_prints = next;
        }
    }

    /// Extract the listing code a non-publisher stream tick scopes to, where present:
    /// - declarative instrument ticks (`stream_label` = instrument code, e.g. Deribit/OKX/IBKR),
    /// - `<code>:<field>` composite quantity ticks (e.g. `kalshi-margin` marks/funding), or
    /// - direct `quantity.code` ticks.
    ///
    /// Authoritative fixing publisher streams (`party.0 == b"publisher"`) never bind to a listing.
    fn tick_subject_code(key: &StreamTickKey) -> Option<&[u8]> {
        if key.0 .0 == PUBLISHER_SCOPE {
            return None;
        }
        if let Some(prefix) = key.1 .1.split(|&b| b == b':').next() {
            if !prefix.is_empty() && prefix.len() < key.1 .1.len() {
                return Some(prefix);
            }
        }
        if !key.2.is_empty() {
            return Some(key.2.as_bytes());
        }
        (!key.1 .1.is_empty()).then_some(key.1 .1.as_slice())
    }

    /// One tick of a published series: the latest by its stated instant stands.
    pub fn tick(&mut self, key: StreamTickKey, state: StreamTickState) {
        // Even an older valid_at can replace the physical cell behind a grant.
        self.changed.series.insert((key.0.clone(), key.1.clone()));
        let subject = Self::tick_subject_code(&key).map(<[u8]>::to_vec);
        if let Some(code) = &subject {
            if self.retired_codes.contains(code) && !self.live_code_counts.contains_key(code) {
                return;
            }
        }
        match self.ticks.get_mut(&key) {
            Some(existing) => {
                let older = match (&existing.valid_at, &state.valid_at) {
                    (Some(current), Some(new)) => new.strictly_before(current),
                    (Some(_), None) | (None, Some(_)) | (None, None) => false,
                };
                if !older {
                    existing.value = state.value;
                    existing.unit = state.unit;
                    existing.valid_at = state.valid_at;
                    existing.stamp = state.stamp;
                    existing.cut = state.cut;
                }
            }
            None => {
                if let Some(code) = subject {
                    if self.live_code_counts.contains_key(&code) {
                        self.ticks_by_listing.entry(code).or_default().push(key.clone());
                    }
                }
                self.ticks.insert(key, state);
            }
        }
    }

    /// A subscription to one listing ended: its socket's full book or its top of book goes.
    pub fn retire_subscription(&mut self, origin: &str, stream_id: u64, listing: &Agreement, extent: BookExtent, epoch: u64) {
        let Some(slot) = self.slot(origin, listing) else {
            return;
        };
        match extent {
            BookExtent::Full => self.drop_socket(slot, stream_id, false, epoch),
            BookExtent::Top => {
                let cell = &mut self.cells[slot];
                if cell.top.as_ref().is_some_and(|t| t.stream_id == stream_id) {
                    self.changed.insert(slot);
                    cell.top = None;
                    self.top_sockets.remove(&(origin.to_owned(), stream_id, slot));
                }
            }
        }
    }

    /// A socket closed or overflowed: every book it carried goes, each replaced by its freshest
    /// alternate, and every top of book it carried goes. Reaches only the cells it carried.
    pub fn retire_stream_books(&mut self, origin: &str, stream_id: u64, epoch: u64) -> usize {
        let start = (origin.to_owned(), stream_id, 0);
        let end = (origin.to_owned(), stream_id, usize::MAX);
        let carried: Vec<usize> = self.sockets.range(start..=end).map(|(_, _, slot)| *slot).collect();
        for slot in &carried {
            self.drop_socket(*slot, stream_id, false, epoch);
        }
        let tops: Vec<usize> = self.top_sockets.range((origin.to_owned(), stream_id, 0)..=(origin.to_owned(), stream_id, usize::MAX)).map(|(_, _, slot)| *slot).collect();
        for slot in tops {
            self.top_sockets.remove(&(origin.to_owned(), stream_id, slot));
            let cell = &mut self.cells[slot];
            if cell.top.as_ref().is_some_and(|t| t.stream_id == stream_id) {
                self.changed.insert(slot);
                cell.top = None;
            }
        }
        carried.len()
    }

    /// `origin` entered maintenance: every book and top of book it stated goes.
    pub fn retire_origin(&mut self, origin: &str) {
        let Some(slots) = self.by_origin.get(origin) else {
            return;
        };
        for slot in slots {
            let cell = &mut self.cells[*slot];
            self.changed.insert(*slot);
            cell.book = None;
            cell.alternates.clear();
            cell.top = None;
        }
        let start = (origin.to_owned(), 0, 0);
        let end = (origin.to_owned(), u64::MAX, usize::MAX);
        let books: Vec<_> = self.sockets.range(start.clone()..=end.clone()).cloned().collect();
        for key in books {
            self.sockets.remove(&key);
        }
        let tops: Vec<_> = self.top_sockets.range(start..=end).cloned().collect();
        for key in tops {
            self.top_sockets.remove(&key);
        }
    }

    /// A run began or stopped: every book and top of book goes. Slots stay, so a
    /// listing keeps its slot across runs.
    pub fn retire_all(&mut self) -> usize {
        let removed = self.cells.iter().filter(|c| c.book.is_some()).count();
        for (slot, cell) in self.cells.iter_mut().enumerate() {
            self.changed.insert(slot);
            cell.book = None;
            cell.alternates.clear();
            cell.top = None;
        }
        self.sockets.clear();
        self.top_sockets.clear();
        removed
    }
}

/// What a fold holds: the ledger view and the market, each op applied to its side.
#[derive(Clone, Default)]
pub struct Folded {
    pub view: View,
    pub market: Market,
}

/// A fold's state is its ledger view, with the market beside it: every ledger read is the view's.
impl std::ops::Deref for Folded {
    type Target = View;
    fn deref(&self) -> &View {
        &self.view
    }
}

impl std::ops::DerefMut for Folded {
    fn deref_mut(&mut self) -> &mut View {
        &mut self.view
    }
}

impl Folded {
    /// Plane 1 Custody fold state: custody-only [`View`] paired with an apart [`Market`] so zero
    /// unpinned catalog listings and zero public books enter memory.
    pub fn custody() -> Self {
        Self {
            view: View::custody(),
            market: Market::apart(),
        }
    }

    /// Apply one event at `cut` and `stamp`.
    pub fn apply(&mut self, cut: u64, stamp: Stamp, event: &Event) {
        self.apply_delivery(cut, stamp, event, false, None);
    }

    /// Apply one event after its transport sequence was resolved at session scope. A market event
    /// moves the ledger's clock and goes to the market; any other goes to the ledger, and an
    /// origin's maintenance also retires its books.
    pub fn apply_delivery(&mut self, cut: u64, stamp: Stamp, event: &Event, sequenced: bool, sending_wall_ns: Option<u64>) {
        if event.is_market() {
            self.view.advance(cut, stamp);
        } else {
            self.view.apply_ledger(cut, stamp, event);
        }
        let view = &self.view;
        self.market
            .apply_delivery(cut, stamp, event, sequenced, sending_wall_ns, |origin| view.origin_state(origin));
    }

    /// Make the call `op` records: its ledger half on the ledger, then its market half on the
    /// market (a market op's ledger half moves the clock; a retirement's retires the ledger's
    /// streams).
    pub fn apply_op(&mut self, cut: u64, stamp: Stamp, op: &Op) {
        match op {
            Op::Apply { event, sequenced, sending_wall_ns } => {
                return self.apply_delivery(cut, stamp, event, *sequenced, *sending_wall_ns);
            }
            Op::RetireSubscription { .. } | Op::RetireStreamBooks { .. } | Op::RetireSessionBooks => {
                self.view.apply_op(cut, stamp, op);
            }
            Op::Advance
            | Op::DesignateAccount { .. }
            | Op::Observation(_)
            | Op::DecisionReceipt { .. }
            | Op::OrderEntered { .. }
            | Op::LiquidityReservation { .. }
            | Op::BindEntry { .. }
            | Op::RetireKeeperStream { .. }
            | Op::KeeperDelivery(_)
            | Op::HistoryRevision { .. }
            | Op::HistoryCoverage { .. }
            | Op::CatalogRetention { .. }
            | Op::PinListing { .. }
            | Op::OpenSet { .. } => return self.view.apply_op(cut, stamp, op),
        }
        let view = &self.view;
        self.market.apply_op(cut, stamp, op, |origin| view.origin_state(origin));
    }

    /// Apply every op of `transition` in order.
    pub fn apply_transition(&mut self, transition: &Transition) {
        for op in &transition.ops {
            self.apply_op(transition.cut, transition.stamp, op);
        }
    }
}

/// The one market of a fold that is applied apart from it: every op's market half, in the order
/// the fold made the ops, with each origin's state as the ledger stated it at that op. An
/// origin's state is its epoch and whether it is in maintenance, which the ledger changes only
/// at that origin's maintenance ([`View::apply_ledger`]), so the lane keeps them itself from the
/// same ops and needs nothing else of the ledger.
pub struct Lane {
    pub market: Market,
    origins: BTreeMap<String, OriginState>,
}

impl Lane {
    /// The lane holding `market`, the market of a fold whose ledger is `view`.
    pub fn of(market: Market, view: &View) -> Lane {
        Lane { market, origins: view.origin_states() }
    }

    /// Every op of `transition`, in order.
    pub fn apply_transition(&mut self, transition: &Transition) {
        for op in &transition.ops {
            self.apply_op(transition.cut, transition.stamp, op);
        }
    }

    /// `origin`'s state as the lane holds it: its epoch and whether it is in maintenance.
    pub fn origin(&self, origin: &str) -> OriginState {
        match self.origins.get(origin) {
            Some(state) => *state,
            None => OriginState { epoch: 0, in_maintenance: false },
        }
    }

    /// One op's market half, after its ledger half's effect on the origin's state.
    pub fn apply_op(&mut self, cut: u64, stamp: Stamp, op: &Op) {
        if let Op::Apply { event: Event::Maintenance { origin, active }, .. } = op {
            let state = self
                .origins
                .entry(origin.clone())
                .or_insert(OriginState { epoch: 0, in_maintenance: false });
            state.in_maintenance = *active;
            if *active {
                if let Some(next) = state.epoch.checked_add(1) {
                    state.epoch = next;
                }
            }
        }
        let origins = &self.origins;
        self.market.apply_op(cut, stamp, op, |origin| match origins.get(origin) {
            Some(state) => *state,
            None => OriginState { epoch: 0, in_maintenance: false },
        });
    }
}

/// A whole public frame decoded ahead of the fold, with each full snapshot's ladders already
/// built. Which socket, epoch and lifecycle a book belongs to is decided when it is
/// published, at the frame's cut.
pub struct PreparedBooks {
    events: Vec<Event>,
    /// One pair per full snapshot, in order.
    ladders: VecDeque<(Ladder, Ladder)>,
}

impl PreparedBooks {
    pub fn new(events: Vec<Event>) -> Self {
        let ladders = events
            .iter()
            .filter_map(|event| {
                if let Event::BookSnapshot { bids, asks, extent: BookExtent::Full, .. } = event {
                    Some((Ladder::from_wire(bids, true), Ladder::from_wire(asks, false)))
                } else {
                    None
                }
            })
            .collect();
        Self { events, ladders }
    }

    /// Publish one indivisible, unsequenced public receipt at its cut, and hand back its events.
    pub fn publish(mut self, folded: &mut Folded, cut: u64, stamp: Stamp) -> Vec<Event> {
        for event in &self.events {
            if let Event::BookSnapshot { origin, stream_id, listing, extent: BookExtent::Full, bids, asks, sequence } = event {
                let prepared = self.ladders.pop_front().expect("one pair of ladders per full snapshot");
                folded.view.advance(cut, stamp);
                let at = folded.view.origin_state(origin);
                folded.market.snapshot(
                    origin, *stream_id, listing, BookExtent::Full, bids, asks, *sequence, at, false, None, cut, stamp,
                    Some(prepared),
                );
            } else {
                folded.apply(cut, stamp, event);
            }
        }
        if self.events.is_empty() {
            folded.view.advance(cut, stamp);
        }
        self.events
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::Scoped;

    fn stamp(ns: u64) -> Stamp {
        Stamp { wall_ns: ns, monotonic_ns: ns }
    }

    fn mkt(code: &str) -> Agreement {
        Agreement::of(Scoped::of(b"kalshi market", code.as_bytes()))
    }

    fn lvl(price: u64, qty: u64) -> BookLevel {
        BookLevel { price: Q::from_u64(price), qty: Q::from_u64(qty) }
    }

    fn all(ladder: &Ladder) -> Vec<BookLevel> {
        ladder.iter().collect()
    }

    fn ratio(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).expect("nonzero"))
    }

    #[test]
    fn a_figure_is_a_whole_number_of_a_ladders_units_exactly_or_not_at_all() {
        assert_eq!(at_scale(&ratio(1, 5), 9), Some(200_000_000));
        assert_eq!(at_scale(&ratio(1, 5), 1), Some(2));
        assert_eq!(at_scale(&ratio(1, 5), 0), None);
        assert_eq!(at_scale(&Q::from_u64(3).neg(), 2), Some(-300));
        assert_eq!(at_scale(&ratio(1, 3), 18), None);
        assert_eq!(at_scale(&Q::from_u64(u64::MAX), 0), None);
        assert_eq!(scale_for(&ratio(1, 10_000_000_000), 0), Some(10));
        assert_eq!(scale_for(&Q::from_u64(13_597_965_900), 0), Some(0));
        assert_eq!(scale_for(&ratio(1, 4), 5), Some(5));
        assert_eq!(scale_for(&ratio(1, 3), 0), None);
        for (figure, scale) in [(ratio(1, 5), 3), (ratio(123_456_789, 1_000), 9), (Q::from_u64(7).neg(), 0), (Q::zero(), 18)] {
            assert!(q_at(at_scale(&figure, scale).expect("whole"), scale) == figure);
        }
    }

    /// The reference a ladder is held to: the stated levels kept as rationals, in side order.
    fn reference(levels: &mut Vec<BookLevel>, u: &LevelUpdate, descending: bool) -> bool {
        update_stated(levels, u, descending)
    }

    /// Two decimal ladders compare as whole numbers widened to the finer unit, and agree with
    /// the exact comparison; a stated ladder compares exactly with a decimal one; and an update
    /// clears the exact levels a whole-side reader built, so no reader sees the side before it.
    #[test]
    fn a_ladder_converts_once_per_change_and_compares_whole_numbers_at_the_finer_unit() {
        for descending in [true, false] {
            let fine = Ladder::from_units(&[(150, 2_000), (140, 1)], (2, 3), descending)
                .or_else(|| Ladder::from_units(&[(140, 2_000), (150, 1)], (2, 3), descending))
                .unwrap();
            let coarse = Ladder::from_units(&fine.units().unwrap().2.map(|(p, q)| (p / 10, q)).collect::<Vec<_>>(), (1, 3), descending)
                .unwrap();
            let moved = Ladder::from_units(&fine.units().unwrap().2.map(|(p, q)| (p + 1, q)).collect::<Vec<_>>(), (2, 3), descending)
                .unwrap();
            assert!(fine == coarse && fine.iter().eq(coarse.iter()), "one figure at two scales");
            assert!(fine != moved && !fine.iter().eq(moved.iter()), "a different price compared equal");
            let stated = Ladder::from_wire(&fine.iter().collect::<Vec<_>>(), descending);
            let stated = Ladder { levels: Levels::Stated(stated.iter().collect()), exact: OnceLock::new() };
            assert!(stated == fine && fine == stated && stated != moved);
            // A whole-side read, then an update: every later read states the update.
            let mut ladder = fine.clone();
            let before: Vec<_> = ladder.iter().collect();
            assert!(ladder.exact.get().is_some());
            let best = before[0].clone();
            let update = LevelUpdate { side: Side::Buy, price: best.price.clone(), qty: Q::from_u64(7), op: LevelOp::SetLevel };
            assert!(ladder.update(&update, descending));
            assert!(ladder.exact.get().is_none(), "an update kept the converted levels");
            let after: Vec<_> = ladder.iter().collect();
            assert!(after[0] == BookLevel { price: best.price, qty: Q::from_u64(7) } && after[1] == before[1]);
            assert!(ladder.get(0) == Some(after[0].clone()) && ladder != fine);
        }
    }

    #[test]
    fn a_ladder_holds_every_figure_exactly_whatever_form_it_takes() {
        let set = |price: Q, qty: Q| LevelUpdate { side: Side::Buy, price, qty, op: LevelOp::SetLevel };
        let add = |price: Q, qty: Q| LevelUpdate { side: Side::Buy, price, qty, op: LevelOp::AddDelta };
        // Figures the fixed nano-unit could not hold, each first as a snapshot, then as updates on
        // a plain book: ten decimals, a size past 64 bits of nano-units, past 64 bits outright,
        // nineteen decimals, and a rational that is no decimal.
        let fine = ratio(19, 10_000_000_000);
        let large = Q::from_u64(13_597_965_900);
        let huge = Q::from_u64(u64::MAX).mul(&Q::from_u64(1_000));
        let finer = ratio(1, 10_000_000_000_000_000_000);
        let third = ratio(1, 3);
        for descending in [true, false] {
            for odd in [&fine, &large, &huge, &finer, &third] {
                let wire = vec![
                    BookLevel { price: ratio(1, 2), qty: Q::from_u64(5) },
                    BookLevel { price: odd.clone(), qty: odd.clone() },
                    BookLevel { price: ratio(1, 4), qty: Q::zero() },
                    BookLevel { price: ratio(1, 2), qty: Q::from_u64(7) },
                ];
                let ladder = Ladder::from_wire(&wire, descending);
                let mut stated = vec![BookLevel { price: ratio(1, 2), qty: Q::from_u64(7) }, BookLevel { price: odd.clone(), qty: odd.clone() }];
                stated.sort_by(|a, b| in_order(&a.price, &b.price, descending));
                assert!(all(&ladder) == stated);

                let mut ladder = Ladder::from_wire(&[lvl(42, 2), lvl(41, 3)], descending);
                let mut levels = vec![lvl(42, 2), lvl(41, 3)];
                levels.sort_by(|a, b| in_order(&a.price, &b.price, descending));
                assert!(matches!(ladder.levels, Levels::Scaled { .. }));
                for u in [
                    set(odd.clone(), Q::from_u64(9)),
                    add(Q::from_u64(42), odd.clone()),
                    add(odd.clone(), ratio(1, 8)),
                    set(Q::from_u64(41), Q::zero()),
                    add(Q::from_u64(42), Q::from_u64(2).neg()),
                    set(ratio(7, 100), odd.clone()),
                ] {
                    assert!(ladder.update(&u, descending) == reference(&mut levels, &u, descending));
                    assert!(all(&ladder) == levels);
                    assert!(ladder.first() == levels.first().cloned() && ladder.len() == levels.len());
                }
                // A level taken below nothing is the bad batch in either form.
                let below = add(Q::from_u64(42), huge.mul(&Q::from_u64(1_000_000)).neg());
                assert!(!ladder.update(&below, descending) && !reference(&mut levels, &below, descending));
            }
        }
        // Decimals of any fineness stay integers; only what no decimal holds is kept as stated.
        let decimal = Ladder::from_wire(&[BookLevel { price: fine.clone(), qty: large.clone() }], true);
        assert!(matches!(decimal.levels, Levels::Scaled { price_scale: 10, qty_scale: 0, .. }));
        assert!(matches!(Ladder::from_wire(&[BookLevel { price: third.clone(), qty: Q::one() }], true).levels, Levels::Stated(_)));
        // The two forms of one book are equal.
        let mut widened = Ladder::from_wire(&[lvl(42, 2)], true);
        assert!(widened.update(&set(third.clone(), Q::one()), true) && widened.update(&set(third, Q::zero()), true));
        assert!(matches!(widened.levels, Levels::Stated(_)) && widened == Ladder::from_wire(&[lvl(42, 2)], true));
    }

    #[test]
    fn a_book_answers_its_last_change_before_a_cut_exactly_or_not_at_all() {
        let mut f = Folded::default();
        let m = mkt("W");
        let add = |cut: u64, f: &mut Folded| {
            f.apply(
                cut,
                stamp(cut),
                &Event::BookUpdates {
                    origin: "feed".into(),
                    stream_id: 1,
                    listing: m.clone(),
                    updates: vec![LevelUpdate { side: Side::Buy, price: Q::from_u64(42), qty: Q::one(), op: LevelOp::AddDelta }],
                    sequence: Some(cut),
                },
            );
        };
        f.apply(10, stamp(10), &Event::BookSnapshot {
            origin: "feed".into(),
            stream_id: 1,
            listing: m.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel { price: Q::from_u64(42), qty: Q::one() }],
            asks: vec![],
            sequence: Some(1),
        });
        add(20, &mut f);
        add(30, &mut f);
        let book = f.market.book("feed", &m).expect("book");
        assert_eq!(book.base, 10);
        // Before the snapshot there is no book to ask about; from it on, the last change stands.
        assert_eq!(book.change_before(10), None);
        assert_eq!(book.change_before(11), Some(10));
        assert_eq!(book.change_before(20), Some(10));
        assert_eq!(book.change_before(21), Some(20));
        assert_eq!(book.change_before(1_000), Some(30));
        // Past the window the oldest change cuts go; a cut they would answer is refused.
        let far = 30 + CHANGE_WINDOW + 5;
        add(far, &mut f);
        let book = f.market.book("feed", &m).expect("book");
        assert_eq!(book.change_before(far + 1), Some(far));
        assert_eq!(book.change_before(far), Some(30));
        assert_eq!(book.change_before(31), Some(30));
        assert_eq!(book.change_before(30), None);
        assert_eq!(book.change_before(25), None);
    }

    #[test]
    fn one_frozen_clock_tracks_ties_promotions_rest_and_retirements() {
        let mut f = Folded::default();
        let mut clocks = MarketClockIndex::default();
        let key = |code| ("feed".to_owned(), scoped_key(mkt(code).id()));
        let publish = |f: &mut Folded, ns, code, stream_id, extent| {
            f.apply(ns, stamp(ns), &Event::BookSnapshot {
                origin: "feed".into(), stream_id, listing: mkt(code), extent,
                bids: vec![lvl(42, 5)], asks: vec![], sequence: Some(ns),
            });
        };
        let mut freeze = |f: &mut Folded| {
            let changed = f.market.take_changed_slots();
            let cut = f.cut_u64();
            let snapshot = clocks.freeze(&mut f.market, cut, &changed);
            let rebuilt = MarketClocks::at(&f.market, cut);
            for code in ["A", "B", "C", "rest"] {
                assert_eq!(snapshot.observed(&key(code)), rebuilt.observed(&key(code)));
            }
            snapshot
        };
        publish(&mut f, 1, "rest", 0, BookExtent::Full);
        publish(&mut f, 2, "A", 7, BookExtent::Full);
        publish(&mut f, 3, "B", 9, BookExtent::Full);
        publish(&mut f, 4, "B", 7, BookExtent::Full);
        publish(&mut f, 4, "C", 7, BookExtent::Top);
        publish(&mut f, 5, "A", 8, BookExtent::Top);
        let pricing = freeze(&mut f);
        assert_eq!(pricing.observed(&key("rest")), Some(1));
        assert_eq!(pricing.publication(&key("A"), 7, 2, 0, 3), Some(4));
        assert_eq!(pricing.publication(&key("A"), 8, 5, 0, 6), None);
        assert_eq!(pricing.publication(&key("A"), 7, 1, 0, 3), None);
        assert_eq!(pricing.publication(&key("A"), 7, 2, 1, 3), None);
        assert_eq!(pricing.publication(&key("A"), 7, 2, 0, 4), None);
        f.market.retire_subscription("feed", 7, &mkt("B"), BookExtent::Full, 0);
        let promoted = freeze(&mut f);
        assert_eq!(pricing.cut, promoted.cut);
        assert!(pricing.revision < promoted.revision);
        assert_eq!(promoted.observed(&key("B")), Some(3));
        assert_eq!(promoted.observed(&key("A")), Some(4));
        f.market.retire_subscription("feed", 7, &mkt("C"), BookExtent::Top, 0);
        let quiet = freeze(&mut f);
        assert_eq!(quiet.observed(&key("A")), Some(2));
        f.market.retire_stream_books("feed", 7, 0);
        let top = freeze(&mut f);
        assert_eq!(top.observed(&key("A")), Some(5));
        assert_eq!(top.publication(&key("A"), 7, 2, 0, 3), None);
        f.market.retire_all();
        assert_eq!(freeze(&mut f).observed(&key("A")), None);
        assert_eq!(pricing.observed(&key("A")), Some(4));
    }

    /// A quiet book borrows its connection's newer publication only where the venue numbers
    /// the deliveries: on a sequenced stream a neighbour's frame proves the quiet book's
    /// deliveries arrived; on an unsequenced one it proves nothing about it. Either way the
    /// book's continuity is its connection and epoch.
    #[test]
    fn only_a_sequenced_book_borrows_its_connections_newer_publication() {
        let mut f = Folded::default();
        let key = |code| ("feed".to_owned(), scoped_key(mkt(code).id()));
        let publish = |f: &mut Folded, ns, code, stream_id, sequence| {
            f.apply(ns, stamp(ns), &Event::BookSnapshot {
                origin: "feed".into(), stream_id, listing: mkt(code), extent: BookExtent::Full,
                bids: vec![lvl(42, 5)], asks: vec![], sequence,
            });
        };
        publish(&mut f, 1, "quiet sequenced", 7, Some(1));
        publish(&mut f, 2, "quiet unsequenced", 9, None);
        publish(&mut f, 30, "busy sequenced", 7, Some(30));
        publish(&mut f, 40, "busy unsequenced", 9, None);
        let clocks = MarketClocks::at(&f.market, f.cut_u64());
        assert_eq!(clocks.observed(&key("quiet sequenced")), Some(30));
        assert_eq!(clocks.observed(&key("busy sequenced")), Some(30));
        assert_eq!(clocks.observed(&key("quiet unsequenced")), Some(2), "a neighbour proves nothing unsequenced");
        assert_eq!(clocks.observed(&key("busy unsequenced")), Some(40));
        assert_eq!(clocks.continuity(&key("quiet sequenced")), Some((7, 0)));
        assert_eq!(clocks.continuity(&key("quiet unsequenced")), Some((9, 0)));
        assert_eq!(clocks.shared_clock(&key("quiet sequenced")), Some((7, 0)));
        assert_eq!(clocks.shared_clock(&key("quiet unsequenced")), None);
    }

    #[test]
    fn ambiguous_publisher_cannot_refresh_a_guard_across_snapshots() {
        use exact::name::{Asset, Party, Quantity};
        use exact::num::PosQ;
        use exact::unit::{Denominator, Dimension, UnitSpec};
        let party = Party::of(Scoped::of(b"venue", b"publisher"));
        let quantity = Quantity::of(Scoped::of(b"reference", b"spot"));
        let key = (scoped_key(party.id()), scoped_key(quantity.id()));
        let mut clocks = MarketClockIndex::default();
        let mut f = Folded::default();
        let mut publish = |ns, label: &str| {
            f.apply(ns, stamp(ns), &Event::StreamTick {
                party: party.clone(), quantity: quantity.clone(), stream_label: label.into(),
                value: Q::one(), valid_at: None,
                unit: UnitSpec::of(Dimension::Asset { asset: Asset::of(Scoped::of(b"iso", b"USD")) },
                    Denominator::One, PosQ::one()),
            });
            let cut = f.cut_u64();
            clocks.freeze(&mut f.market, cut, &BTreeSet::new())
        };
        let one = publish(1, "a");
        let updated = publish(2, "a");
        let ambiguous = publish(3, "b");
        assert_eq!(one.stream(&key), Some(1));
        assert_eq!(updated.stream(&key), Some(2));
        assert_eq!(updated.measurement(&key, 3), Some(2));
        assert_eq!(updated.measurement(&key, 2), None);
        assert_eq!(ambiguous.stream(&key), None);
        for snapshot in [&one, &updated, &ambiguous] {
            assert_eq!(snapshot.changed_series(), &BTreeSet::from([key.clone()]));
        }
        let cut = f.cut_u64();
        assert!(clocks.freeze(&mut f.market, cut, &BTreeSet::new()).changed_series().is_empty());
        assert_eq!(MarketClocks::at(&f.market, cut).changed_series(), &BTreeSet::from([key]));
    }

    #[test]
    fn a_published_socket_moves_once_and_a_bad_batch_promotes_the_freshest_alternate() {
        let mut f = Folded::default();
        let m = mkt("X");
        let level = |q| BookLevel { price: Q::from_u64(42), qty: Q::from_u64(q) };
        let snap = |stream_id, q| Event::BookSnapshot {
            origin: "feed".into(),
            stream_id,
            listing: m.clone(),
            extent: BookExtent::Full,
            bids: vec![level(9), level(q), level(0)],
            asks: vec![],
            sequence: Some(10),
        };
        let add = |qty| LevelUpdate { side: Side::Buy, price: Q::from_u64(42), qty, op: LevelOp::AddDelta };
        let change = |stream_id, seq, updates| Event::BookUpdates {
            origin: "feed".into(),
            stream_id,
            listing: m.clone(),
            updates,
            sequence: Some(seq),
        };
        f.apply(1, stamp(1), &snap(0, 1));
        f.apply(2, stamp(2), &snap(u64::MAX, 3));
        f.apply(3, stamp(3), &change(0, 11, vec![add(Q::one())]));
        // A duplicate sequence from the alternate cannot promote it.
        f.apply(4, stamp(4), &change(u64::MAX, 10, vec![add(Q::one())]));
        let active = f.market.book("feed", &m).expect("published");
        assert!(active.stream_id == 0 && all(&active.bids) == [lvl(42, 2)]);
        assert_eq!(f.market.cell_of("feed", &m).expect("cell").alternates().len(), 1);
        for (seq, cut) in [(12, 3), (13, 1), (14, 5), (15, 5)] {
            f.apply(cut, stamp(seq), &change(0, seq, vec![add(Q::one())]));
        }
        let active = f.market.book("feed", &m).expect("published");
        assert!(all(&active.bids) == [lvl(42, 6)] && active.cut == 5);
        // The first change applies; the second would go negative, so the whole socket goes.
        f.apply(6, stamp(16), &change(0, 16, vec![add(Q::one()), add(Q::from_u64(8).neg())]));
        let restored = f.market.book("feed", &m).expect("alternate promoted");
        assert!(restored.stream_id == u64::MAX && restored.cut == 2 && all(&restored.bids) == [lvl(42, 3)]);
        assert_eq!(f.market.retire_stream_books("feed", 0, 0), 0);
        f.apply(7, stamp(17), &snap(0, 2));
        let slot = f.market.slot("feed", &m).unwrap();
        assert_eq!(f.market.take_changed_slots(), BTreeSet::from([slot]));
        let mut shadow = f.market.clone();
        assert_eq!(shadow.retire_stream_books("feed", u64::MAX, 0), 1);
        assert!(shadow.take_changed_slots().is_empty());
        assert_eq!(shadow.book("feed", &m).unwrap().stream_id, 0);
        assert_eq!(f.market.retire_stream_books("feed", 0, 0), 1);
        assert_eq!(f.market.take_changed_slots(), BTreeSet::from([slot]));
        assert!(all(&f.market.book("feed", &m).expect("alternate").bids) == [lvl(42, 3)]);
        assert_eq!(f.market.retire_stream_books("feed", u64::MAX, 0), 1);
        assert!(f.market.book("feed", &m).is_none());
        assert!(f.market.cell_of("feed", &m).expect("cell").alternates().is_empty());
    }

    #[test]
    fn full_books_and_tops_are_orthogonal_and_a_batch_is_atomic() {
        let mut f = Folded::default();
        let m = mkt("BTC-USD");
        let bl = |p, q| BookLevel { price: Q::from_u64(p), qty: Q::from_u64(q) };
        let set = |p, q| LevelUpdate { side: Side::Buy, price: Q::from_u64(p), qty: Q::from_u64(q), op: LevelOp::SetLevel };
        let snapshot = |stream_id, extent, bids, asks, sequence| Event::BookSnapshot {
            origin: "coinbase".to_owned(),
            stream_id,
            listing: m.clone(),
            extent,
            bids,
            asks,
            sequence: Some(sequence),
        };
        f.apply(0, stamp(1), &snapshot(1, BookExtent::Full, vec![bl(99, 5), bl(100, 2)], vec![bl(101, 3)], 10));
        assert!(f.market.book("coinbase", &m).expect("full").bids.first() == Some(lvl(100, 2)));
        // A ticker's top of book leaves the full book as it was.
        f.apply(1, stamp(2), &snapshot(2, BookExtent::Top, vec![bl(100, 1)], vec![], 11));
        assert_eq!(f.market.book("coinbase", &m).expect("full intact").bids.len(), 2);
        assert_eq!(f.market.top("coinbase", &m).expect("top").bids.len(), 1);
        // One batch of absolute levels: 100 goes, 98 is set.
        f.apply(
            2,
            stamp(3),
            &Event::BookUpdates {
                origin: "coinbase".to_owned(),
                stream_id: 1,
                listing: m.clone(),
                updates: vec![set(100, 0), set(98, 4)],
                sequence: Some(12),
            },
        );
        let b = f.market.book("coinbase", &m).expect("updated");
        assert!(all(&b.bids) == [lvl(99, 5), lvl(98, 4)]);
        // Socket 2's full book stands apart from socket 1's underflow.
        f.apply(3, stamp(4), &snapshot(2, BookExtent::Full, vec![bl(97, 6)], vec![], 1));
        let underflow = |stream_id, price, sequence| Event::BookUpdates {
            origin: "coinbase".to_owned(),
            stream_id,
            listing: m.clone(),
            updates: vec![LevelUpdate { side: Side::Buy, price: Q::from_u64(price), qty: Q::from_u64(10).neg(), op: LevelOp::AddDelta }],
            sequence: Some(sequence),
        };
        f.apply(4, stamp(5), &underflow(1, 99, 13));
        let b2 = f.market.book("coinbase", &m).expect("socket 2 stands");
        assert!(b2.stream_id == 2 && all(&b2.bids) == [lvl(97, 6)]);
        f.apply(5, stamp(6), &underflow(2, 97, 2));
        assert!(f.market.book("coinbase", &m).is_none());
    }

    /// Every cell of `market` as it reads: origin, listing, its book, its alternates, its top.
    fn reading(market: &Market) -> Vec<String> {
        market
            .cells_by_listing()
            .into_iter()
            .map(|cell| {
                format!(
                    "{} {:?} book={:?} alternates={:?} top={:?}",
                    cell.origin,
                    String::from_utf8_lossy(cell.listing.id().code()),
                    cell.book,
                    cell.alternates(),
                    cell.top
                )
            })
            .collect()
    }

    #[test]
    fn a_lane_applies_the_market_halves_of_each_step_as_the_fold_would_have() {
        let m = mkt("KX");
        let n = mkt("KY");
        let level = |p: u64, q: u64| BookLevel { price: ratio(p, 100), qty: Q::from_u64(q) };
        let snap = |listing: &Agreement, stream_id, sequence, bid| Event::BookSnapshot {
            origin: "kalshi".to_owned(),
            stream_id,
            listing: listing.clone(),
            extent: BookExtent::Full,
            bids: vec![level(bid, 3)],
            asks: vec![level(bid + 2, 4)],
            sequence: Some(sequence),
        };
        let update = |listing: &Agreement, stream_id, sequence, price| Event::BookUpdates {
            origin: "kalshi".to_owned(),
            stream_id,
            listing: listing.clone(),
            updates: vec![LevelUpdate { side: Side::Buy, price: ratio(price, 100), qty: Q::from_u64(5), op: LevelOp::SetLevel }],
            sequence: Some(sequence),
        };
        let maintenance = |active| Event::Maintenance { origin: "kalshi".to_owned(), active };
        let apply = |event: Event| Op::Apply { event, sequenced: true, sending_wall_ns: None };
        // Books on two sockets, an alternate, maintenance on and off (the epoch moves), a socket's
        // retirement, a subscription's, a run's, and books stated again after each.
        let steps: Vec<Vec<Op>> = vec![
            vec![apply(snap(&m, 1, 1, 40)), apply(snap(&n, 1, 1, 60))],
            vec![apply(update(&m, 1, 2, 41)), apply(snap(&m, 2, 7, 42))],
            vec![apply(maintenance(true))],
            vec![apply(snap(&m, 1, 3, 43))],
            vec![apply(maintenance(false)), apply(snap(&m, 1, 4, 44)), apply(update(&m, 1, 5, 45))],
            vec![Op::RetireStreamBooks { origin: "kalshi".to_owned(), stream_id: 1 }],
            vec![apply(snap(&n, 3, 9, 61)), Op::RetireSubscription { origin: "kalshi".to_owned(), stream_id: 3, listing: n.clone(), extent: BookExtent::Full }],
            vec![apply(snap(&m, 4, 1, 46)), Op::RetireSessionBooks, apply(snap(&n, 5, 1, 62))],
        ];
        let mut inline = Folded::default();
        let mut apart = Folded { view: View::default(), market: Market::apart() };
        let mut lane = Lane::of(Market::default(), &apart.view);
        for (cut, ops) in (1u64..).zip(&steps) {
            let transition = Transition { cut, stamp: stamp(cut), ops: ops.clone() };
            inline.apply_transition(&transition);
            apart.apply_transition(&transition);
            lane.apply_transition(&transition);
            assert!(reading(&lane.market) == reading(&inline.market), "after step {cut}");
            assert!(apart.market.cells().is_empty(), "an apart market takes no op");
            assert!(apart.view.cut_u64() == inline.view.cut_u64() && apart.view.origin_states().len() == inline.view.origin_states().len());
        }
        assert!(!reading(&inline.market).is_empty());
    }

    #[test]
    fn maintenance_blocks_books_while_active_and_resumes_when_cleared() {
        let mut f = Folded::default();
        let m = mkt("KX");
        let snap = |sequence| Event::BookSnapshot {
            origin: "kalshi".to_owned(),
            stream_id: 1,
            listing: m.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel { price: ratio(50, 100), qty: Q::one() }],
            asks: vec![],
            sequence: Some(sequence),
        };
        f.apply(0, stamp(1), &Event::Maintenance { origin: "kalshi".to_owned(), active: true });
        f.apply(1, stamp(2), &snap(1));
        assert!(f.market.book("kalshi", &m).is_none());
        f.apply(2, stamp(3), &Event::Maintenance { origin: "kalshi".to_owned(), active: false });
        f.apply(3, stamp(4), &snap(2));
        assert!(f.market.book("kalshi", &m).is_some());
        // Maintenance again retires the book it stated.
        f.apply(4, stamp(5), &Event::Maintenance { origin: "kalshi".to_owned(), active: true });
        assert!(f.market.book("kalshi", &m).is_none());
    }

    #[test]
    fn a_book_with_a_figure_no_decimal_holds_stands_and_updates_like_any_other() {
        let mut f = Folded::default();
        let m = mkt("THIRDS");
        let third = ratio(1, 3);
        f.apply(1, stamp(1), &Event::BookSnapshot {
            origin: "venue".to_owned(),
            stream_id: 1,
            listing: m.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel { price: third.clone(), qty: Q::one() }],
            asks: vec![],
            sequence: Some(1),
        });
        let book = f.market.book("venue", &m).expect("the book stands");
        assert!(book.bids.first() == Some(BookLevel { price: third.clone(), qty: Q::one() }) && book.cut == 1);
        // A decimal book takes an update naming such a figure, and one finer than its units.
        f.apply(2, stamp(2), &Event::BookSnapshot {
            origin: "venue".to_owned(),
            stream_id: 1,
            listing: m.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel { price: ratio(1, 2), qty: Q::one() }],
            asks: vec![],
            sequence: Some(2),
        });
        f.apply(3, stamp(3), &Event::BookUpdates {
            origin: "venue".to_owned(),
            stream_id: 1,
            listing: m.clone(),
            updates: vec![
                LevelUpdate { side: Side::Buy, price: third.clone(), qty: Q::one(), op: LevelOp::SetLevel },
                LevelUpdate { side: Side::Buy, price: ratio(1, 10_000_000_000), qty: Q::from_u64(u64::MAX), op: LevelOp::SetLevel },
            ],
            sequence: Some(3),
        });
        let book = f.market.book("venue", &m).expect("the book stands");
        assert!(
            all(&book.bids)
                == [
                    BookLevel { price: ratio(1, 2), qty: Q::one() },
                    BookLevel { price: third, qty: Q::one() },
                    BookLevel { price: ratio(1, 10_000_000_000), qty: Q::from_u64(u64::MAX) },
                ]
                && book.cut == 3
                && book.change_before(4) == Some(3)
        );
        // A top of book takes the same figures.
        f.apply(4, stamp(4), &Event::BookSnapshot {
            origin: "venue".to_owned(),
            stream_id: 2,
            listing: m.clone(),
            extent: BookExtent::Top,
            bids: vec![BookLevel { price: ratio(1, 7), qty: Q::from_u64(u64::MAX) }],
            asks: vec![],
            sequence: None,
        });
        let top = f.market.top("venue", &m).expect("the top stands");
        assert!(top.bids.first() == Some(BookLevel { price: ratio(1, 7), qty: Q::from_u64(u64::MAX) }));
    }

    #[test]
    fn listing_scoped_ticks_evict_on_retirement_while_quiet_live_iv_and_publisher_fixings_stay() {
        use crate::encoding::{decode_all, Encoded};
        use exact::name::{Asset, Party, Quantity};
        use exact::unit::{Denominator, Dimension, UnitSpec};
        let unit = UnitSpec::of(
            Dimension::Asset { asset: Asset::of(Scoped::of(b"iso", b"USD")) },
            Denominator::One,
            exact::num::PosQ::one(),
        );
        let pub_party = Party::of(Scoped::of(b"publisher", b"spdji"));
        let pub_qty = Quantity::of(Scoped::of(b"index", b"SPX"));
        let opt_party = Party::of(Scoped::of(b"party", b"deribit"));
        let iv_qty = Quantity::of(Scoped::of(b"measure", b"options mark iv"));
        let margin_party = Party::of(Scoped::of(b"venue", b"kalshi-margin"));
        let live_opt = Agreement::of(Scoped::of(b"deribit instrument", b"BTC-LIVE-C"));
        let retired_opt = Agreement::of(Scoped::of(b"deribit instrument", b"BTC-OLD-C"));
        let retired_margin = Agreement::of(Scoped::of(b"kalshi-margin", b"KXPERP-OLD"));
        let margin_qty = Quantity::of(Scoped::of(b"kalshi-margin funding", b"KXPERP-OLD:funding_rate"));

        let snap = |origin: &str, listing: &Agreement| Event::BookSnapshot {
            origin: origin.to_owned(),
            stream_id: 1,
            listing: listing.clone(),
            extent: BookExtent::Full,
            bids: vec![lvl(50, 1)],
            asks: vec![],
            sequence: Some(1),
        };
        let tick = |party: &Party, quantity: &Quantity, label: &str, v: u64| Event::StreamTick {
            party: party.clone(),
            quantity: quantity.clone(),
            stream_label: label.to_owned(),
            value: Q::from_u64(v),
            unit: unit.clone(),
            valid_at: None,
        };
        let t0: u64 = 1_797_200_000_000_000_000;
        let t_hours_later: u64 = t0 + 86_400_000_000_000;
        let mut f = Folded::default();
        let mut clocks = MarketClockIndex::default();
        f.apply(1, stamp(t0), &snap("deribit", &live_opt));
        f.apply(2, stamp(t0), &snap("deribit", &retired_opt));
        f.apply(3, stamp(t0), &snap("kalshi-margin", &retired_margin));
        f.apply(4, stamp(t0), &tick(&pub_party, &pub_qty, "SPX", 6000));
        f.apply(5, stamp(t0), &tick(&opt_party, &iv_qty, "BTC-LIVE-C", 55));
        f.apply(6, stamp(t0), &tick(&opt_party, &iv_qty, "BTC-OLD-C", 60));
        f.apply(7, stamp(t0), &tick(&margin_party, &margin_qty, "funding_rate", 1));
        let cut1 = f.cut_u64();
        let _ = clocks.freeze(&mut f.market, cut1, &BTreeSet::new());
        assert_eq!(f.market.stream_ticks().len(), 4);

        // Encode/decode checkpoint and retire retired_opt + retired_margin a full day later.
        let mut bytes = Vec::new();
        f.market.encode(&mut bytes);
        let mut restored = decode_all::<Market>(&bytes).unwrap();
        let end_opt = Event::SettlementFinalized { listing: retired_opt.clone() };
        let end_margin = Event::SettlementFinalized { listing: retired_margin.clone() };
        let flush = Event::TradePrint {
            origin: "deribit".to_owned(),
            listing: live_opt.clone(),
            price: Q::one(),
            qty: Q::one(),
            side: None,
            trade_id: String::new(),
            event_ts: None,
            sending_ts: None,
        };
        for (cut, ev) in [(8, &end_opt), (9, &end_margin), (10, &flush)] {
            f.apply(cut, stamp(t_hours_later), ev);
            restored.apply_delivery(cut, stamp(t_hours_later), ev, false, None, |_| OriginState {
                epoch: 0,
                in_maintenance: false,
            });
        }
        // Retired listings' ticks evicted cleanly; quiet live option IV & publisher fixing stay 24h later!
        assert_eq!(f.market.stream_ticks().len(), 2);
        assert_eq!(restored.stream_ticks().len(), 2);
        assert_eq!(f.market.stream_ticks_of(&pub_qty).len(), 1, "publisher fixing must stay");
        assert_eq!(f.market.stream_ticks_of(&iv_qty).len(), 1, "quiet live option IV must NEVER expire by TTL");
        assert!(f.market.stream_ticks_of(&margin_qty).is_empty(), "retired margin funding tick must evict");

        // Late tick arriving for an already-retired listing must not resurrect it in Market::ticks.
        f.apply(11, stamp(t_hours_later + 1), &tick(&margin_party, &margin_qty, "funding_rate", 2));
        assert!(f.market.stream_ticks_of(&margin_qty).is_empty());

        let cut2 = f.cut_u64();
        let snap = clocks.freeze(&mut f.market, cut2, &BTreeSet::new());
        assert_eq!(snap.stream(&(scoped_key(margin_party.id()), scoped_key(margin_qty.id()))), None);
        assert!(snap.stream(&(scoped_key(pub_party.id()), scoped_key(pub_qty.id()))).is_some());
    }
}

// ---- The market's byte form ([`crate::encoding`]): a checkpoint is the whole fold, the market
// beside the ledger view, so a fold resumed from one holds the books, ticks, prints and cells the
// fold that wrote it held.

crate::encoding::record!(Units { price, qty });
crate::encoding::choice!(Levels {
    0 => Scaled { price_scale, qty_scale, levels },
    1 => Stated(f0),
});
crate::encoding::record!(Ladder { levels; derived exact });
crate::encoding::record!(SocketBook { stream_id, base, changes, dropped, bids, asks, last_sequence, sequence_run, sending_wall_ns, epoch, updated_at, cut });
crate::encoding::record!(Top { stream_id, bids, asks, sequence, epoch, updated_at, cut });
crate::encoding::record!(Cell { origin, listing, book, alternates, top });
crate::encoding::record!(Folded { view, market });

/// A market is its cells and what sits beside them. Its two indexes, each cell's slot by
/// (origin, listing) and each origin's slots, are found from the cells, which are only ever
/// appended (a cell's slot is its place), so they are rebuilt and never written.
impl crate::encoding::Encoded for Market {
    fn encode(&self, out: &mut Vec<u8>) {
        let Market { changed: _, slots: _, by_origin: _, cells, sockets, top_sockets, ticks, live_code_counts: _, retired_codes: _, ticks_by_listing: _, trade_prints, ending, apart: _ } = self;
        cells.encode(out);
        sockets.encode(out);
        top_sockets.encode(out);
        ticks.encode(out);
        trade_prints.encode(out);
        ending.encode(out);
    }
    fn decode(input: &mut crate::encoding::Input<'_>) -> Result<Self, crate::encoding::Malformed> {
        let cells: Vec<Cell> = crate::encoding::Encoded::decode(input)?;
        let mut slots = Slots::new();
        let mut by_origin: HashMap<String, Vec<usize>> = HashMap::new();
        for (slot, cell) in cells.iter().enumerate() {
            let id = cell.listing.id();
            let of_registry = slots.entry(cell.origin.clone()).or_default().entry(id.registry().to_vec()).or_default();
            if of_registry.insert(id.code().to_vec(), slot).is_some() {
                return crate::encoding::malformed("Market: two cells of one listing");
            }
            by_origin.entry(cell.origin.clone()).or_default().push(slot);
        }
        let sockets: BTreeSet<(String, u64, usize)> = crate::encoding::Encoded::decode(input)?;
        let top_sockets: BTreeSet<(String, u64, usize)> = crate::encoding::Encoded::decode(input)?;
        let ticks: BTreeMap<StreamTickKey, StreamTickState> = crate::encoding::Encoded::decode(input)?;
        let trade_prints: u64 = crate::encoding::Encoded::decode(input)?;
        let ending: Ending = crate::encoding::Encoded::decode(input)?;
        let mut live_code_counts: HashMap<Vec<u8>, usize> = HashMap::new();
        for cell in &cells {
            if !ending.retired.contains(&scoped_key(cell.listing.id())) {
                *live_code_counts.entry(cell.listing.id().code().to_vec()).or_default() += 1;
            }
        }
        let retired_codes: HashSet<Vec<u8>> = ending.retired.iter().map(|k| k.1.clone()).collect();
        let mut ticks_by_listing: HashMap<Vec<u8>, Vec<StreamTickKey>> = HashMap::new();
        for key in ticks.keys() {
            if let Some(code) = Self::tick_subject_code(key) {
                if live_code_counts.contains_key(code) {
                    ticks_by_listing.entry(code.to_vec()).or_default().push(key.clone());
                }
            }
        }
        Ok(Market {
            changed: ChangedSlots {
                series: BTreeSet::new(),
                marked: vec![true; cells.len()],
                pending: (0..cells.len()).collect(),
            },
            slots,
            by_origin,
            cells,
            sockets,
            top_sockets,
            ticks,
            live_code_counts,
            retired_codes,
            ticks_by_listing,
            trade_prints,
            ending,
            apart: false,
        })
    }
    fn form(form: &mut crate::encoding::Form) {
        use crate::encoding::field;
        // Every field is written or rebuilt: one added stops the build here.
        let _ = |market: Market| {
            let Market { changed: _, slots: _, by_origin: _, cells: _, sockets: _, top_sockets: _, ticks: _, live_code_counts: _, retired_codes: _, ticks_by_listing: _, trade_prints: _, ending: _, apart: _ } = market;
        };
        form.record(
            std::any::type_name::<Self>(),
            vec![
                ("cells", field(|m: Market| m.cells)),
                ("sockets", field(|m: Market| m.sockets)),
                ("top_sockets", field(|m: Market| m.top_sockets)),
                ("ticks", field(|m: Market| m.ticks)),
                ("trade_prints", field(|m: Market| m.trade_prints)),
                ("ending", field(|m: Market| m.ending)),
            ],
        );
    }
}
