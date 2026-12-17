//! Translate a cell publication into a predicate input. A latest-value poll is **not** a
//! transition feed. The caller supplies the trusted slot identity and matching sequencer
//! receipt; a missing publication withdraws the dependent region rather than skipping a tick.
use super::Change;
use exact::schema::Side;
use tape::shm::{
    cells::{
        CellRead, PreparedBook, SeriesValue, SweepError, NO_SEQUENCE, NO_STREAM, NO_VALID_TIME,
    },
    changes::Made,
};
use view::{Act, Decimal64, OrderRequest, Stamp};

mod bindings;
pub use bindings::{Bindings, Dependency, Executor, Input, Live, Source, Update};

#[derive(Clone, Copy)]
pub struct Publication {
    pub run: u64,
    pub slot: u32,
    pub stream_id: Option<u64>,
    pub generation: u64,
    pub version: [u8; 32],
    /// Exclusive publisher cut, as in DecisionRef. CellRead.receipt is the zero-based sequence.
    pub cut: u64,
    pub stamp: Stamp,
}

/// Compile displayed depth for the normalized side of a native order. This does not
/// promise a fill or allocate the liquidity: custody still checks remaining shared uses.
pub struct Depth {
    side: Side,
    limit: Decimal64,
    quantity: Decimal64,
}

fn units(value: i128, from: u8, to: u8) -> Option<i128> {
    let places = u32::from(from.abs_diff(to));
    // classified(wire_fact): cell integers are in base ten
    let factor = 10i128.checked_pow(places)?;
    if to >= from {
        value.checked_mul(factor)
    } else if value % factor == 0 {
        Some(value / factor)
    } else {
        None
    }
}

enum Coverage {
    Enough,
    OutsideLimit,
    NeedMore,
}

impl Depth {
    pub fn compile(request: &OrderRequest) -> Result<Self, &'static str> {
        let Act::Enter {
            intent,
            quantity,
            limit,
            ..
        } = &request.act
        else {
            return Err("cancel consumes no book depth");
        };
        if !quantity.is_positive() {
            return Err("nonpositive requested depth");
        }
        Ok(Self {
            side: intent.yes_side(),
            limit: Decimal64::of(limit).ok_or("order limit not representable on decimal cell")?,
            quantity: Decimal64::of(quantity)
                .ok_or("order quantity not representable on decimal cell")?,
        })
    }

    fn available(&self, book: &CellRead) -> Option<bool> {
        let (levels, scales) = match self.side {
            Side::Buy => (&book.asks, book.ask_scales),
            Side::Sell => (&book.bids, book.bid_scales),
        };
        self.covered(scales, levels.iter().copied())
            .map(|state| matches!(state, Coverage::Enough))
    }

    fn published(&self, top: &CellRead, depth: &PreparedBook, made: Made) -> Option<bool> {
        let (levels, scales) = match self.side {
            Side::Buy => (&top.asks, top.ask_scales),
            Side::Sell => (&top.bids, top.bid_scales),
        };
        if levels.is_empty() {
            return Some(false);
        }
        match self.covered(scales, levels.iter().copied())? {
            Coverage::Enough => return Some(true),
            Coverage::OutsideLimit => return Some(false),
            Coverage::NeedMore => {}
        }
        let result = depth.sweep(top.seq, made, |bids, asks| {
            let side = match self.side {
                Side::Buy => asks,
                Side::Sell => bids,
            };
            self.covered(side.scales, side)
                .map(|state| matches!(state, Coverage::Enough))
        });
        match result {
            Ok(covered) => covered,
            // The ordered update still advances the cursor but cannot
            // authorize a sweep against a different image.
            Err(SweepError::Replaced) => Some(false),
            Err(SweepError::Retired | SweepError::Moved) => None,
        }
    }

    /// An exhausted prefix with insufficient size needs the next level.
    /// Invalid quantities or unrepresentable scales invalidate the witness.
    fn covered(
        &self,
        (price_scale, qty_scale): (u8, u8),
        levels: impl Iterator<Item = (i64, i64)>,
    ) -> Option<Coverage> {
        let scale = price_scale.max(self.limit.scale);
        let limit = units(i128::from(self.limit.units), self.limit.scale, scale)?;
        let size_scale = qty_scale.max(self.quantity.scale);
        let need = units(
            i128::from(self.quantity.units),
            self.quantity.scale,
            size_scale,
        )?;
        let mut sum = 0i128;
        // The canonical cell orders both sides best first. No assumption about book depth.
        for (price, qty) in levels {
            if qty <= 0 {
                return None;
            }
            let price = units(i128::from(price), price_scale, scale)?;
            if match self.side {
                Side::Buy => price > limit,
                Side::Sell => price < limit,
            } {
                return Some(Coverage::OutsideLimit);
            }
            sum = sum.checked_add(units(i128::from(qty), qty_scale, size_scale)?)?;
            if sum >= need {
                return Some(Coverage::Enough);
            }
        }
        Some(Coverage::NeedMore)
    }
}

/// A slot subscription starts at a particular publication (the sequence of the snapshot
/// included in publication), never whichever value happened to be in shared memory later.
pub struct Cursor {
    key: u64,
    run: u64,
    slot: u32,
    next: Option<u64>,
}

impl Cursor {
    pub fn new(key: u64, run: u64, slot: u32, initial_sequence: u64) -> Self {
        Self {
            key,
            run,
            slot,
            next: Some(initial_sequence),
        }
    }

    fn project(
        &mut self,
        source: Publication,
        sequence: u64,
        receipt: u64,
        stamp: Stamp,
        value: Option<i128>,
    ) -> Change {
        let contiguous = self.run == source.run
            && self.slot == source.slot
            && self.next == Some(sequence)
            && sequence != 0
            && sequence.is_multiple_of(2)
            && receipt.checked_add(1) == Some(source.cut)
            && stamp == source.stamp;
        let value = value.filter(|_| contiguous);
        // classified(wire_fact): seqlock publication increments once before and once after writing
        self.next = value.and_then(|_| sequence.checked_add(2));
        Change {
            key: self.key,
            generation: source.generation,
            version: source.version,
            cut: source.cut,
            observed_ns: source.stamp.monotonic_ns,
            observed_wall_ns: source.stamp.wall_ns,
            value,
        }
    }

    /// Value one iff the real ladder displays the requested quantity at the limit or better.
    /// A halt, integer overflow, truncated book or obsolete epoch withdraws the policy.
    pub fn depth(
        &mut self,
        source: Publication,
        cell: &CellRead,
        epoch: u64,
        depth: &Depth,
    ) -> Change {
        self.book(source, cell, epoch, |book| depth.available(book))
    }

    fn book(
        &mut self,
        source: Publication,
        cell: &CellRead,
        epoch: u64,
        evaluate: impl FnOnce(&CellRead) -> Option<bool>,
    ) -> Change {
        let stream = (cell.flags & NO_STREAM == 0).then_some(cell.stream_id);
        let enough = if cell.flags & !(NO_SEQUENCE | NO_STREAM) == 0
            && cell.epoch == epoch
            && source.stream_id == stream
        {
            evaluate(cell).map(i128::from)
        } else {
            None
        };
        let stamp = Stamp {
            wall_ns: cell.wall_ns,
            monotonic_ns: cell.monotonic_ns,
        };
        self.project(source, cell.seq, cell.receipt, stamp, enough)
    }

    /// The declared valid-time interval includes clock uncertainty. A source which does
    /// not state valid time needs an explicit receipt-only policy (None), not time zero.
    pub fn series(
        &mut self,
        source: Publication,
        cell: &SeriesValue,
        scale: u8,
        valid: Option<std::ops::RangeInclusive<u64>>,
    ) -> Change {
        let timely = match valid {
            Some(range) => cell.flags & NO_VALID_TIME == 0 && range.contains(&cell.valid_ns),
            None => true,
        };
        let stream = (cell.flags & NO_STREAM == 0).then_some(cell.stream_id);
        let value = if timely
            && cell.flags & !(NO_VALID_TIME | NO_STREAM) == 0
            && source.stream_id == stream
        {
            units(i128::from(cell.value), cell.scale, scale)
        } else {
            None
        };
        let stamp = Stamp {
            wall_ns: cell.wall_ns,
            monotonic_ns: cell.monotonic_ns,
        };
        self.project(source, cell.seq, cell.receipt, stamp, value)
    }
}
