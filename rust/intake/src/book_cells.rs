//! A socket's book as its cell in shared memory states it, and a series' value and a print as
//! the market's cells and change feed state them: the one conversion of each, used by the thread
//! that reads the socket and by the controls that replay it.

mod socket;
pub use socket::{Replay, SocketCells};

use exact::instant::UtcInstant;
use exact::num::{Int, Mag, Sign, Q};
use tape::clock::Stamp;
use tape::shm::cells::{CellBook, SeriesValue, BINARY, NOT_INTEGER, NO_BOOK, NO_SEQUENCE, NO_VALID_TIME};
use tape::shm::changes::{Print, Side};
use view::StreamBook;

/// Exact inverse of the wire reader for dyadics outside the decimal cell
/// range. Derive the exponent and significand with integers, then require the
/// candidate bits to decode to the original rational, including subnormals.
fn binary_bits(q: &Q) -> Option<i64> {
    let Q::Of { sign, size } = q else { return Some(0) };
    let top_bit = |m: &Mag| {
        let limb = m.limb_len().checked_sub(1)?;
        let head = 63 - m.limb_at(limb).leading_zeros();
        let Ok(index) = i32::try_from(limb) else { return None };
        index.checked_mul(64)?.checked_add(i32::try_from(head).expect("bit in a word"))
    };
    let n = size.numer().as_mag();
    let high = top_bit(n)?;
    let exponent = high - top_bit(size.denom().as_mag())?;
    if !(-1074..=1023).contains(&exponent) {
        return None;
    }
    // The normal leading bit is implicit. Subnormal encoding holds the
    // whole significand at a fixed weight of 2^-1074.
    let fraction_bits = 52.min(exponent + 1074);
    let shift = high - fraction_bits;
    let significand = if shift <= 0 {
        n.limb_at(0) << -shift
    } else {
        let offset = usize::try_from(shift).expect("positive shift");
        let word = offset / 64;
        let pair = u128::from(n.limb_at(word)) | (u128::from(n.limb_at(word + 1)) << 64);
        u64::try_from(pair >> (offset % 64)).expect("at most 53 significant bits")
    };
    let biased = u64::try_from((exponent + 1023).max(0)).expect("biased exponent is nonnegative");
    let bits = (u64::from(*sign == Sign::Neg) << 63) | (biased << 52) | (significand & ((1 << 52) - 1));
    (codec::kalshi_margin_sbe::exact_q_from_ieee754_bits(bits).as_ref() == Some(q)).then_some(bits.cast_signed())
}

/// One decoder of the exact quantity for both changes and rereads.
pub fn series_quantity(units: i64, scale: u8, flags: u8) -> Option<Q> {
    if flags & !(BINARY | NO_VALID_TIME | tape::shm::cells::NO_STREAM) != 0 {
        return None;
    }
    if flags & BINARY != 0 {
        if scale != 0 {
            return None;
        }
        return codec::kalshi_margin_sbe::exact_q_from_ieee754_bits(units.cast_unsigned());
    }
    let Ok(value) = crate::liquidity::scaled_i64_to_q(units, scale) else { return None };
    Some(value)
}

/// A series' value as its cell states it: the quantity its declared unit makes of the venue's
/// figure `value` (a percent of 57.37 is 0.5737), as codec's tick reader states it, in whole units
/// of its decimal scale or exact binary64 bits. The publisher's own
/// time for it ([`NO_VALID_TIME`] where it states none); and the receipt that carried it.
pub fn series_value(value: &Q, unit: &exact::unit::UnitSpec, valid_at: Option<&UtcInstant>, receipt: u64, stamp: Stamp, stream_id: u64) -> SeriesValue {
    let quantity = unit.quantity(value);
    let (units, scale, exact) = match view::decimal_units(&quantity) {
        Some((units, scale)) => (units, scale, 0),
        None => match binary_bits(&quantity) {
            Some(bits) => (bits, 0, BINARY),
            None => (0, 0, NOT_INTEGER),
        },
    };
    let (valid_ns, timed) = match valid_at.map(UtcInstant::ticks_ns) {
        Some(Int::Zero) => (0, 0),
        Some(Int::Of { sign: Sign::Pos, mag }) => match mag.as_mag() {
            Mag::Small { value } => (*value, 0),
            Mag::Wide { .. } => (0, NO_VALID_TIME),
        },
        Some(Int::Of { sign: Sign::Neg, .. }) | None => (0, NO_VALID_TIME),
    };
    SeriesValue {
        value: units,
        scale,
        flags: exact | timed,
        valid_ns,
        receipt,
        wall_ns: stamp.wall_ns,
        monotonic_ns: stamp.monotonic_ns,
        stream_id,
        seq: 0,
    }
}

/// A print as the change feed states it: its price and quantity as whole units of their own
/// decimal scales, and its taker's side. `None` where a figure is no 64-bit decimal: such a print
/// is the socket's frame on the tape.
pub fn print_of(price: &Q, quantity: &Q, side: Option<&exact::schema::Side>) -> Option<Print> {
    let (price, price_scale) = view::decimal_units(price)?;
    let (quantity, quantity_scale) = view::decimal_units(quantity)?;
    let side = match side {
        Some(exact::schema::Side::Buy) => Side::Buy,
        Some(exact::schema::Side::Sell) => Side::Sell,
        None => Side::Unstated,
    };
    Some(Print { price, quantity, price_scale, quantity_scale, side })
}

/// `book`, as a socket's reader holds it after the receipt `receipt` stamped `stamp`, as its cell
/// states it: every level of each side as whole numbers of the side's own decimal units, into
/// `bids` and `asks` (cleared first); [`NO_BOOK`] where the socket no longer holds it;
/// [`NOT_INTEGER`] where a figure is no 64-bit decimal; [`NO_SEQUENCE`] where the venue states
/// none.
pub fn cell_of<'a>(book: &StreamBook, receipt: u64, stamp: Stamp, stream_id: u64, bids: &'a mut Vec<(i64, i64)>, asks: &'a mut Vec<(i64, i64)>) -> CellBook<'a> {
    let (book_sequence, unsequenced) = match book.last_sequence {
        Some(sequence) => (sequence, 0),
        None => (0, NO_SEQUENCE),
    };
    bids.clear();
    asks.clear();
    let (flags, bid_scales, ask_scales) = if book.held {
        match (book.bids.units(), book.asks.units()) {
            (Some((bid_price, bid_qty, bid_levels)), Some((ask_price, ask_qty, ask_levels))) => {
                bids.extend(bid_levels);
                asks.extend(ask_levels);
                (0, (bid_price, bid_qty), (ask_price, ask_qty))
            }
            (None, _) | (_, None) => (NOT_INTEGER, (0, 0), (0, 0)),
        }
    } else {
        (NO_BOOK, (0, 0), (0, 0))
    };
    CellBook {
        book_sequence,
        receipt,
        epoch: book.epoch,
        wall_ns: stamp.wall_ns,
        monotonic_ns: stamp.monotonic_ns,
        stream_id,
        bid_scales,
        ask_scales,
        flags: flags | unsequenced,
        bids,
        asks,
    }
}


#[cfg(test)]
mod series_tests {
    use super::*;

    #[test]
    fn binary_series_round_trip_without_rounding_or_accepting_nonfinite_bits() {
        // Negative funding rate, smallest subnormal, smallest normal, largest finite.
        for bits in [0xbf1a_36e2_eb1c_432d, 1, 1 << 52, 0x7fef_ffff_ffff_ffff] {
            let q = codec::kalshi_margin_sbe::exact_q_from_ieee754_bits(bits).expect("finite");
            let units = binary_bits(&q).expect("exact binary64");
            assert_eq!(units.cast_unsigned(), bits);
            assert!(series_quantity(units, 0, BINARY) == Some(q));
            assert!(series_quantity(units, 1, BINARY).is_none());
        }
        let third = Q::from_u64_ratio(Sign::Pos, 1, exact::num::PosMag::from_u64(3).expect("three"));
        assert!(binary_bits(&third).is_none());
        assert!(series_quantity(0x7ff0_0000_0000_0000, 0, BINARY).is_none());
        assert!(series_quantity(1, 0, NOT_INTEGER).is_none());
    }
}
