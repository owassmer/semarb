//! The one boundary between the kernel's exact numbers and the model's floats.
//!
//! A number enters the model by three coordinates: whether it is zero, whether it is negative,
//! and the base-2 logarithm of its size. Each is computed from the number's exact parts, the
//! logarithm from the top 24 bits of the numerator and of the denominator, so a number's
//! coordinates are a function of the number alone: two equal numbers enter as the same bits,
//! however each was reached. Zero has no size and no sign, and enters as zero and nothing else.
//!
//! The crate is for hosts whose `usize` is 64 bits wide, and `float_of_usize` says so by
//! compiling only there.

use exact::num::{Int, Mag, PosQ, Sign, Q};

// classified(measured_machine): 3-coordinate exact rational encoding (is_zero, is_neg, log2|q|)
/// How many coordinates a number enters by.
pub(crate) const NUMBER: usize = 3;

// classified(measured_machine): power-of-two scaling (1/32) mapping [2^-64, 2^64] into [-2, 2]
/// The logarithm's scale: sizes from 2^-64 to 2^64 enter within [-2, 2].
const LOG_SCALE: f32 = 1.0 / 32.0;

/// A natural number as a float: exact below 2^24, and truncated toward zero to 24 bits above.
pub(crate) fn float_of(n: u64) -> f32 {
    if n == 0 {
        return 0.0;
    }
    let top: u32 = 63 - n.leading_zeros();
    // classified(measured_machine): IEEE 754 f32 significand width is 23 explicit mantissa bits
    let shifted: u64 = if top <= 23 {
        n << (23 - top)
    } else {
        n >> (top - 23)
    };
    let b = (shifted & 0x7F_FFFF).to_le_bytes();
    let mantissa = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
    f32::from_bits(((127 + top) << 23) | mantissa)
}

/// A count of things as a float, on a host whose `usize` is 64 bits.
pub(crate) fn float_of_usize(n: usize) -> f32 {
    float_of(u64::from_le_bytes(n.to_le_bytes()))
}

/// The base-2 logarithm of a natural number that is not zero, from its top 24 bits.
fn log2_mag(m: &Mag) -> f32 {
    let len = m.limb_len();
    if len == 0 {
        return 0.0;
    }
    let top_limb = m.limb_at(len - 1);
    // classified(measured_machine): 64-bit limb window spans top two limbs when limb_len >= 2
    let below = if len >= 2 { m.limb_at(len - 2) } else { 0 };
    let top_bit: u32 = 63 - top_limb.leading_zeros();
    // The 64 bits that start at the number's top bit.
    let window: u64 = if top_bit == 63 {
        top_limb
    } else {
        (top_limb << (63 - top_bit)) | (below >> (top_bit + 1))
    };
    let b = ((window >> 40) & 0x7F_FFFF).to_le_bytes();
    let mantissa = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
    // In [1, 2): the number over 2^(its bits − 1).
    let fraction = f32::from_bits((127 << 23) | mantissa);
    let whole_limbs = float_of_usize(len - 1) * 64.0;
    whole_limbs + float_of(u64::from(top_bit)) + fraction.log2()
}

fn log2_pos_q(q: &PosQ) -> f32 {
    log2_mag(q.numer().as_mag()) - log2_mag(q.denom().as_mag())
}

fn negative(sign: Sign) -> f32 {
    match sign {
        Sign::Neg => 1.0,
        Sign::Pos => 0.0,
    }
}

/// A rational: whether it is zero, whether it is negative, and the logarithm of its size.
pub(crate) fn rational(q: &Q) -> [f32; NUMBER] {
    match q {
        Q::Zero => [1.0, 0.0, 0.0],
        Q::Of { sign, size } => [0.0, negative(*sign), log2_pos_q(size) * LOG_SCALE],
    }
}

/// An integer, as a rational is.
pub(crate) fn integer(n: &Int) -> [f32; NUMBER] {
    match n {
        Int::Zero => [1.0, 0.0, 0.0],
        Int::Of { sign, mag } => [0.0, negative(*sign), log2_mag(mag.as_mag()) * LOG_SCALE],
    }
}

/// A positive rational's logarithm.
pub(crate) fn positive(q: &PosQ) -> f32 {
    log2_pos_q(q) * LOG_SCALE
}

/// A count: the logarithm of one more than it.
pub(crate) fn count(m: &Mag) -> f32 {
    log2_mag(&m.add(&Mag::one())) * LOG_SCALE
}

/// An index as the model's integers hold it, on a host whose `usize` is 64 bits.
pub(crate) fn index_of(i: usize) -> i64 {
    i64::from_le_bytes(i.to_le_bytes())
}

/// A count of things held in memory, as a count is.
pub(crate) fn count_of(n: usize) -> f32 {
    count(&Mag::from_u64(u64::from_le_bytes(n.to_le_bytes())))
}

/// `later − earlier`, of two counts of nanoseconds.
pub(crate) fn since(later: &Mag, earlier: &Mag) -> Int {
    later.difference(earlier)
}

/// `at − origin`, where `at` is an integer count of nanoseconds and `origin` a natural one.
pub(crate) fn offset(at: &Int, origin: &Mag) -> Int {
    match at {
        Int::Zero => Int::of(Sign::Neg, origin.clone()),
        Int::Of { sign, mag } => match sign {
            Sign::Pos => mag.as_mag().difference(origin),
            Sign::Neg => Int::of(Sign::Neg, mag.as_mag().add(origin)),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{float_of, integer, log2_mag, offset, rational};
    use exact::num::{Int, Mag, PosMag, Sign, Q};

    #[test]
    fn a_float_holds_a_whole_number_below_two_to_the_twenty_four_exactly() {
        for n in [1u64, 2, 3, 7, 1000, 65_535, 65_536, 16_777_215] {
            let expected: f32 = format!("{n}").parse().expect("a numeral");
            assert_eq!(float_of(n).to_bits(), expected.to_bits(), "{n}");
        }
        assert_eq!(float_of(0).to_bits(), 0.0f32.to_bits());
    }

    #[test]
    fn the_logarithm_of_a_power_of_two_is_its_exponent() {
        for k in [0u32, 1, 10, 40, 63] {
            let n = 1u64 << k;
            let expected: f32 = format!("{k}").parse().expect("a numeral");
            assert_eq!(log2_mag(&Mag::from_u64(n)), expected, "2^{k}");
        }
        let wide = Mag::from_u128(1u128 << 100);
        assert_eq!(log2_mag(&wide), 100.0);
    }

    /// Two ways of writing one rational are one number, and enter as the same bits.
    #[test]
    fn a_rational_enters_by_its_value() {
        let d = |n: u64| PosMag::from_u64(n).expect("not zero");
        let half = Q::from_ratio(Sign::Pos, Mag::from_u64(1), d(2));
        let also_half = Q::from_ratio(Sign::Pos, Mag::from_u64(50), d(100));
        assert_eq!(rational(&half), rational(&also_half));
        assert_ne!(rational(&half), rational(&half.neg()));
        assert_eq!(rational(&Q::zero()), [1.0, 0.0, 0.0]);
        assert_ne!(rational(&Q::zero()), rational(&half));
    }

    #[test]
    fn an_offset_is_signed() {
        let at = Int::of(Sign::Pos, Mag::from_u64(5));
        assert_eq!(integer(&offset(&at, &Mag::from_u64(8)))[1], 1.0);
        assert_eq!(integer(&offset(&at, &Mag::from_u64(2)))[1], 0.0);
        assert_eq!(integer(&offset(&at, &Mag::from_u64(5)))[0], 1.0);
    }
}
