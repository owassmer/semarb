use exact::logarithm::{log_interval, normalize_dyadic, LogInterval};
use exact::num::{Cmp, Mag, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;

fn q(n: u64, d: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        n,
        PosMag::from_u64(d).expect("positive denominator"),
    )
}
fn interval(x: &Q, n: u64) -> LogInterval {
    match log_interval(x, n) {
        Opt::Some { value } => value,
        Opt::None => panic!("positive input"),
    }
}
fn lt(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less)
}
fn le(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less | Cmp::Equal)
}
fn pow2_pos_mag(exp: u32) -> PosMag {
    let mut out = PosMag::one();
    let two = PosMag::after(&Mag::one());
    for _ in 0..exp {
        out = out.mul(&two);
    }
    out
}
fn q_limbs(value: &Q) -> usize {
    match value {
        Q::Zero => 0,
        Q::Of { size, .. } => size.numer().as_mag().limb_len() + size.denom().as_mag().limb_len(),
    }
}

#[test]
fn domain_and_identity() {
    assert!(log_interval(&Q::zero(), 8) == Opt::None);
    assert!(log_interval(&Q::one().neg(), 8) == Opt::None);
    for n in [0, 1, 2, 8, 16, 24] {
        let value = interval(&Q::one(), n);
        assert!(value.lower == Q::zero() && value.upper == Q::zero());
    }
}

#[test]
fn dyadic_identity_and_negative_exponent_reverse_endpoints() {
    let ln2 = interval(&q(2, 1), 12);
    let ln8 = interval(&q(8, 1), 12);
    let reciprocal = interval(&q(1, 8), 12);
    assert!(ln8.lower == q(3, 1).mul(&ln2.lower));
    assert!(ln8.upper == q(3, 1).mul(&ln2.upper));
    assert!(reciprocal.lower == ln8.upper.neg());
    assert!(reciprocal.upper == ln8.lower.neg());
    assert!(lt(&q(69, 100), &ln2.lower));
    assert!(lt(&ln2.upper, &q(7, 10)));
}

#[test]
fn normalization_keeps_the_exact_input_and_boundary() {
    let size = PosQ::of(PosMag::from_u64(3).unwrap(), PosMag::from_u64(4).unwrap());
    let value = normalize_dyadic(&size);
    assert!(value.mantissa.to_q() == q(3, 4));
    assert!(value.exponent == Q::zero());
    let at_two = normalize_dyadic(&PosQ::whole(PosMag::from_u64(2).unwrap()));
    assert!(at_two.mantissa == PosQ::one());
    assert!(at_two.exponent == Q::one());
}

#[test]
fn tolerance_depends_on_the_dyadic_exponent() {
    let small = interval(&q(2, 1), 2);
    let large = interval(&q(1_048_576, 1), 2);
    assert!(large.upper.sub(&large.lower) == q(20, 1).mul(&small.upper.sub(&small.lower)));
    // At order two, scaling by twenty crosses 1/20 even though the unscaled ln(2) interval is
    // narrower than that tolerance.
    let threshold = q(1, 20);
    assert!(lt(&small.upper.sub(&small.lower), &threshold));
    assert!(lt(&threshold, &large.upper.sub(&large.lower)));
    let precise = interval(&q(1_048_576, 1), 16);
    assert!(lt(
        &precise.upper.sub(&precise.lower),
        &q(3, 1_000_000_000_000)
    ));
}

// Independent rational brackets: consecutive 10^-36 grid points around
// log(2), log(3/2) and log(7/5), obtained by directed decimal rounding.
// Check both endpoints, not merely overlap with a second call to this code.
#[test]
fn enclosures_contain_independent_log_brackets() {
    for (p, d, floor) in [
        (2, 1, 693_147_180_559_945_309_417_232_121_458_176_568u128),
        (3, 2, 405_465_108_108_164_381_978_013_115_464_349_136),
        (7, 5, 336_472_236_621_212_930_504_593_410_216_992_090),
    ] {
        let denominator = PosMag::from_mag(Mag::from_u128(10u128.pow(36))).unwrap();
        let lo = Q::from_ratio(Sign::Pos, Mag::from_u128(floor), denominator.clone());
        let hi = Q::from_ratio(Sign::Pos, Mag::from_u128(floor + 1), denominator);
        for n in [0, 1, 2, 4, 8, 10, 12, 16] {
            let iv = interval(&q(p, d), n);
            let inv = interval(&q(d, p), n);
            assert!(le(&iv.lower, &lo) && le(&hi, &iv.upper));
            assert!(le(&inv.lower, &hi.neg()) && le(&lo.neg(), &inv.upper));
        }
    }
}

#[test]
fn zero_terms_tiny_large_dyadic_negatives_and_high_precision_controls() {
    // 1. Zero terms yields sound wide enclosures across sub-1, 1, and >1 inputs.
    for x in [
        q(1, 100),
        q(1, 2),
        q(3, 4),
        Q::one(),
        q(3, 2),
        q(2, 1),
        q(100, 1),
    ] {
        let iv = interval(&x, 0);
        assert!(le(&iv.lower, &iv.upper));
        let tight = interval(&x, 12);
        assert!(le(&iv.lower, &tight.upper));
        assert!(le(&tight.lower, &iv.upper));
    }

    // 2. Exact reciprocal negation symmetry on non-power-of-two rationals.
    for (n, d) in [(3u64, 2u64), (7, 5), (17, 13), (1_000_003, 999_999)] {
        let pos = interval(&q(n, d), 10);
        let neg = interval(&q(d, n), 10);
        assert!(lt(&Q::zero(), &pos.lower));
        assert!(neg.lower == pos.upper.neg());
        assert!(neg.upper == pos.lower.neg());
    }

    // 3. Tiny and large dyadic powers beyond u64 (2^80 and 2^-80, plus 3/2 * 2^±80).
    let two_80 = pow2_pos_mag(80);
    let big_pow = PosQ::whole(two_80.clone()).to_q();
    let tiny_pow = PosQ::unit_fraction(two_80.clone()).to_q();
    let ln2 = interval(&q(2, 1), 12);
    let big_iv = interval(&big_pow, 12);
    let tiny_iv = interval(&tiny_pow, 12);
    assert!(big_iv.lower == q(80, 1).mul(&ln2.lower));
    assert!(big_iv.upper == q(80, 1).mul(&ln2.upper));
    assert!(tiny_iv.lower == big_iv.upper.neg());
    assert!(tiny_iv.upper == big_iv.lower.neg());

    let big_scaled = big_pow.mul(&q(3, 2));
    let tiny_scaled = tiny_pow.mul(&q(2, 3));
    let big_s = interval(&big_scaled, 12);
    let tiny_s = interval(&tiny_scaled, 12);
    assert!(le(&big_s.lower, &big_s.upper));
    assert!(tiny_s.lower == big_s.upper.neg());
    assert!(tiny_s.upper == big_s.lower.neg());

    // 4. High precision (terms = 20 and terms = 28, scale > 2^64) stays strictly decreasing.
    let w2 = interval(&q(3, 2), 2);
    let w8 = interval(&q(3, 2), 8);
    let w20 = interval(&q(3, 2), 20);
    let w28 = interval(&q(3, 2), 28);
    assert!(lt(&w8.upper.sub(&w8.lower), &w2.upper.sub(&w2.lower)));
    assert!(lt(&w20.upper.sub(&w20.lower), &w8.upper.sub(&w8.lower)));
    assert!(lt(&w28.upper.sub(&w28.lower), &w20.upper.sub(&w20.lower)));
    assert!(lt(
        &w20.upper.sub(&w20.lower),
        &q(1, 1_000_000_000_000_000_000)
    ));

    // 5. Huge-limb rational input (2^300 + 3) / (2^300 + 1) produces bounded-limb output.
    let big_den = pow2_pos_mag(300).plus(&Mag::one());
    let big_num = pow2_pos_mag(300).plus(&Mag::from_u64(3));
    let huge_input = PosQ::of(big_num, big_den).to_q();
    assert!(q_limbs(&huge_input) >= 10);
    let bounded = interval(&huge_input, 10);
    assert!(le(&Q::zero(), &bounded.lower));
    assert!(le(&bounded.lower, &bounded.upper));
    assert!(q_limbs(&bounded.lower) <= 4);
    assert!(q_limbs(&bounded.upper) <= 4);
}
