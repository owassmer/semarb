use exact::logarithm::{log_interval, normalize_dyadic, LogInterval};
use exact::num::{Cmp, PosMag, PosQ, Sign, Q};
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

#[test]
fn domain_and_identity() {
    assert!(log_interval(&Q::zero(), 8) == Opt::None);
    assert!(log_interval(&Q::one().neg(), 8) == Opt::None);
    for n in [0, 1, 8] {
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
    // At order two, the symmetric ln(2) interval has width 1/54. Scaling by twenty
    // crosses 1/20 even though the unscaled interval is narrower than that tolerance.
    let threshold = q(1, 20);
    assert!(lt(&small.upper.sub(&small.lower), &threshold));
    assert!(lt(&threshold, &large.upper.sub(&large.lower)));
    let precise = interval(&q(1_048_576, 1), 16);
    assert!(lt(
        &precise.upper.sub(&precise.lower),
        &q(3, 1_000_000_000_000)
    ));
}
