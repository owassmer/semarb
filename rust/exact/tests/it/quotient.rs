//! A guessed word is not a quotient until the full Euclidean residual
//! agrees. Exercise underestimates, overestimates and multi-limb quotients.
use exact::num::{Cmp, Mag, PosMag};

fn check(a: &Mag, d: &PosMag, q: &Mag, r: &Mag) {
    let out = a.div_rem(d);
    assert!(out.quot == *q && out.rem == *r);
    assert!(out.quot.mul(d.as_mag()).add(&out.rem) == *a);
    assert!(matches!(out.rem.compare(d.as_mag()), Cmp::Less));
}

#[test]
fn word_boundary_and_carry_across_equal_leading_limbs() {
    let b = Mag::from_limbs(vec![0, 1]);
    let m = Mag::from_u64(u64::MAX);
    let one = Mag::one();
    let zero = Mag::zero();
    for n in [2, 3, 4, 7, 12, 32] {
        for top in [1, 2, 1 << 63, u64::MAX] {
            let mut limbs = vec![u64::MAX; n];
            limbs[n - 1] = top;
            let d = PosMag::from_mag(Mag::from_limbs(limbs)).unwrap();
            let last = d.as_mag().minus(&one).unwrap();
            for q in [&zero, &one, &m, &b, &b.add(&one), &b.mul(&b)] {
                for r in [&zero, &one, &last] {
                    check(&q.mul(d.as_mag()).add(r), &d, q, r);
                }
            }
        }
    }
}

#[test]
fn two_word_dividends_match_independent_native_arithmetic() {
    let b = 1u128 << 64;
    for hi in [1, 2, 3, b / 2, b - 1] {
        for low in [0, 1, b / 2, b - 2, b - 1] {
            let d = hi * b + low;
            let divisor = PosMag::from_mag(Mag::from_u128(d)).unwrap();
            for a in [0, 1, b - 1, b, d - 1, d, u128::MAX - 1, u128::MAX] {
                check(
                    &Mag::from_u128(a),
                    &divisor,
                    &Mag::from_u128(a / d),
                    &Mag::from_u128(a % d),
                );
            }
        }
    }
}
