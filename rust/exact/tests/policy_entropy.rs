//! Exhaustive finite-source controls for exact rational policy sampling.

use exact::certificate::Verdict;
use exact::num::{Mag, PosMag, Sign, Q};
use exact::policy_binding::{choice_row, ChoiceDomain};
use exact::policy_entropy::{byte_domain, choice_from_entropy, extend_modulus, DrawProgress};

fn q(n: u64, d: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        n,
        PosMag::from_u64(d).expect("positive denominator"),
    )
}

fn model(actions: usize) -> ChoiceDomain {
    choice_row(actions)
}

#[test]
fn every_accepted_byte_has_exactly_the_declared_action_frequency() {
    let model = model(3);
    let masses = [q(1, 7), q(2, 7), q(4, 7)];
    let mut counts = [0; 3];
    let mut rejected = 0;
    let mut naive_modulo = [0; 3];
    for byte in 0..=u8::MAX {
        // Deliberately wrong control: reduction without rejection has counts 37,74,145.
        naive_modulo[match byte % 7 {
            0 => 0,
            1 | 2 => 1,
            _ => 2,
        }] += 1;
        match choice_from_entropy(&model, &masses, 0, &[byte]) {
            Verdict::Established {
                checked: DrawProgress::Complete { value },
            } => {
                counts[value.action] += 1;
                assert_eq!(value.attempts, 1);
                assert_eq!(value.consumed, 1);
            }
            Verdict::Established {
                checked: DrawProgress::More { bytes },
            } => {
                rejected += 1;
                assert_eq!(bytes, 1);
                assert!(byte >= 252);
            }
            Verdict::Refuted { .. } | Verdict::Rejected { .. } => {
                panic!("a valid row must be sampled or request further entropy")
            }
        }
    }
    assert_eq!(counts, [36, 72, 144]);
    assert_eq!(rejected, 4);
    assert_eq!(naive_modulo, [37, 74, 145]);
    assert_ne!(naive_modulo[2], 4 * naive_modulo[0]);
}

#[test]
fn rejected_blocks_are_consumed_before_the_first_accepted_block() {
    let model = model(2);
    let masses = [q(1, 3), q(2, 3)];
    match choice_from_entropy(&model, &masses, 0, &[255, 255, 2, 0]) {
        Verdict::Established {
            checked: DrawProgress::Complete { value },
        } => {
            assert_eq!(value.action, 1);
            assert_eq!(value.consumed, 3);
            assert_eq!(value.attempts, 3);
            assert!(value.choice.draw == q(2, 3));
        }
        Verdict::Established {
            checked: DrawProgress::More { .. },
        }
        | Verdict::Refuted { .. }
        | Verdict::Rejected { .. } => panic!("third block is the first accepted block"),
    }
}

#[test]
fn mixed_denominators_use_their_common_grid_and_zero_mass_is_never_selected() {
    let model = model(4);
    let masses = [q(1, 6), Q::zero(), q(1, 3), q(1, 2)];
    let mut counts = [0; 4];
    for byte in 0..252u8 {
        match choice_from_entropy(&model, &masses, 0, &[byte]) {
            Verdict::Established {
                checked: DrawProgress::Complete { value },
            } => {
                counts[value.action] += 1;
                assert!(value.modulus == PosMag::from_u64(6).unwrap());
            }
            Verdict::Established {
                checked: DrawProgress::More { .. },
            }
            | Verdict::Refuted { .. }
            | Verdict::Rejected { .. } => {
                panic!("all six residues have 42 accepted byte preimages")
            }
        }
    }
    assert_eq!(counts, [42, 0, 84, 126]);
    let common = extend_modulus(
        &PosMag::from_u64(12).unwrap(),
        &PosMag::from_u64(18).unwrap(),
    );
    assert!(common == PosMag::from_u64(36).unwrap());
}

#[test]
fn large_denominators_keep_all_limbs_and_incomplete_blocks_request_exact_length() {
    let modulus = PosMag::from_u64(u64::MAX)
        .unwrap()
        .mul(&PosMag::from_u64(257).unwrap());
    let domain = byte_domain(&modulus);
    assert_eq!(domain.bytes_per_attempt, 10);
    assert!(domain.accepted_range.div_rem(&modulus).rem.is_zero());
    assert!(!domain.accepted_range.is_zero());
    assert!(domain.byte_range == Mag::from_u128(1u128 << 80));
    let mass = Q::from_ratio(Sign::Pos, Mag::one(), modulus);
    let model = model(2);
    match choice_from_entropy(&model, &[mass.clone(), Q::one().sub(&mass)], 0, &[0; 7]) {
        Verdict::Established {
            checked: DrawProgress::More { bytes },
        } => assert_eq!(bytes, 3),
        Verdict::Established {
            checked: DrawProgress::Complete { .. },
        }
        | Verdict::Refuted { .. }
        | Verdict::Rejected { .. } => panic!("a ten-byte grid needs exactly three more bytes"),
    }
}

#[test]
fn malformed_probability_tail_is_rejected_even_when_first_action_would_be_selected() {
    let model = model(2);
    for masses in [[Q::one(), Q::one()], [q(3, 2), q(1, 2).neg()]] {
        assert!(matches!(
            choice_from_entropy(&model, &masses, 0, &[0]),
            Verdict::Rejected { .. }
        ));
    }
    assert!(matches!(
        choice_from_entropy(&model, &[Q::one()], 0, &[0]),
        Verdict::Rejected { .. }
    ));
    assert!(matches!(
        choice_from_entropy(&model, &[Q::one(), Q::zero()], 1, &[0]),
        Verdict::Rejected { .. }
    ));
}
