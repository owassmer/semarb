//! Hypothetical native cash pools discriminate joint funding, split reservations,
//! post-cancel floors, identity errors, and risk-reducing cancellation at zero cash.
//! Recorded account controls run separately against private evidence.

use exact::certificate::{
    check_cancel_relief, check_pool_funding, CertPoolBalance, CertPoolEntry, RejectReason, Verdict,
    WitnessKind, WitnessLoc,
};
use exact::decimal::{read, Exponents};
use exact::num::Q;

fn q(decimal: &str) -> Q {
    read(decimal.as_bytes(), Exponents::None).expect("exact decimal")
}

fn hypothetical_pool() -> CertPoolBalance {
    CertPoolBalance {
        pool_id: 1,
        cash: q("151.2345"),
        existing_encumbrance: Q::zero(),
    }
}

fn request(amount: &str) -> CertPoolEntry {
    CertPoolEntry {
        pool_id: 1,
        amount: q(amount),
    }
}

#[test]
fn shared_cash_counts_split_requested_reserves_once_each() {
    let pool = hypothetical_pool();
    assert!(matches!(
        check_pool_funding(std::slice::from_ref(&pool), &[], &[]),
        Verdict::Established { checked } if checked == q("151.2345")
    ));
    assert!(matches!(
        check_pool_funding(std::slice::from_ref(&pool), &[request("80")], &[]),
        Verdict::Established { checked } if checked == q("71.2345")
    ));
    assert!(matches!(
        check_pool_funding(std::slice::from_ref(&pool), &[request("70"), request("80")], &[]),
        Verdict::Established { checked } if checked == q("1.2345")
    ));
    // Each 80 fits alone. Splitting 160 into two requests must preserve the 8.7655 shortfall.
    for requests in [vec![request("80"), request("80")], vec![request("160")]] {
        assert!(matches!(
            check_pool_funding(std::slice::from_ref(&pool), &requests, &[]),
            Verdict::Refuted {
                kind: WitnessKind::PoolShortfall,
                loc: WitnessLoc::Pool { pool_id: 1 },
                violation,
            } if violation == q("8.7655")
        ));
    }
}

#[test]
fn shared_cash_uses_maximum_post_cancel_floor_and_sum_of_reserves() {
    let pool = hypothetical_pool();
    assert!(matches!(
        check_pool_funding(
            std::slice::from_ref(&pool),
            &[request("20"), request("30")],
            &[request("40"), request("100")],
        ),
        Verdict::Established { checked } if checked == q("1.2345")
    ));
    assert!(matches!(
        check_pool_funding(
            std::slice::from_ref(&pool),
            &[request("20"), request("20")],
            &[request("40"), request("120")],
        ),
        Verdict::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::Pool { pool_id: 1 },
            violation,
        } if violation == q("8.7655")
    ));
}

#[test]
fn pool_rejects_invalid_identity_and_preserves_initial_shortfall() {
    let pool = hypothetical_pool();
    assert!(matches!(
        check_pool_funding(&[pool.clone(), pool.clone()], &[], &[]),
        Verdict::Rejected {
            reason: RejectReason::DuplicatePool
        }
    ));
    let missing = CertPoolEntry {
        pool_id: 2,
        amount: q("1"),
    };
    assert!(matches!(
        check_pool_funding(
            std::slice::from_ref(&pool),
            std::slice::from_ref(&missing),
            &[],
        ),
        Verdict::Rejected {
            reason: RejectReason::PoolMissing
        }
    ));
    assert!(matches!(
        check_pool_funding(std::slice::from_ref(&pool), &[], &[missing]),
        Verdict::Rejected {
            reason: RejectReason::PoolMissing
        }
    ));
    assert!(matches!(
        check_pool_funding(std::slice::from_ref(&pool), &[request("-1")], &[]),
        Verdict::Rejected {
            reason: RejectReason::NegativeQuantity
        }
    ));
    assert!(matches!(
        check_pool_funding(std::slice::from_ref(&pool), &[], &[request("-1")]),
        Verdict::Rejected {
            reason: RejectReason::NegativeQuantity
        }
    ));
    let insolvent = CertPoolBalance {
        existing_encumbrance: q("160"),
        ..pool
    };
    // Initial insolvency is the first outcome, before this invalid new request is read.
    assert!(matches!(
        check_pool_funding(&[insolvent], &[request("-1")], &[request("200")]),
        Verdict::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::Pool { pool_id: 1 },
            violation,
        } if violation == q("8.7655")
    ));
}

#[test]
fn drained_pool_can_cancel_without_new_cash() {
    let pool = hypothetical_pool();
    let drained_cash = pool.cash.sub(&pool.cash);
    assert!(matches!(
        check_cancel_relief(&drained_cash, &q("80"), &q("40")),
        Verdict::Established { checked } if checked == Q::zero()
    ));
    assert!(matches!(
        check_cancel_relief(&drained_cash, &q("80"), &q("81")),
        Verdict::Rejected {
            reason: RejectReason::CancelIncreasesExposure
        }
    ));
    assert!(matches!(
        check_cancel_relief(&drained_cash, &Q::zero(), &Q::zero()),
        Verdict::Established { checked } if checked == Q::zero()
    ));
}
