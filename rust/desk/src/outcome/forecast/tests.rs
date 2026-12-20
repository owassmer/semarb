
use super::*;
#[test]
fn softmax_normalizes_once_and_preserves_subnormals() {
    let raw = [0.2, 0.5, 0.3, f32::from_bits(1)];
    let p = normalized(&raw).unwrap();
    assert!(p.iter().fold(Q::zero(), |total, cell| total.add(cell)) == Q::one());
    assert!(p[3].is_positive());
    assert!(normalized(&[f32::NAN]).is_err());
    assert!(normalized(&[0.0]).is_err());
    assert!(normalized(&[-0.1, 1.0]).is_err());
}

use crate::outcome::{
    credal::CredalSet,
    joint::{assemble, decide, Tier},
    tests::decision::one_take,
};
use std::collections::BTreeMap;

#[test]
fn identical_marginals_can_reverse_the_funded_kalshi_decision() {
    let (market, funds, order) = one_take(10);
    let part = OrderRef::of(&order);
    let subject = Subject {
        action_id: [1; 32],
        origin: part.origin.clone(),
        listing: part.listing.clone(),
        book: 1,
        buy: part.buy,
        immediate: part.immediate,
        post_only: part.post_only,
        limit: format_ratio(&part.limit),
        quantity: format_ratio(&part.quantity),
        arrival_ns: None,
        horizon_ns: 1,
        basis: Basis::Displayed,
        one_in: 1,
        context: None,
        ex_ante_tte_ns: None,
    };
    let issue = |equal: bool| Issue {
        monotonic_ns: 1,
        wall_ns: None,
        evidence: 1,
        chain: [2; 32],
        model: Model {
            tape: [3; 32],
            trained_through: 0,
            weights_sha256: [4; 32],
            prior_sha256: None,
            max_maturity_wall_ns: None,
        },
        orders: vec![subject.clone()],
        cells: CELLS
            .into_iter()
            .map(|bits| {
                let p = if (bits.0 == bits.1) == equal {
                    "1/2"
                } else {
                    "0"
                };
                (vec![bits], p.to_owned())
            })
            .collect(),
        lineage: vec![vec![]],
        missing_sources: vec![0],
        epistemic: None,
    };
    let choice = |correlated| {
        let raw = serde_json::to_vec(&Publication::Issue(issue(correlated))).unwrap();
        let Publication::Issue(decoded) = serde_json::from_slice(&raw).unwrap() else {
            panic!("expected issued question");
        };
        let read = decoded.read(Q::zero()).unwrap();
        assert!(read.orders == vec![part.clone()]);
        for paid in [false, true] {
            let mass = read
                .cells
                .iter()
                .filter(|(bits, _)| if paid { bits[0].1 } else { bits[0].0 })
                .fold(Q::zero(), |sum, (_, p)| sum.add(p));
            assert!(mass.add(&mass) == Q::one());
        }
        let laws = CredalSet::from_reads(&[read], 1).unwrap();
        let joint = assemble(&market, &funds, &laws, &BTreeMap::new()).unwrap();
        decide(&joint).unwrap()
    };
    let take = choice(true);
    assert!(take.tier == Some(Tier::CredalGrowth));
    assert_eq!(take.changed, vec![0]);
    let hold = choice(false);
    assert!(hold.tier.is_none());
    assert!(hold.changed.is_empty());

    let mut incomplete = issue(true);
    incomplete.cells[1].0 = incomplete.cells[2].0.clone();
    assert!(incomplete.read(Q::one()).is_err());
    assert!(issue(true).read(Q::from_u64(2)).is_err());
    let mut duplicate = issue(true);
    duplicate.cells[0].1 = "2/4".into();
    assert!(duplicate.read(Q::zero()).is_err());
    let mut late = issue(true);
    late.model.trained_through = 1;
    assert!(late.read(Q::one()).is_err());

    // Pillar 6 Control: cross-tape future wall_ns accepted even when cut <= trained_through;
    // out-of-support EpistemicRecord monotonically widens Calibration TV radius K without ever touching Gamma.
    let mut cross_tape = issue(true);
    cross_tape.evidence = 0;
    cross_tape.orders[0].book = 0;
    cross_tape.model.trained_through = 500;
    cross_tape.model.max_maturity_wall_ns = Some(10_000);
    cross_tape.wall_ns = Some(9_999);
    assert!(cross_tape.read(Q::one()).is_err(), "past cross-tape wall_ns must be refused");
    cross_tape.wall_ns = Some(10_001);
    assert!(cross_tape.read(Q::one()).is_ok(), "strictly future cross-tape wall_ns must be accepted");

    let low_ep = EpistemicRecord {
        mahalanobis_z: 1.0,
        recall_max_sim: 0.9,
        head_tv_spread: 0.01,
        missing_sources: 0,
    };
    let mid_ep = EpistemicRecord {
        mahalanobis_z: 4.0,
        recall_max_sim: 0.4,
        head_tv_spread: 0.08,
        missing_sources: 0,
    };
    let high_ep = EpistemicRecord {
        mahalanobis_z: 10.0,
        recall_max_sim: 0.0,
        head_tv_spread: 0.30,
        missing_sources: 0,
    };
    let m_low = calibration::epistemic_novelty_margin(&low_ep).unwrap();
    let m_mid = calibration::epistemic_novelty_margin(&mid_ep).unwrap();
    let m_high = calibration::epistemic_novelty_margin(&high_ep).unwrap();
    assert!(m_low.compare(&m_mid) == exact::num::Cmp::Less);
    assert!(m_mid.compare(&m_high) == exact::num::Cmp::Less);
}
