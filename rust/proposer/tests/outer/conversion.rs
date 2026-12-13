//! Coinbase product and depth receipts 335618, 334424 and 416844 at
//! the retained cut 443287. The test prices the conditional at-limit
//! principal. Every transfer would separately need fees and release.
use super::{qu, Q};
use exact::{
    funding::{transfer::Conversion, LotRange},
    schema::Side,
};
use proposer::{
    growth::conversion::{separate_conversions, size_circuit, Arc, Ladder, Market, Offer, Return},
    qmath::q_pos_from_q,
};

fn link(index: usize, spend: Q, receive: Q, first: u64, last: u64) -> Arc {
    Arc {
        from: index,
        to: (index + 1) % 3,
        resource: index,
        exchange: Conversion {
            spend: q_pos_from_q(&spend).unwrap(),
            receive: q_pos_from_q(&receive).unwrap(),
            lots: LotRange {
                first: Q::from_u64(first),
                last: Q::from_u64(last),
            },
        },
    }
}

fn links() -> [Arc; 3] {
    [
        link(0, qu(1, 100_000_000), qu(153, 100_000), 654, 115_168_922),
        link(1, qu(587443, 100000), qu(1, 1000), 2, 42),
        link(2, qu(1, 10000), qu(799, 200_000_000), 56, 93294),
    ]
}

fn receipt(id: usize, spend: Q, receive: Q, first: u64, last: u64) -> Offer {
    Offer {
        id,
        exchange: link(0, spend, receive, first, last).exchange,
    }
}

fn dollars() -> Return {
    Return {
        source: 0,
        available: Some(Q::from_u64(50)),
        displacement: Q::zero(),
    }
}

// Recorded ETH-USD (442579), ETH-INR (335618), SOL-INR (334424)
// and SOL-USD (442729) at the same cut as the three-leg conversion.
fn anchored() -> Vec<Ladder> {
    vec![
        Ladder {
            from: 0,
            to: 1,
            resource: 0,
            side: Side::Buy,
            levels: vec![receipt(
                195386,
                qu(144567, 10_000_000_000),
                qu(1, 100_000_000),
                69173,
                487018,
            )],
        },
        Ladder {
            from: 1,
            to: 2,
            resource: 1,
            side: Side::Sell,
            levels: vec![receipt(
                195351,
                qu(1, 100_000_000),
                qu(153, 100_000),
                654,
                115168922,
            )],
        },
        Ladder {
            from: 2,
            to: 3,
            resource: 2,
            side: Side::Buy,
            levels: vec![receipt(397464, qu(587443, 100000), qu(1, 1000), 2, 42)],
        },
        Ladder {
            from: 3,
            to: 0,
            resource: 3,
            side: Side::Sell,
            levels: vec![receipt(
                408878,
                qu(1, 100_000_000),
                qu(5782, 10_000_000_000),
                1729506,
                11421139481,
            )],
        },
        Ladder {
            from: 3,
            to: 1,
            resource: 4,
            side: Side::Sell,
            levels: vec![receipt(
                394725,
                qu(1, 10000),
                qu(799, 200_000_000),
                56,
                93294,
            )],
        },
    ]
}

#[test]
fn fee_threshold_and_optimal_size_are_different_questions() {
    let market = Market::new(4, anchored()).unwrap();
    let request = dollars();
    let mut bound = market.threshold(&request).unwrap();
    bound.verify(&market, &request).unwrap();
    assert!(bound.rate == qu(128543087, 12591856913));
    assert!(!bound.attained);
    let witness = bound.witness.as_mut().unwrap();
    assert_eq!(witness.orders, [195386, 195351, 397464, 408878]);
    assert!(witness.sizing.steps[0].lots == Q::from_u64(129317));
    assert!(witness.sizing.steps[2].lots == Q::from_u64(33));
    assert!(witness.sizing.gain.is_zero());
    // The 90 bp stress comes from rest_transaction_summary. All four
    // orders bear it on quote, including both sides of the INR bridge.
    let rate = qu(9, 1000);
    let best = market.best(&request, &rate).unwrap().0.unwrap();
    assert!(best.sizing.steps[0].lots == Q::from_u64(164188));
    assert!(best.sizing.steps[2].lots == Q::from_u64(42));
    assert!(best.sizing.gain == qu(29012076159, 2500000000000));
    assert!(market.best(&request, &qu(11, 1000)).unwrap().0.is_none());
    bound.attained = true;
    assert!(bound.verify(&market, &request).is_err());
    bound.attained = false;
    bound.witness.as_mut().unwrap().sizing.steps[2].lots = Q::from_u64(34);
    assert!(bound.verify(&market, &request).is_err());
    let mut bound = market.threshold(&request).unwrap();
    bound.upper.prices[1] = Q::zero();
    assert!(bound.verify(&market, &request).is_err());
    let mut shared = anchored();
    shared[3].resource = 0;
    let aliased = Market::new(4, shared).unwrap();
    assert!(aliased.threshold(&request).unwrap().witness.is_none());
}

#[test]
fn a_binding_intermediate_charge_can_be_attainable() {
    // At precisely 1/3 the sale of two pays for one. Any additional
    // charge breaks the relay although the complete circuit earns one.
    let books = vec![
        Ladder {
            from: 0,
            to: 1,
            resource: 0,
            side: Side::Sell,
            levels: vec![receipt(1, Q::one(), Q::from_u64(2), 1, 1)],
        },
        Ladder {
            from: 1,
            to: 0,
            resource: 1,
            side: Side::Buy,
            levels: vec![receipt(2, Q::one(), Q::from_u64(2), 1, 1)],
        },
    ];
    let market = Market::new(2, books).unwrap();
    let request = dollars();
    let solution = market.threshold(&request).unwrap();
    solution.verify(&market, &request).unwrap();
    assert!(solution.rate == qu(1, 3) && solution.attained);
    assert!(solution.witness.as_ref().unwrap().sizing.gain == Q::one());
}

#[test]
fn potentials_cover_every_edge_and_wealth_controls_the_lot_choice() {
    let mut arcs = links();
    let mut proof = separate_conversions(3, &arcs).unwrap();
    assert!(proof.product == qu(611235, 587443));
    proof.verify(3, &arcs).unwrap();
    let route = [0, 1, 2];
    let at = |q: Option<&Q>| size_circuit(&arcs, &route, q).unwrap();
    assert!(at(Some(&qu(20, 100_000))).is_none());
    let large = at(None).unwrap();
    assert!(large.gain == qu(6531, 100_000_000));
    assert!(large.steps[0].paid == qu(161259, 100_000_000));
    assert!(large.steps[1].delivered == qu(42, 1000));
    assert!(large.steps[2].delivered == qu(16779, 10_000_000));
    assert!(large.steps[0].delivered.sub(&large.steps[1].paid) == qu(21, 100000));
    let small = at(Some(&qu(1, 1000))).unwrap();
    assert!(small.gain.is_positive() && small.steps[1].delivered == qu(26, 1000));
    assert!(large.verify(&arcs, &route, Some(&qu(1, 1000))).is_err());
    let old = proof.potentials[0].clone();
    proof.potentials[0] = old.add(&Q::one());
    assert!(proof.verify(3, &arcs).is_err());
    proof.potentials[0] = old;
    assert!(proof.verify(3, &arcs[1..]).is_err());
    arcs[1].resource = arcs[2].resource;
    assert!(large.verify(&arcs, &route, None).is_err());
    assert!(size_circuit(&arcs, &route, None).is_err());
    arcs[1].resource = 1;
    arcs[2].exchange.receive = q_pos_from_q(&qu(700, 200_000_000)).unwrap();
    assert!(proof.verify(3, &arcs).is_err());
    let no = separate_conversions(3, &arcs).unwrap();
    assert!(no.circuit.is_empty());
    assert!(size_circuit(&arcs, &route, None).unwrap().is_none());
}

#[test]
fn exact_sizing_matches_the_whole_attainable_terminal_lattice() {
    let arcs = links();
    for count in [6, 8, 14, 25, 41, 42] {
        let cash = qu(39 * count, 1_000_000);
        let best = size_circuit(&arcs, &[0, 1, 2], Some(&cash)).unwrap();
        // Independent integer calculation in 10⁻⁸ ETH, 10⁻⁵ INR and
        // 10⁻⁴ SOL, enumerating even the non-round-trip remainders.
        let mut gross = Q::zero();
        for last in 56_u64..=420 {
            let middle = last.div_ceil(10);
            let first = (middle * 587443).div_ceil(153);
            if first <= 3900 * count {
                let gain = qu(last * 799, 200_000_000).sub(&qu(first, 100_000_000));
                gross = gross.max(&gain);
            }
        }
        match best {
            Some(result) => assert!(result.gain == gross),
            None => assert!(gross.is_zero()),
        }
    }
}
