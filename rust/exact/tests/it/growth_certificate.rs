use exact::certificate::{RejectReason, Verdict, WitnessKind};
use exact::growth_certificate::{
    check_growth, GrowthCertificate, GrowthProblem, ProjectedCredalDomain,
};
use exact::logarithm::log_interval;
use exact::num::{Cmp, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;

fn q(n: u64, d: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap())
}
fn lower(x: &Q, terms: u64) -> Q {
    match log_interval(x, terms) {
        Opt::Some { value } => value.lower,
        Opt::None => panic!("positive"),
    }
}
fn control() -> (GrowthProblem, GrowthCertificate) {
    let reference = vec![q(3, 2), q(3, 4)];
    let probability_dual =
        vec![q(1, 2).mul(&lower(&reference[0], 8).add(&lower(&reference[1], 8)))];
    (
        GrowthProblem {
            portfolio_a: vec![vec![Q::one(), Q::one()]],
            portfolio_b: vec![Q::one()],
            credal: ProjectedCredalDomain {
                a: vec![vec![Q::one()]],
                b: vec![Q::one()],
                projection: vec![vec![q(1, 2)], vec![q(1, 2)]],
            },
            bankroll: PosQ::one(),
            base_cash: vec![Q::one(), Q::one()],
            fixed_cost: vec![Q::zero(), Q::zero()],
            cash_flow: vec![vec![Q::one(), Q::zero()], vec![q(1, 2).neg(), Q::zero()]],
            unit_cost: vec![vec![Q::zero(), Q::zero()], vec![Q::zero(), Q::zero()]],
            continuation: vec![Q::zero(), Q::zero()],
        },
        GrowthCertificate {
            candidate: vec![q(1, 2), q(1, 2)],
            reference,
            probability_dual,
            adverse_lifts: vec![vec![Q::one()]],
            mixture: vec![Q::one()],
            portfolio_dual: vec![Q::zero()],
            log_terms: 8,
            maximum_gap: q(3, 1_000_000_000_000),
        },
    )
}

#[test]
fn nonlinear_control_is_checked_on_the_returned_runtime_bracket() {
    let (problem, certificate) = control();
    let Verdict::Established { checked } = check_growth(&problem, &certificate) else {
        panic!("control")
    };
    assert!(matches!(checked.lower.compare(&q(58, 1000)), Cmp::Greater));
    assert!(matches!(
        checked.gap.compare(&q(3, 1_000_000_000_000)),
        Cmp::Less
    ));
    assert!(checked.candidate_wealth == vec![q(3, 2), q(3, 4)]);
}

#[test]
fn forged_probability_and_portfolio_duals_are_refuted() {
    let (problem, mut certificate) = control();
    certificate.probability_dual[0] = Q::one();
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            ..
        }
    ));
    let (problem, mut certificate) = control();
    certificate.portfolio_dual[0] = Q::one();
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            ..
        }
    ));
}

#[test]
fn zero_probability_does_not_remove_a_solvency_world() {
    let (mut problem, certificate) = control();
    problem.credal.projection = vec![vec![Q::one()], vec![Q::zero()]];
    problem.fixed_cost[1] = q(2, 1);
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Refuted {
            kind: WitnessKind::NonPositiveWealth,
            ..
        }
    ));
}

#[test]
fn costs_are_recomputed_and_reference_is_not_candidate_wealth() {
    let (mut problem, certificate) = control();
    problem.fixed_cost[0] = q(1, 10);
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Refuted {
            kind: WitnessKind::LpDualInfeasible,
            ..
        }
    ));
    let (problem, mut certificate) = control();
    certificate.reference[0] = Q::zero();
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Rejected {
            reason: RejectReason::LogDomain
        }
    ));
}

#[test]
fn auxiliary_lift_coordinates_are_not_outcomes() {
    let (mut problem, mut certificate) = control();
    problem.credal = ProjectedCredalDomain {
        a: vec![vec![Q::one(), Q::one()]],
        b: vec![Q::one()],
        projection: vec![vec![q(1, 2), Q::zero()], vec![q(1, 2), Q::one()]],
    };
    certificate.probability_dual = vec![lower(&q(3, 4), certificate.log_terms)];
    certificate.adverse_lifts = vec![vec![Q::zero(), Q::one()]];
    certificate.maximum_gap = Q::one();
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Established { .. }
    ));
    certificate.adverse_lifts[0] = vec![Q::one(), Q::one()];
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Refuted {
            kind: WitnessKind::LpPrimalEquality,
            ..
        }
    ));
}

#[test]
fn gap_and_projected_probability_are_checked() {
    let (problem, mut certificate) = control();
    certificate.maximum_gap = Q::zero();
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Rejected {
            reason: RejectReason::GrowthGapTooWide
        }
    ));
    let (mut problem, mut certificate) = control();
    problem.credal.projection[0][0] = q(3, 2);
    certificate.probability_dual[0] = q(100, 1).neg();
    certificate.maximum_gap = q(1000, 1);
    assert!(matches!(
        check_growth(&problem, &certificate),
        Verdict::Rejected {
            reason: RejectReason::InvalidProbabilityLaw
        }
    ));
}

/// Complete offer-side dimensions of the retained PMUS book. The $0.0001 per-contract
/// charge is an explicit benchmark scenario, not a claim about that venue's rounded fees.
/// K is the whole binary simplex; no forecast is inferred from the book.
#[cfg(not(debug_assertions))]
fn retained_book_scope() -> (GrowthProblem, GrowthCertificate) {
    let source: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json"
    ))
    .expect("retained book JSON");
    let offers = source["payload"]["marketData"]["offers"]
        .as_array()
        .expect("offers");
    let read = |value: &serde_json::Value| {
        exact::decimal::read(
            value.as_str().expect("decimal string").as_bytes(),
            exact::decimal::Exponents::None,
        )
        .expect("exact decimal")
    };
    let levels = offers.len();
    let columns = 2 * levels + 1;
    let mut prices = Vec::new();
    let mut depths = Vec::new();
    for offer in offers {
        prices.push(read(&offer["px"]["value"]));
        depths.push(read(&offer["qty"]));
    }
    let fee = q(1, 10_000);
    let mut a = vec![vec![Q::zero(); columns]; levels + 1];
    let mut b = depths.clone();
    b.push(Q::one());
    let mut cash_flow = vec![vec![Q::zero(); columns]; 2];
    let mut unit_cost = vec![vec![Q::zero(); columns]; 2];
    let mut candidate = vec![Q::zero(); columns];
    for j in 0..levels {
        a[j][j] = Q::one();
        a[j][levels + j] = Q::one();
        a[levels][j] = prices[j].add(&fee);
        cash_flow[0][j] = Q::one().sub(&prices[j]);
        cash_flow[1][j] = prices[j].neg();
        unit_cost[0][j] = fee.clone();
        unit_cost[1][j] = fee.clone();
        candidate[levels + j] = depths[j].clone();
    }
    a[levels][2 * levels] = Q::one();
    let quantity = depths[0].min(&q(1, 10));
    candidate[0] = quantity.clone();
    candidate[levels] = depths[0].sub(&quantity);
    let paid = prices[0].add(&fee).mul(&quantity);
    candidate[2 * levels] = Q::one().sub(&paid);
    let wealth = vec![Q::one().add(&quantity).sub(&paid), Q::one().sub(&paid)];
    let terms = 4;
    for value in &wealth {
        let Opt::Some { value: interval } = log_interval(value, terms) else {
            panic!("positive wealth")
        };
        assert!(matches!(
            interval
                .upper
                .sub(&interval.lower)
                .compare(&q(3, 1_000_000_000_000)),
            Cmp::Less
        ));
    }
    let probability_dual = vec![lower(&wealth[1], terms)];
    (
        GrowthProblem {
            portfolio_a: a,
            portfolio_b: b,
            credal: ProjectedCredalDomain {
                a: vec![vec![Q::one(), Q::one()]],
                b: vec![Q::one()],
                projection: vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]],
            },
            bankroll: PosQ::one(),
            base_cash: vec![Q::one(), Q::one()],
            fixed_cost: vec![Q::zero(), Q::zero()],
            cash_flow,
            unit_cost,
            continuation: vec![Q::zero(), Q::zero()],
        },
        GrowthCertificate {
            candidate,
            reference: wealth,
            probability_dual,
            adverse_lifts: vec![vec![Q::zero(), Q::one()]],
            mixture: vec![Q::one()],
            portfolio_dual: vec![Q::zero(); levels + 1],
            log_terms: terms,
            maximum_gap: q(1, 10),
        },
    )
}

#[cfg(not(debug_assertions))]
struct BenchmarkRatio<'a>(&'a Q);

#[cfg(not(debug_assertions))]
impl std::fmt::Display for BenchmarkRatio<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        fn magnitude(
            value: &exact::num::Mag,
            formatter: &mut std::fmt::Formatter<'_>,
        ) -> std::fmt::Result {
            let ten = PosMag::from_u64(10).expect("ten");
            let mut current = value.clone();
            let mut digits = Vec::new();
            while !current.is_zero() {
                let split = current.div_rem(&ten);
                let digit = u8::try_from(split.rem.limb_at(0)).expect("digit");
                digits.push(b'0' + digit);
                current = split.quot;
            }
            if digits.is_empty() {
                return formatter.write_str("0");
            }
            digits.reverse();
            formatter.write_str(std::str::from_utf8(&digits).expect("decimal digits"))
        }
        match self.0 {
            Q::Zero => formatter.write_str("0"),
            Q::Of { sign, size } => {
                if matches!(sign, Sign::Neg) {
                    if let Err(error) = formatter.write_str("-") {
                        return Err(error);
                    }
                }
                if let Err(error) = magnitude(size.numer().as_mag(), formatter) {
                    return Err(error);
                }
                if let Err(error) = formatter.write_str("/") {
                    return Err(error);
                }
                magnitude(size.denom().as_mag(), formatter)
            }
        }
    }
}

#[test]
#[ignore = "explicit release-mode latency measurement; reports evidence, not a machine-independent gate"]
#[cfg(not(debug_assertions))]
fn growth_verifier_latency() {
    let samples = match std::env::var("SEMARB_GROWTH_BENCH_SAMPLES") {
        Ok(value) => value.parse::<usize>().expect("sample count"),
        Err(std::env::VarError::NotPresent) => 10_000,
        Err(std::env::VarError::NotUnicode(_)) => panic!("sample count must be a decimal integer"),
    };
    assert!(samples >= 1000, "p99.9 requires at least 1000 samples");
    fn cpu_ns() -> u128 {
        let now = rustix::time::clock_gettime(rustix::time::ClockId::ThreadCPUTime);
        u128::try_from(now.tv_sec).expect("seconds") * 1_000_000_000
            + u128::try_from(now.tv_nsec).expect("nanoseconds")
    }
    for (label, (problem, certificate)) in [
        ("PortfolioCertificateControl", control()),
        (
            "PMUS_all_14_offer_levels_declared_fee_0_0001_cash_per_contract",
            retained_book_scope(),
        ),
    ] {
        let Verdict::Established { checked } = check_growth(&problem, &certificate) else {
            panic!("benchmark certificate must establish before timing")
        };
        println!("growth_case={label} outcomes={} portfolio_rows={} portfolio_columns={} lift_columns={} log_terms={} lower={} upper={} gap={}",
            problem.base_cash.len(), problem.portfolio_a.len(), certificate.candidate.len(),
            problem.credal.projection[0].len(), certificate.log_terms,
            BenchmarkRatio(&checked.lower), BenchmarkRatio(&checked.upper), BenchmarkRatio(&checked.gap));
        let mut cpu = Vec::with_capacity(samples);
        let mut wall = Vec::with_capacity(samples);
        for _ in 0..samples {
            let start_wall = std::time::Instant::now();
            let start_cpu = cpu_ns();
            let result = std::hint::black_box(check_growth(
                std::hint::black_box(&problem),
                std::hint::black_box(&certificate),
            ));
            cpu.push(cpu_ns() - start_cpu);
            wall.push(start_wall.elapsed().as_nanos());
            assert!(matches!(result, Verdict::Established { .. }));
        }
        cpu.sort_unstable();
        wall.sort_unstable();
        println!("growth_latency={label} samples={samples} cpu_ns_p50={} cpu_ns_p99={} cpu_ns_p999={} wall_ns_p50={} wall_ns_p99={} wall_ns_p999={}",
            cpu[samples / 2], cpu[samples * 99 / 100], cpu[samples * 999 / 1000],
            wall[samples / 2], wall[samples * 99 / 100], wall[samples * 999 / 1000]);
    }
}
