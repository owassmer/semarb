//! Real 3 Dec 2026 completed 1s closes plus trailing five-minute USD basis,
//! reconstructed by zs_intervention_panel.py, and publicly declared fixings.
use latent::factor::surface::{Region, Sample, Series, Window};
use latent::factor::Error;

const NS: u64 = 1_000_000_000;

#[test]
fn common_fixing_cells_have_no_independent_strike_noise() {
    let mut source = Series::default();
    let path = [
        52755.54, 52747.09, 52747.10, 52753.94, 52759.22, 52759.22, 52769.18, 52779.85, 52779.84,
        52789.28, 52805.15,
    ];
    for (j, x) in (1796296670..).zip(path) {
        source.append(j * NS, x).unwrap();
    }
    let samples: Vec<_> = (1796299140..1796299200)
        .map(|i| Sample {
            at_ns: i * NS,
            weight: 1.0,
        })
        .collect();
    let window = Window {
        lookback_ns: 10 * NS,
        min_span_ns: 8 * NS,
        max_gap_ns: 2 * NS,
    };
    let cut = 1796296680 * NS;
    let law = source.project(cut, &window, &samples).unwrap();
    assert_eq!(law.last_ns, cut - NS);
    assert!((law.mean - 52789.28).abs() < 1e-10);
    // Two KXBTC-26DEC0307 declarations on one underlying number.
    let interval = |a, b| Region {
        lower: Some(a),
        upper: Some(b),
        inside: true,
    };
    let a = interval(52_700.0, 52_799.99);
    let b = interval(52_800.0, 52_899.99);
    let p = law.probability(a).unwrap();
    let q = law.probability(b).unwrap();
    assert!(p * q > 0.0);
    let pmf = law.miss_distribution(&[a, b]).unwrap();
    assert_eq!(pmf[0], 0.0);
    assert!((pmf[1] - (p + q)).abs() < 1e-14);
    assert_eq!(pmf, law.miss_distribution(&[b, a]).unwrap());
    let not_a = Region { inside: false, ..a };
    let pmf = law.miss_distribution(&[a, not_a]).unwrap();
    assert!(pmf[0] == 0.0 && pmf[2] == 0.0 && (pmf[1] - 1.0).abs() < 1e-14);
    assert!(matches!(
        source.project(cut + 3 * NS, &window, &samples),
        Err(Error::StaleBook)
    ));
    assert!(matches!(
        source.append(cut, 52805.15),
        Err(Error::Chronology)
    ));
    assert!(matches!(
        law.probability(interval(52_800.0, 52_700.0)),
        Err(Error::Dimension)
    ));
}

#[test]
fn partially_seen_average_uses_only_observed_source_levels() {
    // KXXRP15M-26DEC030630-30, with 15 samples known at the guarded order cut.
    let mut s = Series::default();
    let levels = [
        0.8739, 0.8739, 0.8739, 0.8739, 0.8740, 0.8738, 0.8738, 0.8738, 0.8739, 0.8739, 0.8738,
        0.8738, 0.8738, 0.8738, 0.8738, 0.8739,
    ];
    for (i, x) in (1796297340..).zip(levels) {
        s.append(i * NS, x).unwrap();
    }
    let samples: Vec<_> = (1796297340..1796297400)
        .map(|i| Sample {
            at_ns: i * NS,
            weight: 1.0,
        })
        .collect();
    let w = Window {
        lookback_ns: 14 * NS,
        min_span_ns: 14 * NS,
        max_gap_ns: NS,
    };
    let law = s.project(1_796_297_354_660_717_000, &w, &samples).unwrap();
    assert_eq!(law.observed, 15);
    assert!((law.mean - 0.8738133333333332).abs() < 1e-14);
    let v = levels[..15]
        .windows(2)
        .map(|w| (w[1] - w[0]).powi(2))
        .sum::<f64>()
        / 14.0;
    let pairs: f64 = (1..=45)
        .flat_map(|a| (1..=45).map(move |b| f64::from(a.min(b))))
        .sum();
    assert!((law.variance - v * pairs / 3600.0).abs() < 1e-18);
}
