//! Analytic and adversarial controls. Recorded-wire controls live in zstar.
use latent::factor::{Error, Exposure, Integration};
use std::collections::BTreeMap;

fn leg(p: f64, yes: bool, b: f64) -> Exposure {
    Exposure {
        yes: p,
        select_yes: yes,
        loadings: BTreeMap::from([(37, b)]),
    }
}
#[test]
fn one_shared_normal_matches_the_exact_orthant_law_and_its_complement() {
    // rho=1/2. P(X>0,Y>0)=1/4+asin(rho)/(2*pi)=1/3.
    let engine = Integration {
        pairs: 32_768,
        seed: 43,
    };
    let mut legs = [leg(0.5, true, 1.0), leg(0.5, true, 1.0)];
    let yes = engine.estimate(&legs, 0).unwrap();
    assert!((yes.probability - 1.0 / 3.0).abs() < 0.003);
    assert!((yes.independent - 0.25).abs() < 1e-14);
    assert_eq!(yes.shared_factors, 1);
    legs[1].select_yes = false;
    let no = engine.estimate(&legs, 0).unwrap();
    assert!((yes.probability + no.probability - 0.5).abs() < 1e-12);
    assert!((no.probability - 1.0 / 6.0).abs() < 0.003);
    legs.reverse();
    assert_eq!(engine.estimate(&legs, 0).unwrap(), no);
    legs[0].select_yes = true;
    legs[0].loadings.insert(37, -1.0);
    assert_eq!(engine.estimate(&legs, 0).unwrap(), no);
}

#[test]
fn every_miss_cut_matches_enumeration_and_long_baskets_keep_the_log_mass() {
    let engine = Integration {
        pairs: 64,
        seed: 77,
    };
    // The seven observed midpoints at the 02:33 pilot, with selected NO
    // mutations and a pinned YES. Only the control enumerates the joint rows.
    let p = [0.595, 0.705, 0.615, 0.805, 0.715, 0.750, 0.675, 1.0];
    let legs: Vec<_> = p
        .iter()
        .enumerate()
        .map(|(i, &x)| leg(x, i % 3 != 1, 0.0))
        .collect();
    for m in 0..legs.len() {
        let mut expected = 0.0;
        for mask in 0..1u32 << legs.len() {
            let mut prob = 1.0;
            let mut misses = 0;
            for (i, l) in legs.iter().enumerate() {
                let yes = mask & (1 << i) != 0;
                misses += usize::from(yes != l.select_yes);
                prob *= if yes { l.yes } else { 1.0 - l.yes };
            }
            if misses <= m {
                expected += prob;
            }
        }
        let result = engine.estimate(&legs, m).unwrap();
        assert!((expected - result.probability).abs() < 1e-12);
        assert_eq!(result.integration_se, 0.0);
    }
    let many = vec![leg(0.5, true, 0.0); 4096];
    let answer = engine.estimate(&many, 0).unwrap();
    assert!((answer.log_probability + 4096.0 * std::f64::consts::LN_2).abs() < 1e-9);
    assert!(engine.estimate(&[], 0).is_err());
    assert_eq!(engine.estimate(&legs, legs.len()), Err(Error::Dimension));
    assert_eq!(
        engine.estimate(&[leg(f64::NAN, true, 1.0)], 0),
        Err(Error::Numerical)
    );
    assert_eq!(
        engine.estimate(&[leg(0.5, true, f64::INFINITY)], 0),
        Err(Error::Numerical)
    );
}

#[test]
fn private_factor_axes_integrate_out_and_partial_support_does_not_alias_zero() {
    let engine = Integration {
        pairs: 128,
        seed: 7,
    };
    let mut legs = [
        leg(0.8, true, 0.4),
        leg(0.3, false, -0.7),
        leg(1.0, true, 0.0),
    ];
    let original = engine.estimate(&legs, 1).unwrap();
    legs.swap(0, 2);
    assert_eq!(engine.estimate(&legs, 1).unwrap(), original);
    legs[1].loadings = BTreeMap::from([(117, 20.0)]);
    let alone = engine.estimate(&legs, 1).unwrap();
    assert_eq!(alone.shared_factors, 0);
    assert_eq!(alone.probability, alone.independent);
    assert_ne!(alone.probability, original.probability);
    legs[0].select_yes = false;
    assert_eq!(engine.estimate(&legs, 0).unwrap().probability, 0.0);
}
