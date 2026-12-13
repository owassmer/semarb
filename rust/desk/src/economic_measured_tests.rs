//! Public ContractDetails replies from the v228 option population.
//! Each JSON line preserves a complete binary frame. Its other fields
//! are independent observations for the receipt-to-law check.
use super::*;
use crate::economic::fixing::Support;
use exact::certificate::{
    check_multi_basis_payoff_infimum, UnderlyingDomain, Verdict, WitnessKind,
};
use exact::payout::measured::joint_basis;

#[derive(serde::Deserialize)]
struct Receipt {
    key: String,
    cid: u64,
    event: bool,
    strike: i64,
    data: Vec<u8>,
}

fn recorded_series() -> (Fold, Vec<Listing>) {
    let mut f = Fold::declared().expect("checked-in declarations");
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for source in intake::provenance::load_scoped_bundle(&dir, |name| name == "ibkr")
        .unwrap()
        .frames
    {
        append(&mut f, &source.origin, &source.channel, "", source.payload);
    }
    let mut rows = Vec::new();
    for line in include_str!("economic/fixtures/option-series.jsonl").lines() {
        let mut row = serde_json::from_str::<Receipt>(line).unwrap();
        append(
            &mut f,
            "ibkr",
            "tws/v228",
            "",
            std::mem::take(&mut row.data),
        );
        rows.push(row);
    }
    let view = f.view();
    let options = rows
        .iter()
        .map(|r| {
            let l = view.resolved_listing_by_code("ibkr", &r.key).unwrap();
            assert!(l.params.iter().any(|p| p.quantity.id().code() == b"con_id"
            && matches!(&p.value, ParamValue::Scalar { value } if value == &Q::from_u64(r.cid))));
            let s = settlement(view, &l).unwrap();
            let m = s.measured.as_ref().unwrap();
            let raw = number_q(&r.strike.to_string());
            let knot = if r.event {
                raw
            } else {
                raw.mul(&Q::from_u64(10))
            };
            assert!(m.normal.piece.start_knot == knot);
            assert!(m.normal.amount(&knot.sub(&Q::one())).is_zero());
            if r.event {
                assert!(s.binary_unit().unwrap() == &Q::one());
                assert!(m.normal.amount(&knot) == Q::one());
                assert!(m.normal.amount(&knot.add(&Q::one())) == Q::one());
                assert!(m.delayed == Some((10, Q::zero())));
                assert!(s.contains(&number_q("0.45")));
                assert!(!s.contains(&number_q("1.01")));
            } else {
                assert!(s.binary_unit().is_err() && s.full.is_none());
                assert!(m.normal.amount(&knot).is_zero());
                assert!(m.normal.amount(&knot.add(&Q::one())) == number_q("10"));
                assert!(m.payment_business_days == Some(1));
                assert!(s.contains(&number_q("10000000000000.5")));
            }
            assert!(!s.contains(&number_q("-1")));
            l
        })
        .collect();
    (f, options)
}

#[test]
fn fixing_equality_contingencies_and_signed_series_identity() {
    let (fold, listings) = recorded_series();
    let v = fold.view();
    let laws = listings
        .iter()
        .map(|l| settlement(v, l).unwrap())
        .collect::<Vec<_>>();
    let events = Support::new(&laws[..4]).unwrap();
    // April at zero, January negative. April's -500000 and 50000
    // thresholds must use the same first report as April's zero.
    let row = |a, b, c, d| [a, b, c, d].map(Q::from_u64);
    assert!(events.accepts(&row(1, 0, 1, 0), false));
    assert!(events.accepts(&row(0, 1, 1, 0), false));
    assert!(!events.accepts(&row(1, 1, 0, 0), false));
    assert!(events.accepts(&row(1, 1, 0, 0), true));
    assert!(!events.accepts(&row(1, 1, 2, 0), true));
    let a = &listings[0];
    let (term, spec) = v.public_spec(a).unwrap().unwrap();
    assert_eq!(term.id, "ibkr.ecnfp_call");
    for field in [
        b"strike".as_slice(),
        b"contract_size",
        b"price_magnifier",
        b"underlying_conid",
        b"strike_unit",
    ] {
        let mut forged = a.clone();
        let p = forged
            .params
            .iter_mut()
            .find(|p| p.quantity.id().code() == field)
            .unwrap();
        p.value = ParamValue::Scalar {
            value: Q::from_u64(17),
        };
        assert!(settlement(v, &forged).is_err());
        if field != b"strike" {
            assert!(spec.award(&forged).is_err());
        }
    }
    let mut stale = a.clone();
    stale.records.clear();
    assert!(settlement(v, &stale).is_err());
}

#[test]
fn calls_share_one_continuous_index_across_forecast_factors() {
    let (fold, listings) = recorded_series();
    let v = fold.view();
    let calls = &listings[4..];
    let laws = calls
        .iter()
        .map(|l| settlement(v, l).unwrap())
        .collect::<Vec<_>>();
    let factors = calls
        .iter()
        .zip(&laws)
        .enumerate()
        .map(|(i, (l, s))| NativeFactor {
            grading: None,
            id: i.to_string(),
            claims: vec![scoped_key(l.agreement.id())],
            asset: scoped_key(s.asset.id()),
            authority: crate::economic::interval::evidence(v, l).unwrap(),
            outcomes: vec![vec![if i == 0 { "1/3" } else { "3001/3" }.into()]],
        })
        .collect();
    let proposal = NativeDomain {
        factors,
        rows: vec![vec![0, 0]],
    };
    let corpus = Corpus::from_view(v);
    assert!(native_domain(v, &corpus, &proposal).unwrap() == proposal);
    let mut wrong = proposal.clone();
    wrong.factors[1].outcomes[0][0] = "1000".into();
    assert!(native_domain(v, &corpus, &wrong).is_err());
    let mut unsigned = proposal;
    unsigned.factors[1].authority.clear();
    assert!(native_domain(v, &corpus, &unsigned).is_err());
    let hi = &laws[0].measured.as_ref().unwrap().normal;
    let lo = &laws[1].measured.as_ref().unwrap().normal;
    let bound = |legs: &[_]| {
        check_multi_basis_payoff_infimum(&[joint_basis(UnderlyingDomain::NonNegative, legs)])
    };
    assert!(matches!(
        bound(&[hi.scale(&number_q("-1"))]),
        Verdict::Refuted {
            kind: WitnessKind::RightTailRay,
            ..
        }
    ));
    assert!(
        matches!(bound(&[hi.scale(&number_q("-1")),lo.clone()]), Verdict::Established{checked} if checked.is_zero())
    );
    assert!(
        matches!(bound(&[hi.clone(),lo.scale(&number_q("-1"))]), Verdict::Established{checked} if checked==number_q("-1000"))
    );
    assert!(matches!(
        bound(&[hi.scale(&number_q("-2")), lo.clone()]),
        Verdict::Refuted {
            kind: WitnessKind::RightTailRay,
            ..
        }
    ));
}

#[test]
fn a_non_knot_close_grades_the_whole_series_without_rewriting_cash() -> Result<(), String> {
    // Cboe daily index histories. 12/01/2026 is an observed, non-knot
    // report used to probe the recorded 12/14 series, not its settlement.
    // https://cdn.cboe.com/api/global/us_indices/daily_prices/SPX_History.csv
    // https://cdn.cboe.com/api/global/us_indices/daily_prices/XSP_History.csv
    let (fold, listings) = recorded_series();
    let v = fold.view();
    let calls = &listings[4..];
    let d = intake::forecast::measured::project(v, calls, &[])?;
    d.verify_grading(v, None)?;
    let spx = number_q("7404.200000");
    let xsp = number_q("740.420000");
    let cash = calls
        .iter()
        .map(|l| {
            let law = settlement(v, l).unwrap();
            law.measured.unwrap().normal.amount(&spx)
        })
        .collect::<Vec<_>>();
    assert!(cash[0] == xsp.sub(&Q::from_u64(480)).mul(&Q::from_u64(100)));
    assert!(cash[0] == Q::from_u64(26042) && cash[1] == Q::from_u64(27042));
    let seq = v.cut_u64();
    let receipts = [
        Some((seq, cash[0].clone())),
        Some((seq + 1, cash[1].clone())),
    ];
    let partial = d.observed(&receipts, seq + 1)?;
    let final_grade = d.observed(&receipts, seq + 2)?;
    assert_eq!(partial.release, None);
    assert_eq!(final_grade.release, Some(seq + 1));
    assert_eq!(final_grade.rows.len(), 1);
    let r = final_grade.rows[0];
    assert!(partial.rows.contains(&r));
    let outcomes = d.payouts()?;
    let bounds = d.cash_bounds()?;
    assert!(outcomes[r] != cash);
    for (cell, value) in bounds[r].iter().zip(&cash) {
        assert!(q_lt(&cell.low, value));
        assert!(cell.high.is_none());
        assert!(cell.adverse(Side::Sell).is_err());
    }
    // Both figures can be in the same cell and still be incompatible.
    let mut wrong = receipts.clone();
    wrong[1] = Some((seq + 1, Q::from_u64(27043)));
    assert_eq!(d.observed(&wrong, seq + 1)?.rows, partial.rows);
    assert!(d.observed(&wrong, seq + 2).is_err());
    assert!(receipts[1] == Some((seq + 1, Q::from_u64(27042))));
    let mut forged = d.clone();
    let index = forged.rows[r][0];
    let map = forged.factors[0].grading.as_mut().unwrap();
    map.cells[index].as_mut().unwrap().slope = Some("1".into());
    assert!(forged.verify_grading(v, None).is_err());
    let mut extra = d.clone();
    extra.rows.push(vec![0; 2]);
    assert!(extra.verify_grading(v, None).is_err());
    let mut stripped = d.clone();
    for f in &mut stripped.factors {
        f.grading = None;
    }
    assert!(stripped.verify_grading(v, None).is_err());
    let mut stale = d;
    stale.factors[0].grading.as_mut().unwrap().records.push(seq);
    assert!(stale.verify_grading(v, None).is_err());
    Ok(())
}

#[test]
fn a_signed_ruling_is_jointly_scored_only_after_all_components() -> Result<(), String> {
    let (fold, listings) = recorded_series();
    let v = fold.view();
    let april = [
        listings[0].clone(),
        listings[2].clone(),
        listings[3].clone(),
    ];
    let d = intake::forecast::measured::project(v, &april, &[])?;
    d.verify_grading(v, None)?;
    let review = d.determination_row().ok_or("missing authorized ruling")?;
    let at = v.cut_u64();
    let mut receipts = [
        Some((at, Q::one())),
        Some((at + 1, Q::one())),
        Some((at + 2, Q::zero())),
    ];
    let before = d.observed(&receipts, at + 2)?;
    assert!(before.rows.contains(&review) && before.rows.len() > 1);
    assert_eq!(before.release, None);
    let ordinary = d.observed(&receipts, at + 3)?;
    assert_eq!(ordinary.release, Some(at + 2));
    assert_eq!(ordinary.rows.len(), 1);
    assert!(!ordinary.rows.contains(&review));
    for q in [Q::zero(), number_q("0.45")] {
        receipts[1] = Some((at + 1, q));
        let after = d.observed(&receipts, at + 2)?;
        assert_eq!(after.rows, [review]);
        assert_eq!(after.release, None);
        assert_eq!(d.observed(&receipts, at + 3)?.release, Some(at + 2));
    }
    let cells = d.cash_bounds()?;
    assert!(cells[review]
        .iter()
        .all(|c| c.low.is_zero() && c.high == Some(Q::one())));
    receipts[1] = Some((at + 1, number_q("1.01")));
    assert!(d.observed(&receipts, at + 2).is_err());
    assert!(intake::forecast::measured::project(v, &listings[..2], &[]).is_err());
    Ok(())
}
