//! A Coinbase Derivatives (CDE) fill is priced cost plus commission: the account's FCM fee rate on
//! the fill's notional, plus the exchange's $0.10 and the clearing house's $0.01 per contract,
//! rounded to the cent. Held to Coinbase's own order previews: for each of the 11 contracts whose
//! preview details the commission's parts, the declared term, given the commission part the
//! preview states, adds the per-contract parts and rounds them to the total Coinbase states.
use exact::num::Q;
use exact::opt::Opt;
use serde_json::Value;
use view::{Event, FeeFormulaSpec, OrderFeeFoldSpec, RateSource};

fn q(text: &str) -> Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::UpTo { greatest: 64 }).expect("decimal")
}

fn pos(text: &str) -> exact::num::PosQ {
    match q(text) {
        Q::Of { sign: exact::num::Sign::Pos, size } => size,
        Q::Zero | Q::Of { sign: exact::num::Sign::Neg, .. } => panic!("positive"),
    }
}

fn term(id: &str) -> (view::TermScope, FeeFormulaSpec) {
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources/coinbase.json");
    let events = codec::terms::decode_venue_terms(&std::fs::read(source).expect("declaration")).expect("terms");
    events
        .iter()
        .find_map(|event| {
            if let Event::VenueTermDeclared(term) = event {
                if term.id == id {
                    if let view::VenueTermRule::FeeFormula(spec) = &term.rule {
                        return Some((term.scope.clone(), spec.clone()));
                    }
                }
            }
            None
        })
        .expect("the term is declared")
}

#[test]
fn a_cde_fill_costs_the_commission_plus_the_exchange_and_clearing_per_contract_to_the_cent() {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/coinbase/account/cde_order_previews.json");
    let fixture: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    let previews = fixture["payload"].as_array().expect("previews");
    assert!(previews.len() == 11);
    for (id, rate) in [("coinbase.cde_taker_fee", "taker_fee_rate"), ("coinbase.cde_maker_fee", "maker_fee_rate")] {
        let (scope, spec) = term(id);
        // Only a futures fill: the term is more specific than the account-tier term, which states no
        // product type.
        assert!(scope.when.len() == 1);
        let instantiated = view::terms::instantiate_fee_schedule(
            &spec,
            &OrderFeeFoldSpec::PerFill,
            &pos("0.01"),
            None,
            &|source| match source {
                RateSource::Const(value) => Ok(value.clone()),
                RateSource::AccountParam(name) if name == rate => Ok(q("0.001")),
                RateSource::AccountListingParam { .. } | RateSource::AccountParam(_) | RateSource::ListingParam(_) | RateSource::ListingParamScaled { .. } => {
                    Err("unexpected rate source")
                }
            },
        )
        .expect("the schedule instantiates");
        for preview in previews {
            let parts = &preview["reply"]["commission_detail_total"];
            let stated = |field: &str| q(parts[field].as_str().expect("a stated decimal"));
            assert!(stated("venue_commission") == q("0.1") && stated("clearing_commission") == q("0.01"));
            assert!(stated("regulatory_commission").is_zero());
            // One contract whose notional makes the rate's part the commission the preview states.
            let notional = stated("client_commission").mul(&q("1000"));
            let Opt::Some { value: fee } = exact::funding::spot_fill_fee(&instantiated.schedule, &q("1"), &q("1"), &notional) else {
                panic!("{} prices", preview["product_id"]);
            };
            let total = q(preview["reply"]["commission_total"].as_str().expect("total"));
            assert!(fee == total, "{} {id}", preview["product_id"]);
        }
    }
}
