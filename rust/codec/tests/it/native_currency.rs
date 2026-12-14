//! Units published in native contract fields survive into the general domain model.

use exact::schema::ParamValue;
use serde_json::Value;
use view::Event;

#[test]
fn kalshi_fixed_point_dollar_notional_retains_the_published_us_dollar_unit() {
    let fixture: Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/kalshi/catalog/rest_market_binary_strike.json"
    ))
    .expect("actual recorded response");
    let mut payload = fixture["payload"].clone();
    let declared = codec::declared_frame(
        "kalshi",
        "rest/markets",
        "",
        1,
        &serde_json::to_vec(&payload).expect("original payload"),
    )
    .expect("native catalog");
    let listings: Vec<_> = declared
        .iter()
        .filter_map(|event| {
            if let Event::ListingDeclared { params, .. } = event {
                Some(params)
            } else {
                None
            }
        })
        .collect();
    assert!(!listings.is_empty());
    assert!(listings.iter().all(|params| params.iter().any(|parameter|
        parameter.quantity.id().code() == b"quote_currency" && matches!(&parameter.value,
            ParamValue::Asset { asset } if asset.id().registry() == b"asset" && asset.id().code() == b"USD"))));

    for market in payload["markets"].as_array_mut().expect("markets") {
        market
            .as_object_mut()
            .expect("market object")
            .remove("notional_value_dollars");
    }
    let without_notional = codec::declared_frame(
        "kalshi",
        "rest/markets",
        "",
        1,
        &serde_json::to_vec(&payload).expect("missing unit control"),
    )
    .expect("partial catalog");
    assert!(
        without_notional.iter().all(|event| {
            if let Event::ListingDeclared { params, .. } = event {
                params
                    .iter()
                    .all(|parameter| parameter.quantity.id().code() != b"quote_currency")
            } else {
                true
            }
        }),
        "no downstream USD fallback when the native dimensional field is absent"
    );
}
