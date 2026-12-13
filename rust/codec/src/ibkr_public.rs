//! Broker-published contract identities. A complex quote may combine exchanges;
//! only its constituent declarations, never its prices, reach native listings.
use crate::{
    ibkr::contract_agreement,
    num::{parse_q_value, unix_secs_instant},
    DecodeError,
};
use exact::{
    name::{Agreement, Quantity, Scoped, Source},
    num::Q,
    schema::{Param, ParamValue},
    text::Text,
};
use serde_json::Value;
use std::collections::BTreeSet;
use view::{Event, RetainedSourceDocument};

const ORIGIN: &str = "ibkr-public";
pub const ROUTE: &str = "rest/prediction/contract/list";

fn param(key: &str, value: ParamValue) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(b"term", key.as_bytes())),
        value,
    }
}
fn label(key: &str, value: &str) -> Param {
    param(
        key,
        ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(key.as_bytes(), value.as_bytes())),
        },
    )
}
fn integer(key: &str, v: i32) -> Param {
    param(
        key,
        ParamValue::Scalar {
            value: Q::from_u64(u64::from(v.unsigned_abs())),
        },
    )
}

pub fn decode(channel: &str, account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let error = |why: &str| DecodeError::new(ORIGIN, channel, why);
    let tokens = channel.split(':').collect::<Vec<_>>();
    let [ROUTE, venue @ "FORECASTX", raw] = tokens.as_slice() else {
        return Err(error("expected public ForecastEx product route"));
    };
    let product = raw
        .parse::<i32>()
        .map_err(|_| error("invalid product id"))?;
    if product <= 0 || product.to_string() != *raw || !account.is_empty() {
        return Err(error("invalid public identity"));
    }
    let mut page: Value =
        serde_json::from_slice(payload).map_err(|_| error("invalid contract-list JSON"))?;
    // Only these fields on the merged quote row are transient. Never strip
    // names recursively: an issuer condition can itself refer to a price.
    for row in page["complex_contracts"]
        .as_array_mut()
        .ok_or_else(|| error("missing complex_contracts"))?
    {
        let fields = row
            .as_object_mut()
            .ok_or_else(|| error("invalid quote row"))?;
        for name in ["ask_yes", "ask_no", "bid_yes", "bid_no", "open_interest"] {
            fields.remove(name);
        }
    }
    let declaration = serde_json::to_vec(&page).map_err(|_| error("contract projection"))?;
    let rows = page["complex_contracts"]
        .as_array()
        .expect("validated rows");
    let url=format!("https://www.interactivebrokers.com/tws.proxy/public/forecasttrader/prediction/contract/list?conid={product}&exchange=FORECASTX");
    let source = Source::of(Scoped::of(b"ibkr public contract list", url.as_bytes()));
    // Co-received at the same original sequence. Only the structural
    // document is cited by contracts. Raw quote revisions are independent
    // immutable receipts, not an unordered amendment of that document.
    let mut receipt_key = url.into_bytes();
    receipt_key.extend_from_slice(view::source::sha256_digest(payload).bytes());
    let receipt = Source::of(Scoped::of(b"ibkr public contract receipt", &receipt_key));
    let mut events = vec![
        RetainedSourceDocument::from_bytes(source.clone(), declaration).into_event(),
        RetainedSourceDocument::from_bytes(receipt, payload.to_vec()).into_event(),
    ];
    let series = Agreement::of(Scoped::of(b"ibkr FORECASTX product", raw.as_bytes()));
    events.push(Event::AgreementTerms {
        agreement: series.clone(),
        params: vec![integer("product_conid", product), label("exchange", venue)],
    });
    let mut ids = BTreeSet::new();
    let mut groups = BTreeSet::new();
    for row in rows {
        let contracts = row["contracts"]
            .as_array()
            .ok_or_else(|| error("missing contracts"))?;
        for c in contracts {
            let exchange = c["exchange"]
                .as_str()
                .ok_or_else(|| error("missing exchange"))?;
            if exchange != "FORECASTX" {
                continue;
            }
            let id = |field: &str| {
                let n = c[field]
                    .as_i64()
                    .filter(|n| *n > 0)
                    .ok_or_else(|| error(field))?;
                i32::try_from(n).map_err(|_| error(field))
            };
            if id("product_conid")? != product {
                return Err(error("wrong native product"));
            }
            let underlying = id("underlying_conid")?;
            let last = c["last_trade_time"]
                .as_i64()
                .filter(|v| *v > 0)
                .ok_or_else(|| error("invalid last trade time"))?;
            let question = c["question"]
                .as_str()
                .filter(|q| !q.trim().is_empty())
                .ok_or_else(|| error("missing question"))?;
            let expiry = row["expiration"]
                .as_str()
                .filter(|s| !s.is_empty())
                .ok_or_else(|| error("missing expiry"))?;
            let measured = row["measured_period"]
                .as_str()
                .filter(|s| !s.is_empty())
                .ok_or_else(|| error("missing measured period"))?;
            let strike = c["strike_label"]
                .as_str()
                .ok_or_else(|| error("missing native strike label"))?;
            let key = serde_json::to_vec(&(
                exchange,
                product,
                underlying,
                expiry,
                measured,
                last,
                &row["condition_conid"],
                &row["settlement_conid"],
            ))
            .map_err(|_| error("calendar identity"))?;
            let group = Agreement::of(Scoped::of(b"ibkr event", &key));
            if groups.insert(key) {
                events.push(Event::AgreementTerms {
                    agreement: group.clone(),
                    params: vec![
                        param(
                            "series",
                            ParamValue::Agreement {
                                agreement: series.clone(),
                            },
                        ),
                        label("exchange", exchange),
                        integer("product_conid", product),
                        integer("underlying_conid", underlying),
                        label("measured period", measured),
                        label("expiration", expiry),
                        param(
                            "close time",
                            ParamValue::Instant {
                                value: unix_secs_instant("ibkr", last),
                            },
                        ),
                        param(
                            "contract list",
                            ParamValue::Source {
                                source: source.clone(),
                            },
                        ),
                    ],
                });
            }
            let yes = id("conid_yes")?;
            let no = id("conid_no")?;
            for (native, other, side) in [(yes, no, "YES"), (no, yes, "NO")] {
                if !ids.insert(native) {
                    return Err(error("duplicate native conid"));
                }
                let question_source = Source::of(Scoped::of(
                    b"ibkr contract question",
                    native.to_string().as_bytes(),
                ));
                let mut params = vec![
                    integer("paired conid", other),
                    label("side", side),
                    param(
                        "event",
                        ParamValue::Agreement {
                            agreement: group.clone(),
                        },
                    ),
                    param(
                        "question",
                        ParamValue::Inline {
                            source: question_source,
                            text: Text::from_bytes(question.as_bytes()),
                        },
                    ),
                    param(
                        "publication restricted",
                        ParamValue::Flag {
                            value: c["restricted"]
                                .as_bool()
                                .ok_or_else(|| error("missing restriction"))?,
                        },
                    ),
                    param(
                        "publication ready",
                        ParamValue::Flag {
                            value: row["ready"]
                                .as_bool()
                                .ok_or_else(|| error("missing readiness"))?,
                        },
                    ),
                ];
                if !strike.is_empty() {
                    params.push(label("strike label", strike));
                }
                let value = parse_q_value(ORIGIN, channel, "strike", &row["strike"])?;
                let (field, mode) = match strike.split_whitespace().collect::<Vec<_>>().as_slice() {
                    ["Above", _, ..] => ("floor strike", Some("greater")),
                    ["Below", _, ..] => ("cap strike", Some("less")),
                    ["At", "Least", _, ..] => ("floor strike", Some("greater_or_equal")),
                    _ => ("strike", None),
                };
                params.push(param(field, ParamValue::Scalar { value }));
                if let Some(tag) = mode {
                    params.push(label("strike type", tag));
                }
                events.push(Event::AgreementTerms {
                    agreement: contract_agreement(native),
                    params,
                });
            }
        }
    }
    // A merged page also lists strikes offered exclusively elsewhere.
    // Retain the complete document, but only bind its native constituents.
    if ids.is_empty() && !rows.is_empty() {
        return Err(error("page lacks requested venue"));
    }
    Ok(events)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quote_changes_are_receipts_not_amendments() {
        let raw = br#"{"product_name":"Daily High Temperature in Atlanta","category_id":"g138136","complex_contracts":[{"strike_label":"Above 50","expiration":"20261212","measured_period":"Dec12'26 10:59 PM ET","strike":50.0,"interval_type":"Daily","restricted":false,"ready":true,"ask_no":0.02,"bid_yes":0.98,"open_interest":0,"contracts":[{"conid_yes":954591520,"conid_no":954591525,"exchange":"FORECASTX","strike_label":"Above 50","underlying_conid":853047096,"product_conid":853047310,"restricted":false,"start_trade_time":1797026400,"last_trade_time":1797134340,"question":"Will the highest temperature in Atlanta exceed 50 F on December 12, 2026?"}]}]}"#;
        let read = |bytes: &[u8]| {
            let events = decode(
                "rest/prediction/contract/list:FORECASTX:853047310",
                "",
                bytes,
            )
            .expect("page");
            let Event::SourceServed { source, digest, .. } = &events[0] else {
                panic!("declaration")
            };
            let Event::SourceServed {
                source: receipt,
                body: Some(original),
                ..
            } = &events[1]
            else {
                panic!("receipt")
            };
            assert_eq!(original, bytes);
            (source.clone(), digest.clone(), receipt.clone())
        };
        let first = read(raw);
        let mut page: Value = serde_json::from_slice(raw).expect("original");
        page["complex_contracts"][0]["bid_yes"] = Value::from(0.45);
        page["complex_contracts"][0]["ask_yes"] = Value::from(0.50);
        let second = read(&serde_json::to_vec(&page).expect("quote update"));
        assert!(first.0 == second.0 && first.1 == second.1 && first.2 != second.2);
        page["complex_contracts"][0]["contracts"][0]["restricted"] = Value::Bool(true);
        let third = read(&serde_json::to_vec(&page).expect("restriction"));
        assert!(first.0 == third.0 && first.1 != third.1 && second.2 != third.2);
    }
}
