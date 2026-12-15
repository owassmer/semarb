//! Encode a conversion at the account boundary. A quote, a commit and an
//! inquiry are separate requests even when their replies share one schema.
use exact::num::Q;
use serde_json::Value;
use view::ConversionEndpointSpec;

pub enum Request<'a> {
    Quote { amount: &'a Q },
    Commit { trade_id: &'a str },
    Status { trade_id: &'a str },
}

pub struct Wire<'a> {
    pub method: &'static str,
    pub path: String,
    pub body: Option<Value>,
    pub reply_channel: &'a str,
}

/// The caller binds the pair and, for a commit, the trade ID to its authorized
/// account and recorded quote. The encoder never rounds a requested amount.
pub fn encode<'a>(
    route: &'a ConversionEndpointSpec,
    source: &str,
    target: &str,
    request: Request<'_>,
) -> Result<Wire<'a>, String> {
    if !route
        .pairs
        .iter()
        .any(|(from, to)| from == source && to == target)
    {
        return Err("undeclared conversion direction".into());
    }
    let mut body = serde_json::json!({
        (route.source_field.as_str()): source,
        (route.target_field.as_str()): target,
    });
    match request {
        Request::Quote { amount } => {
            let Q::Of { size, .. } = amount else {
                return Err("zero conversion amount".into());
            };
            if !amount.is_positive() {
                return Err("negative conversion amount".into());
            }
            body[&route.amount_field] =
                crate::order_wire::format_wire_decimal(amount, size, 0)?.into();
            Ok(Wire {
                method: "POST",
                path: route.quote_path.clone(),
                body: Some(body),
                reply_channel: &route.quote_channel,
            })
        }
        Request::Commit { trade_id } | Request::Status { trade_id } => {
            if trade_id.is_empty()
                || !trade_id
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"-_".contains(&b))
            {
                return Err("invalid conversion trade identifier".into());
            }
            let path = route.trade_path.replace("{trade_id}", trade_id);
            if matches!(request, Request::Status { .. }) {
                return Ok(Wire {
                    method: "GET",
                    path: format!(
                        "{path}?{}={source}&{}={target}",
                        route.source_field, route.target_field
                    ),
                    body: None,
                    reply_channel: &route.status_channel,
                });
            }
            Ok(Wire {
                method: "POST",
                path,
                body: Some(body),
                reply_channel: &route.commit_channel,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use view::{Event, VenueTermRule};

    #[test]
    fn recorded_quote_and_inquiry_are_scoped_to_the_trade() {
        let bytes = include_bytes!("../../../rows/sources/coinbase.json");
        let terms = crate::terms::decode_venue_terms(bytes).unwrap();
        let route = terms
            .iter()
            .find_map(|event| {
                let Event::VenueTermDeclared(term) = event else {
                    return None;
                };
                let VenueTermRule::ConversionEndpoint(spec) = &term.rule else {
                    return None;
                };
                Some(spec)
            })
            .unwrap();
        let fixture: Value =
            serde_json::from_str(include_str!("../tests/fixtures/convert.json")).unwrap();
        let quote = encode(route, "USDC", "USD", Request::Quote { amount: &Q::one() }).unwrap();
        assert_eq!(quote.body.as_ref(), Some(&fixture["request"]));
        let trade_id = fixture["reply"]["trade"]["id"].as_str().unwrap();
        let status = encode(route, "USDC", "USD", Request::Status { trade_id }).unwrap();
        let commit = encode(route, "USDC", "USD", Request::Commit { trade_id }).unwrap();
        assert_eq!(status.method, "GET");
        assert_eq!(
            status.path,
            format!("{}?from_account=USDC&to_account=USD", commit.path)
        );
        assert_eq!(
            commit.body,
            Some(serde_json::json!({"from_account":"USDC","to_account":"USD"}))
        );
        assert_ne!(quote.reply_channel, commit.reply_channel);
        for (wire, key) in [(quote, "reply"), (status, "inquiry")] {
            let payload = serde_json::to_vec(&fixture[key]).unwrap();
            let events =
                crate::declared_frame("coinbase", wire.reply_channel, "spot", 1, &payload).unwrap();
            let [Event::AccountTerms {
                scope,
                account,
                params,
                replace_scope: true,
                ..
            }] = events.as_slice()
            else {
                panic!("expected a single scoped trade statement")
            };
            assert_eq!(account, "spot");
            assert_eq!(scope.id().code(), trade_id.as_bytes());
            assert_eq!(scope.id().registry(), route.scope_registry.as_bytes());
            for (key, value) in [
                ("amount", Q::one()),
                ("total", Q::one()),
                ("fee", Q::zero()),
            ] {
                assert!(params
                    .iter()
                    .any(|p| p.quantity.id().code() == key.as_bytes()
                        && p.value
                            == exact::schema::ParamValue::Scalar {
                                value: value.clone()
                            }));
            }
        }
        assert!(encode(route, "USDC", "USD", Request::Quote { amount: &Q::zero() }).is_err());
        assert!(encode(route, "USDC", "EUR", Request::Quote { amount: &Q::one() }).is_err());
        assert!(encode(route, "USDC", "USD", Request::Commit { trade_id: "../" }).is_err());
        assert!(crate::declared_frame(
            "coinbase",
            &route.quote_channel,
            "spot",
            1,
            br#"{"trade":{}}"#
        )
        .is_err());
    }
}
