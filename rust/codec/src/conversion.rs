//! Encode a conversion at the account boundary. A quote, a commit and an
//! inquiry are separate requests even when their replies share one schema.
use exact::funding::{transfer::Conversion, LotRange};
use exact::num::{Sign, Q};
use exact::schema::ParamValue;
use view::Event;
use serde_json::Value;
use view::ConversionEndpointSpec;

pub enum Request<'a> {
    Quote { amount: &'a Q },
    Commit { quote: &'a BoundQuote, origin: &'a str, account: &'a str },
    Status { trade_id: &'a str },
}

pub struct Wire<'a> {
    pub method: &'static str,
    pub path: String,
    pub body: Option<Value>,
    pub reply_channel: &'a str,
}

/// A quote for one indivisible conversion. The native reply can truncate the
/// requested source amount. No balance is credited by a quote or an inquiry.
pub struct BoundQuote {
    trade_id: String,
    origin: String,
    route: ConversionEndpointSpec,
    source: String,
    target: String,
    account: String,
    lot: Conversion,
}

impl BoundQuote {
    pub fn lot(&self) -> &Conversion {
        &self.lot
    }

    pub fn trade_id(&self) -> &str {
        &self.trade_id
    }
}

/// Bind both private publications to the authenticated ledger pair. The
/// caller supplies ledger IDs from the account walk, independently of the
/// quote. A later authorization must price the resulting lot as a whole.
pub fn bind(
    route: &ConversionEndpointSpec,
    quote: &Event,
    inquiry: &Event,
    source_ledger: &str,
    target_ledger: &str,
) -> Result<BoundQuote, &'static str> {
    if quote != inquiry || source_ledger == target_ledger
        || source_ledger.is_empty() || target_ledger.is_empty()
    {
        return Err("conversion inquiry or ledger mismatch");
    }
    let Event::AccountTerms { origin, account, scope, params, replace_scope: true } = quote else {
        return Err("missing whole conversion quote");
    };
    if origin.is_empty() || account.is_empty() || scope.id().registry() != route.scope_registry.as_bytes() {
        return Err("wrong conversion account or registry");
    }
    let field = |key: &str| {
        let mut matches = params.iter().filter(|p| p.quantity.id().code() == key.as_bytes());
        let first = matches.next().ok_or("missing conversion field")?;
        if matches.next().is_some() {
            return Err("duplicate conversion field");
        }
        Ok(&first.value)
    };
    let text = |key| {
        let ParamValue::Quantity { quantity } = field(key)? else {
            return Err("missing conversion identifier");
        };
        Ok(quantity.id().code())
    };
    if text("status")? != route.quote_status.as_bytes() {
        return Err("trade is no longer a quote");
    }
    if text("source_ledger")? != source_ledger.as_bytes()
        || text("target_ledger")? != target_ledger.as_bytes()
    {
        return Err("foreign conversion ledger");
    }
    let currency = |key| {
        let ParamValue::Asset { asset } = field(key)? else {
            return Err("missing conversion currency");
        };
        Ok(asset)
    };
    let source = currency("source_asset")?;
    let target = currency("target_asset")?;
    if source != currency("source_ledger_asset")? || source != currency("amount_asset")?
        || target != currency("target_ledger_asset")? || target != currency("subtotal_asset")?
        || target != currency("total_asset")? || target != currency("fee_asset")?
    {
        return Err("conversion currency mismatch");
    }
    let (source, target) = route.pairs.iter().find(|(from, to)| {
        &crate::num::asset(from) == source && &crate::num::asset(to) == target
    }).ok_or("undeclared conversion pair")?;
    let positive = |key| {
        let ParamValue::Scalar { value: Q::Of { sign: Sign::Pos, size } } = field(key)? else {
            return Err("invalid conversion amount");
        };
        Ok(size.clone())
    };
    let lot = Conversion {
        spend: positive("amount")?,
        receive: positive("total")?,
        lots: LotRange { first: Q::one(), last: Q::one() },
    };
    let ParamValue::Scalar { value: fee } = field("fee")? else {
        return Err("missing conversion fee");
    };
    if fee.is_negative() || positive("subtotal")?.to_q() != lot.receive.to_q().add(fee) {
        return Err("inconsistent net conversion proceeds");
    }
    Ok(BoundQuote {
        origin: origin.clone(),
        route: route.clone(),
        trade_id: std::str::from_utf8(scope.id().code()).map_err(|_| "invalid conversion id")?.to_owned(),
        source: source.clone(),
        target: target.clone(),
        account: account.clone(),
        lot,
    })
}

/// The encoder never rounds a requested amount.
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
        Request::Commit { quote, origin, account } => {
            if quote.source != source || quote.target != target || quote.account != account
                || quote.origin != origin || &quote.route != route
            {
                return Err("conversion scope changed".into());
            }
            Ok(Wire {
                method: "POST",
                path: trade_path(route, quote.trade_id())?,
                body: Some(body),
                reply_channel: &route.commit_channel,
            })
        }
        Request::Status { trade_id } => {
            let path = trade_path(route, trade_id)?;
            Ok(Wire {
                method: "GET",
                path: format!(
                    "{path}?{}={source}&{}={target}",
                    route.source_field, route.target_field
                ),
                body: None,
                reply_channel: &route.status_channel,
            })
        }
    }
}

fn trade_path(route: &ConversionEndpointSpec, trade_id: &str) -> Result<String, String> {
    if trade_id.is_empty() || !trade_id.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_".contains(&b)) {
        return Err("invalid conversion trade identifier".into());
    }
    Ok(route.trade_path.replace("{trade_id}", trade_id))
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
        let statement = |channel: &str, value: &Value| {
            let payload = serde_json::to_vec(value).unwrap();
            crate::declared_frame("coinbase", channel, "spot", 1, &payload).unwrap().remove(0)
        };
        let reply = statement(&route.quote_channel, &fixture["reply"]);
        let inquiry = statement(&route.status_channel, &fixture["inquiry"]);
        let verified = bind(route, &reply, &inquiry, "recorded-source", "recorded-target").unwrap();
        let commit = encode(route, "USDC", "USD", Request::Commit { quote: &verified, origin: "coinbase", account: "spot" }).unwrap();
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
        let full: Value = serde_json::from_str(include_str!("../tests/fixtures/convert-balance.json")).unwrap();
        let reply = statement(&route.quote_channel, &full["reply"]);
        let inquiry = statement(&route.status_channel, &full["inquiry"]);
        let verified = bind(route, &reply, &inquiry, "recorded-source", "recorded-target").unwrap();
        assert!(verified.lot().valid());
        let amount = crate::num::parse_q_str("coinbase", "convert", "amount", "104.82").unwrap();
        assert!(verified.lot().spend.to_q() == amount && verified.lot().receive.to_q() == amount);
        assert!(bind(route, &reply, &inquiry, "other", "recorded-target").is_err());
        assert!(encode(route, "PYUSD", "USD", Request::Commit { quote: &verified, origin: "coinbase", account: "spot" }).is_err());
        assert!(encode(route, "USDC", "USD", Request::Commit {
            quote: &verified, origin: "coinbase", account: "other",
        }).is_err());
        for (path, value) in [
            ("/trade/status", "TRADE_STATUS_COMPLETED"),
            ("/trade/total_fee/amount/value", "0.01"),
            ("/trade/source/ledger_account/currency", "USD"),
            ("/trade/target/ledger_account/account_id", "other"),
        ] {
            let mut changed = full["inquiry"].clone();
            *changed.pointer_mut(path).unwrap() = value.into();
            let other = statement(&route.status_channel, &changed);
            assert!(bind(route, &other, &other, "recorded-source", "recorded-target").is_err());
        }
        for field in ["amount", "subtotal", "total"] {
            let mut changed = full["inquiry"].clone();
            changed["trade"][field]["value"] = "104.827161".into();
            let other = statement(&route.status_channel, &changed);
            assert!(bind(route, &reply, &other, "recorded-source", "recorded-target").is_err());
        }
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
        assert!(encode(route, "USDC", "USD", Request::Status { trade_id: "../" }).is_err());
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
