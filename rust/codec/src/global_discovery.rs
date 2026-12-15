//! Zero-`f64` typed wire decoders for unrestricted global observable price-discovery feeds
//! (`B1`: Deribit options/futures surfaces, Polymarket International Gamma markets, OKX global
//! spot/perp tickers & mark prices, and Kraken spot tickers).
//!
//! Strictly non-executable read-only global price discovery (`origin` values are distinct from
//! legally executable US accounts, zero private account/balance coordinates, zero synthetic sizes).

use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::PosQ;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue};
use exact::text::Text;
use exact::unit::{Denominator, Dimension, UnitSpec};
use serde_json::Value;
use view::Event;

use crate::num::{parse_q_value, parse_rfc3339, pure_unit, unix_millis_instant, usd_unit};
use crate::DecodeError;

fn parse_ms_value(v: &Value) -> Option<i64> {
    if let Some(n) = v.as_i64() {
        return Some(n);
    }
    let s = v.as_str()?.trim();
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut acc: i64 = 0;
    for b in s.bytes() {
        acc = acc.checked_mul(10)?.checked_add(i64::from(b - b'0'))?;
    }
    Some(acc)
}

fn non_null_q(
    origin: &str,
    channel: &str,
    field: &str,
    obj: &serde_json::Map<String, Value>,
) -> Result<Option<exact::num::Q>, DecodeError> {
    match obj.get(field) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(s)) if s.is_empty() => Ok(None),
        Some(v) => Ok(Some(parse_q_value(origin, channel, field, v)?)),
    }
}

fn unit_for_code(code: &str) -> UnitSpec {
    if code == "USD" || code == "USDT" || code == "USDC" {
        usd_unit()
    } else if code.is_empty() {
        pure_unit()
    } else {
        UnitSpec::of(
            Dimension::Asset {
                asset: Asset::of(Scoped::of(b"asset", code.as_bytes())),
            },
            Denominator::One,
            PosQ::one(),
        )
    }
}

fn term_param(key: &[u8], value: ParamValue) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(b"term", key)),
        value,
    }
}

fn inline_param(scope: &[u8], key: &[u8], code: &[u8], text: &str) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(scope, key)),
        value: ParamValue::Inline {
            source: Source::of(Scoped::of(scope, code)),
            text: Text::from_bytes(text.as_bytes()),
        },
    }
}

/// Decode Deribit public REST v2 book summaries (`get_book_summary_by_currency`) and `ticker`
/// responses into exact `StreamTick` observations (`bid_price`, `ask_price`, `mark_price`,
/// `mark_iv`, `underlying_price`, `estimated_delivery_price`, `mid_price`, `last`,
/// `open_interest`) without fabricating top-of-book depth sizes.
pub fn decode_deribit(channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    const ORIGIN: &str = "deribit";
    let val: Value = serde_json::from_slice(payload)
        .map_err(|e| DecodeError::new(ORIGIN, channel, format!("invalid json: {e}")))?;
    if let Some(err) = val.get("error").filter(|v| !v.is_null()) {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("deribit json-rpc error: {err}"),
        ));
    }
    let Some(result) = val.get("result") else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "deribit response missing result",
        ));
    };
    let items: Vec<&serde_json::Map<String, Value>> = if let Some(arr) = result.as_array() {
        arr.iter().filter_map(Value::as_object).collect()
    } else if let Some(obj) = result.as_object() {
        vec![obj]
    } else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "deribit result must be array or object",
        ));
    };

    let party = Party::of(Scoped::of(b"venue", b"deribit"));
    let mut events = Vec::with_capacity(items.len() * 4);
    for obj in items {
        let Some(inst) = obj
            .get("instrument_name")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        else {
            continue;
        };
        let label = match obj
            .get("underlying_index")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            Some(idx) => idx.to_owned(),
            None => inst.to_owned(),
        };
        let px_unit = match obj.get("quote_currency").and_then(Value::as_str) {
            Some(c) if !c.is_empty() => unit_for_code(c),
            _ => pure_unit(),
        };
        let valid_at: Option<UtcInstant> = obj
            .get("creation_timestamp")
            .or_else(|| obj.get("timestamp"))
            .and_then(parse_ms_value)
            .filter(|&ms| ms > 0)
            .map(|ms| unix_millis_instant(ORIGIN, ms));

        // What the instrument's ticker also states, its series as the declaration states it: the
        // same party, measure, label and unit, so the summary and the socket are one series.
        for (field, measure) in [
            ("mark_iv", "deribit mark iv"),
            ("mark_price", "deribit mark price"),
            ("underlying_price", "deribit underlying price"),
        ] {
            if let Some(q) = non_null_q(ORIGIN, channel, field, obj)? {
                let tick = crate::message::declared_tick(ORIGIN, measure, inst, q, valid_at.clone())
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("this build declares no series {measure:?}")))?;
                events.push(tick);
            }
        }
        for (field, unit) in [
            ("bid_price", px_unit.clone()),
            ("ask_price", px_unit.clone()),
            ("mid_price", px_unit.clone()),
            ("last", px_unit.clone()),
            ("estimated_delivery_price", usd_unit()),
            ("open_interest", pure_unit()),
        ] {
            if let Some(q) = non_null_q(ORIGIN, channel, field, obj)? {
                let qname = format!("{inst}:{field}");
                events.push(Event::StreamTick {
                    party: party.clone(),
                    quantity: Quantity::of(Scoped::of(b"deribit quote", qname.as_bytes())),
                    stream_label: label.clone(),
                    value: q,
                    unit,
                    valid_at: valid_at.clone(),
                });
            }
        }
    }
    Ok(events)
}

/// Decode Polymarket International public Gamma REST market catalogs (`gamma-api.polymarket.com`)
/// into `ListingDeclared` (governing question, description, resolution source, condition ID,
/// outcomes, token IDs, tick/min size) plus exact `StreamTick` best-bid/best-ask/named-outcome
/// observations.
pub fn decode_polymarket_intl(channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    const ORIGIN: &str = "polymarket-intl";
    let val: Value = serde_json::from_slice(payload)
        .map_err(|e| DecodeError::new(ORIGIN, channel, format!("invalid json: {e}")))?;
    let Some(arr) = val.as_array() else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "polymarket-intl markets payload must be a JSON array",
        ));
    };
    polymarket_intl_markets(channel, arr)
}

/// A page of Polymarket international's keyset walk of the Gamma API's markets
/// (`KeysetMarketsResponse`): the markets under `markets`, each read as one of the offset walk's,
/// and the cursor of the next page under `next_cursor`, which states nothing of a market.
pub fn decode_polymarket_intl_keyset(channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    const ORIGIN: &str = "polymarket-intl";
    let val: Value = serde_json::from_slice(payload)
        .map_err(|e| DecodeError::new(ORIGIN, channel, format!("invalid json: {e}")))?;
    let Some(page) = val.as_object() else {
        return Err(DecodeError::new(ORIGIN, channel, "a keyset page of markets is a JSON object"));
    };
    if let Some(member) = page.keys().find(|member| !matches!(member.as_str(), "markets" | "next_cursor")) {
        return Err(DecodeError::new(ORIGIN, channel, format!("a keyset page states {member:?}, which its declaration does not name")));
    }
    let Some(arr) = page.get("markets").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "a keyset page states no markets list"));
    };
    polymarket_intl_markets(channel, arr)
}

/// Polymarket international's markets as the Gamma API states them: each a listing, its quotes and
/// its outcomes' prices.
fn polymarket_intl_markets(channel: &str, arr: &[Value]) -> Result<Vec<Event>, DecodeError> {
    const ORIGIN: &str = "polymarket-intl";
    let party = Party::of(Scoped::of(b"venue", b"polymarket-intl"));
    let mut events = Vec::with_capacity(arr.len() * 3);
    for item in arr {
        let Some(obj) = item.as_object() else {
            continue;
        };
        let code = match obj
            .get("slug")
            .or_else(|| obj.get("id"))
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            Some(s) => s,
            None => continue,
        };
        let listing = Agreement::of(Scoped::of(b"polymarket-intl market", code.as_bytes()));
        let mut params = Vec::new();
        for (json_key, param_key) in [
            ("question", b"question".as_slice()),
            ("description", b"description".as_slice()),
            ("resolutionSource", b"resolution_source".as_slice()),
            ("conditionId", b"condition_id".as_slice()),
            ("clobTokenIds", b"clob_token_ids".as_slice()),
        ] {
            if let Some(txt) = obj
                .get(json_key)
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                params.push(inline_param(
                    b"polymarket-intl market",
                    param_key,
                    code.as_bytes(),
                    txt,
                ));
            }
        }
        if let Some(end_s) = obj
            .get("endDate")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            if let Some(inst) = parse_rfc3339(ORIGIN, end_s) {
                params.push(term_param(
                    b"end_date",
                    ParamValue::Instant { value: inst },
                ));
            }
        }
        if let Some(tick) = non_null_q(ORIGIN, channel, "orderPriceMinTickSize", obj)? {
            params.push(term_param(b"price_tick", ParamValue::Scalar { value: tick }));
        }
        if let Some(min_sz) = non_null_q(ORIGIN, channel, "orderMinSize", obj)? {
            params.push(term_param(b"min_size", ParamValue::Scalar { value: min_sz }));
        }
        if let Some(nr) = obj.get("negRisk").and_then(Value::as_bool) {
            params.push(term_param(b"neg_risk", ParamValue::Flag { value: nr }));
        }
        events.push(Event::ListingDeclared {
            listing,
            constituting_source: Source::of(Scoped::of(b"polymarket-intl", code.as_bytes())),
            params,
            legs: Vec::new(),
        });

        for field in ["bestBid", "bestAsk", "lastTradePrice"] {
            if let Some(q) = non_null_q(ORIGIN, channel, field, obj)? {
                let qname = format!("{code}:{field}");
                events.push(Event::StreamTick {
                    party: party.clone(),
                    quantity: Quantity::of(Scoped::of(b"polymarket-intl quote", qname.as_bytes())),
                    stream_label: code.to_owned(),
                    value: q,
                    unit: usd_unit(),
                    valid_at: None,
                });
            }
        }
        // Pair `outcomes` and `outcomePrices` strictly by explicit named outcome label.
        if let (Some(outcomes_raw), Some(prices_raw)) = (
            obj.get("outcomes").and_then(Value::as_str),
            obj.get("outcomePrices").and_then(Value::as_str),
        ) {
            if let (Ok(Value::Array(outs)), Ok(Value::Array(pxs))) = (
                serde_json::from_str::<Value>(outcomes_raw),
                serde_json::from_str::<Value>(prices_raw),
            ) {
                if outs.len() == pxs.len() {
                    for (out_v, px_v) in outs.iter().zip(pxs.iter()) {
                        if let Some(out_name) = out_v.as_str().filter(|s| !s.is_empty()) {
                            if let Ok(q) = parse_q_value(ORIGIN, channel, "outcomePrices", px_v) {
                                let qname = format!("{code}:outcome:{out_name}");
                                events.push(Event::StreamTick {
                                    party: party.clone(),
                                    quantity: Quantity::of(Scoped::of(
                                        b"polymarket-intl quote",
                                        qname.as_bytes(),
                                    )),
                                    stream_label: out_name.to_owned(),
                                    value: q,
                                    unit: usd_unit(),
                                    valid_at: None,
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(events)
}

/// Decode OKX public REST v5 `market/tickers` and `public/mark-price` responses into exact top-of-book
/// `BookSnapshot` (preserving real `bidSz` and `askSz`) plus `last` / `markPx` `StreamTick`s.
/// `mark_price` is the declared message: a `public/mark-price` response rather than a
/// `market/tickers` one.
pub fn decode_okx(
    mark_price: bool,
    channel: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    const ORIGIN: &str = "okx";
    let val: Value = serde_json::from_slice(payload)
        .map_err(|e| DecodeError::new(ORIGIN, channel, format!("invalid json: {e}")))?;
    if val.get("code").and_then(Value::as_str) != Some("0") {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("okx non-zero code: {:?}", val.get("code")),
        ));
    }
    let Some(data) = val.get("data").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "okx missing data array"));
    };
    let party = Party::of(Scoped::of(b"venue", b"okx"));
    let mut events = Vec::with_capacity(data.len() * 2);
    for item in data {
        let Some(obj) = item.as_object() else {
            continue;
        };
        let Some(inst_id) = obj
            .get("instId")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        else {
            continue;
        };
        let valid_at = obj
            .get("ts")
            .and_then(parse_ms_value)
            .filter(|&ms| ms > 0)
            .map(|ms| unix_millis_instant(ORIGIN, ms));

        if mark_price {
            let mark_unit = match inst_id.split('-').nth(1) {
                Some(qccy) => unit_for_code(qccy),
                None => pure_unit(),
            };
            if let Some(mark) = non_null_q(ORIGIN, channel, "markPx", obj)? {
                let qname = format!("{inst_id}:mark_px");
                events.push(Event::StreamTick {
                    party: party.clone(),
                    quantity: Quantity::of(Scoped::of(b"okx mark", qname.as_bytes())),
                    stream_label: inst_id.to_owned(),
                    value: mark,
                    unit: mark_unit,
                    valid_at,
                });
            }
            continue;
        }

        let mut bids = Vec::new();
        if let (Some(bp), Some(bs)) = (
            non_null_q(ORIGIN, channel, "bidPx", obj)?,
            non_null_q(ORIGIN, channel, "bidSz", obj)?,
        ) {
            if bp.is_positive() && bs.is_positive() {
                bids.push(BookLevel { price: bp, qty: bs });
            }
        }
        let mut asks = Vec::new();
        if let (Some(ap), Some(as_)) = (
            non_null_q(ORIGIN, channel, "askPx", obj)?,
            non_null_q(ORIGIN, channel, "askSz", obj)?,
        ) {
            if ap.is_positive() && as_.is_positive() {
                asks.push(BookLevel {
                    price: ap,
                    qty: as_,
                });
            }
        }
        if !bids.is_empty() || !asks.is_empty() {
            events.push(Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                listing: Agreement::of(Scoped::of(b"okx", inst_id.as_bytes())),
                extent: BookExtent::Top,
                bids,
                asks,
                stream_id,
                sequence: None,
            });
        }
        if let Some(last) = non_null_q(ORIGIN, channel, "last", obj)? {
            let last_unit = match inst_id.split('-').nth(1) {
                Some(qccy) => unit_for_code(qccy),
                None => pure_unit(),
            };
            let qname = format!("{inst_id}:last");
            events.push(Event::StreamTick {
                party: party.clone(),
                quantity: Quantity::of(Scoped::of(b"okx ticker", qname.as_bytes())),
                stream_label: inst_id.to_owned(),
                value: last,
                unit: last_unit,
                valid_at,
            });
        }
    }
    Ok(events)
}

fn kraken_quote_unit(pair: &str) -> UnitSpec {
    for (suffix, code) in [
        ("USDT", "USDT"),
        ("USDC", "USDC"),
        ("ZUSD", "USD"),
        ("USD", "USD"),
        ("ZEUR", "EUR"),
        ("EUR", "EUR"),
        ("ZGBP", "GBP"),
        ("GBP", "GBP"),
        ("ZCAD", "CAD"),
        ("CAD", "CAD"),
        ("ZJPY", "JPY"),
        ("JPY", "JPY"),
        ("CHF", "CHF"),
        ("AUD", "AUD"),
        ("XXBT", "BTC"),
        ("XBT", "BTC"),
        ("XETH", "ETH"),
        ("ETH", "ETH"),
    ] {
        if pair.len() > suffix.len() && &pair[pair.len() - suffix.len()..] == suffix {
            return unit_for_code(code);
        }
    }
    pure_unit()
}

/// Decode Kraken public REST `/0/public/Ticker` responses (direct CF Benchmarks BRTI constituent
/// exchange) into exact top-of-book `BookSnapshot` (`a[0], a[2]` and `b[0], b[2]`) plus `last`
/// (`c[0]`) `StreamTick`s.
pub fn decode_kraken(
    channel: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    const ORIGIN: &str = "kraken";
    let val: Value = serde_json::from_slice(payload)
        .map_err(|e| DecodeError::new(ORIGIN, channel, format!("invalid json: {e}")))?;
    if let Some(errs) = val.get("error").and_then(Value::as_array) {
        if !errs.is_empty() {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                format!("kraken api error: {errs:?}"),
            ));
        }
    }
    let Some(result) = val.get("result").and_then(Value::as_object) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "kraken missing result object",
        ));
    };
    let party = Party::of(Scoped::of(b"venue", b"kraken"));
    let mut events = Vec::with_capacity(result.len() * 2);
    for (pair, entry) in result {
        let Some(obj) = entry.as_object() else {
            continue;
        };
        let mut bids = Vec::new();
        if let Some(b_arr) = obj.get("b").and_then(Value::as_array) {
            if b_arr.len() >= 3 {
                let bp = parse_q_value(ORIGIN, channel, "b[0]", &b_arr[0])?;
                let bs = parse_q_value(ORIGIN, channel, "b[2]", &b_arr[2])?;
                if bp.is_positive() && bs.is_positive() {
                    bids.push(BookLevel { price: bp, qty: bs });
                }
            }
        }
        let mut asks = Vec::new();
        if let Some(a_arr) = obj.get("a").and_then(Value::as_array) {
            if a_arr.len() >= 3 {
                let ap = parse_q_value(ORIGIN, channel, "a[0]", &a_arr[0])?;
                let as_ = parse_q_value(ORIGIN, channel, "a[2]", &a_arr[2])?;
                if ap.is_positive() && as_.is_positive() {
                    asks.push(BookLevel {
                        price: ap,
                        qty: as_,
                    });
                }
            }
        }
        if !bids.is_empty() || !asks.is_empty() {
            events.push(Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                listing: Agreement::of(Scoped::of(b"kraken", pair.as_bytes())),
                extent: BookExtent::Top,
                bids,
                asks,
                stream_id,
                sequence: None,
            });
        }
        if let Some(c_arr) = obj.get("c").and_then(Value::as_array) {
            if let Some(last_v) = c_arr.first() {
                let last = parse_q_value(ORIGIN, channel, "c[0]", last_v)?;
                let pair_unit = kraken_quote_unit(pair);
                let qname = format!("{pair}:last");
                events.push(Event::StreamTick {
                    party: party.clone(),
                    quantity: Quantity::of(Scoped::of(b"kraken ticker", qname.as_bytes())),
                    stream_label: pair.clone(),
                    value: last,
                    unit: pair_unit,
                    valid_at: None,
                });
            }
        }
    }
    Ok(events)
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::num::Q;

    fn q(s: &str) -> Q {
        crate::num::parse_q_str("test", "test", "q", s).expect("valid Q")
    }

    #[test]
    fn global_discovery_decoders_parse_real_ashburn_wire_payloads_losslessly() {
        let deribit_raw = br#"{"jsonrpc":"2.0","result":[{"instrument_name":"BTC-18DEC26-50000-C","bid_price":0.009,"ask_price":0.01,"mark_price":0.00929033,"mark_iv":53.61,"underlying_price":47491.5,"underlying_index":"BTC-18DEC26","estimated_delivery_price":47518.67,"open_interest":903.9,"quote_currency":"BTC","creation_timestamp":1797060872357}]}"#;
        let devs = decode_deribit("rest/options_btc", deribit_raw).expect("deribit ok");
        // The summary's mark IV and underlying price are the series the instrument's ticker states,
        // by its declaration: Deribit's party, the declared measure, the instrument as series and
        // label, and the declared unit (a percent; the instrument's counter currency).
        let declared = |measure: &[u8]| {
            devs.iter().find_map(|ev| {
                let Event::StreamTick { party, quantity, stream_label, value, unit, valid_at } = ev else {
                    return None;
                };
                if quantity.id().registry() != measure || quantity.id().code() != b"BTC-18DEC26-50000-C" {
                    return None;
                }
                assert!(party.id().registry() == b"party" && party.id().code() == b"deribit");
                assert!(stream_label == "BTC-18DEC26-50000-C" && valid_at.is_some());
                Some((value.clone(), unit.clone()))
            })
        };
        let (iv, iv_unit) = declared(b"deribit mark iv").expect("the summary's mark iv");
        assert!(iv == q("53.61") && iv_unit.quantity(&iv) == q("0.5361"));
        let (underlying, underlying_unit) = declared(b"deribit underlying price").expect("the summary's underlying price");
        assert!(underlying == q("47491.5"));
        assert!(matches!(underlying_unit.numerator(), exact::unit::Dimension::Asset { asset }
            if asset.id().registry() == b"deribit instrument counter currency"));
        assert!(decode_deribit("rest/options_btc", br#"{"jsonrpc":"2.0","error":{"code":10000}}"#).is_err());

        let pm_raw = br#"[{"id":"559651","question":"Xi Jinping out before 2027?","slug":"xi-jinping-out-before-2027","conditionId":"0xa467","outcomes":"[\"Yes\", \"No\"]","outcomePrices":"[\"0.0035\", \"0.9965\"]","bestBid":0.003,"bestAsk":0.004,"endDate":"2027-01-01T04:59:00Z","orderPriceMinTickSize":0.001,"orderMinSize":5,"negRisk":false}]"#;
        let pevs = decode_polymarket_intl("rest/markets_active", pm_raw).expect("pm_intl ok");
        assert!(pevs.iter().any(|ev| matches!(
            ev,
            Event::ListingDeclared { listing, .. }
                if listing.id().registry() == b"polymarket-intl market"
                && listing.id().code() == b"xi-jinping-out-before-2027"
        )));
        assert!(pevs.iter().any(|ev| matches!(
            ev,
            Event::StreamTick { quantity, value, .. }
                if quantity.id().code() == b"xi-jinping-out-before-2027:outcome:Yes"
                && *value == q("0.0035")
        )));

        let okx_raw = br#"{"code":"0","data":[{"instType":"SPOT","instId":"BTC-USDT","last":"47550.6","askPx":"47550.7","askSz":"0.14065648","bidPx":"47550.6","bidSz":"0.20554293","ts":"1797060873663"}],"msg":""}"#;
        let oevs = decode_okx(false, "rest/tickers_spot", 1, okx_raw).expect("okx ok");
        assert!(oevs.iter().any(|ev| matches!(
            ev,
            Event::BookSnapshot { origin, extent: BookExtent::Top, bids, asks, .. }
                if origin == "okx"
                && bids.len() == 1 && bids[0].price == q("47550.6")
                && asks.len() == 1 && asks[0].price == q("47550.7")
        )));
        assert!(decode_okx(false, "rest/tickers_spot", 1, br#"{"code":"50001","data":[]}"#).is_err());

        let kraken_raw = br#"{"error":[],"result":{"XXBTZUSD":{"a":["47515.30000","1","1.000"],"b":["47515.20000","1","1.000"],"c":["47515.20000","0.09550988"]}}}"#;
        let kevs = decode_kraken("rest/ticker", 2, kraken_raw).expect("kraken ok");
        assert!(kevs.iter().any(|ev| matches!(
            ev,
            Event::BookSnapshot { origin, extent: BookExtent::Top, bids, asks, .. }
                if origin == "kraken"
                && bids.len() == 1 && bids[0].price == q("47515.2")
                && asks.len() == 1 && asks[0].price == q("47515.3")
        )));
        assert!(decode_kraken("rest/ticker", 2, br#"{"error":["EGeneral:Invalid arguments"]}"#).is_err());
    }
}
