//! Borrow the public wire grammar. A large L2 snapshot contains tens of
//! thousands of observations, not tens of thousands of independent JSON DOMs.
//! Named fields are decoded once and duplicate named fields are rejected.
use super::{listing, DecodeError, ORIGIN};
use crate::num::{parse_q_str, parse_rfc3339};
use exact::num::{PosMag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Side};
use serde::Deserialize;
use serde_json::value::RawValue;
use std::borrow::Cow;
use view::{Event, LevelOp, LevelUpdate, LifecycleKind};

#[derive(Deserialize)]
struct Message<'a> {
    #[serde(borrow)]
    channel: Option<Cow<'a, str>>,
    #[serde(borrow, rename = "type")]
    kind: Option<Cow<'a, str>>,
    sequence_num: Option<u64>,
    #[serde(borrow, rename = "timestamp")]
    _timestamp: Option<&'a RawValue>,
    #[serde(borrow)]
    events: Option<Vec<Block<'a>>>,
}

#[derive(Deserialize)]
struct Block<'a> {
    #[serde(borrow, rename = "type")]
    kind: Option<Cow<'a, str>>,
    #[serde(borrow)]
    product_id: Option<Cow<'a, str>>,
    #[serde(borrow)]
    updates: Option<Vec<Level<'a>>>,
    #[serde(borrow)]
    tickers: Option<Vec<Ticker<'a>>>,
    #[serde(borrow)]
    trades: Option<Vec<Trade<'a>>>,
    #[serde(borrow)]
    products: Option<Vec<Product<'a>>>,
    #[serde(borrow, rename = "subscriptions")]
    _subscriptions: Option<&'a RawValue>,
}

#[derive(Deserialize)]
struct Level<'a> {
    #[serde(borrow)]
    side: Cow<'a, str>,
    #[serde(borrow)]
    price_level: &'a RawValue,
    #[serde(borrow)]
    new_quantity: &'a RawValue,
    #[serde(borrow, rename = "event_time")]
    _event_time: Option<&'a RawValue>,
}

#[derive(Deserialize)]
struct Ticker<'a> {
    #[serde(borrow)]
    product_id: Cow<'a, str>,
    #[serde(borrow)]
    best_bid: Option<&'a RawValue>,
    #[serde(borrow)]
    best_bid_quantity: Option<&'a RawValue>,
    #[serde(borrow)]
    best_ask: Option<&'a RawValue>,
    #[serde(borrow)]
    best_ask_quantity: Option<&'a RawValue>,
}

#[derive(Deserialize)]
struct Trade<'a> {
    #[serde(borrow)]
    product_id: Cow<'a, str>,
    #[serde(borrow)]
    trade_id: Option<Cow<'a, str>>,
    #[serde(borrow)]
    price: &'a RawValue,
    #[serde(borrow)]
    size: &'a RawValue,
    #[serde(borrow)]
    side: Option<Cow<'a, str>>,
    #[serde(borrow)]
    time: Option<Cow<'a, str>>,
}

#[derive(Deserialize)]
struct Product<'a> {
    #[serde(borrow)]
    id: Cow<'a, str>,
    #[serde(borrow)]
    status: Cow<'a, str>,
    #[serde(flatten)]
    terms: serde_json::Map<String, serde_json::Value>,
}

// At most 19 unsigned digits and 19 fractional places: 10^19 fits u64.
// The unrestricted grammar (including exponents, signs, whitespace, escaped
// strings and arbitrary limb counts) still uses the exact source decimal.
fn unsigned_fixed(bytes: &[u8]) -> Option<Q> {
    if bytes.is_empty() || bytes.len() > 19 {
        return None;
    }
    let mut dot = None;
    let mut value = 0;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'0'..=b'9' => value = value * 10 + u64::from(b - b'0'),
            b'.' if dot.is_none() && bytes.len() > 1 => dot = Some(i),
            _ => return None,
        }
    }
    let Some(i) = dot else {
        return Some(Q::from_u64(value));
    };
    let scale = 10u64.pow(u32::try_from(bytes.len() - i - 1).expect("at most 18 decimal places"));
    Some(Q::from_u64_ratio(
        Sign::Pos,
        value,
        PosMag::from_u64(scale)?,
    ))
}

fn number(channel: &str, name: &str, raw: &RawValue) -> Result<Q, DecodeError> {
    let s = raw.get();
    let decoded;
    let text = match s.as_bytes() {
        [b'"', .., b'"'] => {
            let inner = &s[1..s.len() - 1];
            if inner.as_bytes().contains(&b'\\') {
                decoded = serde_json::from_str::<String>(s)
                    .map_err(|e| DecodeError::new(ORIGIN, channel, e.to_string()))?;
                &decoded
            } else {
                inner
            }
        }
        [b'0'..=b'9' | b'-', ..] => s,
        _ => {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                format!("expected decimal in {name}"),
            ))
        }
    };
    if let Some(v) = unsigned_fixed(text.as_bytes()) {
        return Ok(v);
    }
    parse_q_str(ORIGIN, channel, name, text)
}

fn top(
    channel: &str,
    px: Option<&RawValue>,
    qty: Option<&RawValue>,
) -> Result<Vec<BookLevel>, DecodeError> {
    let mut out = vec![];
    if let (Some(p), Some(q)) = (px, qty) {
        let price = number(channel, "top price", p)?;
        let qty = number(channel, "top size", q)?;
        if qty.is_positive() {
            out.push(BookLevel { price, qty });
        }
    }
    Ok(out)
}

pub(super) fn decode(
    channel: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let err = |s: &str| DecodeError::new(ORIGIN, channel, s);
    let m: Message<'_> = serde_json::from_slice(payload).map_err(|e| err(&format!("json: {e}")))?;
    if m.kind.as_deref() == Some("error") || m.channel.as_deref() == Some("error") {
        let v: serde_json::Value =
            serde_json::from_slice(payload).map_err(|e| err(&e.to_string()))?;
        return Err(err(&format!("Coinbase WS error frame: {v}")));
    }
    let ch = m
        .channel
        .as_deref()
        .ok_or_else(|| err("WS message missing channel"))?;
    if matches!(ch, "heartbeats" | "subscriptions") {
        return Ok(Vec::new());
    }
    if !matches!(ch, "l2_data" | "ticker" | "market_trades" | "status") {
        return Err(err(&format!("unhandled Coinbase WS channel {ch:?}")));
    }
    let sequence = m.sequence_num;
    let blocks = m
        .events
        .ok_or_else(|| err(&format!("{ch} missing events")))?;
    let mut events = Vec::with_capacity(blocks.len());
    for block in blocks {
        match ch {
            "l2_data" => {
                let id = block
                    .product_id
                    .ok_or_else(|| err("l2_data event missing product_id"))?;
                let rows = block
                    .updates
                    .ok_or_else(|| err("l2_data event missing updates"))?;
                let snapshot = match block.kind.as_deref() {
                    Some("snapshot") => true,
                    Some("update") => false,
                    Some(other) => {
                        return Err(err(&format!(
                            "unhandled Coinbase l2_data event type {other:?}"
                        )))
                    }
                    None => return Err(err("l2_data event missing type")),
                };
                let mut bids = Vec::new();
                let mut asks = Vec::new();
                let mut updates = Vec::new();
                if snapshot {
                    bids.reserve(rows.len() / 2);
                    asks.reserve(rows.len() / 2);
                } else {
                    updates.reserve(rows.len());
                }
                for row in rows {
                    let side = match row.side.as_ref() {
                        "bid" => Side::Buy,
                        "offer" => Side::Sell,
                        other => {
                            return Err(err(&format!("unexpected Coinbase l2 side {other:?}")))
                        }
                    };
                    let price = number(channel, "price_level", row.price_level)?;
                    let qty = number(channel, "new_quantity", row.new_quantity)?;
                    if snapshot {
                        let ladder = match side {
                            Side::Buy => &mut bids,
                            Side::Sell => &mut asks,
                        };
                        ladder.push(BookLevel { price, qty });
                    } else {
                        updates.push(LevelUpdate {
                            side,
                            price,
                            qty,
                            op: LevelOp::SetLevel,
                        });
                    }
                }
                if snapshot {
                    events.push(Event::BookSnapshot {
                        origin: ORIGIN.into(),
                        stream_id,
                        listing: listing(&id),
                        extent: BookExtent::Full,
                        bids,
                        asks,
                        sequence,
                    });
                } else if !updates.is_empty() {
                    events.push(Event::BookUpdates {
                        origin: ORIGIN.into(),
                        stream_id,
                        listing: listing(&id),
                        updates,
                        sequence,
                    });
                }
            }
            "ticker" => {
                for t in block.tickers.ok_or_else(|| err("ticker missing tickers"))? {
                    let bids = top(channel, t.best_bid, t.best_bid_quantity)?;
                    let asks = top(channel, t.best_ask, t.best_ask_quantity)?;
                    if !bids.is_empty() || !asks.is_empty() {
                        events.push(Event::BookSnapshot {
                            origin: ORIGIN.into(),
                            stream_id,
                            listing: listing(&t.product_id),
                            extent: BookExtent::Top,
                            bids,
                            asks,
                            sequence,
                        });
                    }
                }
            }
            "market_trades" => {
                for tr in block
                    .trades
                    .ok_or_else(|| err("market_trades missing trades"))?
                {
                    let side = match tr.side.as_deref() {
                        Some("BUY") => Some(Side::Buy),
                        Some("SELL") => Some(Side::Sell),
                        None | Some("" | "UNKNOWN_ORDER_SIDE") => None,
                        Some(other) => {
                            return Err(err(&format!(
                                "unexpected Coinbase market_trade side {other:?}"
                            )))
                        }
                    };
                    events.push(Event::TradePrint {
                        origin: ORIGIN.into(),
                        listing: listing(&tr.product_id),
                        side,
                        price: number(channel, "trade.price", tr.price)?,
                        qty: number(channel, "trade.size", tr.size)?,
                        trade_id: match tr.trade_id {
                            Some(x) => x.into_owned(),
                            None => String::new(),
                        },
                        event_ts: tr.time.as_deref().and_then(|t| parse_rfc3339(ORIGIN, t)),
                        sending_ts: None,
                    });
                }
            }
            "status" => {
                for p in block.products.into_iter().flatten() {
                    let pid = p.id.as_ref();
                    let status = p.status.as_ref();
                    let kind = match status {
                        "online" | "limit_only" | "post_only" => LifecycleKind::Activated,
                        "delisted" | "internal" => LifecycleKind::Closed,
                        "offline" | "cancel_only" => LifecycleKind::Halted,
                        other => {
                            return Err(err(&format!(
                                "unhandled Coinbase product status {other:?}"
                            )))
                        }
                    };
                    let terms = serde_json::Value::Object(p.terms);
                    super::declare_product(channel, &mut events, &terms, pid, Some(status))?;
                    events.push(Event::LifecycleSignal {
                        origin: ORIGIN.into(),
                        target: listing(pid),
                        kind,
                        detail: p.status.into_owned(),
                        effective_at: None,
                    });
                }
            }
            other => return Err(err(&format!("unhandled Coinbase WS channel {other:?}"))),
        }
    }
    Ok(events)
}
