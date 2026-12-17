//! Outbound wire order-body grammar encoders and decoders (bijection boundary).
//!
//! Strictly separates venue wire syntax (how a venue spells ticker, side, quantity, price, and
//! order envelope on the wire) from economic/fee/contract terms (which live exclusively as
//! declarative data in [`view::View`]). Both [`encode_order_submission`] and [`decode_order_wire`]
//! live here so neither `desk::decide` nor `capture::orders` carries closed venue syntax tables.

use exact::amount::Rounding;
use exact::decimal::{read as read_decimal, Exponents};
use exact::funding::{binary_order_debit, quote_buy_order_bounds, OrderSpec};
use exact::instant::UtcInstant;
use exact::num::{Int, Mag, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::{ParamValue, Side};
use serde::Deserialize;
use serde_json::value::RawValue;
use serde_json::{json, Value};
use std::borrow::Cow;
use view::{EndpointDecision, OrderIntent, View};

// classified(wire_fact): RFC 8259 section 7 control-character upper bound (U+0000..U+001F)
const RFC8259_CTRL_LIMIT: u8 = 0x20;
// classified(wire_fact): 4 bits per hexadecimal nibble
const HEX_NIBBLE_SHIFT: u8 = 4;
// classified(wire_fact): 4-bit hexadecimal nibble mask
const HEX_NIBBLE_MASK: u8 = 0x0f;
// classified(wire_fact): base-16 hexadecimal alphabet length
const HEX_RADIX: usize = 16;
const HEX_DIGITS: &[u8; HEX_RADIX] = b"0123456789abcdef";
// classified(wire_fact): Kalshi V2 FixedPointDollars uses 4 decimal places
const KALSHI_PRICE_DECIMALS: u32 = 4;
// classified(estimated_band): initial byte headroom for outer order-submission JSON envelope fields
const ENVELOPE_OVERHEAD_BYTES: usize = 256;

/// Write `s` as an RFC 8259 §7 JSON string (including surrounding quotes) directly into `out`
/// without allocating intermediate `serde_json::Value` trees.
pub fn write_json_str(out: &mut Vec<u8>, s: &str) {
    out.push(b'"');
    let bytes = s.as_bytes();
    let mut start = 0usize;
    for (idx, &b) in bytes.iter().enumerate() {
        let esc: Option<&[u8]> = match b {
            b'"' => Some(b"\\\""),
            b'\\' => Some(b"\\\\"),
            b'\x08' => Some(b"\\b"),
            b'\x0c' => Some(b"\\f"),
            b'\n' => Some(b"\\n"),
            b'\r' => Some(b"\\r"),
            b'\t' => Some(b"\\t"),
            c if c < RFC8259_CTRL_LIMIT => {
                if start < idx {
                    out.extend_from_slice(&bytes[start..idx]);
                }
                out.extend_from_slice(b"\\u00");
                out.push(HEX_DIGITS[usize::from(c >> HEX_NIBBLE_SHIFT)]);
                out.push(HEX_DIGITS[usize::from(c & HEX_NIBBLE_MASK)]);
                start = idx + 1;
                continue;
            }
            _ => None,
        };
        if let Some(replacement) = esc {
            if start < idx {
                out.extend_from_slice(&bytes[start..idx]);
            }
            out.extend_from_slice(replacement);
            start = idx + 1;
        }
    }
    if start < bytes.len() {
        out.extend_from_slice(&bytes[start..]);
    }
    out.push(b'"');
}

/// Format an exact rational `value` on `step` with at least `minimum` decimal places, refusing
/// any non-decimal or lossy rounding.
pub fn format_wire_decimal(value: &Q, step: &PosQ, minimum: u32) -> Result<String, String> {
    wire_decimal(value, step, minimum)
}

/// Order time-in-force policy for venue-agnostic outbound order intents.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimeInForce {
    ImmediateOrCancel,
    GoodTillCanceled,
    Day,
}

/// Venue-agnostic outbound order intent produced by the decision engine and encoded into a
/// custodian submission JSON envelope strictly via [`encode_order_submission`].
///
/// Preserves original four-way [`OrderIntent`] (`BuyLong`, `SellLong`, `BuyShort`, `SellShort`)
/// rather than collapsing `BuyShort` (buying NO) and `SellLong` (selling YES) into `Side::Sell`.
#[derive(Clone, PartialEq, Eq)]
pub struct OutboundOrderIntent {
    pub origin: String,
    pub account: String,
    pub client_order_id: String,
    pub listing_code: String,
    pub intent: OrderIntent,
    pub qty: Q,
    pub limit_price: Q,
    pub worst_debit: Q,
    pub worst_loss: Q,
    pub time_in_force: TimeInForce,
    pub post_only: bool,
    pub deadline_monotonic_ns: u64,
}

impl OutboundOrderIntent {
    /// YES-normalized book side implied by [`Self::intent`].
    pub const fn side(&self) -> Side {
        self.intent.yes_side()
    }
}

fn format_mag_ascii(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!("mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii digits")
}

/// Exact coordinates for a signed delivery declaration. Unlike a venue
/// submission, the public grammar accepts arbitrary rational units.
pub fn format_ratio(value: &Q) -> String {
    let Q::Of { sign, size } = value else {
        return "0".into();
    };
    let mut result = format_mag_ascii(size.numer().as_mag());
    if *sign == Sign::Neg {
        result.insert(0, '-');
    }
    if !size.denom().is_one() {
        result.push('/');
        result.push_str(&format_mag_ascii(size.denom().as_mag()));
    }
    result
}

/// Format a non-negative exact rational `q` rounded UP (`Rounding::Up`) to `decimals` fixed
/// decimal places using pure integer arithmetic (zero floats).
pub fn format_q_decimal_ceil(q: &Q, decimals: u32) -> Result<String, String> {
    if q.is_negative() {
        return Err("format_q_decimal_ceil requires non-negative Q".to_owned());
    }
    let ten = PosMag::from_u64(10).expect("positive base");
    let mut scale_pos = PosMag::one();
    for _ in 0..decimals {
        scale_pos = scale_pos.mul(&ten);
    }
    let quantum = PosQ::unit_fraction(scale_pos.clone());
    let aligned = Rounding::Up.apply(&quantum, q);
    let scaled_q = aligned.mul(&quantum.reciprocal().to_q());
    let whole_mag = match scaled_q.floored().floor {
        Int::Zero => Mag::zero(),
        Int::Of {
            sign: Sign::Pos,
            mag,
        } => mag.into_mag(),
        Int::Of {
            sign: Sign::Neg, ..
        } => {
            return Err("unexpected negative scaled value".to_owned());
        }
    };
    if decimals == 0 {
        return Ok(format_mag_ascii(&whole_mag));
    }
    let dr = whole_mag.div_rem(&scale_pos);
    let int_part = format_mag_ascii(&dr.quot);
    let frac_raw = format_mag_ascii(&dr.rem);
    let pad = usize::try_from(decimals).expect("decimals fits usize");
    let frac_part = if frac_raw.len() < pad {
        let mut s = String::new();
        for _ in 0..(pad - frac_raw.len()) {
            s.push('0');
        }
        s.push_str(&frac_raw);
        s
    } else {
        frac_raw
    };
    Ok(format!("{int_part}.{frac_part}"))
}

/// A reduced denominator divides 10^k exactly when it has no primes
/// besides 2 and 5 and neither exponent exceeds k.
pub fn decimal_places_for_step(step: &PosQ) -> Option<u32> {
    let mut denominator = step.denom().as_mag().clone();
    let mut places = 0;
    for prime in [2, 5] {
        let divisor = PosMag::from_u64(prime).expect("positive prime");
        let mut count = 0u32;
        while !denominator.is_one() {
            let division = denominator.div_rem(&divisor);
            if !division.rem.is_zero() {
                break;
            }
            denominator = division.quot;
            count = count.checked_add(1)?;
        }
        places = places.max(count);
    }
    denominator.is_one().then_some(places)
}

/// A nondecimal grid can have decimal points (e.g. three thirds).
/// Preserve the actual coordinate and the venue's minimum padding.
fn wire_decimal(value: &Q, step: &PosQ, minimum: u32) -> Result<String, String> {
    let places = match value {
        Q::Zero => 0,
        Q::Of { size, .. } => {
            decimal_places_for_step(size).ok_or("wire value has no exact decimal expansion")?
        }
    };
    let padding = match decimal_places_for_step(step) {
        Some(scale) => minimum.max(scale),
        None => minimum,
    };
    let encoded = format_q_decimal_ceil(value, places.max(padding))?;
    if read_decimal(encoded.as_bytes(), Exponents::None).as_ref() != Some(value) {
        return Err("wire decimal changes the authorized amount".into());
    }
    Ok(encoded)
}

struct BrokerContractFields<'a> {
    local_symbol: &'a str,
    con_id: u64,
    exchange: &'a str,
    currency: &'a str,
    sec_type: &'a str,
}

/// Price and submit the very same contract. The writer addresses a TWS
/// order by conId, exchange and currency, not its display symbol. Never
/// round an identifier or accept a second, inconsistent route coordinate.
fn extract_broker_contract<'a>(
    listing: &'a view::Listing,
) -> Result<BrokerContractFields<'a>, &'static str> {
    fn text(s: &[u8]) -> Result<&str, &'static str> {
        std::str::from_utf8(s).map_err(|_| "invalid_broker_label")
    }
    let field = |k: &[u8]| -> Result<&'a ParamValue, &'static str> {
        let mut values = listing
            .params
            .iter()
            // classified(wire_fact): canonical view listing-parameter registry identifier
            .filter(|p| p.quantity.id().registry() == b"term" && p.quantity.id().code() == k)
            .map(|p| &p.value);
        let value = values.next().ok_or("missing_broker_coordinate")?;
        if values.any(|v| v != value) {
            return Err("ambiguous_broker_coordinate");
        }
        Ok(value)
    };
    let ParamValue::Scalar { value } = field(b"con_id")? else {
        return Err("invalid_contract_id");
    };
    let Int::Of {
        sign: Sign::Pos,
        mag,
    } = value.floored().floor
    else {
        return Err("invalid_contract_id");
    };
    let Mag::Small { value: id } = mag.into_mag() else {
        return Err("invalid_contract_id");
    };
    if Q::from_u64(id) != *value || i32::try_from(id).is_err() {
        return Err("invalid_contract_id");
    }
    let label = |k: &[u8]| -> Result<&'a str, &'static str> {
        let ParamValue::Quantity { quantity } = field(k)? else {
            return Err("invalid_broker_label");
        };
        if quantity.id().code().is_empty() {
            return Err("missing_broker_label");
        }
        text(quantity.id().code())
    };
    let ParamValue::Asset { asset } = field(b"quote_currency")? else {
        return Err("invalid_broker_currency");
    };
    Ok(BrokerContractFields {
        local_symbol: text(listing.agreement.id().code())?,
        con_id: id,
        exchange: label(b"exchange")?,
        currency: text(asset.id().code())?,
        sec_type: label(b"sec_type")?,
    })
}

fn write_broker_contract_bytes(
    listing: &view::Listing,
    out: &mut Vec<u8>,
) -> Result<(), &'static str> {
    let c = extract_broker_contract(listing)?;
    out.extend_from_slice(b"{\"local_symbol\":");
    write_json_str(out, c.local_symbol);
    out.extend_from_slice(b",\"con_id\":");
    out.extend_from_slice(c.con_id.to_string().as_bytes());
    out.extend_from_slice(b",\"exchange\":");
    write_json_str(out, c.exchange);
    out.extend_from_slice(b",\"currency\":");
    write_json_str(out, c.currency);
    out.extend_from_slice(b",\"sec_type\":");
    write_json_str(out, c.sec_type);
    out.push(b'}');
    Ok(())
}

/// Metadata resolved alongside a direct-byte outbound wire order body by [`write_order_body_bytes`].
#[derive(Clone)]
pub struct PreparedOrderMeta {
    pub method: String,
    pub target: String,
    pub asset_code: String,
    pub worst_debit_dec: String,
    pub worst_loss_dec: String,
    pub balance_grid: PosQ,
}

pub fn settlement_currency(listing: &view::Listing) -> Result<String, String> {
    let asset = listing.params.iter().find_map(|p| {
        if p.quantity.id().code() == b"quote_currency" {
            if let ParamValue::Asset { asset } = &p.value {
                return Some(asset);
            }
        }
        None
    }).ok_or("missing native settlement currency")?;
    std::str::from_utf8(asset.id().code()).map(str::to_owned)
        .map_err(|_| "invalid settlement currency".to_owned())
}

/// Write the exact outbound venue wire JSON body for `intent` directly into `body_out` with zero
/// intermediate `serde_json::Value` tree allocations, validating endpoint, venue terms, tick/lot
/// grids, and order limits against `view` at `at`.
pub fn write_order_body_bytes(
    view: &View,
    intent: &OutboundOrderIntent,
    at: &UtcInstant,
    body_out: &mut Vec<u8>,
) -> Result<PreparedOrderMeta, String> {
    let (method, target) = view
        .primary_submit_endpoint(&intent.origin, at)
        .ok_or_else(|| {
            format!(
                "no active submit endpoint declared for origin {:?}",
                intent.origin
            )
        })?;
    let tags = [("order_entry".to_owned(), "api".to_owned())];
    let terms = view
        .resolve_venue_terms(
            &intent.origin,
            &intent.account,
            &intent.listing_code,
            None,
            &tags,
            at,
        )
        .map_err(|err| format!("resolve terms for {:?}: {err}", intent.origin))?;
    if !terms.admits_sell
        && matches!(
            intent.intent,
            OrderIntent::SellLong | OrderIntent::SellShort
        )
    {
        return Err("sell_prohibited_by_contract_terms".to_owned());
    }

    let listing = view.resolved_listing_by_code(&intent.origin, &intent.listing_code)
        .ok_or("missing_order_contract")?;
    let asset_code = settlement_currency(&listing)?;

    // The limit is held to the step of the price band it lies in.
    let price_tick = terms
        .tick_at(&intent.limit_price)
        .ok_or_else(|| "off-grid execution".to_owned())?;
    if !intent.qty.is_positive()
        || Rounding::Up.apply(&terms.least_fill, &intent.qty) != intent.qty
        || Rounding::Up.apply(&price_tick, &intent.limit_price) != intent.limit_price
    {
        return Err("off-grid execution".into());
    }
    terms.conditions.limit_mode(
        intent.post_only,
        matches!(intent.time_in_force, TimeInForce::ImmediateOrCancel),
    )?;
    terms
        .conditions
        .check_limit(&terms.least_fill, &intent.limit_price, &intent.qty)?;
    let worst_debit_dec = wire_decimal(&intent.worst_debit, &terms.balance_grid, 2)?;
    let worst_loss_dec = wire_decimal(&intent.worst_loss, &terms.balance_grid, 2)?;
    let quantity = |padding| wire_decimal(&intent.qty, &terms.least_fill, padding);
    let price = |padding| wire_decimal(&intent.limit_price, &price_tick, padding);

    body_out.clear();
    // classified(wire_fact): per-origin wire order payload serialization schema
    match intent.origin.as_str() {
        "kalshi" => {
            // Kalshi V2 `FixedPointCount` uses 2dp (`"1.00"`) and `FixedPointDollars` uses 4dp.
            let qty_dec = quantity(2)?;
            let limit_dec = price(KALSHI_PRICE_DECIMALS)?;
            let side_str = match intent.side() {
                Side::Buy => "bid",
                Side::Sell => "ask",
            };
            let tif_str = match intent.time_in_force {
                TimeInForce::ImmediateOrCancel => "immediate_or_cancel",
                TimeInForce::GoodTillCanceled | TimeInForce::Day => "good_till_canceled",
            };
            body_out.extend_from_slice(b"{\"ticker\":");
            write_json_str(body_out, &intent.listing_code);
            body_out.extend_from_slice(b",\"client_order_id\":");
            write_json_str(body_out, &intent.client_order_id);
            body_out.extend_from_slice(b",\"side\":");
            write_json_str(body_out, side_str);
            body_out.extend_from_slice(b",\"count\":");
            write_json_str(body_out, &qty_dec);
            body_out.extend_from_slice(b",\"price\":");
            write_json_str(body_out, &limit_dec);
            body_out.extend_from_slice(b",\"time_in_force\":");
            write_json_str(body_out, tif_str);
            body_out.extend_from_slice(b",\"self_trade_prevention_type\":\"taker_at_cross\"");
            if !intent.intent.is_buy() {
                body_out.extend_from_slice(br#","reduce_only":true"#);
            }
            if intent.post_only {
                body_out.extend_from_slice(b",\"post_only\":true");
            }
            body_out.push(b'}');
        }
        "polymarket-us" => {
            let qty_dec = quantity(2)?;
            let limit_dec = price(2)?;
            let intent_str = match intent.intent {
                OrderIntent::BuyLong => "ORDER_INTENT_BUY_LONG",
                OrderIntent::SellLong => "ORDER_INTENT_SELL_LONG",
                OrderIntent::BuyShort => "ORDER_INTENT_BUY_SHORT",
                OrderIntent::SellShort => "ORDER_INTENT_SELL_SHORT",
            };
            let tif_str = match intent.time_in_force {
                TimeInForce::ImmediateOrCancel => "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
                TimeInForce::GoodTillCanceled | TimeInForce::Day => {
                    "TIME_IN_FORCE_GOOD_TILL_CANCEL"
                }
            };
            body_out.extend_from_slice(b"{\"marketSlug\":");
            write_json_str(body_out, &intent.listing_code);
            body_out.extend_from_slice(b",\"clientOrderId\":");
            write_json_str(body_out, &intent.client_order_id);
            body_out.extend_from_slice(b",\"intent\":");
            write_json_str(body_out, intent_str);
            body_out.extend_from_slice(b",\"type\":\"ORDER_TYPE_LIMIT\",\"quantity\":");
            write_json_str(body_out, &qty_dec);
            body_out.extend_from_slice(b",\"price\":{\"value\":");
            write_json_str(body_out, &limit_dec);
            body_out.extend_from_slice(b",\"currency\":");
            write_json_str(body_out, &asset_code);
            body_out.extend_from_slice(b"},\"tif\":");
            write_json_str(body_out, tif_str);
            if intent.post_only {
                body_out.extend_from_slice(b",\"participateDontInitiate\":true");
            }
            body_out.push(b'}');
        }
        "coinbase" => {
            let qty_dec = quantity(0)?;
            let limit_dec = price(0)?;
            let side_str = match intent.intent {
                OrderIntent::BuyLong => "BUY",
                OrderIntent::SellLong => "SELL",
                OrderIntent::BuyShort | OrderIntent::SellShort => {
                    return Err("unsupported_short_intent_for_origin".to_owned());
                }
            };
            body_out.extend_from_slice(b"{\"client_order_id\":");
            write_json_str(body_out, &intent.client_order_id);
            body_out.extend_from_slice(b",\"product_id\":");
            write_json_str(body_out, &intent.listing_code);
            body_out.extend_from_slice(b",\"side\":");
            write_json_str(body_out, side_str);
            body_out.extend_from_slice(b",\"order_configuration\":");
            match intent.time_in_force {
                TimeInForce::ImmediateOrCancel => {
                    body_out.extend_from_slice(b"{\"sor_limit_ioc\":{\"base_size\":");
                    write_json_str(body_out, &qty_dec);
                    body_out.extend_from_slice(b",\"limit_price\":");
                    write_json_str(body_out, &limit_dec);
                    body_out.extend_from_slice(b"}}");
                }
                TimeInForce::GoodTillCanceled | TimeInForce::Day => {
                    body_out.extend_from_slice(b"{\"limit_limit_gtc\":{\"base_size\":");
                    write_json_str(body_out, &qty_dec);
                    body_out.extend_from_slice(b",\"limit_price\":");
                    write_json_str(body_out, &limit_dec);
                    body_out.extend_from_slice(b",\"post_only\":");
                    body_out.extend_from_slice(if intent.post_only { b"true" } else { b"false" });
                    body_out.extend_from_slice(b"}}");
                }
            }
            body_out.push(b'}');
        }
        "ibkr" => {
            if intent.post_only {
                return Err("broker LMT wire cannot express post-only".into());
            }
            let qty_dec = quantity(0)?;
            let limit_dec = price(0)?;
            let action_str = match intent.intent {
                OrderIntent::BuyLong => "BUY",
                OrderIntent::SellLong => "SELL",
                OrderIntent::BuyShort | OrderIntent::SellShort => {
                    return Err("unsupported_short_intent_for_origin".to_owned());
                }
            };
            let tif_str = match intent.time_in_force {
                TimeInForce::ImmediateOrCancel => "IOC",
                TimeInForce::GoodTillCanceled => "GTC",
                TimeInForce::Day => "DAY",
            };
            body_out.extend_from_slice(b"{\"contract\":");
            write_broker_contract_bytes(
                &listing,
                body_out,
            )?;
            body_out.extend_from_slice(b",\"action\":");
            write_json_str(body_out, action_str);
            body_out.extend_from_slice(b",\"order_type\":\"LMT\",\"total_quantity\":");
            write_json_str(body_out, &qty_dec);
            body_out.extend_from_slice(b",\"limit_price\":");
            write_json_str(body_out, &limit_dec);
            body_out.extend_from_slice(b",\"tif\":");
            write_json_str(body_out, tif_str);
            body_out.extend_from_slice(b",\"account\":");
            write_json_str(body_out, &intent.account);
            body_out.extend_from_slice(b",\"order_ref\":");
            write_json_str(body_out, &intent.client_order_id);
            body_out.push(b'}');
        }
        other => {
            return Err(format!(
                "wire order encoder not declared for origin {other:?}"
            ));
        }
    }

    Ok(PreparedOrderMeta {
        method: method.to_owned(),
        target: target.to_owned(),
        asset_code,
        worst_debit_dec,
        worst_loss_dec,
        balance_grid: terms.balance_grid,
    })
}

/// Encode a venue-agnostic [`OutboundOrderIntent`] into a canonical custodian submission JSON
/// payload directly as UTF-8 JSON bytes (zero intermediate `serde_json::Value` trees), resolving
/// the venue's allowlisted submit `(method, target)`, quote asset, exact quantity/price/balance
/// decimal scales, and contract metadata directly from [`View`].
pub fn encode_order_submission(
    view: &View,
    intent: &OutboundOrderIntent,
    at: &UtcInstant,
) -> Result<Vec<u8>, String> {
    let mut body = Vec::new();
    let meta = write_order_body_bytes(view, intent, at, &mut body)?;
    let mut out = Vec::with_capacity(body.len() + ENVELOPE_OVERHEAD_BYTES);
    out.extend_from_slice(b"{\"client_order_id\":");
    write_json_str(&mut out, &intent.client_order_id);
    out.extend_from_slice(b",\"origin\":");
    write_json_str(&mut out, &intent.origin);
    out.extend_from_slice(b",\"method\":");
    write_json_str(&mut out, &meta.method);
    out.extend_from_slice(b",\"target\":");
    write_json_str(&mut out, &meta.target);
    out.extend_from_slice(b",\"asset\":");
    write_json_str(&mut out, &meta.asset_code);
    out.extend_from_slice(b",\"worst_debit\":");
    write_json_str(&mut out, &meta.worst_debit_dec);
    out.extend_from_slice(b",\"worst_loss\":");
    write_json_str(&mut out, &meta.worst_loss_dec);
    out.extend_from_slice(b",\"deadline_monotonic_ns\":");
    out.extend_from_slice(intent.deadline_monotonic_ns.to_string().as_bytes());
    out.extend_from_slice(b",\"body\":");
    out.extend_from_slice(&body);
    out.push(b'}');
    Ok(out)
}

/// A cancellation's request ID and original order ID are different
/// namespaces. Custody proves the association with the scoped reserve.
pub struct OutboundCancel<'a> {
    pub origin: &'a str,
    pub asset: &'a exact::name::Asset,
    pub client_order_id: &'a str,
    pub original_client_id: &'a str,
    pub order_id: &'a str,
    /// The cancelled order's listing, as its reserve states it, for a cancel form that names it.
    pub listing: Option<&'a exact::name::Agreement>,
    pub deadline_monotonic_ns: u64,
}

#[derive(Clone, PartialEq, Eq)]
struct CancelBodyTemplate {
    /// Static compact JSON byte slices interleaved around `slots` (`literals.len() == slots.len() + 1`).
    literals: Vec<Vec<u8>>,
    slots: Vec<view::CancelValue>,
}

impl CancelBodyTemplate {
    fn compile(text: &str) -> Result<Self, String> {
        fn walk(
            value: &Value,
            cur: &mut Vec<u8>,
            literals: &mut Vec<Vec<u8>>,
            slots: &mut Vec<view::CancelValue>,
        ) -> Result<(), String> {
            match value {
                Value::Object(fields) => match fields.get(view::CANCEL_SLOT_KEY) {
                    Some(name) => {
                        let slot = name
                            .as_str()
                            .and_then(view::CancelValue::slot)
                            .ok_or("a slot object names no slot")?;
                        literals.push(std::mem::take(cur));
                        slots.push(slot);
                    }
                    None => {
                        cur.push(b'{');
                        for (idx, (k, v)) in fields.iter().enumerate() {
                            if idx > 0 {
                                cur.push(b',');
                            }
                            write_json_str(cur, k);
                            cur.push(b':');
                            walk(v, cur, literals, slots)?;
                        }
                        cur.push(b'}');
                    }
                },
                Value::Array(items) => {
                    cur.push(b'[');
                    for (idx, item) in items.iter().enumerate() {
                        if idx > 0 {
                            cur.push(b',');
                        }
                        walk(item, cur, literals, slots)?;
                    }
                    cur.push(b']');
                }
                Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {
                    serde_json::to_writer(&mut *cur, value).map_err(|err| err.to_string())?;
                }
            }
            Ok(())
        }

        let parsed: Value = serde_json::from_str(text).map_err(|err| err.to_string())?;
        let mut literals = Vec::new();
        let mut slots = Vec::new();
        let mut cur = Vec::new();
        walk(&parsed, &mut cur, &mut literals, &mut slots)?;
        literals.push(cur);
        Ok(Self { literals, slots })
    }

    fn render_into(
        &self,
        order_id: &str,
        listing: Option<&str>,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        out.clear();
        for (idx, slot) in self.slots.iter().enumerate() {
            out.extend_from_slice(&self.literals[idx]);
            let val = match slot {
                view::CancelValue::Literal(literal) => literal.as_str(),
                view::CancelValue::OrderId => order_id,
                view::CancelValue::Listing => listing.ok_or_else(|| {
                    "the cancel form names the order's listing, which its reserve does not state"
                        .to_owned()
                })?,
            };
            write_json_str(out, val);
        }
        if let Some(tail) = self.literals.last() {
            out.extend_from_slice(tail);
        }
        Ok(())
    }
}

/// Precompiled single-order cancel template derived once from a venue's declared
/// [`view::OrderEndpointConfig`]. Hot cancels render target and body bytes directly into caller
/// buffers with zero `serde_json` parsing or `serde_json::Value` tree construction.
#[derive(Clone, PartialEq, Eq)]
pub struct CancelTemplate {
    method: String,
    transport: view::OrderTransport,
    path_has_id_segment: bool,
    path_parts: Vec<String>,
    query: Vec<(String, view::CancelValue)>,
    body: Option<CancelBodyTemplate>,
}

fn path_segment(id: &str) -> bool {
    !matches!(id, "" | "." | "..")
        && id.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_' | b'.' | b'~'))
}

impl CancelTemplate {
    /// Compile the single declared cancel rule of `cfg` into a reusable direct-byte template.
    pub fn compile(cfg: &view::OrderEndpointConfig) -> Result<Self, String> {
        let (rule, template) = Self::compile_with_rule(cfg)?;
        let _ = rule;
        Ok(template)
    }

    /// Bind the solicitation before send. Only its ticket remains variable
    /// when the reply arrives, including when a guard has already fired.
    pub fn quote(cfg: &view::OrderEndpointConfig, rfq: &str) -> Result<Self, String> {
        if !path_segment(rfq) || cfg.transport != view::OrderTransport::Http1Tls {
            return Err("invalid RFQ cancel address".into());
        }
        let mut rules = cfg.endpoints.iter().filter(|rule| {
            rule.is_cancel && rule.path.split('/').any(|part| part == "{quote_id}")
        });
        let rule = rules.next().ok_or("missing ticket cancellation")?;
        if rules.next().is_some() || rule.cancel.is_some()
            || rule.path.split('/').filter(|p| *p == "{rfq_id}").count() != 1
            || rule.path.split('/').filter(|p| *p == "{quote_id}").count() != 1
        {
            return Err("ambiguous ticket cancellation".into());
        }
        let mut path_parts = vec![String::new()];
        let mut segments = rule.path.split('/');
        if segments.next() != Some("") {
            return Err("relative ticket path".into());
        }
        for segment in segments {
            let part = path_parts.last_mut().expect("path prefix");
            part.push('/');
            match segment {
                "{rfq_id}" => part.push_str(rfq),
                "{quote_id}" => path_parts.push(String::new()),
                name if path_segment(name) => part.push_str(name),
                _ => return Err("unbound ticket cancellation".into()),
            }
        }
        Ok(Self {
            method: rule.method.clone(),
            transport: cfg.transport,
            path_has_id_segment: true,
            path_parts,
            query: Vec::new(),
            body: None,
        })
    }

    fn compile_with_rule(
        cfg: &view::OrderEndpointConfig,
    ) -> Result<(&view::OrderEndpointRule, Self), String> {
        let mut declared = cfg
            .endpoints
            .iter()
            .filter_map(|rule| Some((rule, rule.cancel.as_ref()?)));
        let (rule, form) = declared.next().ok_or("no declared single-order cancel")?;
        if declared.next().is_some() {
            return Err("more than one declared single-order cancel".into());
        }
        if !rule.is_cancel {
            return Err("a cancel form on an endpoint that is no cancel".into());
        }
        let path_has_id_segment = rule.path.split('/').any(|segment| segment == "{id}");
        let path_parts: Vec<String> = rule.path.split("{id}").map(str::to_owned).collect();
        let mut query = Vec::with_capacity(form.query.len());
        for (at, pair) in form.query.iter().enumerate() {
            let mut prefix = String::new();
            prefix.push(if at == 0 { '?' } else { '&' });
            prefix.push_str(&crate::sources::percent_encode_query_value(&pair.key));
            prefix.push('=');
            query.push((prefix, pair.value.clone()));
        }
        let body = match &form.body {
            None => None,
            Some(text) => Some(CancelBodyTemplate::compile(text)?),
        };
        Ok((
            rule,
            Self {
                method: rule.method.clone(),
                transport: cfg.transport,
                path_has_id_segment,
                path_parts,
                query,
                body,
            },
        ))
    }

    /// HTTP/protocol method declared for this single-order cancel.
    pub fn method(&self) -> &str {
        self.method.as_str()
    }

    /// Render the cancel request target and raw JSON body bytes directly into `target_out` and
    /// `body_out`, returning the declared method. `body_out` is cleared and left empty when the
    /// venue's cancel form declares no body.
    pub fn render_into(
        &self,
        order_id: &str,
        listing: Option<&str>,
        target_out: &mut String,
        body_out: &mut Vec<u8>,
    ) -> Result<&str, String> {
        if order_id.is_empty() {
            return Err("a cancel names no order".into());
        }
        // Over HTTP the id becomes a segment of the request's path, so it must be one. Over a
        // broker session it only rides in the target, which the gate reads back up to its first
        // `/`, and the cancel goes by the address the session gave the order (an IBKR identity is
        // `perm:<id>` or `api:<client>:<id>`).
        let addressable = match self.transport {
            view::OrderTransport::Http1Tls => path_segment(order_id),
            view::OrderTransport::TwsProto => !order_id.bytes().any(|c| c == b'/'),
        };
        if self.path_has_id_segment && !addressable {
            return Err("order ID cannot be encoded as a single path segment".into());
        }
        target_out.clear();
        for (idx, part) in self.path_parts.iter().enumerate() {
            if idx > 0 {
                target_out.push_str(order_id);
            }
            target_out.push_str(part);
        }
        for (prefix, value) in &self.query {
            target_out.push_str(prefix);
            let raw = match value {
                view::CancelValue::Literal(literal) => literal.as_str(),
                view::CancelValue::OrderId => order_id,
                view::CancelValue::Listing => listing.ok_or_else(|| {
                    "the cancel form names the order's listing, which its reserve does not state"
                        .to_owned()
                })?,
            };
            target_out.push_str(&crate::sources::percent_encode_query_value(raw));
        }
        match &self.body {
            None => body_out.clear(),
            Some(tpl) => tpl.render_into(order_id, listing, body_out)?,
        }
        Ok(self.method.as_str())
    }
}

/// The cancel of one order, written as its venue documents it: the one endpoint that declares a
/// [`view::CancelForm`], with `{id}`, the query and the body filled from the order. Some venues
/// also class an amend, a group command or quote management as cancels; an endpoint without a
/// form is never written as one.
pub fn cancel_endpoint<'a>(
    cfg: &'a view::OrderEndpointConfig,
    order_id: &str,
    listing: Option<&str>,
) -> Result<(&'a str, String, Value), String> {
    if order_id.is_empty() {
        return Err("a cancel names no order".into());
    }
    let (rule, template) = CancelTemplate::compile_with_rule(cfg)?;
    let mut target = String::new();
    let mut body_bytes = Vec::new();
    template.render_into(order_id, listing, &mut target, &mut body_bytes)?;
    let body = if body_bytes.is_empty() {
        Value::Null
    } else {
        serde_json::from_slice(&body_bytes).map_err(|err| err.to_string())?
    };
    Ok((rule.method.as_str(), target, body))
}

pub fn encode_order_cancellation(
    view: &View,
    intent: &OutboundCancel<'_>,
    at: &UtcInstant,
) -> Result<Value, String> {
    if intent.origin.is_empty()
        || intent.client_order_id.is_empty()
        || intent.original_client_id.is_empty()
        || intent.client_order_id == intent.original_client_id
        || intent.deadline_monotonic_ns == 0
    {
        return Err("unscoped or reused cancellation ID".into());
    }
    let cfg = view
        .order_endpoint_config(intent.origin, at)
        .ok_or("no active order protocol")?;
    let listing = intent
        .listing
        .map(|agreement| std::str::from_utf8(agreement.id().code()))
        .transpose()
        .map_err(|err| err.to_string())?;
    let (method, target, body) = cancel_endpoint(cfg, intent.order_id, listing)?;
    if view.check_order_endpoint(intent.origin, method, &target, at)
        != view::EndpointDecision::AllowedCancel
    {
        return Err("cancel endpoint is inactive".into());
    }
    let asset = std::str::from_utf8(intent.asset.id().code()).map_err(|e| e.to_string())?;
    Ok(json!({
        "client_order_id":intent.client_order_id, "origin":intent.origin,
        "cancel_client_order_id":intent.original_client_id,
        "method":method,"target":target,"body":body,"asset":asset,
        "worst_debit":"0","worst_loss":"0","deadline_monotonic_ns":intent.deadline_monotonic_ns,
    }))
}

/// Quantity and price specification decoded from an outbound wire order body.
#[derive(Clone, PartialEq, Eq)]
pub enum OrderQtyWire {
    /// Contract or base-asset quantity at an explicit limit price (plus optional upper fill price
    /// cap on linear sells).
    ContractsAtLimit {
        qty: Q,
        limit_price: Q,
        max_fill_price: Option<Q>,
    },
    /// Quote-denominated buy order (`quote_size` in quote currency).
    QuoteBuy { quote_size: Q },
    /// Two-sided maker quote bound to a live open RFQ carrying either
    /// explicit contract quantity (`qty`) or taker spend budget (`target_cost`), plus maker bids.
    RfqQuote {
        rfq_id: String,
        subaccount: Option<u32>,
        qty: Option<Q>,
        target_cost: Option<Q>,
        yes_bid: Q,
        no_bid: Q,
    },
}

/// Venue-agnostic order intent decoded strictly from a venue's wire JSON payload.
#[derive(Clone, PartialEq, Eq)]
pub struct DecodedOrderWire {
    pub listing_code: String,
    pub side: Side,
    pub intent: OrderIntent,
    /// Native close instruction. A two-way ask alone does not imply a close.
    pub reduce_only: bool,
    pub qty: OrderQtyWire,
    pub post_only: bool,
    pub immediate: bool,
    /// Order-channel context tags (e.g. `("order_entry", "api")`).
    pub tags: Vec<(String, String)>,
}

impl DecodedOrderWire {
    pub fn position_commitment(&self) -> Option<(Side, Q)> {
        match &self.qty {
            OrderQtyWire::ContractsAtLimit { qty, .. } => Some((self.side, qty.clone())),
            OrderQtyWire::QuoteBuy { .. } | OrderQtyWire::RfqQuote { .. } => None,
        }
    }

    pub fn check_conditions(&self, terms: &view::ResolvedVenueTerms) -> Result<(), &'static str> {
        match &self.qty {
            OrderQtyWire::ContractsAtLimit { qty, limit_price, .. } => {
                terms.conditions.limit_mode(self.post_only, self.immediate)?;
                terms.conditions.check_limit(&terms.least_fill, limit_price, qty)
            }
            OrderQtyWire::QuoteBuy { quote_size } => terms.conditions.quote_buy(quote_size),
            OrderQtyWire::RfqQuote { .. } => terms.conditions.limit_mode(self.post_only, self.immediate),
        }
    }
}

/// A ticket belongs to its solicitation. It is not an order ID.
pub fn quote_form<'a>(
    cfg: &'a view::OrderEndpointConfig,
    method: &str,
    target: &str,
) -> Option<&'a view::QuoteForm> {
    cfg.endpoints.iter().find(|rule| rule.method == method && rule.path == target)?
        .quote.as_deref()
}

pub fn quote_id(field: &str, bytes: &[u8]) -> Result<String, &'static str> {
    let reply: Value = serde_json::from_slice(bytes).map_err(|_| "invalid quotation acknowledgement")?;
    if reply.get("error").is_some_and(|error| !error.is_null()) || reply.get("executions").is_some() {
        return Err("inconsistent quotation acknowledgement");
    }
    reply[field].as_str()
        .filter(|id| !id.is_empty() && id.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_')))
        .map(str::to_owned)
        .ok_or("missing native quotation id")
}

/// Invert the identity used by the balance and order readers. The
/// wire allows omission only for the primary account.
pub fn quote_subaccount(account: &str) -> Result<u32, &'static str> {
    let Some((root, value)) = account.rsplit_once(":sub:") else {
        return Ok(0);
    };
    let number = value.parse::<u32>().map_err(|_| "invalid_quote_subaccount")?;
    let expected = crate::kalshi::subaccount_identity("quote", root, Some(i64::from(number)))
        .map_err(|_| "invalid_quote_subaccount")?;
    // classified(wire_fact): CreateQuoteRequest.subaccount names 0..63.
    if root.is_empty() || expected != account || number > 63 {
        return Err("invalid_quote_subaccount");
    }
    Ok(number)
}

/// A zero premium disables a side, so it stays zero when the wire
/// spells a short bid as the counterparty's long purchase price.
fn short_axis(form: &view::QuoteForm, price: &Q) -> Q {
    if form.short_as_ask && !price.is_zero() {
        Q::one().sub(price)
    } else {
        price.clone()
    }
}

fn quote_prices(long: &Q, short: &Q) -> Result<(), &'static str> {
    if long.is_zero() && short.is_zero() {
        return Err("quote_bids_both_zero");
    }
    for price in [long, short] {
        if price.is_negative() || !matches!(price.compare(&Q::one()), exact::num::Cmp::Less) {
            return Err("invalid_quote_bid_price");
        }
    }
    Ok(())
}

pub fn encode_rfq_quote(
    cfg: &view::OrderEndpointConfig,
    rfq_id: &str,
    (yes_bid, no_bid): (&Q, &Q),
    rest_remainder: bool,
    post_only: bool,
    subaccount: Option<u32>,
    allowed_leg_misses: Option<u8>,
) -> Result<(String, String, Value), String> {
    let (rule, form) = cfg.endpoints.iter()
        .find_map(|rule| Some((rule, rule.quote.as_deref()?)))
        .ok_or("no declared quotation endpoint")?;
    // Decoding also passes through this check during canonical re-encoding.
    check_quote_mode(form, post_only)?;
    if rfq_id.is_empty() {
        return Err("missing_rfq_id".to_owned());
    }
    quote_prices(yes_bid, no_bid)?;
    let quoted = |price: &Q| -> Result<String, String> {
        let decimals = match (form.decimals, price) {
            (Some(n), _) => n,
            (None, Q::Zero) => 0,
            (None, Q::Of { size, .. }) => decimal_places_for_step(size).ok_or("quote_bid_off_decimal_grid")?,
        };
        let value = format_q_decimal_ceil(price, decimals)?;
        if read_decimal(value.as_bytes(), Exponents::None).as_ref() != Some(price) {
            return Err("quote_bid_off_decimal_grid".to_owned());
        }
        Ok(value)
    };
    let mut obj = serde_json::Map::new();
    obj.insert(form.solicitation.clone(), json!(rfq_id));
    obj.insert(form.long_bid.clone(), json!(quoted(yes_bid)?));
    obj.insert(form.short_bid.clone(), json!(quoted(&short_axis(form, no_bid))?));
    obj.insert(form.rest.clone(), json!(rest_remainder));
    if post_only {
        obj.insert(form.post_only.clone(), json!(true));
    }
    if let (Some(key), Some(value)) = (&form.subaccount, subaccount) {
        obj.insert(key.clone(), json!(value));
    }
    if let Some(misses) = allowed_leg_misses {
        if let Some(key) = &form.leg_misses {
            obj.insert(key.clone(), json!(misses));
        } else if misses != 0 {
            return Err("unrepresentable_leg_misses".to_owned());
        }
    }
    Ok((rule.method.clone(), rule.path.clone(), Value::Object(obj)))
}

fn check_quote_mode(form: &view::QuoteForm, post_only: bool) -> Result<(), &'static str> {
    if form.requires_post_only && !post_only {
        return Err("quote_requires_post_only");
    }
    Ok(())
}

fn decode_quote(origin: &str, raw: &[u8], view: &View) -> Result<DecodedOrderWire, &'static str> {
    let at = view.current_utc().ok_or("missing_quote_clock")?;
    let cfg = view.order_endpoint_config(origin, &at).ok_or("missing_quote_terms")?;
    let form = cfg.endpoints.iter().find_map(|rule| rule.quote.as_deref()).ok_or("missing_quote_terms")?;
    let body: Value = serde_json::from_slice(raw).map_err(|_| "invalid_quote_body")?;
    let rfq_id = body[&form.solicitation].as_str().filter(|s| !s.is_empty()).ok_or("missing_rfq_id")?;
    let rfq = view.open_rfqs().get(&(origin.to_owned(), rfq_id.to_owned())).ok_or("unknown_rfq_id")?;
    if rfq.action != view::RfqAction::Created {
        return Err("rfq_no_longer_quotable");
    }
    let premium = |name: &str| {
        body[name].as_str().and_then(|s| read_decimal(s.as_bytes(), Exponents::None))
            .ok_or("invalid_quote_bid_price")
    };
    let yes_bid = premium(&form.long_bid)?;
    let raw_short = premium(&form.short_bid)?;
    quote_prices(&yes_bid, &raw_short)?;
    if let Some(tick) = &rfq.details.tick_size {
        let Q::Of { sign: exact::num::Sign::Pos, size } = tick else {
            return Err("invalid_rfq_tick");
        };
        for price in [&yes_bid, &raw_short] {
            if exact::amount::Rounding::Up.apply(size, price) != *price {
                return Err("off_grid_quote_bid");
            }
        }
    }
    let no_bid = short_axis(form, &raw_short);
    let rest = body[&form.rest].as_bool().ok_or("missing_rest_remainder")?;
    let post_only = match body.get(&form.post_only) {
        Some(v) => v.as_bool().ok_or("invalid_quote_post_only")?,
        None => false,
    };
    let unsigned = |key: &Option<String>| -> Result<Option<u64>, &'static str> {
        key.as_ref().and_then(|k| body.get(k)).map(|v| v.as_u64().ok_or("invalid_quote_integer")).transpose()
    };
    let subaccount = unsigned(&form.subaccount)?
        .map(|x| u32::try_from(x).map_err(|_| "invalid_quote_subaccount")).transpose()?;
    let misses = unsigned(&form.leg_misses)?
        .map(|x| u8::try_from(x).map_err(|_| "invalid_quote_leg_misses")).transpose()?;
    if form.leg_misses.is_some() && rfq.details.allowed_leg_misses.is_none() && !rfq.details.legs.is_empty() {
        return Err("unknown_combo_leg_misses");
    }
    match (misses, rfq.details.allowed_leg_misses) {
        (Some(a), Some(b)) if a == b => {}
        (None | Some(0), None | Some(0)) => {}
        _ => return Err("allowed_leg_misses_mismatch"),
    }
    let (_, _, canonical) = encode_rfq_quote(cfg, rfq_id, (&yes_bid, &no_bid), rest, post_only, subaccount, misses)
        .map_err(|_| "unrepresentable_quote")?;
    if canonical != body {
        return Err("noncanonical_quote_body");
    }
    let listing_code = std::str::from_utf8(rfq.listing.id().code()).map_err(|_| "invalid_rfq_listing")?;
    if listing_code.is_empty() {
        return Err("missing_rfq_listing");
    }
    let qty = rfq.qty.clone().filter(Q::is_positive);
    let target_cost = rfq.details.target_cost.clone().filter(Q::is_positive);
    if qty.is_some() == target_cost.is_some() {
        return Err("unbounded_rfq_exposure");
    }
    Ok(DecodedOrderWire {
        listing_code: listing_code.to_owned(),
        post_only,
        immediate: false,
        side: Side::Buy,
        intent: OrderIntent::BuyLong,
        reduce_only: false,
        qty: OrderQtyWire::RfqQuote { rfq_id: rfq_id.to_owned(), subaccount, qty, target_cost, yes_bid, no_bid },
        tags: vec![("order_entry".to_owned(), "api".to_owned())],
    })
}

/// Decode an outbound wire order JSON body for `origin` into a venue-agnostic [`DecodedOrderWire`].
/// Delegates directly to the single canonical [`decode_order_wire_bytes`] parser so live byte
/// paths and `Value`-based replay/audit callers execute identical validation and decoding logic.
pub fn decode_order_wire(
    origin: &str,
    body: &Value,
    folded: &view::Folded,
) -> Result<DecodedOrderWire, &'static str> {
    if !body.is_object() {
        return Err("missing_order_body");
    }
    let Ok(bytes) = serde_json::to_vec(body) else {
        return Err("missing_order_body");
    };
    decode_order_wire_bytes(origin, &bytes, folded)
}

fn read_raw_q(raw: &RawValue) -> Option<Q> {
    let text = raw.get().trim();
    let bytes = text.as_bytes();
    if let [b'"', inner @ .., b'"'] = bytes {
        if !inner.contains(&b'\\') {
            return read_decimal(inner, Exponents::None);
        }
        return match serde_json::from_str::<String>(text) {
            Ok(unescaped) => read_decimal(unescaped.as_bytes(), Exponents::None),
            Err(_) => None,
        };
    }
    if bytes
        .first()
        .is_some_and(|b| b.is_ascii_digit() || *b == b'-')
    {
        return read_decimal(bytes, Exponents::None);
    }
    None
}

fn read_raw_decimal_string(raw: &RawValue) -> Option<String> {
    let text = raw.get().trim();
    let bytes = text.as_bytes();
    if let [b'"', .., b'"'] = bytes {
        return match serde_json::from_str::<String>(text) {
            Ok(s) if !s.is_empty() => Some(s),
            Ok(_) | Err(_) => None,
        };
    }
    if bytes
        .first()
        .is_some_and(|b| b.is_ascii_digit() || *b == b'-')
    {
        return Some(text.to_owned());
    }
    None
}

fn read_raw_bool(raw: &RawValue) -> Option<bool> {
    match raw.get().trim() {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

fn read_raw_u64(raw: &RawValue) -> Option<u64> {
    let Ok(n) = raw.get().trim().parse::<u64>() else {
        return None;
    };
    Some(n)
}

fn read_raw_str<'a>(raw: &'a RawValue) -> Option<Cow<'a, str>> {
    let text = raw.get().trim();
    let bytes = text.as_bytes();
    if let [b'"', inner @ .., b'"'] = bytes {
        if !inner.contains(&b'\\') {
            return Some(Cow::Borrowed(&text[1..text.len() - 1]));
        }
        return match serde_json::from_str::<String>(text) {
            Ok(unescaped) => Some(Cow::Owned(unescaped)),
            Err(_) => None,
        };
    }
    None
}

/// Check that every declared idempotency key present as a string in the top-level JSON object of
/// `body_bytes` matches `client_order_id`, without building a `serde_json::Value` tree.
pub fn check_body_idempotency_bytes(
    body_bytes: &[u8],
    idempotency_keys: &[String],
    client_order_id: &str,
) -> bool {
    if body_bytes.is_empty() || idempotency_keys.is_empty() {
        return true;
    }
    struct CheckVisitor<'a> {
        keys: &'a [String],
        expected: &'a str,
    }
    impl<'de> serde::de::Visitor<'de> for CheckVisitor<'_> {
        type Value = bool;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a JSON object")
        }
        fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<bool, A::Error> {
            let mut matched = true;
            while let Some(key) = map.next_key::<Cow<'de, str>>()? {
                if self.keys.iter().any(|k| k.as_str() == key.as_ref()) {
                    let raw: &'de RawValue = map.next_value()?;
                    if let Some(val) = read_raw_str(raw) {
                        if val.as_ref() != self.expected {
                            matched = false;
                        }
                    }
                } else {
                    let _: serde::de::IgnoredAny = map.next_value()?;
                }
            }
            Ok(matched)
        }
    }
    let Some(start) = body_bytes.iter().position(|b| !b.is_ascii_whitespace()) else {
        return true;
    };
    if body_bytes[start] != b'{' {
        return true;
    }
    let mut de = serde_json::Deserializer::from_slice(body_bytes);
    let Ok(matched) = serde::Deserializer::deserialize_map(
        &mut de,
        CheckVisitor {
            keys: idempotency_keys,
            expected: client_order_id,
        },
    ) else {
        return false;
    };
    matched
}

#[derive(Deserialize)]
struct KalshiWireBody<'a> {
    #[serde(borrow)]
    rfq_id: Option<&'a RawValue>,
    #[serde(borrow)]
    ticker: Option<&'a RawValue>,
    #[serde(borrow)]
    side: Option<&'a RawValue>,
    #[serde(borrow)]
    count: Option<&'a RawValue>,
    #[serde(borrow)]
    price: Option<&'a RawValue>,
    #[serde(borrow)]
    time_in_force: Option<&'a RawValue>,
    #[serde(borrow)]
    self_trade_prevention_type: Option<&'a RawValue>,
    #[serde(borrow)]
    post_only: Option<&'a RawValue>,
    #[serde(borrow)]
    reduce_only: Option<&'a RawValue>,
    #[serde(borrow)]
    updated_client_order_id: Option<&'a RawValue>,
}

#[derive(Deserialize)]
struct PmusWireBody<'a> {
    #[serde(borrow, rename = "rfqId")]
    rfq_id: Option<&'a RawValue>,
    #[serde(borrow, rename = "type")]
    order_type: Option<&'a RawValue>,
    #[serde(borrow)]
    intent: Option<&'a RawValue>,
    #[serde(borrow)]
    side: Option<&'a RawValue>,
    #[serde(borrow, rename = "marketSlug")]
    market_slug: Option<&'a RawValue>,
    #[serde(borrow)]
    quantity: Option<&'a RawValue>,
    #[serde(borrow)]
    price: Option<&'a RawValue>,
    #[serde(borrow, rename = "participateDontInitiate")]
    participate_dont_initiate: Option<&'a RawValue>,
    #[serde(borrow)]
    tif: Option<&'a RawValue>,
}

#[derive(Deserialize)]
struct PmusPriceObj<'a> {
    #[serde(borrow)]
    value: Option<&'a RawValue>,
}

#[derive(Deserialize)]
struct CoinbaseInner<'a> {
    #[serde(borrow)]
    base_size: Option<&'a RawValue>,
    #[serde(borrow)]
    quote_size: Option<&'a RawValue>,
    #[serde(borrow)]
    limit_price: Option<&'a RawValue>,
    #[serde(borrow)]
    post_only: Option<&'a RawValue>,
}

struct CoinbaseOrderConfig<'a> {
    kind: Cow<'a, str>,
    inner: CoinbaseInner<'a>,
}

impl<'de: 'a, 'a> Deserialize<'de> for CoinbaseOrderConfig<'a> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct CfgVisitor;
        impl<'de> serde::de::Visitor<'de> for CfgVisitor {
            type Value = CoinbaseOrderConfig<'de>;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a single-entry coinbase order_configuration object")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> Result<Self::Value, A::Error> {
                let Some((kind, inner)) = map.next_entry::<Cow<'de, str>, CoinbaseInner<'de>>()?
                else {
                    return Err(serde::de::Error::custom("empty order_configuration"));
                };
                if map
                    .next_entry::<serde::de::IgnoredAny, serde::de::IgnoredAny>()?
                    .is_some()
                {
                    return Err(serde::de::Error::custom(
                        "multiple entries in order_configuration",
                    ));
                }
                Ok(CoinbaseOrderConfig { kind, inner })
            }
        }
        deserializer.deserialize_map(CfgVisitor)
    }
}

#[derive(Deserialize)]
struct CoinbaseWireBody<'a> {
    #[serde(borrow)]
    side: Option<&'a RawValue>,
    #[serde(borrow)]
    product_id: Option<&'a RawValue>,
    #[serde(borrow)]
    order_configuration: Option<&'a RawValue>,
    #[serde(borrow)]
    max_fill_price: Option<&'a RawValue>,
}

#[derive(Deserialize)]
struct IbkrContractBody<'a> {
    #[serde(borrow)]
    local_symbol: Option<&'a RawValue>,
    #[serde(borrow)]
    symbol: Option<&'a RawValue>,
    #[serde(borrow)]
    con_id: Option<&'a RawValue>,
    #[serde(borrow)]
    exchange: Option<&'a RawValue>,
    #[serde(borrow)]
    currency: Option<&'a RawValue>,
    #[serde(borrow)]
    sec_type: Option<&'a RawValue>,
}

#[derive(Deserialize)]
struct IbkrWireBody<'a> {
    #[serde(borrow)]
    order_type: Option<&'a RawValue>,
    #[serde(borrow)]
    tif: Option<&'a RawValue>,
    #[serde(borrow)]
    action: Option<&'a RawValue>,
    #[serde(borrow)]
    contract: Option<&'a RawValue>,
    #[serde(borrow)]
    total_quantity: Option<&'a RawValue>,
    #[serde(borrow)]
    limit_price: Option<&'a RawValue>,
    #[serde(borrow)]
    account: Option<&'a RawValue>,
    #[serde(borrow)]
    order_ref: Option<&'a RawValue>,
    #[serde(borrow)]
    what_if: Option<&'a RawValue>,
}

/// Decode raw outbound wire JSON bytes directly into a venue-agnostic [`DecodedOrderWire`] without
/// constructing a `serde_json::Value` tree. Enforces the exact same schema, numeric precision, and
/// contract-identity laws as [`decode_order_wire`].
pub fn decode_order_wire_bytes(
    origin: &str,
    body_bytes: &[u8],
    folded: &view::Folded,
) -> Result<DecodedOrderWire, &'static str> {
    let Some(start) = body_bytes.iter().position(|b| !b.is_ascii_whitespace()) else {
        return Err("missing_order_body");
    };
    if body_bytes[start] != b'{' {
        return Err("missing_order_body");
    }
    let view = &folded.view;
    let api_tags = vec![("order_entry".to_owned(), "api".to_owned())];
    // classified(wire_fact): per-origin wire order payload decoding schema
    match origin {
        "kalshi" => {
            let body: KalshiWireBody<'_> =
                serde_json::from_slice(body_bytes).map_err(|_| "missing_order_body")?;
            if body.rfq_id.is_some() {
                return decode_quote(origin, body_bytes, view);
            }
            let ticker = body
                .ticker
                .and_then(read_raw_str)
                .filter(|s| !s.is_empty())
                .ok_or("missing_order_ticker")?;
            let exact_side = match body.side.and_then(read_raw_str).as_deref() {
                Some("bid") => Side::Buy,
                Some("ask") => Side::Sell,
                _ => return Err("invalid_order_body_side"),
            };
            let qty = body
                .count
                .and_then(read_raw_q)
                .ok_or("invalid_order_body_qty")?;
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let limit_price = body
                .price
                .and_then(read_raw_q)
                .ok_or("invalid_order_body_price")?;
            if !limit_price.is_positive() {
                return Err("invalid_order_body_price");
            }
            let is_v2_amend = body
                .updated_client_order_id
                .and_then(read_raw_str)
                .is_some_and(|s| !s.is_empty());
            let tif = body.time_in_force.and_then(read_raw_str);
            if !is_v2_amend {
                match tif.as_deref() {
                    Some("good_till_canceled" | "immediate_or_cancel" | "fill_or_kill") => {}
                    _ => return Err("invalid_order_time_in_force"),
                }
                match body
                    .self_trade_prevention_type
                    .and_then(read_raw_str)
                    .as_deref()
                {
                    Some("taker_at_cross" | "maker") => {}
                    _ => return Err("invalid_order_stp"),
                }
            }
            let reduce_only = match body.reduce_only {
                Some(raw) => read_raw_bool(raw).ok_or("invalid_order_reduce_only")?,
                None => false,
            };
            Ok(DecodedOrderWire {
                reduce_only,
                listing_code: ticker.into_owned(),
                post_only: body.post_only.and_then(read_raw_bool) == Some(true),
                immediate: matches!(
                    tif.as_deref(),
                    Some("immediate_or_cancel" | "fill_or_kill")
                ),
                side: exact_side,
                intent: OrderIntent::from_two_way_side(exact_side),
                qty: OrderQtyWire::ContractsAtLimit {
                    qty,
                    limit_price,
                    max_fill_price: None,
                },
                tags: api_tags,
            })
        }
        "polymarket-us" => {
            let body: PmusWireBody<'_> =
                serde_json::from_slice(body_bytes).map_err(|_| "missing_order_body")?;
            if body.rfq_id.is_some() {
                return decode_quote(origin, body_bytes, view);
            }
            if matches!(
                body.order_type.and_then(read_raw_str).as_deref(),
                Some("market" | "MARKET" | "ORDER_TYPE_MARKET")
            ) {
                return Err("market_order_unbounded");
            }
            let intent_raw = body
                .intent
                .and_then(read_raw_str)
                .or_else(|| body.side.and_then(read_raw_str));
            let order_intent = match intent_raw.as_deref() {
                Some("ORDER_INTENT_BUY_LONG" | "BUY" | "buy") => OrderIntent::BuyLong,
                Some("ORDER_INTENT_SELL_LONG" | "SELL" | "sell") => OrderIntent::SellLong,
                Some("ORDER_INTENT_BUY_SHORT") => OrderIntent::BuyShort,
                Some("ORDER_INTENT_SELL_SHORT") => OrderIntent::SellShort,
                _ => return Err("invalid_order_body_side"),
            };
            let exact_side = order_intent.yes_side();
            let slug = body
                .market_slug
                .and_then(read_raw_str)
                .ok_or("missing_order_market_slug")?;
            let qty = body
                .quantity
                .and_then(read_raw_q)
                .ok_or("invalid_order_body_qty")?;
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let limit_price = body
                .price
                .and_then(|p| {
                    let s = p.get().trim();
                    if s.as_bytes().first() == Some(&b'{') {
                        match serde_json::from_str::<PmusPriceObj<'_>>(s) {
                            Ok(obj) => obj.value.and_then(read_raw_q),
                            Err(_) => None,
                        }
                    } else {
                        read_raw_q(p)
                    }
                })
                .ok_or("invalid_order_body_price")?;
            let post_only = match body.participate_dont_initiate {
                Some(raw) => read_raw_bool(raw).ok_or("invalid_order_body_config")?,
                None => false,
            };
            Ok(DecodedOrderWire {
                reduce_only: !order_intent.is_buy(),
                listing_code: slug.into_owned(),
                post_only,
                immediate: matches!(
                    body.tif.and_then(read_raw_str).as_deref(),
                    Some("TIME_IN_FORCE_IMMEDIATE_OR_CANCEL" | "TIME_IN_FORCE_FILL_OR_KILL")
                ),
                side: exact_side,
                intent: order_intent,
                qty: OrderQtyWire::ContractsAtLimit {
                    qty,
                    limit_price,
                    max_fill_price: None,
                },
                tags: api_tags,
            })
        }
        "coinbase" => {
            let body: CoinbaseWireBody<'_> =
                serde_json::from_slice(body_bytes).map_err(|_| "missing_order_body")?;
            let side = match body.side.and_then(read_raw_str).as_deref() {
                Some("BUY") => Side::Buy,
                Some("SELL") => Side::Sell,
                _ => return Err("invalid_order_body_side"),
            };
            let cfg_raw = body
                .order_configuration
                .ok_or("invalid_order_body_config")?;
            let cfg: CoinbaseOrderConfig<'_> =
                serde_json::from_str(cfg_raw.get()).map_err(|_| "invalid_order_body_config")?;
            let product_id = body
                .product_id
                .and_then(read_raw_str)
                .ok_or("missing_order_product_id")?;
            let post_only = match cfg.inner.post_only {
                Some(raw) => read_raw_bool(raw).ok_or("invalid_order_body_config")?,
                None => false,
            };
            let immediate = cfg
                .kind
                .split('_')
                .any(|token| matches!(token, "ioc" | "fok"));
            if cfg.inner.base_size.is_some() && cfg.inner.quote_size.is_some() {
                return Err("ambiguous_order_size");
            }
            if cfg.kind.split('_').any(|tok| tok == "market") {
                if post_only {
                    return Err("incompatible_execution_mode");
                }
                if !matches!(side, Side::Buy) {
                    return Err("market_order_unbounded");
                }
                let Some(quote_size) = cfg.inner.quote_size.and_then(read_raw_q) else {
                    return Err("market_order_unbounded");
                };
                return Ok(DecodedOrderWire {
                    reduce_only: false,
                    listing_code: product_id.into_owned(),
                    post_only,
                    immediate,
                    side,
                    intent: OrderIntent::from_two_way_side(side),
                    qty: OrderQtyWire::QuoteBuy { quote_size },
                    tags: api_tags,
                });
            }
            if let (Some(base), Some(px)) = (
                cfg.inner.base_size.and_then(read_raw_q),
                cfg.inner.limit_price.and_then(read_raw_q),
            ) {
                let max_fill_price = match body.max_fill_price {
                    None => None,
                    Some(raw) if raw.get().trim() == "null" => None,
                    Some(raw) => Some(read_raw_q(raw).ok_or("invalid_order_body_price")?),
                };
                Ok(DecodedOrderWire {
                    reduce_only: false,
                    listing_code: product_id.into_owned(),
                    post_only,
                    immediate,
                    side,
                    intent: OrderIntent::from_two_way_side(side),
                    qty: OrderQtyWire::ContractsAtLimit {
                        qty: base,
                        limit_price: px,
                        max_fill_price,
                    },
                    tags: api_tags,
                })
            } else if let Some(quote_size) = cfg.inner.quote_size.and_then(read_raw_q) {
                if !matches!(side, Side::Buy) {
                    return Err("invalid_order_body_bounds");
                }
                Ok(DecodedOrderWire {
                    reduce_only: false,
                    listing_code: product_id.into_owned(),
                    post_only,
                    immediate,
                    side,
                    intent: OrderIntent::from_two_way_side(side),
                    qty: OrderQtyWire::QuoteBuy { quote_size },
                    tags: api_tags,
                })
            } else {
                Err("invalid_order_body_bounds")
            }
        }
        "ibkr" => {
            let body: IbkrWireBody<'_> =
                serde_json::from_slice(body_bytes).map_err(|_| "missing_order_body")?;
            let order_type = body
                .order_type
                .and_then(read_raw_str)
                .ok_or("invalid_order_body_config")?;
            if order_type.as_ref() == "MKT" {
                return Err("market_order_unbounded");
            }
            if order_type.as_ref() != "LMT" {
                return Err("invalid_order_body_config");
            }
            let tif = body
                .tif
                .and_then(read_raw_str)
                .filter(|s| !s.is_empty())
                .ok_or("invalid_order_time_in_force")?;
            if !matches!(tif.as_ref(), "DAY" | "GTC" | "IOC" | "FOK") {
                return Err("invalid_order_time_in_force");
            }
            let side = match body.action.and_then(read_raw_str).as_deref() {
                Some("BUY") => Side::Buy,
                Some("SELL") => Side::Sell,
                _ => return Err("invalid_order_body_side"),
            };
            let contract_raw = body.contract.ok_or("missing_order_contract")?;
            let contract: IbkrContractBody<'_> =
                serde_json::from_str(contract_raw.get()).map_err(|_| "missing_order_contract")?;
            let listing_code = contract
                .local_symbol
                .and_then(read_raw_str)
                .filter(|s| !s.is_empty())
                .ok_or("missing_order_ticker")?;
            let listing = view
                .resolved_listing_by_code(origin, listing_code.as_ref())
                .ok_or("missing_order_contract")?;
            let native = extract_broker_contract(&listing)?;
            let exch = contract.exchange.and_then(read_raw_str);
            let curr = contract.currency.and_then(read_raw_str);
            let cid = contract.con_id.and_then(read_raw_u64);
            let st = contract.sec_type.and_then(read_raw_str);
            if exch.as_deref() != Some(native.exchange)
                || curr.as_deref() != Some(native.currency)
                || cid != Some(native.con_id)
                || (contract.sec_type.is_some() && st.as_deref() != Some(native.sec_type))
            {
                return Err("broker_contract_mismatch");
            }
            let qty = body
                .total_quantity
                .and_then(read_raw_q)
                .ok_or("invalid_order_body_qty")?;
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let limit_price = body
                .limit_price
                .and_then(read_raw_q)
                .ok_or("invalid_order_body_price")?;
            if !limit_price.is_positive() {
                return Err("invalid_order_body_price");
            }
            let mut tags = api_tags;
            if let Some(exch) = exch.filter(|s| !s.is_empty()) {
                tags.push(("exchange".to_owned(), exch.into_owned()));
            }
            if let Some(st) = st.filter(|s| !s.is_empty()) {
                tags.push(("sec_type".to_owned(), st.into_owned()));
            }
            Ok(DecodedOrderWire {
                reduce_only: false,
                listing_code: listing_code.into_owned(),
                post_only: false,
                immediate: matches!(tif.as_ref(), "IOC" | "FOK"),
                side,
                intent: OrderIntent::from_two_way_side(side),
                qty: OrderQtyWire::ContractsAtLimit {
                    qty,
                    limit_price,
                    max_fill_price: None,
                },
                tags,
            })
        }
        _ => Err("unsupported_order_origin"),
    }
}

/// Parse an IBKR TWS `PlaceOrder` request directly from raw wire JSON bytes without building a
/// `serde_json::Value` tree. Equivalent to [`crate::ibkr::place_order_from_wire_json`].
pub fn place_order_from_wire_bytes(
    order_id: i32,
    account: &str,
    client_order_id: &str,
    body_bytes: &[u8],
) -> Result<crate::ibkr::Request, &'static str> {
    let Some(start) = body_bytes.iter().position(|b| !b.is_ascii_whitespace()) else {
        return Err("missing_order_body");
    };
    if body_bytes[start] != b'{' {
        return Err("missing_order_body");
    }
    let body: IbkrWireBody<'_> =
        serde_json::from_slice(body_bytes).map_err(|_| "missing_order_body")?;
    let cobj_raw = body.contract.ok_or("missing_order_contract")?;
    let cobj: IbkrContractBody<'_> =
        serde_json::from_str(cobj_raw.get()).map_err(|_| "missing_order_contract")?;
    let body_acct = body.account.and_then(read_raw_str);
    let body_oref = body.order_ref.and_then(read_raw_str);
    if (!account.is_empty() && body.account.is_some() && body_acct.as_deref() != Some(account))
        || (!client_order_id.is_empty()
            && body.order_ref.is_some()
            && body_oref.as_deref() != Some(client_order_id))
    {
        return Err("broker_identity_mismatch");
    }
    let con_id = match cobj.con_id {
        Some(raw) => {
            let parsed = raw
                .get()
                .trim()
                .parse::<i64>()
                .map_err(|_| "invalid_contract_id")?;
            if parsed <= 0 {
                return Err("invalid_contract_id");
            }
            Some(i32::try_from(parsed).map_err(|_| "invalid_contract_id")?)
        }
        None => None,
    };
    let exchange = cobj
        .exchange
        .and_then(read_raw_str)
        .filter(|s| !s.is_empty())
        .map(Cow::into_owned);
    let currency = cobj
        .currency
        .and_then(read_raw_str)
        .filter(|s| !s.is_empty())
        .map(Cow::into_owned);
    let contract = if con_id.is_some() {
        crate::ibkr::ContractSpec {
            con_id,
            exchange,
            currency,
            ..crate::ibkr::ContractSpec::default()
        }
    } else {
        crate::ibkr::ContractSpec {
            con_id: None,
            symbol: cobj
                .symbol
                .and_then(read_raw_str)
                .filter(|s| !s.is_empty())
                .map(Cow::into_owned),
            sec_type: cobj
                .sec_type
                .and_then(read_raw_str)
                .filter(|s| !s.is_empty())
                .map(Cow::into_owned),
            local_symbol: cobj
                .local_symbol
                .and_then(read_raw_str)
                .filter(|s| !s.is_empty())
                .map(Cow::into_owned),
            exchange,
            currency,
            ..crate::ibkr::ContractSpec::default()
        }
    };
    let action = match body.action.and_then(read_raw_str).as_deref() {
        Some("BUY") => crate::ibkr::OrderAction::Buy,
        Some("SELL") => crate::ibkr::OrderAction::Sell,
        _ => return Err("invalid_order_body_side"),
    };
    let order_type = body
        .order_type
        .and_then(read_raw_str)
        .filter(|s| !s.is_empty())
        .ok_or("invalid_order_body_config")?
        .into_owned();
    let total_quantity_decimal = body
        .total_quantity
        .and_then(read_raw_decimal_string)
        .ok_or("invalid_order_body_qty")?;
    let limit_price_decimal = match body.limit_price {
        None => None,
        Some(raw) if raw.get().trim() == "null" => None,
        Some(raw) => Some(read_raw_decimal_string(raw).ok_or("invalid_order_body_price")?),
    };
    let tif = body
        .tif
        .and_then(read_raw_str)
        .filter(|s| !s.is_empty())
        .ok_or("invalid_order_time_in_force")?
        .into_owned();
    let what_if = body.what_if.and_then(read_raw_bool) == Some(true);
    let acct = if !account.is_empty() {
        Some(account.to_owned())
    } else {
        body_acct.filter(|s| !s.is_empty()).map(Cow::into_owned)
    };
    let oref = if !client_order_id.is_empty() {
        Some(client_order_id.to_owned())
    } else {
        body_oref.filter(|s| !s.is_empty()).map(Cow::into_owned)
    };
    Ok(crate::ibkr::Request::PlaceOrder {
        order_id,
        contract,
        action,
        order_type,
        total_quantity_decimal,
        limit_price_decimal,
        tif,
        account: acct,
        order_ref: oref,
        what_if,
    })
}

/// Independently recompute the exact worst-case cash debit and worst-case loss from an already
/// decoded [`DecodedOrderWire`] and live `View` via `#![no_std]` `exact::funding`.
pub fn recompute_wire_order_bounds_for_decoded(
    folded: &view::Folded,
    origin: &str,
    account: &str,
    method: &str,
    target: &str,
    wire: &DecodedOrderWire,
    at: &UtcInstant,
) -> Result<(Q, Q), &'static str> {
    let v = &folded.view;
    match v.check_order_endpoint(origin, method, target, at) {
        EndpointDecision::AllowedCancel => return Ok((Q::zero(), Q::zero())),
        EndpointDecision::AllowedSubmit => {}
        EndpointDecision::Denied => {
            if v.venue_terms().keys().any(|(o, _)| o == origin) {
                return Err("endpoint_not_allowlisted");
            }
            return Err("missing_venue_terms");
        }
    }
    price_decoded_order_wire(v, origin, account, target, wire, at)
}

/// Independently recompute the exact worst-case cash debit and worst-case loss directly from the
/// exact wire order payload and live `View` (combining payload-declared listing/account terms with
/// active document-stated venue terms at `at`) via `#![no_std]` `exact::funding`.
///
/// 100% venue-agnostic: zero hardcoded venue fee rates, rebates, precisions, payouts, contract
/// multipliers, or endpoint paths live in the gate. Any missing venue term, missing listing term,
/// missing account fee tier, expired schedule, or undeclared wire origin fails closed.
pub fn recompute_wire_order_bounds_at(
    folded: Option<&view::Folded>,
    origin: &str,
    account: &str,
    method: &str,
    target: &str,
    body: Option<&Value>,
    at: &UtcInstant,
) -> Result<(Q, Q), &'static str> {
    let Some(f) = folded else {
        return Err("missing_view_listing_terms");
    };
    let v = &f.view;
    match v.check_order_endpoint(origin, method, target, at) {
        EndpointDecision::AllowedCancel => return Ok((Q::zero(), Q::zero())),
        EndpointDecision::AllowedSubmit => {}
        EndpointDecision::Denied => {
            if v.venue_terms().keys().any(|(o, _)| o == origin) {
                return Err("endpoint_not_allowlisted");
            }
            let Some(raw_body) = body else {
                return Err("missing_order_body");
            };
            let _ = decode_order_wire(origin, raw_body, f)?;
            return Err("missing_venue_terms");
        }
    }
    let Some(raw_body) = body else {
        return Err("missing_order_body");
    };
    let wire = decode_order_wire(origin, raw_body, f)?;
    price_decoded_order_wire(v, origin, account, target, &wire, at)
}

/// The sides the venue can exercise, in listing coordinates. Both the
/// admission and the durable reservation derive them from the same bytes.
pub fn quote_specs(
    wire: &DecodedOrderWire,
    terms: &view::ResolvedVenueTerms,
    form: &view::QuoteForm,
) -> Result<Vec<exact::funding::OrderSpec>, &'static str> {
    let OrderQtyWire::RfqQuote { qty, target_cost, yes_bid, no_bid, .. } = &wire.qty else {
        return Err("not_a_quote");
    };
    wire.check_conditions(terms)?;
    check_quote_mode(form, wire.post_only)?;
    use exact::funding::QuoteSize;
    let stated = match (qty, target_cost) {
        (Some(q), None) => QuoteSize::Contracts { quantity: q.clone() },
        (None, Some(cash)) if form.cash_at_limit => QuoteSize::LimitNotional { cash: cash.clone() },
        (None, Some(cash)) => QuoteSize::SpendCap { cash: cash.clone() },
        _ => return Err("unbounded_rfq_exposure"),
    };
    let full = terms.binary_unit()?;
    let mut specs = Vec::new();
    for (side, bid) in [(Side::Buy, yes_bid), (Side::Sell, no_bid)] {
        if bid.is_zero() {
            continue;
        }
        let Opt::Some { value: spec } = exact::funding::quote_order(
            side, bid, &stated, full,
            &terms.least_fill, &terms.finest_tick(),
        ) else {
            return Err("unbounded_rfq_exposure");
        };
        let on_grid = terms.tick_at(&spec.limit).is_some_and(|tick| {
            exact::amount::Rounding::Up.apply(&tick, &spec.limit) == spec.limit
        });
        if !on_grid {
            return Err("off_grid_quote_bid");
        }
        terms.conditions.check_limit(&spec.least_fill, &spec.limit, &spec.quantity)?;
        specs.push(spec);
    }
    if specs.is_empty() { return Err("quote_bids_both_zero"); }
    Ok(specs)
}

fn price_decoded_order_wire(
    v: &View,
    origin: &str,
    account: &str,
    target: &str,
    wire: &DecodedOrderWire,
    at: &UtcInstant,
) -> Result<(Q, Q), &'static str> {
    let form = v.order_endpoint_config(origin, at)
        .and_then(|cfg| cfg.endpoints.iter().find(|rule| rule.path == target))
        .and_then(|rule| rule.quote.as_deref());
    if matches!(wire.qty, OrderQtyWire::RfqQuote { .. }) != form.is_some() {
        return Err("quote_endpoint_mismatch");
    }
    let terms = v.resolve_venue_terms(origin, account, &wire.listing_code, None, &wire.tags, at)?;
    wire.check_conditions(&terms)?;
    if !terms.admits_sell && matches!(wire.side, Side::Sell) {
        return Err("sell_prohibited_by_contract_terms");
    }

    let schedules = terms.fee_schedules(wire.immediate, wire.post_only)?;
    match &wire.qty {
        OrderQtyWire::QuoteBuy { quote_size } => {
            if !matches!(wire.side, Side::Buy) {
                return Err("invalid_order_body_bounds");
            }
            match quote_buy_order_bounds(
                quote_size,
                &terms.balance_grid,
                &schedules,
                &terms.balance_grid,
            ) {
                Opt::Some { value } => Ok((value.worst_debit, value.worst_loss)),
                Opt::None => Err("invalid_order_body_bounds"),
            }
        }
        OrderQtyWire::RfqQuote { subaccount, no_bid, .. } => {
            if !terms.is_binary || (!terms.admits_sell && no_bid.is_positive()) {
                return Err("invalid_order_body_bounds");
            }
            let form = form.ok_or("quote_endpoint_mismatch")?;
            if form.subaccount.is_some() {
                let expected = quote_subaccount(account)?;
                match subaccount {
                    Some(id) if *id == expected => {}
                    None if expected == 0 => {}
                    Some(_) | None => return Err("quote_account_mismatch"),
                }
            }
            let full = terms.binary_unit()?;
            let mut worst = Q::zero();
            for spec in quote_specs(wire, &terms, form)? {
                let Opt::Some { value } =
                    binary_order_debit(&spec, full, &schedules, &terms.balance_grid)
                else {
                    return Err("invalid_order_body_bounds");
                };
                worst = worst.max(&value);
            }
            if !worst.is_positive() {
                return Err("quote_bids_both_zero");
            }
            Ok((worst.clone(), worst))
        }
        OrderQtyWire::ContractsAtLimit {
            qty,
            limit_price,
            max_fill_price,
        } => {
            if terms.short_unbounded && matches!(wire.side, Side::Sell) {
                return Err("unbounded_short_derivative");
            }
            if terms.cash_claim() {
                let funding = terms.award_funding()?;
                // A limit lies on the step of the price band it is in; its fills can land on the
                // finest step of any band, which the worst-case debit rounds over.
                let on_grid = terms.tick_at(limit_price).is_some_and(|tick| {
                    exact::amount::Rounding::Up.apply(&tick, limit_price) == *limit_price
                });
                if !on_grid {
                    return Err("off_grid_limit");
                }
                let price_tick = terms.finest_tick();
                let spec = OrderSpec {
                    side: wire.side,
                    quantity: qty.clone(),
                    limit: limit_price.clone(),
                    least_fill: terms.least_fill,
                    price_tick,
                };
                match funding.debit(&spec, &schedules, &terms.balance_grid) {
                    Opt::Some { value } => Ok((value.clone(), value)),
                    Opt::None => Err("invalid_order_body_bounds"),
                }
            } else {
                let on_grid = terms.tick_at(limit_price).is_some_and(|tick| {
                    exact::amount::Rounding::Up.apply(&tick, limit_price) == *limit_price
                });
                if !on_grid {
                    return Err("off_grid_limit");
                }
                // Non-netted sales need an explicit highest fill price because gross notional fees
                // grow unboundedly with price improvement; netted spot sales settle fees directly
                // from proceeds and are bounded by `exact::funding::spot_reserve(..., true)`.
                let max_px = match max_fill_price {
                    Some(value) => Opt::Some {
                        value: value.clone(),
                    },
                    None if matches!(wire.side, Side::Sell) && !terms.fee_netted() => {
                        return Err("invalid_order_body_bounds");
                    }
                    None => Opt::None,
                };
                // The desk's law: the order counts the listing's contracts, and each delivers
                // contract_size units of base, so a per-contract fee is charged per contract.
                let Opt::Some { value: reserve } =
                    terms.spot_reserve(wire.side, qty, limit_price, &schedules, &max_px)
                else {
                    return Err("invalid_order_body_bounds");
                };
                // Funding is checked in the quote asset alone, so the base a sale delivers is
                // held there at its limit.
                let delivered =
                    Rounding::Up.apply(&terms.balance_grid, &reserve.base.mul(limit_price));
                let debit = delivered.add(&reserve.quote);
                Ok((debit.clone(), debit))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn order_protocol(
        transport: view::OrderTransport,
        submit: (&str, &str),
        cancel: (&str, &str),
        form: Option<view::CancelForm>,
    ) -> view::OrderEndpointConfig {
        let rule = |(method, path): (&str, &str), is_cancel, cancel| view::OrderEndpointRule {
            method: method.to_owned(),
            path: path.to_owned(),
            is_cancel,
            allowed_query_keys: Vec::new(),
            quote: None,
            cancel,
        };
        view::OrderEndpointConfig {
            transport,
            default_host: "venue.example".to_owned(),
            ack_channel: None,
            idempotency_body_keys: Vec::new(),
            reply_order_id_path: Vec::new(),
            endpoints: vec![rule(submit, false, None), rule(cancel, true, form)],
        }
    }

    fn form(query: &[(&str, view::CancelValue)], body: Option<Value>) -> Option<view::CancelForm> {
        Some(view::CancelForm {
            query: query
                .iter()
                .map(|(key, value)| view::CancelQuery { key: (*key).to_owned(), value: value.clone() })
                .collect(),
            body: body.map(|body| body.to_string()),
        })
    }

    #[test]
    fn a_broker_session_cancels_by_its_own_order_identity_and_a_path_only_by_a_segment() {
        // IBKR's session names an order perm:<id> or api:<client>:<id>; the cancel's target
        // carries it to the gate, which reads it back up to the first `/`.
        let tws = order_protocol(
            view::OrderTransport::TwsProto,
            ("TWS", "PlaceOrder"),
            ("TWS", "CancelOrder/{id}"),
            form(&[], None),
        );
        for id in ["perm:1234567", "api:8720:1"] {
            let (method, target, body) = cancel_endpoint(&tws, id, None).expect("a broker identity cancels");
            assert_eq!((method, target.as_str(), body), ("TWS", format!("CancelOrder/{id}").as_str(), Value::Null));
        }
        for refused in ["", "perm:1/2"] {
            assert!(cancel_endpoint(&tws, refused, None).is_err(), "{refused:?} cannot be read back");
        }
        // Over HTTP the id is a segment of the request path, so a colon or a slash is refused.
        let http = order_protocol(
            view::OrderTransport::Http1Tls,
            ("POST", "/orders"),
            ("DELETE", "/orders/{id}"),
            form(&[], None),
        );
        let (method, target, _) = cancel_endpoint(&http, "abc-123", None).expect("a path segment cancels");
        assert_eq!((method, target.as_str()), ("DELETE", "/orders/abc-123"));
        for refused in ["perm:1", "a/b", "..", ""] {
            assert!(cancel_endpoint(&http, refused, None).is_err(), "{refused:?} is no path segment");
        }
    }

    #[test]
    fn every_venue_cancels_one_order_as_its_declarations_state() {
        // The build's own declarations (rows/sources), each venue's cancel written for an order of
        // ours: PMUS's EAFX0JTG16TP and Kalshi's fill on tapes 0536Z and 0615Z, IBKR's order 1.
        let declared = crate::terms::declared_terms().expect("the build's declarations parse");
        let protocol = |origin: &str| {
            let found = declared.iter().find_map(|event| {
                if let Event::VenueTermDeclared(record) = event {
                    if let view::VenueTermRule::OrderEndpoints(cfg) = &record.rule {
                        return (record.origin == origin).then(|| cfg.clone());
                    }
                }
                None
            });
            match found {
                Some(cfg) => cfg,
                None => panic!("{origin} declares its order endpoints"),
            }
        };
        let pmus = protocol("polymarket-us");
        assert_eq!(
            cancel_endpoint(&pmus, "EAFX0JTG16TP", Some("cpc-btc-updown-1d-2026-12-13-2200z")).expect("PMUS"),
            ("POST", "/v1/order/EAFX0JTG16TP/cancel".to_owned(), json!({"marketSlug": "cpc-btc-updown-1d-2026-12-13-2200z"}))
        );
        let kalshi = protocol("kalshi");
        assert_eq!(
            cancel_endpoint(&kalshi, "01a27336-28f8-7d55-8674-343ba327c1dd", Some("KXBTCTHRESHOLD-14DEC26-BELOW")).expect("Kalshi"),
            (
                "DELETE",
                "/trade-api/v2/portfolio/events/orders/01a27336-28f8-7d55-8674-343ba327c1dd?market_ticker=KXBTCTHRESHOLD-14DEC26-BELOW".to_owned(),
                Value::Null
            )
        );
        let coinbase = protocol("coinbase");
        assert_eq!(
            cancel_endpoint(&coinbase, "7c3a9b1e-0d2f-4e5a-9b8c-1f2e3d4c5b6a", Some("BTC-USDC")).expect("Coinbase"),
            ("POST", "/api/v3/brokerage/orders/batch_cancel".to_owned(), json!({"order_ids": ["7c3a9b1e-0d2f-4e5a-9b8c-1f2e3d4c5b6a"]}))
        );
        let ibkr = protocol("ibkr");
        assert_eq!(
            cancel_endpoint(&ibkr, "perm:1424935701", Some("NHS_1226_790000_YES")).expect("IBKR"),
            ("TWS", "CancelOrder/perm:1424935701".to_owned(), Value::Null)
        );
    }

    #[test]
    fn a_cancel_is_written_by_its_declared_form_with_the_order_and_its_listing_filled_in() {
        // PMUS documents only POST /v1/order/{orderId}/cancel with {"marketSlug"}.
        let pmus = order_protocol(
            view::OrderTransport::Http1Tls,
            ("POST", "/v1/orders"),
            ("POST", "/v1/order/{id}/cancel"),
            form(&[], Some(json!({"marketSlug": {"$slot": "listing"}}))),
        );
        let (method, target, body) =
            cancel_endpoint(&pmus, "EAFX0JTG16TP", Some("cpc-btc-updown-1d-2026-12-13-2200z")).expect("PMUS cancel");
        assert_eq!(
            (method, target.as_str(), body),
            ("POST", "/v1/order/EAFX0JTG16TP/cancel", json!({"marketSlug": "cpc-btc-updown-1d-2026-12-13-2200z"}))
        );
        // Kalshi routes a cancel to the order's shard only by its market_ticker.
        let kalshi = order_protocol(
            view::OrderTransport::Http1Tls,
            ("POST", "/trade-api/v2/portfolio/events/orders"),
            ("DELETE", "/trade-api/v2/portfolio/events/orders/{id}"),
            form(&[("market_ticker", view::CancelValue::Listing)], None),
        );
        let (method, target, body) = cancel_endpoint(
            &kalshi,
            "01a27336-28f8-7d55-8674-343ba327c1dd",
            Some("KXBTCTHRESHOLD-14DEC26-BELOW"),
        )
        .expect("Kalshi cancel");
        assert_eq!(
            (method, target.as_str(), body),
            (
                "DELETE",
                "/trade-api/v2/portfolio/events/orders/01a27336-28f8-7d55-8674-343ba327c1dd?market_ticker=KXBTCTHRESHOLD-14DEC26-BELOW",
                Value::Null
            )
        );
        // Coinbase cancels by id in the body, so the id needn't be a path segment.
        let coinbase = order_protocol(
            view::OrderTransport::Http1Tls,
            ("POST", "/api/v3/brokerage/orders"),
            ("POST", "/api/v3/brokerage/orders/batch_cancel"),
            form(&[], Some(json!({"order_ids": [{"$slot": "order_id"}]}))),
        );
        let (method, target, body) = cancel_endpoint(&coinbase, "7c3a9b1e-0d2f-4e5a-9b8c-1f2e3d4c5b6a", None).expect("Coinbase cancel");
        assert_eq!(
            (method, target.as_str(), body),
            ("POST", "/api/v3/brokerage/orders/batch_cancel", json!({"order_ids": ["7c3a9b1e-0d2f-4e5a-9b8c-1f2e3d4c5b6a"]}))
        );
        // A form that names the listing refuses an order whose reserve states none.
        assert!(cancel_endpoint(&pmus, "EAFX0JTG16TP", None).is_err());
        // No declared form: no cancel is written, whatever the endpoint is classed as.
        let undeclared = order_protocol(view::OrderTransport::Http1Tls, ("POST", "/v1/orders"), ("DELETE", "/v1/orders/{id}"), None);
        assert!(cancel_endpoint(&undeclared, "EAFX0JTG16TP", None).is_err());
        // Two declared forms: refused, never a choice.
        let mut two = pmus.clone();
        two.endpoints.push(view::OrderEndpointRule {
            method: "DELETE".to_owned(),
            path: "/v1/orders/{id}".to_owned(),
            is_cancel: true,
            allowed_query_keys: Vec::new(),
            quote: None,
            cancel: form(&[], None),
        });
        assert!(cancel_endpoint(&two, "EAFX0JTG16TP", Some("cpc-btc-updown-1d-2026-12-13-2200z")).is_err());
    }
    use exact::name::{Agreement, Quantity, Scoped, Source};
    use exact::schema::Param;
    use std::path::Path;
    use view::{Event, Stamp};

    fn parse_q(s: &str) -> Q {
        read_decimal(s.as_bytes(), Exponents::None).expect("valid Q")
    }

    #[test]
    fn exact_wire_preserves_fractional_ticks_and_rejects_nondecimal_amounts() {
        for raw in [
            "0.000000000000001",
            "0.000000000000000000000001",
            "18446744073709551617.000000000000000000000125",
        ] {
            let value = parse_q(raw);
            let Q::Of { size, .. } = &value else {
                panic!("positive test amount")
            };
            assert_eq!(wire_decimal(&value, size, 0).expect("finite decimal"), raw);
        }
        let third = PosQ::unit_fraction(PosMag::from_u64(3).expect("positive denominator"));
        assert_eq!(decimal_places_for_step(&third), None);
        assert!(wire_decimal(&third.to_q(), &third, 0).is_err());
        assert_eq!(
            wire_decimal(&Q::one(), &third, 2).expect("three thirds"),
            "1.00"
        );
        assert_eq!(
            format_q_decimal_ceil(&third.to_q(), 24).expect("ceil"),
            "0.333333333333333333333334"
        );
    }

    /// The first resting bid the desk has named, built as the order path builds it: 204
    /// contracts of a Kalshi market at 2.7 cents, post-only and good till cancelled, on the
    /// market as Kalshi's catalog states it (prices step by a tenth of a cent below 10 cents).
    /// The body is Kalshi's CreateOrderV2Request: the YES price in four decimals, the count in
    /// two, and the maker-only flag. A limit between two steps of that band is refused.
    #[test]
    fn a_post_only_bid_below_ten_cents_is_written_on_the_markets_own_price_band() {
        let mut view = view::Folded::default();
        let rows = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
        let zero = Stamp { wall_ns: 0, monotonic_ns: 0 };
        for ev in crate::terms::load_venue_terms_dir(&rows.join("sources")).expect("declarations") {
            view.apply(0, zero, &ev);
        }
        // The market's series, its event and the market itself, each as Kalshi's catalog states it.
        for (channel, name) in [
            ("rest/series", "series_KXTRUMPADMINLEAVE"),
            ("rest/event", "event_KXTRUMPADMINLEAVE-26DEC31"),
            ("rest/markets", "market_tapered_deci_cent"),
        ] {
            let recorded: Value = serde_json::from_slice(
                &std::fs::read(rows.join(format!("evidence/fixtures/kalshi/catalog/{name}.json"))).expect("fixture"),
            )
            .expect("json");
            let page = serde_json::to_vec(&recorded["payload"]).expect("page");
            for ev in crate::declared_frame("kalshi", channel, "", 1, &page).expect("the catalog page") {
                view.apply(0, zero, &ev);
            }
        }
        let at = crate::num::parse_rfc3339("test", "2026-12-14T17:00:00Z").expect("utc");
        let bid = |limit: &str| OutboundOrderIntent {
            origin: "kalshi".to_owned(),
            account: "k-acct".to_owned(),
            client_order_id: "first-bid".to_owned(),
            listing_code: "KXTRUMPADMINLEAVE-26DEC31-MRUB".to_owned(),
            intent: OrderIntent::BuyLong,
            qty: parse_q("204"),
            limit_price: parse_q(limit),
            worst_debit: parse_q("5.89"),
            worst_loss: parse_q("5.89"),
            time_in_force: TimeInForce::GoodTillCanceled,
            post_only: true,
            deadline_monotonic_ns: 9_999_999,
        };
        let raw = encode_order_submission(&view, &bid("0.027"), &at).expect("the bid is written");
        let envelope: Value = serde_json::from_slice(&raw).expect("json");
        assert_eq!(
            envelope["body"],
            json!({
                "ticker": "KXTRUMPADMINLEAVE-26DEC31-MRUB",
                "client_order_id": "first-bid",
                "side": "bid",
                "count": "204.00",
                "price": "0.0270",
                "time_in_force": "good_till_canceled",
                "self_trade_prevention_type": "taker_at_cross",
                "post_only": true,
            })
        );
        assert!(encode_order_submission(&view, &bid("0.0275"), &at).is_err());
    }

    #[test]
    fn encode_order_submission_roundtrips_through_decode_order_wire_across_all_4_venues() {
        let mut view = view::Folded::default();
        let sources_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let zero = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        for ev in crate::terms::load_venue_terms_dir(&sources_dir).expect("load 4 venues") {
            view.apply(0, zero, &ev);
        }

        // Declare one listing per venue (kalshi, polymarket-us, coinbase, ibkr).
        let mut setup = [
            // Kalshi
            Event::AgreementTerms {
                agreement: Agreement::of(Scoped::of(b"kalshi series", b"KXRT")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"fee_type")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"fee_type", b"quadratic")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"fee_multiplier")),
                        value: ParamValue::Scalar { value: Q::one() },
                    },
                ],
            },
            Event::AgreementTerms {
                agreement: Agreement::of(Scoped::of(b"kalshi event", b"KXRT-EV")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"series")),
                    value: ParamValue::Agreement {
                        agreement: Agreement::of(Scoped::of(b"kalshi series", b"KXRT")),
                    },
                }],
            },
            Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"kalshi", b"KXRT-1")),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"test")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"event")),
                        value: ParamValue::Agreement {
                            agreement: Agreement::of(Scoped::of(b"kalshi event", b"KXRT-EV")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"price_tick")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.01"),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"full_payout")),
                        value: ParamValue::Scalar { value: Q::one() },
                    },
                ],
                legs: Vec::new(),
            },
            // PMUS
            Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"polymarket-us", b"pm-rt-1")),
                constituting_source: Source::of(Scoped::of(b"polymarket-us", b"test")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"product_kind")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"product_kind", b"straight")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"price_tick")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.01"),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"least_fill")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.01"),
                        },
                    },
                ],
                legs: Vec::new(),
            },
            // Coinbase private account fee tier (stored strictly in AccountTerms)
            Event::AccountTerms {
                replace_scope: true,
                origin: "coinbase".to_owned(),
                account: "cb-acct".to_owned(),
                scope: Agreement::of(Scoped::of(b"account", b"terms")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"taker_fee_rate")),
                    value: ParamValue::Scalar {
                        value: parse_q("0.009"),
                    },
                }],
            },
            Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"coinbase product", b"BTC-USD")),
                constituting_source: Source::of(Scoped::of(b"coinbase", b"test")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"product_type")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"product_type", b"SPOT")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"price_tick")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.01"),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"least_fill")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.000000000000000000000001"),
                        },
                    },
                ],
                legs: Vec::new(),
            },
            // IBKR FORECASTX
            Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"ibkr", b"CFBTC_12102616_46000_YES")),
                constituting_source: Source::of(Scoped::of(b"ibkr", b"tws")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"con_id")),
                        value: ParamValue::Scalar {
                            value: Q::from_u64(953_724_979),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"exchange")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"exchange", b"FORECASTX")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"sec_type")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"sec_type", b"OPT")),
                        },
                    },
                ],
                legs: Vec::new(),
            },
        ];
        for (idx, ev) in setup.iter_mut().enumerate() {
            if let Event::ListingDeclared { params, .. } = ev {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"quote_currency")),
                    value: ParamValue::Asset {
                        asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
                    },
                });
            }
            let cut = u64::try_from(idx + 1).expect("u64");
            view.apply(
                cut,
                Stamp {
                    wall_ns: 1_796_880_000_000_000_000 + cut * 1_000_000,
                    monotonic_ns: cut * 1_000_000,
                },
                ev,
            );
        }
        let at = crate::num::parse_rfc3339("test", "2026-12-10T07:00:00Z").expect("utc");

        let cases = [
            (
                "kalshi",
                "k-acct",
                "KXRT-1",
                OrderIntent::SellLong,
                "2.00",
                "0.45",
                "1.15",
                "POST",
                "/trade-api/v2/portfolio/events/orders",
            ),
            (
                "polymarket-us",
                "p-acct",
                "pm-rt-1",
                OrderIntent::BuyLong,
                "5.00",
                "0.40",
                "2.10",
                "POST",
                "/v1/orders",
            ),
            (
                "polymarket-us",
                "p-acct",
                "pm-rt-1",
                OrderIntent::BuyShort,
                "3.00",
                "0.40",
                "1.90",
                "POST",
                "/v1/orders",
            ),
            (
                "polymarket-us",
                "p-acct",
                "pm-rt-1",
                OrderIntent::SellLong,
                "3.00",
                "0.40",
                "1.90",
                "POST",
                "/v1/orders",
            ),
            (
                "polymarket-us",
                "p-acct",
                "pm-rt-1",
                OrderIntent::SellShort,
                "3.00",
                "0.40",
                "1.30",
                "POST",
                "/v1/orders",
            ),
            (
                "coinbase",
                "cb-acct",
                "BTC-USD",
                OrderIntent::BuyLong,
                "0.010000000000000000000001",
                "1000.00",
                "10.090000000000001",
                "POST",
                "/api/v3/brokerage/orders",
            ),
            (
                "ibkr",
                "DUR426496",
                "CFBTC_12102616_46000_YES",
                OrderIntent::BuyLong,
                "1",
                "0.01",
                "0.02",
                "TWS",
                "PlaceOrder",
            ),
        ];
        for (origin, acct, code, order_intent, qty_s, px_s, debit_s, exp_m, exp_t) in cases {
            let intent = OutboundOrderIntent {
                origin: origin.to_owned(),
                account: acct.to_owned(),
                client_order_id: format!("rt-{origin}-{order_intent:?}"),
                listing_code: code.to_owned(),
                intent: order_intent,
                qty: parse_q(qty_s),
                limit_price: parse_q(px_s),
                worst_debit: parse_q(debit_s),
                worst_loss: parse_q(debit_s),
                time_in_force: TimeInForce::Day,
                post_only: false,
                deadline_monotonic_ns: 9_999_999,
            };
            let raw = encode_order_submission(&view, &intent, &at).expect("encode");
            let env: Value = serde_json::from_slice(&raw).expect("json");
            for (key, exact) in [
                ("worst_debit", &intent.worst_debit),
                ("worst_loss", &intent.worst_loss),
            ] {
                assert!(&parse_q(env[key].as_str().expect("amount")) == exact);
            }
            let mut changed = intent.clone();
            changed.limit_price = intent
                .limit_price
                .add(&parse_q("0.000000000000000000000001"));
            assert!(encode_order_submission(&view, &changed, &at).is_err());
            changed = intent.clone();
            changed.qty = intent.qty.add(&parse_q("0.0000000000000000000000001"));
            assert!(encode_order_submission(&view, &changed, &at).is_err());
            changed = intent.clone();
            changed.worst_loss =
                Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(3).expect("positive"));
            assert!(encode_order_submission(&view, &changed, &at).is_err());
            assert_eq!(env["method"], exp_m);
            assert_eq!(env["target"], exp_t);
            let decoded = decode_order_wire(origin, &env["body"], &view).expect("decode roundtrip");
            assert!(!decoded.immediate && !decoded.post_only);
            let mut resting = intent.clone();
            resting.time_in_force = TimeInForce::GoodTillCanceled;
            resting.post_only = true;
            let encoded = encode_order_submission(&view, &resting, &at);
            if origin == "ibkr" {
                assert!(encoded.is_err());
            } else {
                let request: Value = serde_json::from_slice(&encoded.unwrap()).unwrap();
                let posted = decode_order_wire(origin, &request["body"], &view).unwrap();
                assert!(posted.post_only && !posted.immediate);
                if origin == "polymarket-us" {
                    assert_eq!(request["body"]["participateDontInitiate"], true);
                }
            }
            resting.time_in_force = TimeInForce::ImmediateOrCancel;
            assert!(encode_order_submission(&view, &resting, &at).is_err());
            if origin == "ibkr" {
                for (field, changed) in [
                    ("con_id", json!(953724980)),
                    ("con_id", json!(null)),
                    ("con_id", json!(0)),
                    ("exchange", json!("other")),
                    ("currency", json!("EUR")),
                    ("sec_type", json!("FUT")),
                ] {
                    let mut foreign = env["body"].clone();
                    foreign["contract"][field] = changed;
                    assert!(decode_order_wire(origin, &foreign, &view).is_err());
                }
            }
            assert_eq!(decoded.listing_code, code);
            assert_eq!(
                decoded.intent, order_intent,
                "{origin} 4-way intent round-trip mismatch"
            );
            assert!(
                decoded.side == order_intent.yes_side(),
                "{origin} side round-trip mismatch"
            );
            if origin == "polymarket-us" && order_intent == OrderIntent::BuyShort {
                assert_eq!(env["body"]["intent"], "ORDER_INTENT_BUY_SHORT");
            }
            if origin == "polymarket-us" && order_intent == OrderIntent::SellLong {
                assert_eq!(env["body"]["intent"], "ORDER_INTENT_SELL_LONG");
            }
            let OrderQtyWire::ContractsAtLimit {
                qty, limit_price, ..
            } = decoded.qty
            else {
                panic!("expected ContractsAtLimit");
            };
            assert!(qty == intent.qty, "{origin} qty round-trip mismatch");
            assert!(
                limit_price == intent.limit_price,
                "{origin} price round-trip mismatch"
            );
        }

        // Direct SELL on FORECASTX MUST be refused cleanly by encoder (`admits_sell = false`)!
        let bad_sell = OutboundOrderIntent {
            origin: "ibkr".to_owned(),
            account: "DUR426496".to_owned(),
            client_order_id: "rt-ibkr-sell".to_owned(),
            listing_code: "CFBTC_12102616_46000_YES".to_owned(),
            intent: OrderIntent::SellLong,
            qty: Q::one(),
            limit_price: parse_q("0.50"),
            worst_debit: parse_q("0.51"),
            worst_loss: parse_q("0.51"),
            time_in_force: TimeInForce::Day,
            post_only: false,
            deadline_monotonic_ns: 9_999_999,
        };
        assert_eq!(
            encode_order_submission(&view, &bad_sell, &at),
            Err("sell_prohibited_by_contract_terms".to_owned())
        );
    }

    #[test]
    fn kalshi_rfq_quote_wire_bounds_target_cost_leverage_and_enforces_leg_misses() {
        let mut view = view::Folded::default();
        let st = view::Stamp {
            wall_ns: 1_797_060_000_000_000_000,
            monotonic_ns: 1,
        };
        for ev in crate::terms::declared_terms().expect("terms") {
            view.apply(0, st, ev);
        }
        let at = view::terms::utc_from_wall_ns(st.wall_ns);
        let cfg = view.view.order_endpoint_config("kalshi", &at).expect("quote protocol").clone();
        let combo_leg = view::RfqLegSelection {
            event_id: Some("EV-1".to_owned()),
            market_id: "MK-1".to_owned(),
            listing: Some(Agreement::of(Scoped::of(b"kalshi market", b"MK-1"))),
            side: Some(Side::Buy),
            yes_settlement_value: None,
        };
        // 1. Target-cost RFQ ($10 spend, allowed_leg_misses=1): quoting no_bid=$0.90 means taker
        //    pays $0.10/ct for 100 contracts, so maker worst-case outlay is $90 (100 @ $0.90)!
        view.apply(
            1,
            st,
            &view::Event::RfqSignal {
                origin: "kalshi".to_owned(),
                listing: Agreement::of(Scoped::of(b"kalshi market", b"KXMVECROSS-1MISS-1")),
                rfq_id: "rfq-tc-1".to_owned(),
                action: view::RfqAction::Created,
                side: None,
                qty: None,
                price: None,
                details: Some(Box::new(view::RfqDetails {
                    allowed_leg_misses: Some(1),
                    legs: vec![combo_leg.clone()],
                    target_cost: Some(parse_q("10")),
                    ..view::RfqDetails::default()
                })),
            },
        );
        let (method, path, quote_body) = encode_rfq_quote(
            &cfg,
            "rfq-tc-1",
            (&parse_q("0.08"), &parse_q("0.90")),
            false,
            true,
            Some(0),
            Some(1),
        )
        .expect("encode quote");
        assert_eq!(method, "POST");
        assert_eq!(path, "/trade-api/v2/communications/quotes");
        let dec = decode_order_wire("kalshi", &quote_body, &view).expect("decode quote");
        assert_eq!(dec.listing_code, "KXMVECROSS-1MISS-1");
        let OrderQtyWire::RfqQuote {
            qty,
            target_cost,
            yes_bid,
            no_bid,
            rfq_id,
            ..
        } = dec.qty
        else {
            panic!("expected RfqQuote");
        };
        assert_eq!(rfq_id, "rfq-tc-1");
        assert!(qty.is_none());
        assert!(target_cost == Some(parse_q("10")));
        assert!(yes_bid == parse_q("0.08"));
        assert!(no_bid == parse_q("0.90"));

        // Adversarial control: off-4dp quote bid MUST be refused rather than silently rounded up!
        let off_grid = Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(3).expect("3"));
        assert_eq!(
            encode_rfq_quote(
            &cfg,
                "rfq-tc-1",
                (&off_grid, &Q::zero()),
                false,
                false,
                None,
                Some(1)
            ),
            Err("quote_bid_off_decimal_grid".to_owned())
        );

        // Adversarial control: omitting or mismatching `allowed_leg_misses` MUST be refused!
        let (_, _, wrong_misses) = encode_rfq_quote(
            &cfg,
            "rfq-tc-1",
            (&parse_q("0.08"), &parse_q("0.90")),
            false,
            false,
            None,
            None,
        )
        .expect("encode");
        assert!(matches!(
            decode_order_wire("kalshi", &wrong_misses, &view),
            Err("allowed_leg_misses_mismatch")
        ));

        // Adversarial control: combo RFQ with unknown `allowed_leg_misses: None` MUST fail closed!
        view.apply(
            2,
            st,
            &view::Event::RfqSignal {
                origin: "kalshi".to_owned(),
                listing: Agreement::of(Scoped::of(b"kalshi market", b"KXMVECROSS-UNK")),
                rfq_id: "rfq-unk".to_owned(),
                action: view::RfqAction::Created,
                side: None,
                qty: Some(parse_q("10")),
                price: None,
                details: Some(Box::new(view::RfqDetails {
                    allowed_leg_misses: None,
                    legs: vec![combo_leg],
                    ..view::RfqDetails::default()
                })),
            },
        );
        let (_, _, unk_body) = encode_rfq_quote(
            &cfg,
            "rfq-unk",
            (&parse_q("0.40"), &parse_q("0.50")),
            false,
            false,
            None,
            None,
        )
        .expect("encode");
        assert!(matches!(
            decode_order_wire("kalshi", &unk_body, &view),
            Err("unknown_combo_leg_misses")
        ));

        // Adversarial control: unknown RFQ ID and both-zero bids MUST be refused!
        let (_, _, missing_rfq) = encode_rfq_quote(
            &cfg,
            "rfq-nonexistent",
            (&parse_q("0.40"), &parse_q("0")),
            false,
            false,
            None,
            None,
        )
        .expect("encode");
        assert!(matches!(
            decode_order_wire("kalshi", &missing_rfq, &view),
            Err("unknown_rfq_id")
        ));
        assert_eq!(
            encode_rfq_quote(
            &cfg,
                "rfq-tc-1",
                (&Q::zero(), &Q::zero()),
                false,
                false,
                None,
                Some(1)
            ),
            Err("quote_bids_both_zero".to_owned())
        );

        // Verify non-deprecated RFQ quote cancel path format.
        let template = CancelTemplate::quote(&cfg, "rfq-tc-1").expect("ticket template");
        let mut cp = String::new();
        let mut body = vec![1];
        for bad in ["", "..", "a/b", "a?b", "%2f"] {
            assert!(CancelTemplate::quote(&cfg, bad).is_err());
            assert!(template.render_into(bad, None, &mut cp, &mut body).is_err());
        }
        let cm = template.render_into("quote-99", None, &mut cp, &mut body).expect("cancel");
        assert!(body.is_empty());
        assert_eq!(cm, "DELETE");
        assert_eq!(
            cp,
            "/trade-api/v2/communications/rfqs/rfq-tc-1/quotes/quote-99"
        );
    }

    #[test]
    fn write_json_str_matches_serde_json_across_rfc8259_escapes_and_utf8() {
        let mut samples = vec![
            String::new(),
            "simple-ticker_123.45".to_owned(),
            "quote\"and\\slash".to_owned(),
            "line\nfeed\r\t\x08\x0c".to_owned(),
            "utf8-π-€-🚀".to_owned(),
        ];
        let mut all_ctrls = String::new();
        for b in 0u8..RFC8259_CTRL_LIMIT {
            all_ctrls.push(char::from(b));
        }
        samples.push(all_ctrls);
        let mut buf = Vec::new();
        for sample in &samples {
            buf.clear();
            write_json_str(&mut buf, sample);
            let ours = std::str::from_utf8(&buf).expect("valid utf8");
            let parsed_ours: String = serde_json::from_str(ours).expect("valid JSON string");
            assert_eq!(&parsed_ours, sample);
            assert_eq!(
                ours,
                serde_json::to_string(sample).expect("serde_json"),
                "exact RFC 8259 escape match for {sample:?}"
            );
        }
    }

    #[test]
    fn cancel_template_matches_cancel_endpoint_across_all_declared_venues_and_refuses_adversarial_ids() {
        let declared = crate::terms::declared_terms().expect("the build's declarations parse");
        let protocol = |origin: &str| {
            let found = declared.iter().find_map(|event| {
                if let Event::VenueTermDeclared(record) = event {
                    if let view::VenueTermRule::OrderEndpoints(cfg) = &record.rule {
                        return (record.origin == origin).then(|| cfg.clone());
                    }
                }
                None
            });
            match found {
                Some(cfg) => cfg,
                None => panic!("{origin} declares its order endpoints"),
            }
        };

        let cases = [
            ("polymarket-us", "EAFX0JTG16TP", Some("cpc-btc-updown-1d-2026-12-13-2200z")),
            (
                "kalshi",
                "01a27336-28f8-7d55-8674-343ba327c1dd",
                Some("KXBTCTHRESHOLD-14DEC26-BELOW"),
            ),
            ("coinbase", "7c3a9b1e-0d2f-4e5a-9b8c-1f2e3d4c5b6a", Some("BTC-USDC")),
            ("ibkr", "api:1042:7", Some("YES-FED")),
        ];
        let mut target_buf = String::new();
        let mut body_buf = Vec::new();
        for (origin, oid, listing) in cases {
            let cfg = protocol(origin);
            let tpl = CancelTemplate::compile(&cfg).expect("compile declared cancel template");
            let (ref_method, ref_target, ref_body) =
                cancel_endpoint(&cfg, oid, listing).expect("reference cancel_endpoint");
            let method = tpl
                .render_into(oid, listing, &mut target_buf, &mut body_buf)
                .expect("render cancel template");
            assert_eq!(method, ref_method, "{origin} method parity");
            assert_eq!(target_buf, ref_target, "{origin} target parity");
            let parsed_body = if body_buf.is_empty() {
                Value::Null
            } else {
                serde_json::from_slice::<Value>(&body_buf).expect("valid JSON cancel body")
            };
            assert_eq!(parsed_body, ref_body, "{origin} body JSON parity");
        }

        // Reuse the same buffers for a PMUS listing carrying JSON-escape characters.
        let pmus = protocol("polymarket-us");
        let pmus_tpl = CancelTemplate::compile(&pmus).expect("compile pmus");
        let tricky = "slug\"with\\slash\nctrl\x01";
        let m = pmus_tpl
            .render_into("ORD-1", Some(tricky), &mut target_buf, &mut body_buf)
            .expect("render escaped slot");
        assert_eq!(m, "POST");
        let parsed: Value = serde_json::from_slice(&body_buf).expect("escaped JSON parses");
        assert_eq!(parsed, json!({"marketSlug": tricky}));

        // Adversarial controls: empty id, path traversal, slash injection, missing required listing.
        let kalshi = protocol("kalshi");
        let kalshi_tpl = CancelTemplate::compile(&kalshi).expect("compile kalshi");
        for bad in ["", "..", ".", "a/b", "perm:1"] {
            assert!(
                kalshi_tpl
                    .render_into(bad, Some("KX-1"), &mut target_buf, &mut body_buf)
                    .is_err(),
                "must refuse adversarial HTTP cancel id {bad:?}"
            );
        }
        assert!(
            pmus_tpl
                .render_into("ORD-1", None, &mut target_buf, &mut body_buf)
                .is_err(),
            "must refuse PMUS cancel without required listing"
        );
    }

    #[test]
    fn decode_order_wire_bytes_and_ibkr_wire_bytes_match_value_decoders_across_venues() {
        let mut folded = view::Folded::default();
        let st = view::Stamp {
            wall_ns: 1_765_500_000_000_000_000,
            monotonic_ns: 1,
        };
        let ibkr_listing = Agreement::of(Scoped::of(b"ibkr contract", b"YES-FED"));
        folded.apply(
            1,
            st,
            &Event::ListingDeclared {
                listing: ibkr_listing,
                constituting_source: Source::of(Scoped::of(b"source", b"ibkr")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"con_id")),
                        value: ParamValue::Scalar {
                            value: Q::from_u64(123_456),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"exchange")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"exchange", b"FORECASTX")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"sec_type")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"sec_type", b"OPT")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"quote_currency")),
                        value: ParamValue::Asset {
                            asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
                        },
                    },
                ],
                legs: Vec::new(),
            },
        );

        let bodies: [(&str, Value); 5] = [
            (
                "kalshi",
                json!({
                    "ticker": "KXTEST-1",
                    "client_order_id": "cid-k1",
                    "side": "bid",
                    "count": "2.00",
                    "price": "0.4500",
                    "time_in_force": "good_till_canceled",
                    "self_trade_prevention_type": "taker_at_cross",
                    "post_only": true
                }),
            ),
            (
                "polymarket-us",
                json!({
                    "marketSlug": "pm-test-1",
                    "clientOrderId": "cid-p1",
                    "intent": "ORDER_INTENT_BUY_SHORT",
                    "type": "ORDER_TYPE_LIMIT",
                    "quantity": "3.00",
                    "price": { "value": "0.62", "currency": "USD" },
                    "tif": "TIME_IN_FORCE_GOOD_TILL_CANCEL",
                    "participateDontInitiate": true
                }),
            ),
            (
                "coinbase",
                json!({
                    "client_order_id": "cid-c1",
                    "product_id": "BTC-USD",
                    "side": "BUY",
                    "order_configuration": {
                        "limit_limit_gtc": {
                            "base_size": "0.01",
                            "limit_price": "95000",
                            "post_only": true
                        }
                    }
                }),
            ),
            (
                "coinbase",
                json!({
                    "client_order_id": "cid-c2",
                    "product_id": "BTC-USD",
                    "side": "BUY",
                    "order_configuration": {
                        "sor_limit_ioc": {
                            "base_size": "0.02",
                            "limit_price": "95100"
                        }
                    }
                }),
            ),
            (
                "ibkr",
                json!({
                    "contract": {
                        "local_symbol": "YES-FED",
                        "con_id": 123_456,
                        "exchange": "FORECASTX",
                        "currency": "USD",
                        "sec_type": "OPT"
                    },
                    "action": "BUY",
                    "order_type": "LMT",
                    "total_quantity": "5",
                    "limit_price": "0.42",
                    "tif": "IOC",
                    "account": "U12345",
                    "order_ref": "cid-i1"
                }),
            ),
        ];

        for (origin, val) in &bodies {
            let raw = serde_json::to_vec(val).expect("serialize test body");
            let from_val = decode_order_wire(origin, val, &folded).expect("value decode");
            let from_bytes =
                decode_order_wire_bytes(origin, &raw, &folded).expect("direct-byte decode");
            assert!(from_bytes == from_val, "{origin} direct-byte decode parity");
        }

        // IBKR TWS place_order_from_wire_bytes == place_order_from_wire_json.
        let ibkr_raw = serde_json::to_vec(&bodies[4].1).expect("ibkr bytes");
        let tws_val = crate::ibkr::place_order_from_wire_json(7, "U12345", "cid-i1", &bodies[4].1)
            .expect("tws value");
        let tws_bytes =
            place_order_from_wire_bytes(7, "U12345", "cid-i1", &ibkr_raw).expect("tws bytes");
        assert_eq!(
            tws_bytes.to_v228_payload().expect("bytes payload"),
            tws_val.to_v228_payload().expect("val payload")
        );

        // Idempotency key verifier on raw bytes: exact match vs mismatch.
        let kalshi_raw = serde_json::to_vec(&bodies[0].1).expect("kalshi bytes");
        assert!(check_body_idempotency_bytes(
            &kalshi_raw,
            &["client_order_id".to_owned()],
            "cid-k1"
        ));
        assert!(!check_body_idempotency_bytes(
            &kalshi_raw,
            &["client_order_id".to_owned()],
            "cid-other"
        ));

        // Adversarial controls: tampered IBKR con_id, market order, malformed Coinbase config.
        let mut tampered_ibkr = bodies[4].1.clone();
        tampered_ibkr["contract"]["con_id"] = json!(999_999);
        let tampered_raw = serde_json::to_vec(&tampered_ibkr).expect("tampered");
        assert!(matches!(
            decode_order_wire_bytes("ibkr", &tampered_raw, &folded),
            Err("broker_contract_mismatch")
        ));
        assert!(matches!(
            decode_order_wire_bytes(
                "polymarket-us",
                br#"{"type":"ORDER_TYPE_MARKET","intent":"ORDER_INTENT_BUY_LONG","marketSlug":"s","quantity":"1","price":"0.5"}"#,
                &folded
            ),
            Err("market_order_unbounded")
        ));
        assert!(matches!(
            decode_order_wire_bytes(
                "coinbase",
                br#"{"side":"BUY","product_id":"BTC-USD","order_configuration":{"a":{},"b":{}}}"#,
                &folded
            ),
            Err("invalid_order_body_config")
        ));
    }
}
