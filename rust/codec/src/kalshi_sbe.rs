//! Native zero-JSON, zero-`f64` decoder for Kalshi Predictions SBE v1
//! (`Sec-WebSocket-Protocol: kalshi.predictions.sbe.v1`).
//!
//! Realizes every message template (`1..=9`, `16..=27`, `32..=34`) directly from the archived
//! little-endian SBE XML schema
//! (`rows/evidence/sources/bc790e3162b8c29ab730aa688764f49991d0e0bdefc707d7adaf42b2e81e4a16.xml`),
//! preserving exact fixed-point integer ratios (`exact::num::Q`), forward-compatible SBE
//! `blockLength` advancement, and strict `DecodeError` rejection on truncated frames, wrong
//! schema/version headers, or unrecognized template IDs.

use exact::instant::UtcInstant;
use exact::name::{Agreement, Scoped};
use exact::num::{PosMag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Side};
use view::{
    Event, LevelOp, LevelUpdate, LifecycleKind, OrderIntent, RfqAction, RfqDetails, RfqLegSelection,
};

use crate::num::{unix_millis_instant, usd_asset};
use crate::DecodeError;

const ORIGIN: &str = "kalshi";
const SBE_SCHEMA_ID: u16 = 1;
const SBE_VERSION: u16 = 1;

// Template IDs from `kalshi.predictions.sbe` schema v1.
const T_ORDERBOOK_SNAPSHOT: u16 = 1;
const T_ORDERBOOK_DELTA: u16 = 2;
const T_OWNER_ORDERBOOK_DELTA: u16 = 3;
const T_TRADE: u16 = 4;
const T_TICKER: u16 = 5;
const T_FILL: u16 = 6;
const T_USER_ORDER: u16 = 7;
const T_MARKET_POSITION: u16 = 8;
const T_ORDER_GROUP_UPDATES: u16 = 9;
const T_RFQ_CREATED: u16 = 16;
const T_RFQ_DELETED: u16 = 17;
const T_QUOTE_CREATED: u16 = 18;
const T_QUOTE_ACCEPTED: u16 = 19;
const T_QUOTE_EXECUTED: u16 = 20;
const T_RFQ_BATCH_CREATED: u16 = 21;
const T_RFQ_BATCH_DELETED: u16 = 22;
const T_BATCH_QUOTE_CREATED: u16 = 23;
const T_RFQ_BATCH_BEST_QUOTES: u16 = 24;
const T_BATCH_QUOTE_ACCEPTED: u16 = 25;
const T_RFQ_BATCH_EXECUTED: u16 = 26;
const T_BATCH_QUOTE_EXECUTED: u16 = 27;
const T_CFBENCHMARKS_VALUE: u16 = 32;
/// The channels Kalshi relays a publisher's series on, by Kalshi's own names for them; which
/// publisher each carries is kalshi.json's `relays`.
const CFB_VALUE: &str = "cfbenchmarks_value";
const CFB_VALUE_5HZ: &str = "cfbenchmarks_value_5hz";
const PYTH_VALUE: &str = "pyth_value";
const T_CFBENCHMARKS_VALUE_5HZ: u16 = 33;
const T_PYTH_VALUE: u16 = 34;

/// Authoritative `(template_id, min_block_length)` schema table for Kalshi Predictions SBE v1,
/// verified automatically against the archived SBE XML schema (`bc790e31...xml`) in `cargo test`.
pub const KALSHI_SBE_SCHEMA_TABLE: &[(u16, usize)] = &[
    (T_ORDERBOOK_SNAPSHOT, 57),
    (T_ORDERBOOK_DELTA, 75),
    (T_OWNER_ORDERBOOK_DELTA, 83),
    (T_TRADE, 68),
    (T_TICKER, 118),
    (T_FILL, 121),
    (T_USER_ORDER, 173),
    (T_MARKET_POSITION, 105),
    (T_ORDER_GROUP_UPDATES, 50),
    (T_RFQ_CREATED, 95),
    (T_RFQ_DELETED, 94),
    (T_QUOTE_CREATED, 160),
    (T_QUOTE_ACCEPTED, 158),
    (T_QUOTE_EXECUTED, 117),
    (T_RFQ_BATCH_CREATED, 77),
    (T_RFQ_BATCH_DELETED, 76),
    (T_BATCH_QUOTE_CREATED, 85),
    (T_RFQ_BATCH_BEST_QUOTES, 63),
    (T_BATCH_QUOTE_ACCEPTED, 118),
    (T_RFQ_BATCH_EXECUTED, 85),
    (T_BATCH_QUOTE_EXECUTED, 85),
    (T_CFBENCHMARKS_VALUE, 78),
    (T_CFBENCHMARKS_VALUE_5HZ, 57),
    (T_PYTH_VALUE, 57),
];

/// 1-nanosecond zero-allocation storage-class classifier for Kalshi Predictions SBE v1 frames.
///
/// Inspects only the 8-byte little-endian SBE header (`blockLength`, `templateId`, `schemaId`,
/// `version`), returning `Some(true)` strictly for transient market-data/public-RFQ templates,
/// `Some(false)` for private/account/executed-RFQ/benchmark templates, and `None` otherwise.
pub fn is_rolling_sbe_frame(payload: &[u8]) -> Option<bool> {
    if payload.len() < 8 {
        return None;
    }
    let template_id = u16::from_le_bytes([payload[2], payload[3]]);
    let schema_id = u16::from_le_bytes([payload[4], payload[5]]);
    let version = u16::from_le_bytes([payload[6], payload[7]]);
    if schema_id != SBE_SCHEMA_ID || version != SBE_VERSION {
        return Some(false);
    }
    match template_id {
        T_ORDERBOOK_SNAPSHOT
        | T_ORDERBOOK_DELTA
        | T_OWNER_ORDERBOOK_DELTA
        | T_TRADE
        | T_TICKER
        | T_RFQ_CREATED
        | T_RFQ_DELETED
        | T_QUOTE_CREATED
        | T_RFQ_BATCH_CREATED
        | T_RFQ_BATCH_DELETED
        | T_BATCH_QUOTE_CREATED
        | T_RFQ_BATCH_BEST_QUOTES => Some(true),
        T_FILL
        | T_USER_ORDER
        | T_MARKET_POSITION
        | T_ORDER_GROUP_UPDATES
        | T_QUOTE_ACCEPTED
        | T_QUOTE_EXECUTED
        | T_BATCH_QUOTE_ACCEPTED
        | T_RFQ_BATCH_EXECUTED
        | T_BATCH_QUOTE_EXECUTED
        | T_CFBENCHMARKS_VALUE
        | T_CFBENCHMARKS_VALUE_5HZ
        | T_PYTH_VALUE => Some(false),
        _ => Some(false),
    }
}

fn listing(ticker: &str) -> Agreement {
    Agreement::of(Scoped::of(b"kalshi market", ticker.as_bytes()))
}

fn q_scaled_i64(val: i64, scale: u64) -> Q {
    if val == 0 {
        return Q::zero();
    }
    let sign = if val < 0 { Sign::Neg } else { Sign::Pos };
    let denom = PosMag::from_u64(scale).expect("scale > 0");
    Q::from_u64_ratio(sign, val.unsigned_abs(), denom)
}

fn q_scaled_u64(val: u64, scale: u64) -> Q {
    if val == 0 {
        return Q::zero();
    }
    let denom = PosMag::from_u64(scale).expect("scale > 0");
    Q::from_u64_ratio(Sign::Pos, val, denom)
}

fn q_centicents_u16(val: u16) -> Q {
    q_scaled_u64(u64::from(val), 10_000)
}

fn format_uuid(bytes: &[u8; 16]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(36);
    for (i, &b) in bytes.iter().enumerate() {
        if matches!(i, 4 | 6 | 8 | 10) {
            out.push('-');
        }
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
}

/// Exact rational conversion of an IEEE-754 binary64 bit pattern with zero float arithmetic.
fn q_from_ieee754_bits(bits: u64, channel: &str) -> Result<Q, DecodeError> {
    let sign = if (bits >> 63) != 0 {
        Sign::Neg
    } else {
        Sign::Pos
    };
    let exp_u64 = (bits >> 52) & 0x7ff;
    if exp_u64 == 0x7ff {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "sbe indexNumber8 ExtendedFloat is NaN or infinite",
        ));
    }
    let frac = bits & ((1u64 << 52) - 1);
    if exp_u64 == 0 && frac == 0 {
        return Ok(Q::zero());
    }
    let exp_i32 = i32::try_from(exp_u64).expect("11-bit exponent fits i32");
    let (sig, shift): (u64, i32) = if exp_u64 == 0 {
        (frac, 1 - 1023 - 52)
    } else {
        ((1u64 << 52) | frac, exp_i32 - 1023 - 52)
    };
    let val = Q::from_u64_ratio(sign, sig, PosMag::one());
    let mut base = if shift >= 0 {
        Q::from_u64_ratio(Sign::Pos, 2, PosMag::one())
    } else {
        Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(2).expect("2 != 0"))
    };
    let mut k = shift.unsigned_abs();
    let mut factor = Q::one();
    while k > 0 {
        if (k & 1) == 1 {
            factor = factor.mul(&base);
        }
        k >>= 1;
        if k > 0 {
            base = base.mul(&base);
        }
    }
    Ok(val.mul(&factor))
}

fn decode_index_number8(kind: u8, mantissa_or_bits: i64, channel: &str) -> Result<Q, DecodeError> {
    match kind {
        0 => Ok(q_scaled_i64(mantissa_or_bits, 100_000_000)),
        1 => Ok(Q::zero()),
        2 => q_from_ieee754_bits(u64::from_le_bytes(mantissa_or_bits.to_le_bytes()), channel),
        other => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("sbe unknown indexNumber8 kind {other}"),
        )),
    }
}

struct SbeCursor<'a> {
    buf: &'a [u8],
    pos: usize,
    channel: &'a str,
}

impl<'a> SbeCursor<'a> {
    fn new(buf: &'a [u8], channel: &'a str) -> Self {
        Self {
            buf,
            pos: 0,
            channel,
        }
    }

    fn err(&self, detail: impl Into<String>) -> DecodeError {
        DecodeError::new(ORIGIN, self.channel, detail)
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], DecodeError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| self.err("sbe offset overflow"))?;
        let slice = self
            .buf
            .get(self.pos..end)
            .ok_or_else(|| self.err(format!("sbe truncated at {} (need {n} bytes)", self.pos)))?;
        self.pos = end;
        Ok(slice)
    }

    fn skip(&mut self, n: usize) -> Result<(), DecodeError> {
        let _ = self.take(n)?;
        Ok(())
    }

    fn u8(&mut self) -> Result<u8, DecodeError> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> Result<u16, DecodeError> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    fn u32(&mut self) -> Result<u32, DecodeError> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn i32(&mut self) -> Result<i32, DecodeError> {
        let b = self.take(4)?;
        Ok(i32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn u64(&mut self) -> Result<u64, DecodeError> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    fn i64(&mut self) -> Result<i64, DecodeError> {
        let b = self.take(8)?;
        Ok(i64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    fn uuid(&mut self) -> Result<[u8; 16], DecodeError> {
        let b = self.take(16)?;
        let mut out = [0u8; 16];
        out.copy_from_slice(b);
        Ok(out)
    }

    fn utf8_data(&mut self) -> Result<&'a str, DecodeError> {
        let len = usize::try_from(self.u32()?).map_err(|_| self.err("sbe utf8 length overflow"))?;
        let raw = self.take(len)?;
        std::str::from_utf8(raw).map_err(|err| self.err(format!("sbe invalid utf8: {err}")))
    }

    fn group_header(&mut self) -> Result<(usize, usize), DecodeError> {
        let block_len = usize::from(self.u16()?);
        let count =
            usize::try_from(self.u32()?).map_err(|_| self.err("sbe group count overflow"))?;
        Ok((block_len, count))
    }

    fn opt_scaled(&mut self, scale: u64) -> Result<Option<Q>, DecodeError> {
        let present = self.u8()?;
        let val = self.i64()?;
        match present {
            0 => Ok(None),
            1 => Ok(Some(q_scaled_i64(val, scale))),
            other => Err(self.err(format!("sbe invalid booleanValue {other}"))),
        }
    }

    fn opt_i64(&mut self) -> Result<Option<i64>, DecodeError> {
        let present = self.u8()?;
        let val = self.i64()?;
        match present {
            0 => Ok(None),
            1 => Ok(Some(val)),
            other => Err(self.err(format!("sbe invalid booleanValue {other}"))),
        }
    }

    fn index_number8(&mut self) -> Result<Q, DecodeError> {
        let kind = self.u8()?;
        let raw = self.i64()?;
        decode_index_number8(kind, raw, self.channel)
    }

    fn rfq_timestamp(&mut self) -> Result<Option<UtcInstant>, DecodeError> {
        let secs = self.i64()?;
        let nanos = self.u32()?;
        // Zero timestamp of a required source field is `0001-01-01T00:00:00Z` (negative Unix secs).
        if secs <= 0 || nanos >= 1_000_000_000 {
            return Ok(None);
        }
        let secs_u = u64::try_from(secs).map_err(|_| self.err("negative rfqTimestamp seconds"))?;
        let total_ns = secs_u
            .checked_mul(1_000_000_000)
            .and_then(|v| v.checked_add(u64::from(nanos)))
            .ok_or_else(|| self.err("rfqTimestamp nanosecond overflow"))?;
        Ok(Some(view::terms::utc_from_wall_ns(total_ns)))
    }

    fn skip_hash32(&mut self) -> Result<(), DecodeError> {
        self.skip(32)
    }

    fn expect_eof(&self) -> Result<(), DecodeError> {
        if self.pos != self.buf.len() {
            return Err(self.err(format!(
                "sbe trailing unconsumed bytes: consumed {} of {}",
                self.pos,
                self.buf.len()
            )));
        }
        Ok(())
    }
}

fn read_delivery_header(cur: &mut SbeCursor<'_>) -> Result<(u64, Option<u64>, i64), DecodeError> {
    let sid = cur.u64()?;
    let seq_raw = cur.u64()?;
    let sending_ts_ms = cur.i64()?;
    let _request_id = cur.u64()?;
    let seq = if seq_raw == 0 { None } else { Some(seq_raw) };
    Ok((sid, seq, sending_ts_ms))
}

fn non_empty_str(s: &str) -> Option<String> {
    if s.is_empty() {
        None
    } else {
        Some(s.to_owned())
    }
}

fn sending_ts_opt(sending_ts_ms: i64) -> Option<UtcInstant> {
    if sending_ts_ms > 0 {
        Some(unix_millis_instant("kalshi", sending_ts_ms))
    } else {
        None
    }
}

fn decode_optional_leg_misses(raw: u8) -> Option<u8> {
    if raw == 255 {
        None
    } else {
        Some(raw)
    }
}

fn read_mve_selected_legs(cur: &mut SbeCursor<'_>) -> Result<Vec<RfqLegSelection>, DecodeError> {
    let (leg_bl, leg_n) = cur.group_header()?;
    let mut legs = Vec::with_capacity(leg_n);
    for _ in 0..leg_n {
        let gstart = cur.pos;
        let side_code = cur.u8()?;
        let side = match side_code {
            0 | 255 => None,
            1 => Some(Side::Buy),
            2 => Some(Side::Sell),
            other => return Err(cur.err(format!("sbe mveSelectedLegs unknown side {other}"))),
        };
        let yes_settlement_value = cur.opt_scaled(10_000)?;
        advance_block_tail(cur, gstart, leg_bl, 10)?;
        let ev_t = cur.utf8_data()?;
        let mk_t = cur.utf8_data()?;
        legs.push(RfqLegSelection {
            event_id: non_empty_str(ev_t),
            market_id: mk_t.to_owned(),
            listing: Some(listing(mk_t)),
            side,
            yes_settlement_value,
        });
    }
    Ok(legs)
}

fn advance_block_tail(
    cur: &mut SbeCursor<'_>,
    block_start: usize,
    block_len: usize,
    min_len: usize,
) -> Result<(), DecodeError> {
    if block_len < min_len {
        return Err(cur.err(format!("sbe blockLength {block_len} < minimum {min_len}")));
    }
    let target = block_start
        .checked_add(block_len)
        .ok_or_else(|| cur.err("sbe block end overflow"))?;
    if target < cur.pos {
        return Err(cur.err("sbe reader exceeded blockLength"));
    }
    if target > cur.pos {
        cur.skip(target - cur.pos)?;
    }
    Ok(())
}

/// Decode one Kalshi Predictions SBE v1 binary frame into canonical [`view::Event`]s using the
/// default NO-price mode (`use_yes_price = false`).
pub fn decode_sbe(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    decode_sbe_with_price_mode(channel, account, stream_id, payload, false)
}

/// Decode one Kalshi Predictions SBE v1 binary frame with explicit session `use_yes_price` mode:
/// when `use_yes_price == false` (Kalshi default), NO book levels are inverted via `1 - no_px`
/// into YES-price space; when `use_yes_price == true`, NO levels are already in YES-price space.
pub fn decode_sbe_with_price_mode(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
    use_yes_price: bool,
) -> Result<Vec<Event>, DecodeError> {
    decode_delivery(
        channel,
        account,
        stream_id,
        payload,
        use_yes_price,
        &mut None,
    )
}

pub(crate) fn decode_delivery(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
    use_yes_price: bool,
    trade: &mut Option<crate::delivery::TradeDelivery>,
) -> Result<Vec<Event>, DecodeError> {
    let mut cur = SbeCursor::new(payload, channel);
    let block_len = usize::from(cur.u16()?);
    let template_id = cur.u16()?;
    let schema_id = cur.u16()?;
    let version = cur.u16()?;
    if schema_id != SBE_SCHEMA_ID || version != SBE_VERSION {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("unsupported Kalshi SBE header schemaId={schema_id} version={version}"),
        ));
    }
    let block_start = cur.pos;

    let events = match template_id {
        T_ORDERBOOK_SNAPSHOT => {
            let (sid, seq_opt, _) = read_delivery_header(&mut cur)?;
            let _clock = cur.u64()?;
            let market_id_present = cur.u8()?;
            if market_id_present > 1 {
                return Err(cur.err(format!(
                    "sbe orderbook snapshot invalid marketIdPresent {market_id_present}"
                )));
            }
            let _market_id = cur.uuid()?;
            advance_block_tail(&mut cur, block_start, block_len, 57)?;

            let (yes_bl, yes_n) = cur.group_header()?;
            if yes_n > 0 && yes_bl < 10 {
                return Err(cur.err(format!(
                    "sbe yesLevels blockLength {yes_bl} < 10 for {yes_n} entries"
                )));
            }
            let mut bids = Vec::with_capacity(yes_n);
            for _ in 0..yes_n {
                let gstart = cur.pos;
                let px_raw = cur.u16()?;
                if px_raw > 10_000 {
                    return Err(cur.err(format!("sbe yesLevels priceCenticents {px_raw} > 10000")));
                }
                let px = q_centicents_u16(px_raw);
                let qty = q_scaled_i64(cur.i64()?, 100);
                advance_block_tail(&mut cur, gstart, yes_bl, 10)?;
                if qty.is_positive() {
                    bids.push(BookLevel { price: px, qty });
                }
            }
            let (no_bl, no_n) = cur.group_header()?;
            if no_n > 0 && no_bl < 10 {
                return Err(cur.err(format!(
                    "sbe noLevels blockLength {no_bl} < 10 for {no_n} entries"
                )));
            }
            let mut asks = Vec::with_capacity(no_n);
            for _ in 0..no_n {
                let gstart = cur.pos;
                let no_px_raw = cur.u16()?;
                if no_px_raw > 10_000 {
                    return Err(
                        cur.err(format!("sbe noLevels priceCenticents {no_px_raw} > 10000"))
                    );
                }
                let no_px = q_centicents_u16(no_px_raw);
                let qty = q_scaled_i64(cur.i64()?, 100);
                advance_block_tail(&mut cur, gstart, no_bl, 10)?;
                if qty.is_positive() {
                    let ask_px = if use_yes_price {
                        no_px
                    } else {
                        Q::one().sub(&no_px)
                    };
                    asks.push(BookLevel {
                        price: ask_px,
                        qty,
                    });
                }
            }
            let ticker = cur.utf8_data()?;
            let _ = sid;
            Ok(vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(ticker),
                extent: BookExtent::Full,
                bids,
                asks,
                sequence: seq_opt,
            }])
        }
        T_ORDERBOOK_DELTA | T_OWNER_ORDERBOOK_DELTA => {
            let min_bl = if template_id == T_OWNER_ORDERBOOK_DELTA {
                83
            } else {
                75
            };
            let (_sid, seq_opt, _) = read_delivery_header(&mut cur)?;
            let _clock = cur.u64()?;
            let _market_id = cur.uuid()?;
            let raw_px = q_centicents_u16(cur.u16()?);
            let delta_qty = q_scaled_i64(cur.i64()?, 100);
            let side_code = cur.u8()?;
            let _updated_ts_ms = cur.i64()?;
            if template_id == T_OWNER_ORDERBOOK_DELTA {
                let _subaccount = cur.i64()?;
            }
            advance_block_tail(&mut cur, block_start, block_len, min_bl)?;
            let ticker = cur.utf8_data()?;
            if template_id == T_OWNER_ORDERBOOK_DELTA {
                let _client_order_id = cur.utf8_data()?;
            }
            let (side, price) = match side_code {
                1 => (Side::Buy, raw_px),
                2 => (
                    Side::Sell,
                    if use_yes_price {
                        raw_px
                    } else {
                        Q::one().sub(&raw_px)
                    },
                ),
                other => {
                    return Err(cur.err(format!("sbe orderbook delta unknown marketSide {other}")))
                }
            };
            Ok(vec![Event::BookUpdates {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(ticker),
                updates: vec![LevelUpdate {
                    side,
                    price,
                    qty: delta_qty,
                    op: LevelOp::AddDelta,
                }],
                sequence: seq_opt,
            }])
        }
        T_TRADE => {
            let (sid, seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            let qty = q_scaled_i64(cur.i64()?, 100);
            let event_ts_ms = cur.i64()?;
            let cents = cur.u16()?;
            if cents > 10_000 || !qty.is_positive() {
                return Err(cur.err("invalid trade price or quantity"));
            }
            let price = q_centicents_u16(cents);
            let taker_side_code = cur.u8()?;
            let is_block = match cur.u8()? {
                0 => false,
                1 => true,
                _ => return Err(cur.err("invalid block-trade flag")),
            };
            let trade_uuid = cur.uuid()?;
            advance_block_tail(&mut cur, block_start, block_len, 68)?;
            let ticker = cur.utf8_data()?;
            if !is_block && trade_uuid != [0; 16] && !ticker.is_empty() {
                *trade = crate::delivery::TradeDelivery::from_millis(
                    stream_id,
                    sid,
                    seq,
                    event_ts_ms,
                    sending_ts_ms,
                );
            }
            let side = match taker_side_code {
                1 => Some(Side::Buy),
                2 => Some(Side::Sell),
                other => return Err(cur.err(format!("sbe trade unknown takerOutcomeSide {other}"))),
            };
            Ok(vec![Event::TradePrint {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                side,
                price,
                qty,
                trade_id: format_uuid(&trade_uuid),
                event_ts: sending_ts_opt(event_ts_ms),
                sending_ts: sending_ts_opt(sending_ts_ms),
            }])
        }
        T_TICKER => {
            let (_sid, seq_opt, _) = read_delivery_header(&mut cur)?;
            let _market_id = cur.uuid()?;
            let _vol = cur.i64()?;
            let _oi = cur.i64()?;
            let _dvol = cur.i64()?;
            let _doi = cur.i64()?;
            let bid_sz = q_scaled_i64(cur.i64()?, 100);
            let ask_sz = q_scaled_i64(cur.i64()?, 100);
            let _last_sz = cur.i64()?;
            let _event_ts_ms = cur.i64()?;
            let _last_px = cur.u16()?;
            let bid_px = q_centicents_u16(cur.u16()?);
            let ask_px = q_centicents_u16(cur.u16()?);
            advance_block_tail(&mut cur, block_start, block_len, 118)?;
            let ticker = cur.utf8_data()?;
            let mut bids = Vec::new();
            let mut asks = Vec::new();
            if bid_sz.is_positive() {
                bids.push(BookLevel {
                    price: bid_px,
                    qty: bid_sz,
                });
            }
            if ask_sz.is_positive() {
                asks.push(BookLevel {
                    price: ask_px,
                    qty: ask_sz,
                });
            }
            Ok(vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(ticker),
                extent: BookExtent::Top,
                bids,
                asks,
                sequence: seq_opt,
            }])
        }
        T_FILL => {
            let (_sid, _seq, _) = read_delivery_header(&mut cur)?;
            let _exch_idx = cur.i32()?;
            let event_ts_ms = cur.i64()?;
            let yes_price_cc = cur.i64()?;
            let count_cc = cur.i64()?;
            let fee_micro = cur.i64()?;
            let _post_pos = cur.i64()?;
            let is_taker = cur.u8()?;
            let _legacy_side = cur.u8()?;
            let purchased_side = cur.u8()?;
            let _action = cur.u8()?;
            let subaccount = cur.opt_i64()?;
            let account = crate::kalshi::subaccount_identity(channel, account, subaccount)?;
            let trade_uuid = cur.uuid()?;
            let order_uuid = cur.uuid()?;
            advance_block_tail(&mut cur, block_start, block_len, 121)?;
            let ticker = cur.utf8_data()?;
            let _client_order_id = cur.utf8_data()?;

            let yes_price = q_scaled_i64(yes_price_cc, 10_000);
            let (side, order_intent, price) = match purchased_side {
                1 => (Side::Buy, OrderIntent::BuyLong, yes_price.clone()),
                2 => (Side::Sell, OrderIntent::BuyShort, Q::one().sub(&yes_price)),
                other => return Err(cur.err(format!("sbe fill unknown purchasedSide {other}"))),
            };
            let qty = q_scaled_i64(count_cc, 100);
            let fee = q_scaled_i64(fee_micro, 1_000_000);
            let trade_id = format_uuid(&trade_uuid);
            let order_id = format_uuid(&order_uuid);
            let effective_at = if event_ts_ms > 0 {
                Some(unix_millis_instant("kalshi", event_ts_ms))
            } else {
                None
            };
            // What the fee is a function of, for the declared Kalshi fee formula and fold: the
            // order, whether the fill took liquidity (isTaker), the count, the yes price, and the
            // price of the purchased side (the fill's price, the outlay the accumulator rounds).
            let role = match is_taker {
                0 => view::TermRole::Maker,
                1 => view::TermRole::Taker,
                other => return Err(cur.err(format!("sbe fill isTaker is {other}"))),
            };
            let inputs = Event::AccountEvidence {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                fact: view::AccountFact::OrderFeeInputs(Box::new(view::OrderFeeInputs {
                    occurrence_id: crate::accounting::identity(&[ORIGIN, &account, "fill", &trade_id]),
                    record_id: trade_id.clone(),
                    posting_id: format!("fill_f:{trade_id}"),
                    order_id: order_id.clone(),
                    listing: listing(ticker),
                    role: Some(role),
                    context: Vec::new(),
                    quantity: qty.clone(),
                    yes_price,
                    outlay_price: price.clone(),
                    cumulative_quantity: None,
                    cumulative_fee: None,
                    effective_at: effective_at.clone(),
                })),
            };
            Ok(vec![
                inputs,
                Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: format!("fill_p:{trade_id}"),
                    amount: qty.mul(&price).neg(),
                    kind: "fill_principal".to_owned(),
                    effective_at: effective_at.clone(),
                    order: None,
                },
                Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: format!("fill_f:{trade_id}"),
                    amount: fee.neg(),
                    kind: "fill_fee".to_owned(),
                    effective_at,
                    order: None,
                },
                Event::Fill {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    listing: listing(ticker),
                    order_id,
                    trade_id,
                    side,
                    intent: order_intent,
                    price,
                    qty,
                    fee,
                },
            ])
        }
        T_USER_ORDER => {
            let (_sid, _seq, _) = read_delivery_header(&mut cur)?;
            let order_uuid = cur.uuid()?;
            let _user_uuid = cur.uuid()?;
            let _exch_idx = cur.i32()?;
            let status_code = cur.u8()?;
            let _legacy_side = cur.u8()?;
            let outcome_side = cur.u8()?;
            let yes_price = q_scaled_i64(cur.i64()?, 10_000);
            let fill_cnt = q_scaled_u64(cur.u64()?, 100);
            let _rem_cnt = cur.u64()?;
            let init_cnt = q_scaled_u64(cur.u64()?, 100);
            let _t_cost = cur.i64()?;
            let _m_cost = cur.i64()?;
            let _t_fee = cur.i64()?;
            let _m_fee = cur.i64()?;
            let _stp = cur.u8()?;
            let _reason = cur.u8()?;
            let _created = cur.opt_i64()?;
            let _updated = cur.opt_i64()?;
            let _exp = cur.opt_i64()?;
            let subaccount = cur.opt_i64()?;
            let account = crate::kalshi::subaccount_identity(channel, account, subaccount)?;
            advance_block_tail(&mut cur, block_start, block_len, 173)?;
            let ticker = cur.utf8_data()?;
            let client_order_id = cur.utf8_data()?;
            let _order_group_id = cur.utf8_data()?;

            let (side, order_intent, limit) = match outcome_side {
                1 => (Side::Buy, OrderIntent::BuyLong, yes_price),
                2 => (Side::Sell, OrderIntent::BuyShort, Q::one().sub(&yes_price)),
                other => return Err(cur.err(format!("sbe user_order unknown outcomeSide {other}"))),
            };
            let (status, terminal) = match status_code {
                1 => ("resting", false),
                2 => ("canceled", true),
                3 => ("executed", true),
                0 => ("unknown", false),
                other => return Err(cur.err(format!("sbe user_order unknown status {other}"))),
            };
            Ok(vec![Event::OrderState {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                listing: listing(ticker),
                order_id: format_uuid(&order_uuid),
                client_order_id: client_order_id.to_owned(),
                side,
                intent: order_intent,
                limit,
                qty: init_cnt,
                filled: Some(fill_cnt),
                terminal,
                status: status.to_owned(),
            }])
        }
        T_MARKET_POSITION => {
            let (_sid, _seq, _) = read_delivery_header(&mut cur)?;
            let _user_uuid = cur.uuid()?;
            let qty = q_scaled_i64(cur.i64()?, 100);
            let cost_basis = Some(q_scaled_i64(cur.i64()?, 1_000_000));
            let realized_pnl = Some(q_scaled_i64(cur.i64()?, 1_000_000));
            let _fees_paid = cur.i64()?;
            let _pos_fee_cost = cur.i64()?;
            let _vol = cur.i64()?;
            let subaccount = cur.opt_i64()?;
            let account = crate::kalshi::subaccount_identity(channel, account, subaccount)?;
            advance_block_tail(&mut cur, block_start, block_len, 105)?;
            let ticker = cur.utf8_data()?;
            Ok(vec![Event::PositionAttested {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                listing: listing(ticker),
                asset: Some(usd_asset()),
                qty,
                cost_basis,
                realized_pnl,
                unrealized_pnl: None,
            }])
        }
        T_ORDER_GROUP_UPDATES => {
            let (_sid, _seq, _) = read_delivery_header(&mut cur)?;
            let ev_type = cur.u8()?;
            let _limit = cur.opt_i64()?;
            let ts_ms = cur.i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 50)?;
            let gid = cur.utf8_data()?;
            let (kind, detail) = match ev_type {
                1 => (LifecycleKind::Activated, "created"),
                2 => (LifecycleKind::Halted, "triggered"),
                3 => (LifecycleKind::Resumed, "reset"),
                4 => (LifecycleKind::Halted, "deleted"),
                5 => (LifecycleKind::Activated, "limit_updated"),
                other => return Err(cur.err(format!("sbe order_group unknown eventType {other}"))),
            };
            let effective_at = if ts_ms > 0 {
                Some(unix_millis_instant("kalshi", ts_ms))
            } else {
                None
            };
            Ok(vec![Event::AccountLifecycle {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                target: Agreement::of(Scoped::of(b"kalshi order_group", gid.as_bytes())),
                kind,
                detail: detail.to_owned(),
                effective_at,
            }])
        }
        T_RFQ_CREATED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            let native_ts = cur.rfq_timestamp()?;
            let qty = cur.opt_scaled(100)?;
            let target_cost = cur.opt_scaled(10_000)?;
            let allowed_leg_misses = decode_optional_leg_misses(cur.u8()?);
            advance_block_tail(&mut cur, block_start, block_len, 95)?;
            let legs = read_mve_selected_legs(&mut cur)?;
            let rfq_id = cur.utf8_data()?;
            let market_ticker = cur.utf8_data()?;
            let event_ticker = cur.utf8_data()?;
            let mve_coll = cur.utf8_data()?;
            let rfq_batch = cur.utf8_data()?;
            let ticker = if market_ticker.is_empty() {
                event_ticker
            } else {
                market_ticker
            };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: rfq_id.to_owned(),
                action: RfqAction::Created,
                side: None,
                qty,
                // `targetCostDollars` is a spend budget, NEVER a unit bid/ask price.
                price: None,
                details: Some(Box::new(RfqDetails {
                    batch_id: non_empty_str(rfq_batch),
                    collection_id: non_empty_str(mve_coll),
                    allowed_leg_misses,
                    legs,
                    target_cost,
                    native_ts,
                    sending_ts: sending_ts_opt(sending_ts_ms),
                    ..RfqDetails::default()
                })),
            }])
        }
        T_RFQ_DELETED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            let native_ts = cur.rfq_timestamp()?;
            let qty = cur.opt_scaled(100)?;
            let target_cost = cur.opt_scaled(10_000)?;
            advance_block_tail(&mut cur, block_start, block_len, 94)?;
            let rfq_id = cur.utf8_data()?;
            let market_ticker = cur.utf8_data()?;
            let event_ticker = cur.utf8_data()?;
            let rfq_batch = cur.utf8_data()?;
            let ticker = if market_ticker.is_empty() {
                event_ticker
            } else {
                market_ticker
            };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: rfq_id.to_owned(),
                action: RfqAction::Deleted,
                side: None,
                qty,
                price: None,
                details: Some(Box::new(RfqDetails {
                    batch_id: non_empty_str(rfq_batch),
                    target_cost,
                    native_ts,
                    sending_ts: sending_ts_opt(sending_ts_ms),
                    ..RfqDetails::default()
                })),
            }])
        }
        T_QUOTE_CREATED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            cur.skip_hash32()?;
            let native_ts = cur.rfq_timestamp()?;
            let yes_bid = q_scaled_i64(cur.i64()?, 10_000);
            let no_bid = q_scaled_i64(cur.i64()?, 10_000);
            let yes_qty = cur.opt_scaled(100)?;
            let no_qty = cur.opt_scaled(100)?;
            let target_cost = cur.opt_scaled(10_000)?;
            let subaccount = cur.opt_i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 160)?;
            let quote_id = cur.utf8_data()?;
            let rfq_id = cur.utf8_data()?;
            let market_ticker = cur.utf8_data()?;
            let event_ticker = cur.utf8_data()?;
            let ticker = if market_ticker.is_empty() {
                event_ticker
            } else {
                market_ticker
            };
            let id = if rfq_id.is_empty() { quote_id } else { rfq_id };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: id.to_owned(),
                action: RfqAction::QuoteCreated,
                side: None,
                qty: yes_qty.clone(),
                price: Some(yes_bid.clone()),
                details: Some(Box::new(RfqDetails {
                    quote_id: non_empty_str(quote_id),
                    target_cost,
                    yes_bid: Some(yes_bid),
                    yes_qty,
                    no_bid: Some(no_bid),
                    no_qty,
                    native_ts,
                    sending_ts: sending_ts_opt(sending_ts_ms),
                    subaccount,
                    ..RfqDetails::default()
                })),
            }])
        }
        T_QUOTE_ACCEPTED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            cur.skip_hash32()?;
            let side_code = cur.u8()?;
            let qty = cur.opt_scaled(100)?;
            let yes_bid = q_scaled_i64(cur.i64()?, 10_000);
            let no_bid = q_scaled_i64(cur.i64()?, 10_000);
            let yes_qty = cur.opt_scaled(100)?;
            let no_qty = cur.opt_scaled(100)?;
            let target_cost = cur.opt_scaled(10_000)?;
            let subaccount = cur.opt_i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 158)?;
            let quote_id = cur.utf8_data()?;
            let rfq_id = cur.utf8_data()?;
            let market_ticker = cur.utf8_data()?;
            let event_ticker = cur.utf8_data()?;
            let side = match side_code {
                0 | 255 => None,
                1 => Some(Side::Buy),
                2 => Some(Side::Sell),
                other => return Err(cur.err(format!("sbe quote_accepted unknown side {other}"))),
            };
            let ticker = if market_ticker.is_empty() {
                event_ticker
            } else {
                market_ticker
            };
            let id = if rfq_id.is_empty() { quote_id } else { rfq_id };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: id.to_owned(),
                action: RfqAction::QuoteAccepted,
                side,
                qty,
                price: Some(yes_bid.clone()),
                details: Some(Box::new(RfqDetails {
                    quote_id: non_empty_str(quote_id),
                    target_cost,
                    yes_bid: Some(yes_bid),
                    yes_qty,
                    no_bid: Some(no_bid),
                    no_qty,
                    sending_ts: sending_ts_opt(sending_ts_ms),
                    subaccount,
                    ..RfqDetails::default()
                })),
            }])
        }
        T_QUOTE_EXECUTED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            cur.skip_hash32()?;
            let native_ts = cur.rfq_timestamp()?;
            let subaccount = cur.opt_i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 117)?;
            let quote_id = cur.utf8_data()?;
            let rfq_id = cur.utf8_data()?;
            let order_id = cur.utf8_data()?;
            let client_order_id = cur.utf8_data()?;
            let market_ticker = cur.utf8_data()?;
            let rfq_batch = cur.utf8_data()?;
            let id = if rfq_id.is_empty() { quote_id } else { rfq_id };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(market_ticker),
                rfq_id: id.to_owned(),
                action: RfqAction::QuoteExecuted,
                side: None,
                qty: None,
                price: None,
                details: Some(Box::new(RfqDetails {
                    quote_id: non_empty_str(quote_id),
                    batch_id: non_empty_str(rfq_batch),
                    order_id: non_empty_str(order_id),
                    client_order_id: non_empty_str(client_order_id),
                    native_ts,
                    sending_ts: sending_ts_opt(sending_ts_ms),
                    subaccount,
                    ..RfqDetails::default()
                })),
            }])
        }
        T_RFQ_BATCH_CREATED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            let native_ts = cur.rfq_timestamp()?;
            let allowed_leg_misses = decode_optional_leg_misses(cur.u8()?);
            advance_block_tail(&mut cur, block_start, block_len, 77)?;
            let shared_legs = read_mve_selected_legs(&mut cur)?;
            let (rfq_bl, rfq_n) = cur.group_header()?;
            let mut events = Vec::with_capacity(rfq_n.max(1));
            for child_idx in 0..rfq_n {
                let gstart = cur.pos;
                let qty = cur.opt_scaled(100)?;
                let target_cost = cur.opt_scaled(10_000)?;
                advance_block_tail(&mut cur, gstart, rfq_bl, 18)?;
                let (idx_bl, idx_n) = cur.group_header()?;
                let mut child_legs = Vec::with_capacity(idx_n);
                for _ in 0..idx_n {
                    let istart = cur.pos;
                    let raw_idx = cur.i64()?;
                    advance_block_tail(&mut cur, istart, idx_bl, 8)?;
                    let leg_pos = usize::try_from(raw_idx).map_err(|_| {
                        cur.err(format!("sbe rfq_batch_created negative leg index {raw_idx}"))
                    })?;
                    let leg = shared_legs.get(leg_pos).ok_or_else(|| {
                        cur.err(format!(
                            "sbe rfq_batch_created leg index {leg_pos} >= shared_legs {}",
                            shared_legs.len()
                        ))
                    })?;
                    child_legs.push(leg.clone());
                }
                let id = cur.utf8_data()?;
                let mk = cur.utf8_data()?;
                let ev = cur.utf8_data()?;
                let coll = cur.utf8_data()?;
                let ticker = if mk.is_empty() { ev } else { mk };
                let child_u32 = u32::try_from(child_idx).map_err(|_| {
                    cur.err("sbe rfq_batch_created child index overflow")
                })?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(ticker),
                    rfq_id: id.to_owned(),
                    action: RfqAction::Created,
                    side: None,
                    qty,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_child_index: Some(child_u32),
                        collection_id: non_empty_str(coll),
                        allowed_leg_misses,
                        legs: child_legs,
                        target_cost,
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_id = cur.utf8_data()?;
            let batch_opt = non_empty_str(batch_id);
            if events.is_empty() {
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: batch_id.to_owned(),
                    action: RfqAction::Created,
                    side: None,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_id: batch_opt,
                        allowed_leg_misses,
                        legs: shared_legs,
                        native_ts,
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        ..RfqDetails::default()
                    })),
                });
            } else if let Some(bid) = batch_opt {
                for ev in &mut events {
                    if let Event::RfqSignal {
                        details: Some(ref mut d),
                        ..
                    } = ev
                    {
                        d.batch_id = Some(bid.clone());
                    }
                }
            }
            Ok(events)
        }
        T_RFQ_BATCH_DELETED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            let native_ts = cur.rfq_timestamp()?;
            advance_block_tail(&mut cur, block_start, block_len, 76)?;
            let (g_bl, g_n) = cur.group_header()?;
            let mut events = Vec::with_capacity(g_n.max(1));
            for child_idx in 0..g_n {
                let gstart = cur.pos;
                advance_block_tail(&mut cur, gstart, g_bl, 0)?;
                let rfq_id = cur.utf8_data()?;
                let child_u32 = u32::try_from(child_idx).map_err(|_| {
                    cur.err("sbe rfq_batch_deleted child index overflow")
                })?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: rfq_id.to_owned(),
                    action: RfqAction::Deleted,
                    side: None,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_child_index: Some(child_u32),
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_id = cur.utf8_data()?;
            let batch_opt = non_empty_str(batch_id);
            if events.is_empty() {
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: batch_id.to_owned(),
                    action: RfqAction::Deleted,
                    side: None,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_id: batch_opt,
                        native_ts,
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        ..RfqDetails::default()
                    })),
                });
            } else if let Some(bid) = batch_opt {
                for ev in &mut events {
                    if let Event::RfqSignal {
                        details: Some(ref mut d),
                        ..
                    } = ev
                    {
                        d.batch_id = Some(bid.clone());
                    }
                }
            }
            Ok(events)
        }
        T_BATCH_QUOTE_CREATED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            let native_ts = cur.rfq_timestamp()?;
            let subaccount = cur.opt_i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 85)?;
            let (g_bl, g_n) = cur.group_header()?;
            let mut events = Vec::with_capacity(g_n.max(1));
            for child_idx in 0..g_n {
                let gstart = cur.pos;
                let yes_bid = q_scaled_i64(cur.i64()?, 10_000);
                let no_bid = q_scaled_i64(cur.i64()?, 10_000);
                let yes_qty = cur.opt_scaled(100)?;
                let no_qty = cur.opt_scaled(100)?;
                let target_cost = cur.opt_scaled(10_000)?;
                advance_block_tail(&mut cur, gstart, g_bl, 43)?;
                let qid = cur.utf8_data()?;
                let rid = cur.utf8_data()?;
                let mk = cur.utf8_data()?;
                let ev = cur.utf8_data()?;
                let ticker = if mk.is_empty() { ev } else { mk };
                let id = if rid.is_empty() { qid } else { rid };
                let child_u32 = u32::try_from(child_idx).map_err(|_| {
                    cur.err("sbe batch_quote_created child index overflow")
                })?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(ticker),
                    rfq_id: id.to_owned(),
                    action: RfqAction::QuoteCreated,
                    side: None,
                    qty: yes_qty.clone(),
                    price: Some(yes_bid.clone()),
                    details: Some(Box::new(RfqDetails {
                        quote_id: non_empty_str(qid),
                        batch_child_index: Some(child_u32),
                        target_cost,
                        yes_bid: Some(yes_bid),
                        yes_qty,
                        no_bid: Some(no_bid),
                        no_qty,
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_qid = cur.utf8_data()?;
            let rfq_batch = cur.utf8_data()?;
            let batch_opt = non_empty_str(rfq_batch).or_else(|| non_empty_str(batch_qid));
            if events.is_empty() {
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: batch_qid.to_owned(),
                    action: RfqAction::QuoteCreated,
                    side: None,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        quote_id: non_empty_str(batch_qid),
                        batch_id: batch_opt,
                        native_ts,
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            } else if let Some(bid) = batch_opt {
                for ev in &mut events {
                    if let Event::RfqSignal {
                        details: Some(ref mut d),
                        ..
                    } = ev
                    {
                        d.batch_id = Some(bid.clone());
                    }
                }
            }
            Ok(events)
        }
        T_RFQ_BATCH_BEST_QUOTES => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            let _ver = cur.u64()?;
            let native_ts = cur.rfq_timestamp()?;
            let _yes_c = cur.u8()?;
            let _no_c = cur.u8()?;
            let subaccount = cur.opt_i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 63)?;
            let (g_bl, g_n) = cur.group_header()?;
            let mut events = Vec::with_capacity(g_n.max(1));
            for child_idx in 0..g_n {
                let gstart = cur.pos;
                let yes_bid = cur.opt_scaled(10_000)?;
                let no_bid = cur.opt_scaled(10_000)?;
                let qty = cur.opt_scaled(100)?;
                let yes_qty = cur.opt_scaled(100)?;
                let no_qty = cur.opt_scaled(100)?;
                let target_cost = cur.opt_scaled(10_000)?;
                advance_block_tail(&mut cur, gstart, g_bl, 54)?;
                let rid = cur.utf8_data()?;
                let mk = cur.utf8_data()?;
                let ev = cur.utf8_data()?;
                let ticker = if mk.is_empty() { ev } else { mk };
                let child_u32 = u32::try_from(child_idx).map_err(|_| {
                    cur.err("sbe rfq_batch_best_quotes child index overflow")
                })?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(ticker),
                    rfq_id: rid.to_owned(),
                    action: RfqAction::QuoteCreated,
                    side: None,
                    qty,
                    price: yes_bid.clone(),
                    details: Some(Box::new(RfqDetails {
                        batch_child_index: Some(child_u32),
                        target_cost,
                        yes_bid,
                        yes_qty,
                        no_bid,
                        no_qty,
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_id = cur.utf8_data()?;
            let _client_batch = cur.utf8_data()?;
            let batch_opt = non_empty_str(batch_id);
            if events.is_empty() {
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: batch_id.to_owned(),
                    action: RfqAction::QuoteCreated,
                    side: None,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_id: batch_opt,
                        native_ts,
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            } else if let Some(bid) = batch_opt {
                for ev in &mut events {
                    if let Event::RfqSignal {
                        details: Some(ref mut d),
                        ..
                    } = ev
                    {
                        d.batch_id = Some(bid.clone());
                    }
                }
            }
            Ok(events)
        }
        T_BATCH_QUOTE_ACCEPTED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            cur.skip_hash32()?;
            let side_code = cur.u8()?;
            let native_ts = cur.rfq_timestamp()?;
            let subaccount = cur.opt_i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 118)?;
            let side = match side_code {
                1 => Some(Side::Buy),
                2 => Some(Side::Sell),
                other => return Err(cur.err(format!("sbe batch_quote_accepted side {other}"))),
            };
            let (g_bl, g_n) = cur.group_header()?;
            let mut events = Vec::with_capacity(g_n.max(1));
            for child_idx in 0..g_n {
                let gstart = cur.pos;
                let qty = cur.opt_scaled(100)?;
                let yes_bid = q_scaled_i64(cur.i64()?, 10_000);
                let no_bid = q_scaled_i64(cur.i64()?, 10_000);
                let yes_qty = cur.opt_scaled(100)?;
                let no_qty = cur.opt_scaled(100)?;
                let target_cost = cur.opt_scaled(10_000)?;
                advance_block_tail(&mut cur, gstart, g_bl, 52)?;
                let qid = cur.utf8_data()?;
                let rid = cur.utf8_data()?;
                let mk = cur.utf8_data()?;
                let ev = cur.utf8_data()?;
                let ticker = if mk.is_empty() { ev } else { mk };
                let id = if rid.is_empty() { qid } else { rid };
                let child_u32 = u32::try_from(child_idx).map_err(|_| {
                    cur.err("sbe batch_quote_accepted child index overflow")
                })?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(ticker),
                    rfq_id: id.to_owned(),
                    action: RfqAction::QuoteAccepted,
                    side,
                    qty,
                    price: Some(yes_bid.clone()),
                    details: Some(Box::new(RfqDetails {
                        quote_id: non_empty_str(qid),
                        batch_child_index: Some(child_u32),
                        target_cost,
                        yes_bid: Some(yes_bid),
                        yes_qty,
                        no_bid: Some(no_bid),
                        no_qty,
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_qid = cur.utf8_data()?;
            let rfq_batch = cur.utf8_data()?;
            let batch_opt = non_empty_str(rfq_batch).or_else(|| non_empty_str(batch_qid));
            if events.is_empty() {
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: batch_qid.to_owned(),
                    action: RfqAction::QuoteAccepted,
                    side,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        quote_id: non_empty_str(batch_qid),
                        batch_id: batch_opt,
                        native_ts,
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            } else if let Some(bid) = batch_opt {
                for ev in &mut events {
                    if let Event::RfqSignal {
                        details: Some(ref mut d),
                        ..
                    } = ev
                    {
                        d.batch_id = Some(bid.clone());
                    }
                }
            }
            Ok(events)
        }
        T_RFQ_BATCH_EXECUTED | T_BATCH_QUOTE_EXECUTED => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            cur.skip_hash32()?;
            let native_ts = cur.rfq_timestamp()?;
            let subaccount = cur.opt_i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 85)?;
            let (ex_bl, ex_n) = cur.group_header()?;
            let mut events = Vec::with_capacity(ex_n.max(1));
            for child_idx in 0..ex_n {
                let gstart = cur.pos;
                advance_block_tail(&mut cur, gstart, ex_bl, 0)?;
                let rid = cur.utf8_data()?;
                let child_u32 = u32::try_from(child_idx).map_err(|_| {
                    cur.err("sbe rfq_batch_executed child index overflow")
                })?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: rid.to_owned(),
                    action: RfqAction::QuoteExecuted,
                    side: None,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_child_index: Some(child_u32),
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            }
            let (fl_bl, fl_n) = cur.group_header()?;
            for _ in 0..fl_n {
                let gstart = cur.pos;
                advance_block_tail(&mut cur, gstart, fl_bl, 0)?;
                let _failed = cur.utf8_data()?;
            }
            let primary_id = cur.utf8_data()?;
            let secondary = cur.utf8_data()?;
            let _reason = cur.utf8_data()?;
            let batch_opt = non_empty_str(primary_id).or_else(|| non_empty_str(secondary));
            if events.is_empty() {
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: primary_id.to_owned(),
                    action: RfqAction::QuoteExecuted,
                    side: None,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_id: batch_opt,
                        native_ts,
                        sending_ts: sending_ts_opt(sending_ts_ms),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            } else if let Some(bid) = batch_opt {
                for ev in &mut events {
                    if let Event::RfqSignal {
                        details: Some(ref mut d),
                        ..
                    } = ev
                    {
                        d.batch_id = Some(bid.clone());
                    }
                }
            }
            Ok(events)
        }
        T_CFBENCHMARKS_VALUE => {
            let (_sid, _seq, _) = read_delivery_header(&mut cur)?;
            let received_at_ms = cur.i64()?;
            let value = cur.index_number8()?;
            let avg_val = cur.index_number8()?;
            let avg_win_size = cur.u32()?;
            let _avg_win_start = cur.i64()?;
            let avg_win_end = cur.i64()?;
            advance_block_tail(&mut cur, block_start, block_len, 78)?;
            // The quarter-hour final-minute average, present only in the minute before a
            // quarter-hour close: (close - 60 s, close].
            let (g_bl, g_n) = cur.group_header()?;
            let mut quarter = Vec::new();
            for _ in 0..g_n {
                let gstart = cur.pos;
                let average = cur.index_number8()?;
                let _size = cur.u32()?;
                let _start = cur.i64()?;
                let end = cur.i64()?;
                advance_block_tail(&mut cur, gstart, g_bl, 29)?;
                quarter.push((average, end));
            }
            let index = cur.utf8_data()?;
            let _raw_data = cur.utf8_data()?;
            // The value's own instant is the end of its trailing window (the schema's valueUsd).
            let valid_at = if avg_win_end > 0 {
                Some(unix_millis_instant("cfbenchmarks", avg_win_end))
            } else if received_at_ms > 0 {
                Some(unix_millis_instant("cfbenchmarks", received_at_ms))
            } else {
                None
            };
            let mut events = vec![crate::relay::spot(CFB_VALUE, index, value, valid_at.clone())];
            // Kalshi's trailing average of the ticks it received in [T - 60 s, T); with none, it
            // falls back to the tick itself, which is no average, so none is stated.
            if avg_win_size > 0 && avg_win_end > 0 {
                events.push(crate::relay::average(
                    ORIGIN,
                    CFB_VALUE,
                    index,
                    crate::relay::TRAILING_60_CLOSED_OPEN,
                    avg_val,
                    valid_at,
                ));
            }
            for (average, end) in quarter {
                events.push(crate::relay::average(
                    ORIGIN,
                    CFB_VALUE,
                    index,
                    crate::relay::QUARTER_HOUR_60_OPEN_CLOSED,
                    average,
                    Some(unix_millis_instant("cfbenchmarks", end)),
                ));
            }
            Ok(events)
        }
        T_CFBENCHMARKS_VALUE_5HZ => {
            let (_sid, _seq, _) = read_delivery_header(&mut cur)?;
            let source_ts_ms = cur.i64()?;
            let received_at_ms = cur.i64()?;
            let value = cur.index_number8()?;
            advance_block_tail(&mut cur, block_start, block_len, 57)?;
            let index = cur.utf8_data()?;
            let _raw_data = cur.utf8_data()?;
            let valid_at = if source_ts_ms > 0 {
                Some(unix_millis_instant("cfbenchmarks", source_ts_ms))
            } else if received_at_ms > 0 {
                Some(unix_millis_instant("cfbenchmarks", received_at_ms))
            } else {
                None
            };
            Ok(vec![crate::relay::spot(CFB_VALUE_5HZ, index, value, valid_at)])
        }
        T_PYTH_VALUE => {
            let (_sid, _seq, _) = read_delivery_header(&mut cur)?;
            let source_ts_ms = cur.i64()?;
            let received_at_ms = cur.i64()?;
            let value = cur.index_number8()?;
            advance_block_tail(&mut cur, block_start, block_len, 57)?;
            let underlying = cur.utf8_data()?;
            let valid_at = if source_ts_ms > 0 {
                Some(unix_millis_instant("pyth", source_ts_ms))
            } else if received_at_ms > 0 {
                Some(unix_millis_instant("pyth", received_at_ms))
            } else {
                None
            };
            Ok(vec![crate::relay::spot(PYTH_VALUE, underlying, value, valid_at)])
        }
        other => {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                format!("unhandled Kalshi SBE templateId {other}"),
            ))
        }
    }?;
    cur.expect_eof()?;
    Ok(events)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::num::parse_q_str;

    fn q(s: &str) -> Q {
        parse_q_str("test", "test", "q", s).expect("q")
    }

    fn push_header(out: &mut Vec<u8>, block_len: u16, template_id: u16) {
        out.extend_from_slice(&block_len.to_le_bytes());
        out.extend_from_slice(&template_id.to_le_bytes());
        out.extend_from_slice(&SBE_SCHEMA_ID.to_le_bytes());
        out.extend_from_slice(&SBE_VERSION.to_le_bytes());
    }

    fn push_delivery(out: &mut Vec<u8>, sid: u64, seq: u64, ts_ms: i64, req_id: u64) {
        out.extend_from_slice(&sid.to_le_bytes());
        out.extend_from_slice(&seq.to_le_bytes());
        out.extend_from_slice(&ts_ms.to_le_bytes());
        out.extend_from_slice(&req_id.to_le_bytes());
    }

    fn push_utf8(out: &mut Vec<u8>, s: &str) {
        let len = u32::try_from(s.len()).expect("len");
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(s.as_bytes());
    }

    fn push_optional(out: &mut Vec<u8>, value: Option<i64>) {
        match value {
            Some(value) => {
                out.push(1);
                out.extend_from_slice(&value.to_le_bytes());
            }
            None => out.extend_from_slice(&[0; 9]), // Absent-field tag plus its unused wire slot.
        }
    }

    #[test]
    fn private_sbe_records_preserve_subaccounts_across_cash_orders_and_positions() {
        for subaccount in [None, Some(0), Some(7), Some(-1)] {
            let mut fill = Vec::new();
            push_header(&mut fill, 121, T_FILL);
            push_delivery(&mut fill, 1, 1, 1_796_957_000_000, 0);
            fill.extend_from_slice(&0i32.to_le_bytes());
            for value in [1_796_957_000_000i64, 4000, 200, 0, 200] {
                fill.extend_from_slice(&value.to_le_bytes());
            }
            fill.extend_from_slice(&[1, 1, 1, 1]);
            push_optional(&mut fill, subaccount);
            fill.extend_from_slice(&[0x11; 16]);
            fill.extend_from_slice(&[0x22; 16]);
            push_utf8(&mut fill, "KXCONTROL");
            push_utf8(&mut fill, "control-order");

            let mut order = Vec::new();
            push_header(&mut order, 173, T_USER_ORDER);
            push_delivery(&mut order, 1, 2, 1_796_957_000_000, 0);
            order.extend_from_slice(&[0x22; 16]);
            order.extend_from_slice(&[0x33; 16]);
            order.extend_from_slice(&0i32.to_le_bytes());
            order.extend_from_slice(&[1, 1, 1]);
            order.extend_from_slice(&4000i64.to_le_bytes());
            for value in [0u64, 200, 200] {
                order.extend_from_slice(&value.to_le_bytes());
            }
            for _ in 0..4 {
                order.extend_from_slice(&0i64.to_le_bytes());
            }
            order.extend_from_slice(&[0, 0]);
            for _ in 0..3 {
                push_optional(&mut order, None);
            }
            push_optional(&mut order, subaccount);
            push_utf8(&mut order, "KXCONTROL");
            push_utf8(&mut order, "control-order");
            push_utf8(&mut order, "");

            let mut position = Vec::new();
            push_header(&mut position, 105, T_MARKET_POSITION);
            push_delivery(&mut position, 1, 3, 1_796_957_000_000, 0);
            position.extend_from_slice(&[0x33; 16]);
            for value in [200i64, 800_000, 0, 0, 0, 200] {
                position.extend_from_slice(&value.to_le_bytes());
            }
            push_optional(&mut position, subaccount);
            push_utf8(&mut position, "KXCONTROL");

            for frame in [&fill, &order, &position] {
                let result = decode_sbe("ws/v2", "account", 1, frame);
                if subaccount == Some(-1) {
                    assert!(result.is_err());
                    continue;
                }
                let expected = if subaccount == Some(7) {
                    "account:sub:7"
                } else {
                    "account"
                };
                let events = result.expect("valid private frame");
                assert!(!events.is_empty());
                for event in events {
                    if let Event::CashPosting { account, .. }
                    | Event::Fill { account, .. }
                    | Event::OrderState { account, .. }
                    | Event::PositionAttested { account, .. }
                    | Event::AccountEvidence { account, .. } = event
                    {
                        assert_eq!(account, expected);
                    } else {
                        panic!("unexpected private event");
                    }
                }
            }
        }
    }

    #[test]
    fn decodes_sbe_trade_orderbook_delta_and_cfbenchmarks_5hz_exactly() {
        // Template 4: Trade (blockLength = 68) with distinct native eventTsMs vs sendingTsMs
        let mut trade = Vec::new();
        push_header(&mut trade, 68, T_TRADE);
        push_delivery(&mut trade, 2, 77, 1_796_957_000_050, 0);
        trade.extend_from_slice(&250i64.to_le_bytes()); // 2.50 contracts
        trade.extend_from_slice(&1_796_957_000_000i64.to_le_bytes());
        trade.extend_from_slice(&4_325u16.to_le_bytes()); // $0.4325
        trade.push(1); // YES
        trade.push(0); // not block
        trade.extend_from_slice(&[0x12u8; 16]);
        push_utf8(&mut trade, "KXBTC-26DEC-T100K");
        assert_eq!(is_rolling_sbe_frame(&trade), Some(true));
        let evs = decode_sbe("ws/v2", "k", 9, &trade).expect("trade");
        assert!(matches!(
            evs.as_slice(),
            [Event::TradePrint {
                side: Some(Side::Buy),
                price,
                qty,
                event_ts: Some(ev_ts),
                sending_ts: Some(sd_ts),
                ..
            }] if *price == q("0.4325")
                && *qty == q("2.5")
                && *ev_ts == crate::num::unix_millis_instant("kalshi", 1_796_957_000_000)
                && *sd_ts == crate::num::unix_millis_instant("kalshi", 1_796_957_000_050)
        ));

        // Template 2: OrderbookDelta (default NO-price mode inverts $0.38 -> $0.62;
        // `use_yes_price=true` keeps $0.38 directly in YES-price space).
        let mut delta = Vec::new();
        push_header(&mut delta, 75, T_ORDERBOOK_DELTA);
        push_delivery(&mut delta, 1, 99, 1_796_957_000_000, 0);
        delta.extend_from_slice(&1u64.to_le_bytes()); // clock
        delta.extend_from_slice(&[0u8; 16]); // market_id
        delta.extend_from_slice(&3_800u16.to_le_bytes()); // NO price $0.38 -> YES ask $0.62
        delta.extend_from_slice(&1_500i64.to_le_bytes());
        delta.push(2); // NO side
        delta.extend_from_slice(&1_796_957_000_000i64.to_le_bytes());
        push_utf8(&mut delta, "KXBTC-26DEC-T100K");
        let yes_mode_evs =
            decode_sbe_with_price_mode("ws/v2", "k", 9, &delta, true).expect("yes-mode delta");
        assert!(matches!(
            yes_mode_evs.as_slice(),
            [Event::BookUpdates { updates, .. }]
                if updates.len() == 1
                && updates[0].side == Side::Sell
                && updates[0].price == q("0.38")
        ));
        delta.clear();
        push_header(&mut delta, 75, T_ORDERBOOK_DELTA);
        push_delivery(&mut delta, 1, 99, 1_796_957_000_000, 0);
        delta.extend_from_slice(&1u64.to_le_bytes()); // clock
        delta.extend_from_slice(&[0u8; 16]); // market_id
        delta.extend_from_slice(&3_800u16.to_le_bytes()); // NO price $0.38 -> YES ask $0.62
        delta.extend_from_slice(&(-150i64).to_le_bytes()); // -1.50 contracts
        delta.push(2); // NO
        delta.extend_from_slice(&1_796_957_000_000i64.to_le_bytes());
        push_utf8(&mut delta, "KXBTC-26DEC-T100K");
        assert_eq!(is_rolling_sbe_frame(&delta), Some(true));
        let devs = decode_sbe("ws/v2", "k", 9, &delta).expect("delta");
        assert!(matches!(
            devs.as_slice(),
            [Event::BookUpdates { updates, sequence: Some(99), .. }]
                if updates.len() == 1
                    && updates[0].side == Side::Sell
                    && updates[0].price == q("0.62")
                    && updates[0].qty == q("-1.5")
        ));

        // Template 33: CfBenchmarksValue5Hz (blockLength = 57)
        let mut cfb = Vec::new();
        push_header(&mut cfb, 57, T_CFBENCHMARKS_VALUE_5HZ);
        push_delivery(&mut cfb, 2, 1, 1_796_957_000_000, 0);
        cfb.extend_from_slice(&1_796_956_999_800i64.to_le_bytes()); // sourceTsMs
        cfb.extend_from_slice(&1_796_956_999_900i64.to_le_bytes()); // receivedAtMs
        cfb.push(0); // Decimal8
        cfb.extend_from_slice(&262_530_000i64.to_le_bytes()); // 2.62530000
        push_utf8(&mut cfb, "NEARUSD_RTI");
        push_utf8(&mut cfb, "{}");
        assert_eq!(is_rolling_sbe_frame(&cfb), Some(false));
        let cevs = decode_sbe("ws/v2", "k", 9, &cfb).expect("cfb5hz");
        assert!(matches!(
            cevs.as_slice(),
            [Event::StreamTick { stream_label, value, .. }]
                if stream_label == "NEARUSD_RTI" && *value == q("2.6253")
        ));

        // Wrong schema version fails explicitly (zero catch-all)
        let mut bad = cfb.clone();
        bad[4] = 99;
        assert!(decode_sbe("ws/v2", "k", 9, &bad).is_err());

        // Trailing garbage bytes fail explicitly (`expect_eof` recovered from 6750c65~1)
        let mut trailing = cfb.clone();
        trailing.push(0x00);
        assert!(decode_sbe("ws/v2", "k", 9, &trailing).is_err());
    }

    #[test]
    fn sbe_schema_table_matches_archived_kalshi_xml_bijectively() {
        let xml_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join("rows/evidence/sources/bc790e3162b8c29ab730aa688764f49991d0e0bdefc707d7adaf42b2e81e4a16.xml");
        let xml = std::fs::read_to_string(&xml_path).expect("read archived Kalshi SBE XML schema");
        let mut xml_entries: Vec<(u16, usize)> = Vec::new();
        for line in xml.lines() {
            let trimmed = line.trim();
            let mut toks = trimmed.split_whitespace();
            if toks.next() != Some("<sbe:message") {
                continue;
            }
            let mut tid: Option<u16> = None;
            let mut bl: Option<usize> = None;
            for tok in toks {
                if let Some((k, rest)) = tok.split_once('=') {
                    if let Some(val) = rest.split('"').nth(1) {
                        if k == "id" {
                            tid = Some(val.parse().expect("xml message id"));
                        } else if k == "blockLength" {
                            bl = Some(val.parse().expect("xml blockLength"));
                        }
                    }
                }
            }
            xml_entries.push((
                tid.expect("sbe:message id"),
                bl.expect("sbe:message blockLength"),
            ));
        }
        assert_eq!(
            xml_entries, KALSHI_SBE_SCHEMA_TABLE,
            "KALSHI_SBE_SCHEMA_TABLE must match archived kalshi-predictions-sbe-v1.xml 100% bijectively"
        );
    }

    #[test]
    fn sbe_rfq_and_quote_preserve_combo_legs_misses_budget_and_both_sides() {
        let mut rfq = Vec::new();
        push_header(&mut rfq, 95, T_RFQ_CREATED);
        push_delivery(&mut rfq, 5, 11, 1_797_057_000_123, 0);
        rfq.extend_from_slice(&[0xAAu8; 32]); // creatorId
        rfq.extend_from_slice(&1_797_057_000i64.to_le_bytes()); // createdTs.seconds
        rfq.extend_from_slice(&500_000_000u32.to_le_bytes()); // createdTs.nanoseconds
        // contractsFp = absent (0, 0)
        rfq.push(0);
        rfq.extend_from_slice(&0i64.to_le_bytes());
        // targetCostDollars = $25.5000 (spend budget, NOT unit price!)
        rfq.push(1);
        rfq.extend_from_slice(&255_000i64.to_le_bytes());
        // allowedLegMisses = 0 (standard combo, strictly distinct from 255 = absent)
        rfq.push(0);
        // mveSelectedLegs: 2 legs, blockLength=10
        rfq.extend_from_slice(&10u16.to_le_bytes());
        rfq.extend_from_slice(&2u32.to_le_bytes());
        // Leg 0: YES, no stated settlement
        rfq.push(1);
        rfq.push(0);
        rfq.extend_from_slice(&0i64.to_le_bytes());
        push_utf8(&mut rfq, "EV-BTC");
        push_utf8(&mut rfq, "MK-BTC-YES");
        // Leg 1: NO, stated YES settlement = $0.0000
        rfq.push(2);
        rfq.push(1);
        rfq.extend_from_slice(&0i64.to_le_bytes());
        push_utf8(&mut rfq, "EV-ETH");
        push_utf8(&mut rfq, "MK-ETH-NO");
        push_utf8(&mut rfq, "rfq-combo-1");
        push_utf8(&mut rfq, "KXMVECROSS-1");
        push_utf8(&mut rfq, "KXMVECROSS-EV");
        push_utf8(&mut rfq, "KXMVECROSSCATEGORY-R");
        push_utf8(&mut rfq, "batch-9");

        let evs = decode_sbe("ws/v2", "k", 9, &rfq).expect("decode RfqCreated");
        assert_eq!(evs.len(), 1);
        let Event::RfqSignal {
            rfq_id,
            action,
            price,
            details: Some(d),
            ..
        } = &evs[0]
        else {
            panic!("unexpected RfqCreated event");
        };
        assert_eq!(rfq_id, "rfq-combo-1");
        assert_eq!(*action, RfqAction::Created);
        assert!(
            price.is_none(),
            "targetCostDollars spend budget MUST NEVER populate unit price"
        );
        assert_eq!(d.allowed_leg_misses, Some(0));
        assert_eq!(d.collection_id.as_deref(), Some("KXMVECROSSCATEGORY-R"));
        assert_eq!(d.batch_id.as_deref(), Some("batch-9"));
        assert!(d.native_ts.is_some() && d.sending_ts.is_some());
        assert_eq!(d.legs.len(), 2);
        assert_eq!(d.legs[0].event_id.as_deref(), Some("EV-BTC"));
        assert_eq!(d.legs[0].market_id, "MK-BTC-YES");
        assert!(d.legs[0].side == Some(Side::Buy));
        assert!(d.legs[0].yes_settlement_value.is_none());
        assert!(d.legs[1].side == Some(Side::Sell));
        assert!(d.legs[1].yes_settlement_value == Some(Q::zero()));
        assert!(d.target_cost == Some(q("25.5")));

        // Template 21: RfqBatchCreated with allowedLegMisses = 255 (absent != 0) + child legIndices
        let mut batch = Vec::new();
        push_header(&mut batch, 77, T_RFQ_BATCH_CREATED);
        push_delivery(&mut batch, 5, 12, 1_797_057_001_000, 0);
        batch.extend_from_slice(&[0xBBu8; 32]);
        batch.extend_from_slice(&1_797_057_001i64.to_le_bytes());
        batch.extend_from_slice(&0u32.to_le_bytes());
        batch.push(255); // nullValue => None!
        // shared legs: 2 legs
        batch.extend_from_slice(&10u16.to_le_bytes());
        batch.extend_from_slice(&2u32.to_le_bytes());
        batch.push(1);
        batch.push(0);
        batch.extend_from_slice(&0i64.to_le_bytes());
        push_utf8(&mut batch, "E0");
        push_utf8(&mut batch, "M0");
        batch.push(2);
        batch.push(1);
        batch.extend_from_slice(&10_000i64.to_le_bytes()); // $1.0000
        push_utf8(&mut batch, "E1");
        push_utf8(&mut batch, "M1");
        // rfqs group: 1 child referencing leg index 1 only
        batch.extend_from_slice(&18u16.to_le_bytes());
        batch.extend_from_slice(&1u32.to_le_bytes());
        batch.push(1);
        batch.extend_from_slice(&500i64.to_le_bytes()); // 5.00 contracts
        batch.push(0);
        batch.extend_from_slice(&0i64.to_le_bytes()); // no targetCostDollars
        batch.extend_from_slice(&8u16.to_le_bytes());
        batch.extend_from_slice(&1u32.to_le_bytes());
        batch.extend_from_slice(&1i64.to_le_bytes()); // leg index 1
        push_utf8(&mut batch, "child-rfq-0");
        push_utf8(&mut batch, "MK-CHILD");
        push_utf8(&mut batch, "EV-CHILD");
        push_utf8(&mut batch, "COLL-1MISS");
        push_utf8(&mut batch, "batch-root-42");

        let bevs = decode_sbe("ws/v2", "k", 9, &batch).expect("decode RfqBatchCreated");
        assert_eq!(bevs.len(), 1);
        let Event::RfqSignal {
            rfq_id,
            qty,
            price,
            details: Some(d),
            ..
        } = &bevs[0]
        else {
            panic!("unexpected RfqBatchCreated event");
        };
        assert_eq!(rfq_id, "child-rfq-0");
        assert!(*qty == Some(q("5")));
        assert!(price.is_none());
        assert_eq!(d.allowed_leg_misses, None);
        assert_eq!(d.batch_id.as_deref(), Some("batch-root-42"));
        assert_eq!(d.batch_child_index, Some(0));
        assert_eq!(d.legs.len(), 1);
        assert_eq!(d.legs[0].market_id, "M1");
        assert!(d.legs[0].side == Some(Side::Sell));
        assert!(d.legs[0].yes_settlement_value == Some(Q::one()));

        // Template 18: QuoteCreated preserves distinct quote_id + rfq_id + yes_bid + no_bid + both qtys
        let mut qm = Vec::new();
        push_header(&mut qm, 160, T_QUOTE_CREATED);
        push_delivery(&mut qm, 5, 13, 1_797_057_002_000, 0);
        qm.extend_from_slice(&[0xCCu8; 32]);
        qm.extend_from_slice(&[0xDDu8; 32]);
        qm.extend_from_slice(&1_797_057_002i64.to_le_bytes());
        qm.extend_from_slice(&250_000_000u32.to_le_bytes());
        qm.extend_from_slice(&3_400i64.to_le_bytes()); // yesBid = $0.3400
        qm.extend_from_slice(&6_500i64.to_le_bytes()); // noBid = $0.6500
        qm.push(1);
        qm.extend_from_slice(&1_000i64.to_le_bytes()); // yesQty = 10.00
        qm.push(1);
        qm.extend_from_slice(&1_200i64.to_le_bytes()); // noQty = 12.00
        qm.push(1);
        qm.extend_from_slice(&100_000i64.to_le_bytes()); // targetCost = $10.0000
        qm.push(1);
        qm.extend_from_slice(&3i64.to_le_bytes()); // subaccount = 3
        push_utf8(&mut qm, "quote-777");
        push_utf8(&mut qm, "rfq-combo-1");
        push_utf8(&mut qm, "KXMVECROSS-1");
        push_utf8(&mut qm, "KXMVECROSS-EV");

        let qevs = decode_sbe("ws/v2", "k", 9, &qm).expect("decode QuoteCreated");
        let Event::RfqSignal {
            rfq_id,
            action,
            price,
            qty,
            details: Some(d),
            ..
        } = &qevs[0]
        else {
            panic!("unexpected QuoteCreated event");
        };
        assert_eq!(rfq_id, "rfq-combo-1");
        assert_eq!(*action, RfqAction::QuoteCreated);
        assert!(*price == Some(q("0.34")));
        assert!(*qty == Some(q("10")));
        assert_eq!(d.quote_id.as_deref(), Some("quote-777"));
        assert!(d.yes_bid == Some(q("0.34")));
        assert!(d.no_bid == Some(q("0.65")));
        assert!(d.yes_qty == Some(q("10")));
        assert!(d.no_qty == Some(q("12")));
        assert!(d.target_cost == Some(q("10")));
        assert_eq!(d.subaccount, Some(3));
    }
}
