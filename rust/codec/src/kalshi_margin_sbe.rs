//! Native zero-`f64` Kalshi Margin SBE v1 (`kalshi.margin.sbe.v1`, `schemaId = 2`, `version = 1`)
//! binary WebSocket decoder.
//!
//! Realizes every message template in Kalshi's archived `kalshi-margin-sbe-v1.xml` schema
//! (`rows/evidence/sources/938985b8bee22c3a11a67f95eda90184ef5664fc95292ab75320fa2aa1bb6d6c.xml`):
//! - `1`: `MarginOrderbookSnapshot` (`blockLength = 32`) -> `Event::BookSnapshot (Full)`
//! - `2`: `MarginOrderbookDelta` (`blockLength = 58`) -> `Event::BookUpdates (AddDelta)`
//! - `3`: `MarginOwnerOrderbookDelta` (`blockLength = 69`) -> `Event::BookUpdates (AddDelta)`
//! - `4`: `MarginTrade` (`blockLength = 74`) -> `Event::TradePrint`
//! - `5`: `MarginTicker` (`blockLength = 144`) -> `Event::BookSnapshot (Top)` + `Event::StreamTick`
//!   (marks & exact-rational funding rate from raw IEEE-754 binary64 bits, zero `f64` ops)
//! - `6`: `MarginFill` (`blockLength = 117`) -> `Event::Fill` + `Event::CashPosting (fill_fee)`
//! - `7`: `MarginUserOrder` (`blockLength = 129`) -> `Event::OrderState`
//! - `9`: `MarginOrderGroupUpdates` (`blockLength = 50`) -> `Event::AccountLifecycle`

use exact::name::{Agreement, Party, Quantity, Scoped};
use exact::num::{Mag, PosMag, PosQ, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Side};
use view::{Event, LevelOp, LevelUpdate, LifecycleKind, OrderIntent};

use crate::num::{pure_unit, unix_millis_instant, usd_asset, usd_per_contract};
use crate::DecodeError;

const ORIGIN: &str = "kalshi-margin";

pub const MARGIN_SBE_SCHEMA_ID: u16 = 2;
pub const MARGIN_SBE_VERSION: u16 = 1;

const T_OB_SNAPSHOT: u16 = 1;
const T_OB_DELTA: u16 = 2;
const T_OWNER_OB_DELTA: u16 = 3;
const T_TRADE: u16 = 4;
const T_TICKER: u16 = 5;
const T_FILL: u16 = 6;
const T_USER_ORDER: u16 = 7;
const T_ORDER_GROUP_UPDATES: u16 = 9;

/// Exact `(template_id, min_block_length)` table matching archived `kalshi-margin-sbe-v1.xml`.
pub const MARGIN_SBE_TEMPLATE_BLOCK_LENGTHS: &[(u16, usize)] = &[
    (T_OB_SNAPSHOT, 32),
    (T_OB_DELTA, 58),
    (T_OWNER_OB_DELTA, 69),
    (T_TRADE, 74),
    (T_TICKER, 144),
    (T_FILL, 117),
    (T_USER_ORDER, 129),
    (T_ORDER_GROUP_UPDATES, 50),
];

fn listing(ticker: &str) -> Agreement {
    Agreement::of(Scoped::of(b"kalshi-margin market", ticker.as_bytes()))
}

fn margin_party() -> Party {
    Party::of(Scoped::of(b"venue", b"kalshi-margin"))
}

fn subaccount_label(account: &str, sub: Option<i64>) -> Result<String, String> {
    match sub {
        None | Some(0) => Ok(account.to_owned()),
        Some(n) if n > 0 => Ok(format!("{account}:sub:{n}")),
        Some(neg) => Err(format!("margin sbe negative subaccount {neg}")),
    }
}

fn q_scaled_i64(val: i64, denom: u64) -> Q {
    if val == 0 {
        return Q::zero();
    }
    let sign = if val < 0 { Sign::Neg } else { Sign::Pos };
    let abs = val.unsigned_abs();
    let numer = PosMag::from_u64(abs).expect("val != 0");
    let d = PosMag::from_u64(denom).expect("denom > 0");
    Q::Of {
        sign,
        size: PosQ::of(numer, d),
    }
}

fn q_scaled_u64(val: u64, denom: u64) -> Q {
    match PosMag::from_u64(val) {
        Some(numer) => Q::Of {
            sign: Sign::Pos,
            size: PosQ::of(numer, PosMag::from_u64(denom).expect("denom > 0")),
        },
        None => Q::zero(),
    }
}

/// Convert raw IEEE-754 binary64 bits directly into an exact rational [`Q`] with ZERO `f64`
/// arithmetic. Returns `None` for NaN / Infinity (per Kalshi's `marginFundingValue` schema, where
/// NaN encodes JSON `null`).
pub fn exact_q_from_ieee754_bits(bits: u64) -> Option<Q> {
    let sign_neg = (bits >> 63) != 0;
    let exp_bits = (bits >> 52) & 0x7ff;
    let frac = bits & ((1u64 << 52) - 1);
    if exp_bits == 0x7ff {
        return None;
    }
    if exp_bits == 0 && frac == 0 {
        return Some(Q::zero());
    }
    let (mut sig, mut exp2): (u64, i32) = if exp_bits == 0 {
        (frac, -1074)
    } else {
        let eb = i32::try_from(exp_bits).expect("11-bit exponent fits i32");
        ((1u64 << 52) | frac, eb - 1075)
    };
    let tz = sig.trailing_zeros();
    sig >>= tz;
    exp2 += i32::try_from(tz).expect("tz <= 52");

    let two = Mag::from_u64(2);
    let pow2 = |k: u32| -> Mag {
        let mut acc = Mag::from_u64(1);
        let mut base = two.clone();
        let mut n = k;
        while n > 0 {
            if (n & 1) != 0 {
                acc = acc.mul(&base);
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(&base);
            }
        }
        acc
    };

    let sign = if sign_neg { Sign::Neg } else { Sign::Pos };
    let sig_mag = Mag::from_u64(sig);
    let (num_mag, den_mag) = if exp2 >= 0 {
        let k = u32::try_from(exp2).expect("exp2 >= 0");
        (sig_mag.mul(&pow2(k)), Mag::from_u64(1))
    } else {
        let k = u32::try_from(-exp2).expect("-exp2 > 0");
        (sig_mag, pow2(k))
    };
    let numer = PosMag::from_mag(num_mag)?;
    let denom = PosMag::from_mag(den_mag)?;
    Some(Q::Of {
        sign,
        size: PosQ::of(numer, denom),
    })
}

fn format_uuid(raw: &[u8; 16]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(36);
    for (i, &b) in raw.iter().enumerate() {
        if matches!(i, 4 | 6 | 8 | 10) {
            out.push('-');
        }
        out.push(char::from(HEX[usize::from(b >> 4)]));
        out.push(char::from(HEX[usize::from(b & 0x0f)]));
    }
    out
}

/// Zero-allocation rolling-storage classifier for `kalshi.margin.sbe.v1` binary frames (`schemaId = 2`).
pub fn is_rolling_margin_sbe_frame(payload: &[u8]) -> Option<bool> {
    if payload.len() < 8 {
        return Some(false);
    }
    let tid = u16::from_le_bytes([payload[2], payload[3]]);
    let schema = u16::from_le_bytes([payload[4], payload[5]]);
    let version = u16::from_le_bytes([payload[6], payload[7]]);
    if schema != MARGIN_SBE_SCHEMA_ID || version != MARGIN_SBE_VERSION {
        return None;
    }
    match tid {
        T_OB_SNAPSHOT | T_OB_DELTA | T_OWNER_OB_DELTA | T_TRADE => Some(true),
        // MarginTicker carries settlement/reference/liquidation marks and funding-rate StreamTicks
        // (`is_permanent() == true`), so it MUST stay on the permanent ledger.
        T_TICKER | T_FILL | T_USER_ORDER | T_ORDER_GROUP_UPDATES => Some(false),
        _ => Some(false),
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
            .ok_or_else(|| self.err("margin sbe offset overflow"))?;
        let slice = self
            .buf
            .get(self.pos..end)
            .ok_or_else(|| self.err("truncated margin sbe frame"))?;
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

    fn opt_i64(&mut self) -> Result<Option<i64>, DecodeError> {
        let present = self.u8()?;
        let val = self.i64()?;
        match present {
            0 => Ok(None),
            1 => Ok(Some(val)),
            other => Err(self.err(format!("margin sbe invalid booleanValue {other}"))),
        }
    }

    fn utf8_data(&mut self) -> Result<&'a str, DecodeError> {
        let len = usize::try_from(self.u32()?)
            .map_err(|_| self.err("margin sbe utf8 length overflow"))?;
        let raw = self.take(len)?;
        std::str::from_utf8(raw)
            .map_err(|err| self.err(format!("margin sbe invalid utf8: {err}")))
    }

    fn group_header(&mut self) -> Result<(usize, usize), DecodeError> {
        let block_len = usize::from(self.u16()?);
        let count = usize::try_from(self.u32()?)
            .map_err(|_| self.err("margin sbe group count overflow"))?;
        Ok((block_len, count))
    }

    fn expect_eof(&self) -> Result<(), DecodeError> {
        if self.pos != self.buf.len() {
            return Err(self.err(format!(
                "margin sbe trailing bytes: consumed {} of {}",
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

fn advance_block_tail(
    cur: &mut SbeCursor<'_>,
    block_start: usize,
    block_len: usize,
    min_len: usize,
) -> Result<(), DecodeError> {
    if block_len < min_len {
        return Err(cur.err(format!(
            "margin sbe blockLength {block_len} < minimum {min_len}"
        )));
    }
    let target = block_start
        .checked_add(block_len)
        .ok_or_else(|| cur.err("margin sbe block end overflow"))?;
    if target < cur.pos {
        return Err(cur.err("margin sbe reader exceeded blockLength"));
    }
    if target > cur.pos {
        cur.skip(target - cur.pos)?;
    }
    Ok(())
}

fn decode_book_side(cur: &SbeCursor<'_>, code: u8) -> Result<Side, DecodeError> {
    match code {
        1 => Ok(Side::Buy),
        2 => Ok(Side::Sell),
        other => Err(cur.err(format!("margin sbe unknown bookSide {other}"))),
    }
}

/// Decode one `kalshi.margin.sbe.v1` binary frame into canonical [`view::Event`]s.
pub fn decode_sbe(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let mut cur = SbeCursor::new(payload, channel);
    let block_len = usize::from(cur.u16()?);
    let template_id = cur.u16()?;
    let schema_id = cur.u16()?;
    let version = cur.u16()?;
    if schema_id != MARGIN_SBE_SCHEMA_ID || version != MARGIN_SBE_VERSION {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("unsupported Kalshi Margin SBE schemaId={schema_id} version={version}"),
        ));
    }
    let block_start = cur.pos;

    let events = match template_id {
        T_OB_SNAPSHOT => {
            let (_sid, seq_opt, _) = read_delivery_header(&mut cur)?;
            advance_block_tail(&mut cur, block_start, block_len, 32)?;

            let (bid_bl, bid_n) = cur.group_header()?;
            if bid_n > 0 && bid_bl < 16 {
                return Err(cur.err(format!("margin sbe bidLevels blockLength {bid_bl} < 16")));
            }
            let mut bids = Vec::with_capacity(bid_n);
            for _ in 0..bid_n {
                let gs = cur.pos;
                let px = q_scaled_i64(cur.i64()?, 10_000);
                let qty = q_scaled_i64(cur.i64()?, 100);
                advance_block_tail(&mut cur, gs, bid_bl, 16)?;
                if qty.is_positive() {
                    bids.push(BookLevel { price: px, qty });
                }
            }
            let (ask_bl, ask_n) = cur.group_header()?;
            if ask_n > 0 && ask_bl < 16 {
                return Err(cur.err(format!("margin sbe askLevels blockLength {ask_bl} < 16")));
            }
            let mut asks = Vec::with_capacity(ask_n);
            for _ in 0..ask_n {
                let gs = cur.pos;
                let px = q_scaled_i64(cur.i64()?, 10_000);
                let qty = q_scaled_i64(cur.i64()?, 100);
                advance_block_tail(&mut cur, gs, ask_bl, 16)?;
                if qty.is_positive() {
                    asks.push(BookLevel { price: px, qty });
                }
            }
            let ticker = cur.utf8_data()?;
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
        T_OB_DELTA | T_OWNER_OB_DELTA => {
            let min_bl = if template_id == T_OWNER_OB_DELTA {
                69
            } else {
                58
            };
            let (_sid, seq_opt, _) = read_delivery_header(&mut cur)?;
            let price = q_scaled_i64(cur.i64()?, 10_000);
            let qty = q_scaled_i64(cur.i64()?, 100);
            let side_code = cur.u8()?;
            let side = decode_book_side(&cur, side_code)?;
            let _updated_ts = cur.opt_i64()?;
            if template_id == T_OWNER_OB_DELTA {
                let _sub = cur.opt_i64()?;
                let _sub_ty = cur.u8()?;
                let _reason = cur.u8()?;
            }
            advance_block_tail(&mut cur, block_start, block_len, min_bl)?;
            let ticker = cur.utf8_data()?;
            if template_id == T_OWNER_OB_DELTA {
                let _client_order_id = cur.utf8_data()?;
            }
            Ok(vec![Event::BookUpdates {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(ticker),
                updates: vec![LevelUpdate {
                    side,
                    price,
                    qty,
                    op: LevelOp::AddDelta,
                }],
                sequence: seq_opt,
            }])
        }
        T_TRADE => {
            let (_sid, _seq, sending_ts_ms) = read_delivery_header(&mut cur)?;
            let qty = q_scaled_i64(cur.i64()?, 100);
            let event_ts_ms = cur.i64()?;
            let price = q_scaled_i64(cur.i64()?, 10_000);
            let side_code = cur.u8()?;
            let side = decode_book_side(&cur, side_code)?;
            let _is_block = cur.u8()?;
            let trade_uuid = cur.uuid()?;
            advance_block_tail(&mut cur, block_start, block_len, 74)?;
            let ticker = cur.utf8_data()?;
            let event_ts = if event_ts_ms > 0 {
                Some(crate::num::unix_millis_instant(ORIGIN, event_ts_ms))
            } else {
                None
            };
            let sending_ts = if sending_ts_ms > 0 {
                Some(crate::num::unix_millis_instant(ORIGIN, sending_ts_ms))
            } else {
                None
            };
            Ok(vec![Event::TradePrint {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                side: Some(side),
                price,
                qty,
                trade_id: format_uuid(&trade_uuid),
                event_ts,
                sending_ts,
            }])
        }
        T_TICKER => {
            let (_sid, seq_opt, _) = read_delivery_header(&mut cur)?;
            let _vol = cur.i64()?;
            let _oi = cur.i64()?;
            let _vol24h = cur.i64()?;
            let bid_sz = q_scaled_i64(cur.i64()?, 100);
            let ask_sz = q_scaled_i64(cur.i64()?, 100);
            let _last_sz = cur.i64()?;
            let _last_px = cur.i64()?;
            let bid_px = q_scaled_i64(cur.i64()?, 10_000);
            let ask_px = q_scaled_i64(cur.i64()?, 10_000);
            let _event_ts_ms = cur.i64()?;
            cur.skip(16)?; // volumeNotional marginMicrodollars128
            cur.skip(16)?; // openInterestNotional marginMicrodollars128
            advance_block_tail(&mut cur, block_start, block_len, 144)?;

            let (mark_bl, mark_n) = cur.group_header()?;
            if mark_n > 0 && mark_bl < 17 {
                return Err(cur.err(format!("margin sbe marks blockLength {mark_bl} < 17")));
            }
            let mut marks: Vec<(&'static str, Q, i64)> = Vec::with_capacity(mark_n);
            for _ in 0..mark_n {
                let gs = cur.pos;
                let kind_label = match cur.u8()? {
                    1 => "reference_mark",
                    2 => "settlement_mark",
                    3 => "liquidation_mark",
                    other => {
                        return Err(cur.err(format!("margin sbe unknown marginMarkKind {other}")))
                    }
                };
                let px = q_scaled_i64(cur.i64()?, 10_000);
                let ts_ms = cur.i64()?;
                advance_block_tail(&mut cur, gs, mark_bl, 17)?;
                marks.push((kind_label, px, ts_ms));
            }

            let (fund_bl, fund_n) = cur.group_header()?;
            if fund_n > 0 && fund_bl < 24 {
                return Err(cur.err(format!("margin sbe funding blockLength {fund_bl} < 24")));
            }
            let mut fundings: Vec<(Option<Q>, i64)> = Vec::with_capacity(fund_n);
            for _ in 0..fund_n {
                let gs = cur.pos;
                let rate_bits = cur.u64()?;
                let _next_funding_ms = cur.i64()?;
                let ts_ms = cur.i64()?;
                advance_block_tail(&mut cur, gs, fund_bl, 24)?;
                fundings.push((exact_q_from_ieee754_bits(rate_bits), ts_ms));
            }

            let ticker = cur.utf8_data()?;
            let _vol24h_notional = cur.utf8_data()?;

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
            let mut out = vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(ticker),
                extent: BookExtent::Top,
                bids,
                asks,
                sequence: seq_opt,
            }];
            let party = margin_party();
            for (kind_label, px, ts_ms) in marks {
                let qname = format!("{ticker}:{kind_label}");
                out.push(Event::StreamTick {
                    party: party.clone(),
                    quantity: Quantity::of(Scoped::of(b"kalshi-margin mark", qname.as_bytes())),
                    stream_label: kind_label.to_owned(),
                    value: px,
                    unit: usd_per_contract(),
                    valid_at: if ts_ms > 0 {
                        Some(unix_millis_instant(ORIGIN, ts_ms))
                    } else {
                        None
                    },
                });
            }
            for (rate_opt, ts_ms) in fundings {
                if let Some(rate) = rate_opt {
                    let qname = format!("{ticker}:funding_rate");
                    out.push(Event::StreamTick {
                        party: party.clone(),
                        quantity: Quantity::of(Scoped::of(
                            b"kalshi-margin funding",
                            qname.as_bytes(),
                        )),
                        stream_label: "funding_rate".to_owned(),
                        value: rate,
                        unit: pure_unit(),
                        valid_at: if ts_ms > 0 {
                            Some(unix_millis_instant(ORIGIN, ts_ms))
                        } else {
                            None
                        },
                    });
                }
            }
            Ok(out)
        }
        T_FILL => {
            let (_sid, _seq, _) = read_delivery_header(&mut cur)?;
            let trade_uuid = cur.uuid()?;
            let order_uuid = cur.uuid()?;
            let _is_taker = cur.u8()?;
            let side_code = cur.u8()?;
            let side = decode_book_side(&cur, side_code)?;
            let ts_ms = cur.i64()?;
            let price = q_scaled_i64(cur.i64()?, 10_000);
            let qty = q_scaled_u64(cur.u64()?, 100);
            let fee = q_scaled_i64(cur.i64()?, 10_000);
            let _post_pos = cur.i64()?;
            let sub = cur.opt_i64()?;
            let _sub_ty = cur.u8()?;
            let _order_src = cur.u8()?;
            advance_block_tail(&mut cur, block_start, block_len, 117)?;
            let ticker = cur.utf8_data()?;
            let _client_order_id = cur.utf8_data()?;

            let acct = subaccount_label(account, sub).map_err(|e| cur.err(e))?;
            let trade_id = format_uuid(&trade_uuid);
            let order_id = format_uuid(&order_uuid);
            let effective_at = if ts_ms > 0 {
                Some(unix_millis_instant(ORIGIN, ts_ms))
            } else {
                None
            };
            Ok(vec![
                Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: acct.clone(),
                    asset: usd_asset(),
                    posting_id: format!("margin_fill_f:{trade_id}"),
                    amount: fee.neg(),
                    kind: "fill_fee".to_owned(),
                    effective_at,
                    order: None,
                },
                Event::Fill {
                    origin: ORIGIN.to_owned(),
                    account: acct,
                    asset: usd_asset(),
                    listing: listing(ticker),
                    order_id,
                    trade_id,
                    side,
                    intent: OrderIntent::from_two_way_side(side),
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
            let side_code = cur.u8()?;
            let side = decode_book_side(&cur, side_code)?;
            let limit = q_scaled_i64(cur.i64()?, 10_000);
            let fill_raw = cur.u64()?;
            let rem_raw = cur.u64()?;
            let _stp = cur.u8()?;
            let _exp = cur.opt_i64()?;
            let _created = cur.opt_i64()?;
            let _updated = cur.opt_i64()?;
            let _reason = cur.u8()?;
            let sub = cur.opt_i64()?;
            let _sub_ty = cur.u8()?;
            let _src = cur.u8()?;
            advance_block_tail(&mut cur, block_start, block_len, 129)?;
            let client_order_id = cur.utf8_data()?;
            let ticker = cur.utf8_data()?;
            let _order_group_id = cur.utf8_data()?;

            let acct = subaccount_label(account, sub).map_err(|e| cur.err(e))?;
            let total_raw = fill_raw
                .checked_add(rem_raw)
                .ok_or_else(|| cur.err("margin user_order qty overflow"))?;
            let terminal = rem_raw == 0;
            let status = if terminal { "executed_or_closed" } else { "resting" };
            Ok(vec![Event::OrderState {
                origin: ORIGIN.to_owned(),
                account: acct,
                asset: usd_asset(),
                listing: listing(ticker),
                order_id: format_uuid(&order_uuid),
                client_order_id: client_order_id.to_owned(),
                side,
                intent: OrderIntent::from_two_way_side(side),
                limit,
                qty: q_scaled_u64(total_raw, 100),
                filled: Some(q_scaled_u64(fill_raw, 100)),
                terminal,
                status: status.to_owned(),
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
                other => {
                    return Err(cur.err(format!("margin sbe unknown groupUpdateKind {other}")))
                }
            };
            Ok(vec![Event::AccountLifecycle {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                target: Agreement::of(Scoped::of(b"kalshi-margin order_group", gid.as_bytes())),
                kind,
                detail: detail.to_owned(),
                effective_at: if ts_ms > 0 {
                    Some(unix_millis_instant(ORIGIN, ts_ms))
                } else {
                    None
                },
            }])
        }
        other => Err(cur.err(format!("unknown Kalshi Margin SBE templateId {other}"))),
    }?;
    cur.expect_eof()?;
    Ok(events)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn archived_margin_sbe_xml_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/sources/938985b8bee22c3a11a67f95eda90184ef5664fc95292ab75320fa2aa1bb6d6c.xml")
    }

    fn parse_xml_attr<'a>(tag: &'a str, key: &str) -> Option<&'a str> {
        let needle = format!("{key}=\"");
        let nb = needle.as_bytes();
        let tb = tag.as_bytes();
        if tb.len() < nb.len() {
            return None;
        }
        let mut i = 0usize;
        while i + nb.len() <= tb.len() {
            if &tb[i..i + nb.len()] == nb {
                let start = i + nb.len();
                let mut end = start;
                while end < tb.len() && tb[end] != b'"' {
                    end += 1;
                }
                if end < tb.len() {
                    return Some(&tag[start..end]);
                }
            }
            i += 1;
        }
        None
    }

    #[test]
    fn margin_sbe_template_table_matches_archived_xml_schema_bijection() {
        let xml = std::fs::read_to_string(archived_margin_sbe_xml_path())
            .expect("read archived kalshi-margin-sbe-v1.xml");
        let mut xml_pairs: Vec<(u16, usize)> = Vec::new();
        for line in xml.lines() {
            let trimmed = line.trim();
            let tb = trimmed.as_bytes();
            let pfx = b"<sbe:message ";
            if tb.len() >= pfx.len() && &tb[..pfx.len()] == pfx {
                let id: u16 = parse_xml_attr(trimmed, "id")
                    .expect("message id")
                    .parse()
                    .expect("u16 id");
                let bl: usize = parse_xml_attr(trimmed, "blockLength")
                    .expect("message blockLength")
                    .parse()
                    .expect("usize bl");
                xml_pairs.push((id, bl));
            }
        }
        assert_eq!(xml_pairs.len(), MARGIN_SBE_TEMPLATE_BLOCK_LENGTHS.len());
        assert_eq!(xml_pairs.as_slice(), MARGIN_SBE_TEMPLATE_BLOCK_LENGTHS);
    }

    #[test]
    fn exact_ieee754_bits_to_q_handles_exact_dyadics_negative_zero_and_nan() {
        // 0.0 -> 0
        assert!(exact_q_from_ieee754_bits(0u64) == Some(Q::zero()));
        // -0.0 -> 0
        assert!(exact_q_from_ieee754_bits(1u64 << 63) == Some(Q::zero()));
        // NaN -> None
        assert!(exact_q_from_ieee754_bits(0x7ff8_0000_0000_0000).is_none());
        // +Inf -> None
        assert!(exact_q_from_ieee754_bits(0x7ff0_0000_0000_0000).is_none());
        // 0.25 (2^-2 = 1/4) -> exact 1/4 (bits = 0x3fd0_0000_0000_0000)
        assert!(exact_q_from_ieee754_bits(0x3fd0_0000_0000_0000) == Some(q_scaled_i64(1, 4)));
        // -0.125 (-1/8) -> exact -1/8 (bits = 0xbfc0_0000_0000_0000)
        assert!(exact_q_from_ieee754_bits(0xbfc0_0000_0000_0000) == Some(q_scaled_i64(-1, 8)));
    }

    #[test]
    fn decodes_margin_snapshot_delta_trade_ticker_and_rejects_trailing_bytes() {
        // 1. MarginOrderbookSnapshot (T=1, bl=32)
        let mut snap = Vec::new();
        snap.extend_from_slice(&32u16.to_le_bytes());
        snap.extend_from_slice(&1u16.to_le_bytes());
        snap.extend_from_slice(&2u16.to_le_bytes());
        snap.extend_from_slice(&1u16.to_le_bytes());
        snap.extend_from_slice(&2u64.to_le_bytes()); // sid
        snap.extend_from_slice(&1u64.to_le_bytes()); // seq
        snap.extend_from_slice(&1_797_022_265_000i64.to_le_bytes()); // sendingTsMs
        snap.extend_from_slice(&0u64.to_le_bytes()); // reqId
        // 1 bid level: 6.7805 x 3276.00
        snap.extend_from_slice(&16u16.to_le_bytes());
        snap.extend_from_slice(&1u32.to_le_bytes());
        snap.extend_from_slice(&67_805i64.to_le_bytes());
        snap.extend_from_slice(&327_600i64.to_le_bytes());
        // 1 ask level: 6.7816 x 3782.45
        snap.extend_from_slice(&16u16.to_le_bytes());
        snap.extend_from_slice(&1u32.to_le_bytes());
        snap.extend_from_slice(&67_816i64.to_le_bytes());
        snap.extend_from_slice(&378_245i64.to_le_bytes());
        let ticker = b"KXAAPLPERP";
        snap.extend_from_slice(&u32::try_from(ticker.len()).expect("len").to_le_bytes());
        snap.extend_from_slice(ticker);

        assert_eq!(is_rolling_margin_sbe_frame(&snap), Some(true));
        let evs = decode_sbe("ws/margin", "acct", 9, &snap).expect("decode snapshot");
        assert_eq!(evs.len(), 1);
        let Event::BookSnapshot {
            origin,
            bids,
            asks,
            extent,
            sequence,
            ..
        } = &evs[0]
        else {
            panic!("expected BookSnapshot");
        };
        assert_eq!(origin, "kalshi-margin");
        assert!(*extent == BookExtent::Full);
        assert_eq!(*sequence, Some(1));
        assert_eq!(bids.len(), 1);
        assert!(bids[0].price == q_scaled_i64(67_805, 10_000));
        assert!(asks[0].price == q_scaled_i64(67_816, 10_000));

        // Adversarial control: trailing byte MUST fail closed!
        let mut bad = snap.clone();
        bad.push(0x00);
        assert!(decode_sbe("ws/margin", "acct", 9, &bad).is_err());

        // 2. MarginTicker (T=5, bl=144) with 1 mark + 1 finite funding rate (0.25)
        let mut tk = Vec::new();
        tk.extend_from_slice(&144u16.to_le_bytes());
        tk.extend_from_slice(&5u16.to_le_bytes());
        tk.extend_from_slice(&2u16.to_le_bytes());
        tk.extend_from_slice(&1u16.to_le_bytes());
        tk.extend_from_slice(&1u64.to_le_bytes());
        tk.extend_from_slice(&7u64.to_le_bytes());
        tk.extend_from_slice(&1_797_022_265_000i64.to_le_bytes());
        tk.extend_from_slice(&0u64.to_le_bytes());
        for v in [100i64, 200, 300, 5000, 6000, 100, 67_814, 67_805, 67_816, 1_797_022_265_000] {
            tk.extend_from_slice(&v.to_le_bytes());
        }
        tk.extend_from_slice(&[0u8; 32]); // 2x marginMicrodollars128
        // 1 mark: Reference 6.7800
        tk.extend_from_slice(&17u16.to_le_bytes());
        tk.extend_from_slice(&1u32.to_le_bytes());
        tk.push(1);
        tk.extend_from_slice(&67_800i64.to_le_bytes());
        tk.extend_from_slice(&1_797_022_265_000i64.to_le_bytes());
        // 1 funding: 0.25 (exact bits 0x3fd0_0000_0000_0000)
        tk.extend_from_slice(&24u16.to_le_bytes());
        tk.extend_from_slice(&1u32.to_le_bytes());
        tk.extend_from_slice(&0x3fd0_0000_0000_0000u64.to_le_bytes());
        tk.extend_from_slice(&1_797_026_400_000i64.to_le_bytes());
        tk.extend_from_slice(&1_797_022_265_000i64.to_le_bytes());
        tk.extend_from_slice(&u32::try_from(ticker.len()).expect("len").to_le_bytes());
        tk.extend_from_slice(ticker);
        let vn = b"5551795.798928";
        tk.extend_from_slice(&u32::try_from(vn.len()).expect("len").to_le_bytes());
        tk.extend_from_slice(vn);

        assert_eq!(is_rolling_margin_sbe_frame(&tk), Some(false));
        let tevs = decode_sbe("ws/margin", "acct", 9, &tk).expect("decode margin ticker");
        assert!(tevs.iter().any(|e| e.is_permanent()));
        assert_eq!(tevs.len(), 3); // Top snapshot + reference_mark + funding_rate
        assert!(matches!(tevs[0], Event::BookSnapshot { extent: BookExtent::Top, .. }));
        assert!(matches!(
            &tevs[1],
            Event::StreamTick { stream_label, value, .. }
                if stream_label == "reference_mark" && *value == q_scaled_i64(67_800, 10_000)
        ));
        assert!(matches!(
            &tevs[2],
            Event::StreamTick { stream_label, value, .. }
                if stream_label == "funding_rate" && *value == q_scaled_i64(1, 4)
        ));
    }
}
