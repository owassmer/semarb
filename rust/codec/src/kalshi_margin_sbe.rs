//! Kalshi Margin SBE v1 (`kalshi.margin.sbe.v1`): what each message of the schema states, as the
//! desk's events.
//!
//! A frame is read by the decoder `build.rs` writes from the archived schema itself
//! (`crate::sbe::kalshi_margin_sbe`, from
//! `rows/evidence/sources/938985b8bee22c3a11a67f95eda90184ef5664fc95292ab75320fa2aa1bb6d6c.xml`,
//! which `kalshi-margin.json` states as its `sbe_schemas`), checked whole as the schema lays it
//! out. Here is only what the fields mean:
//! - `MarginOrderbookSnapshot` -> `Event::BookSnapshot (Full)`
//! - `MarginOrderbookDelta`, `MarginOwnerOrderbookDelta` -> `Event::BookUpdates (AddDelta)`
//! - `MarginTrade` -> `Event::TradePrint`
//! - `MarginTicker` -> `Event::BookSnapshot (Top)` + `Event::StreamTick` (marks, and the funding
//!   rate as an exact rational from its IEEE-754 bits, with no float arithmetic)
//! - `MarginFill` -> `Event::Fill` + `Event::CashPosting (fill_fee)`
//! - `MarginUserOrder` -> `Event::OrderState`
//! - `MarginOrderGroupUpdates` -> `Event::AccountLifecycle`

use exact::name::{Agreement, Party, Quantity, Scoped};
use exact::num::{Mag, PosMag, PosQ, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Side};
use view::{Event, Figure, LevelOp, LevelUpdate, LifecycleKind, OrderIntent};

use crate::message::books::{BinaryBook, BinaryStated};
use crate::num::{pure_unit, unix_millis_instant, usd_asset, usd_per_contract};
use crate::sbe::kalshi_margin_sbe as schema;
use crate::sbe::Refusal;
use crate::DecodeError;

const ORIGIN: &str = "kalshi-margin";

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

/// A frame the schema's decoder refuses, as the refusal of this channel's frame.
fn refused(channel: &str, refusal: Refusal) -> DecodeError {
    let why = match refusal {
        Refusal::Schema { schema, version } => {
            format!("unsupported Kalshi Margin SBE schemaId={schema} version={version}")
        }
        Refusal::Template(template) => format!("unknown Kalshi Margin SBE templateId {template}"),
        Refusal::Layout(why) => format!("margin {why}"),
    };
    DecodeError::new(ORIGIN, channel, why)
}

/// An `optionalInteger`: none where its presence flag is False, its value where True; any other
/// flag is no booleanValue, and the frame is refused.
fn optional_integer(channel: &str, value: schema::OptionalInteger<'_>) -> Result<Option<i64>, DecodeError> {
    match schema::BooleanValue::of(value.present()) {
        Some(schema::BooleanValue::False) => Ok(None),
        Some(schema::BooleanValue::True) => Ok(Some(value.value())),
        None => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("margin sbe invalid booleanValue {}", value.present()),
        )),
    }
}

fn book_side(channel: &str, code: u8) -> Result<Side, DecodeError> {
    match schema::BookSide::of(code) {
        Some(schema::BookSide::Bid) => Ok(Side::Buy),
        Some(schema::BookSide::Ask) => Ok(Side::Sell),
        None => Err(DecodeError::new(ORIGIN, channel, format!("margin sbe unknown bookSide {code}"))),
    }
}

fn instant(ts_ms: i64) -> Option<exact::instant::UtcInstant> {
    if ts_ms > 0 {
        Some(unix_millis_instant(ORIGIN, ts_ms))
    } else {
        None
    }
}

/// One change to a book's level: its side, its price and the signed change in contracts.
fn delta(channel: &str, stream_id: u64, sequence: Option<u64>, price: i64, change: i64, side: u8, ticker: &str) -> Result<Vec<Event>, DecodeError> {
    Ok(vec![Event::BookUpdates {
        origin: ORIGIN.to_owned(),
        stream_id,
        listing: listing(ticker),
        updates: vec![LevelUpdate {
            side: book_side(channel, side)?,
            price: q_scaled_i64(price, 10_000),
            qty: q_scaled_i64(change, 100),
            op: LevelOp::AddDelta,
        }],
        sequence,
    }])
}

/// One change to a book's level, into `out`, as [`delta`] states it.
fn change(channel: &str, out: &mut BinaryBook, sequence: Option<u64>, price: i64, delta: i64, side: u8, ticker: &str) -> Result<(), DecodeError> {
    let side = book_side(channel, side)?;
    out.states(BinaryStated::Update, "kalshi-margin market", ticker, sequence);
    out.updates.push((side, LevelOp::AddDelta, Figure::from_units(price, 4), Figure::from_units(delta, 2)));
    Ok(())
}

/// The book one frame states, read from the schema's integers straight to figures into `out`: a
/// snapshot's levels, or a delta's change, each price 10,000 units per dollar and each size 100 per
/// contract; nothing for any other message. It refuses a frame wherever [`decode_sbe`] refuses its
/// book; a frame of another message it reads for its layout alone.
pub(crate) fn read_books(channel: &str, payload: &[u8], out: &mut BinaryBook) -> Result<(), DecodeError> {
    match schema::decode(payload).map_err(|refusal| refused(channel, refusal))? {
        schema::Message::MarginOrderbookSnapshot(m) => {
            out.states(BinaryStated::Snapshot, "kalshi-margin market", m.market_ticker(), m.seq());
            for level in m.bid_levels() {
                out.bids.push((Figure::from_units(level.price_centicents(), 4), Figure::from_units(level.quantity_centicontracts(), 2)));
            }
            for level in m.ask_levels() {
                out.asks.push((Figure::from_units(level.price_centicents(), 4), Figure::from_units(level.quantity_centicontracts(), 2)));
            }
            Ok(())
        }
        schema::Message::MarginOrderbookDelta(m) => {
            optional_integer(channel, m.updated_ts_ms())?;
            change(channel, out, m.seq(), m.price_centicents(), m.delta_centicontracts(), m.side(), m.market_ticker())
        }
        schema::Message::MarginOwnerOrderbookDelta(m) => {
            optional_integer(channel, m.updated_ts_ms())?;
            optional_integer(channel, m.subaccount())?;
            change(channel, out, m.seq(), m.price_centicents(), m.delta_centicontracts(), m.side(), m.market_ticker())
        }
        schema::Message::MarginTrade(_)
        | schema::Message::MarginTicker(_)
        | schema::Message::MarginFill(_)
        | schema::Message::MarginUserOrder(_)
        | schema::Message::MarginOrderGroupUpdates(_) => Ok(()),
    }
}

/// Decode one `kalshi.margin.sbe.v1` binary frame into canonical [`view::Event`]s.
pub fn decode_sbe(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let err = |why: String| DecodeError::new(ORIGIN, channel, why);
    let message = schema::decode(payload).map_err(|refusal| refused(channel, refusal))?;
    match message {
        schema::Message::MarginOrderbookSnapshot(m) => {
            let mut bids = Vec::with_capacity(m.bid_levels_count());
            for level in m.bid_levels() {
                let qty = q_scaled_i64(level.quantity_centicontracts(), 100);
                if qty.is_positive() {
                    bids.push(BookLevel { price: q_scaled_i64(level.price_centicents(), 10_000), qty });
                }
            }
            let mut asks = Vec::with_capacity(m.ask_levels_count());
            for level in m.ask_levels() {
                let qty = q_scaled_i64(level.quantity_centicontracts(), 100);
                if qty.is_positive() {
                    asks.push(BookLevel { price: q_scaled_i64(level.price_centicents(), 10_000), qty });
                }
            }
            Ok(vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(m.market_ticker()),
                extent: BookExtent::Full,
                bids,
                asks,
                sequence: m.seq(),
            }])
        }
        schema::Message::MarginOrderbookDelta(m) => {
            optional_integer(channel, m.updated_ts_ms())?;
            delta(channel, stream_id, m.seq(), m.price_centicents(), m.delta_centicontracts(), m.side(), m.market_ticker())
        }
        schema::Message::MarginOwnerOrderbookDelta(m) => {
            optional_integer(channel, m.updated_ts_ms())?;
            optional_integer(channel, m.subaccount())?;
            delta(channel, stream_id, m.seq(), m.price_centicents(), m.delta_centicontracts(), m.side(), m.market_ticker())
        }
        schema::Message::MarginTrade(m) => {
            let side = book_side(channel, m.taker_side())?;
            Ok(vec![Event::TradePrint {
                origin: ORIGIN.to_owned(),
                listing: listing(m.market_ticker()),
                side: Some(side),
                price: q_scaled_i64(m.price_centicents(), 10_000),
                qty: q_scaled_i64(m.quantity_centicontracts(), 100),
                trade_id: format_uuid(&m.trade_id()),
                event_ts: instant(m.event_ts_ms()),
                sending_ts: instant(m.sending_ts_ms()),
            }])
        }
        schema::Message::MarginTicker(m) => {
            let bid_sz = q_scaled_i64(m.bid_size_centicontracts(), 100);
            let ask_sz = q_scaled_i64(m.ask_size_centicontracts(), 100);
            let ticker = m.market_ticker();
            let mut bids = Vec::new();
            let mut asks = Vec::new();
            if bid_sz.is_positive() {
                bids.push(BookLevel { price: q_scaled_i64(m.bid_centicents(), 10_000), qty: bid_sz });
            }
            if ask_sz.is_positive() {
                asks.push(BookLevel { price: q_scaled_i64(m.ask_centicents(), 10_000), qty: ask_sz });
            }
            let mut out = vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(ticker),
                extent: BookExtent::Top,
                bids,
                asks,
                sequence: m.seq(),
            }];
            let party = margin_party();
            for mark in m.marks() {
                let kind_label = match schema::MarginMarkKind::of(mark.kind()) {
                    Some(schema::MarginMarkKind::Reference) => "reference_mark",
                    Some(schema::MarginMarkKind::Settlement) => "settlement_mark",
                    Some(schema::MarginMarkKind::Liquidation) => "liquidation_mark",
                    None => return Err(err(format!("margin sbe unknown marginMarkKind {}", mark.kind()))),
                };
                let qname = format!("{ticker}:{kind_label}");
                out.push(Event::StreamTick {
                    party: party.clone(),
                    quantity: Quantity::of(Scoped::of(b"kalshi-margin mark", qname.as_bytes())),
                    stream_label: kind_label.to_owned(),
                    value: q_scaled_i64(mark.price_centicents(), 10_000),
                    unit: usd_per_contract(),
                    valid_at: instant(mark.ts_ms()),
                });
            }
            for funding in m.funding() {
                // A rate of NaN is the schema's null: no rate is stated.
                if let Some(rate) = exact_q_from_ieee754_bits(funding.rate()) {
                    let qname = format!("{ticker}:funding_rate");
                    out.push(Event::StreamTick {
                        party: party.clone(),
                        quantity: Quantity::of(Scoped::of(b"kalshi-margin funding", qname.as_bytes())),
                        stream_label: "funding_rate".to_owned(),
                        value: rate,
                        unit: pure_unit(),
                        valid_at: instant(funding.ts_ms()),
                    });
                }
            }
            Ok(out)
        }
        schema::Message::MarginFill(m) => {
            let side = book_side(channel, m.side())?;
            let sub = optional_integer(channel, m.subaccount())?;
            let acct = subaccount_label(account, sub).map_err(err)?;
            let trade_id = format_uuid(&m.trade_id());
            let order_id = format_uuid(&m.order_id());
            let fee = q_scaled_i64(m.fee_cost_centicents(), 10_000);
            Ok(vec![
                Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: acct.clone(),
                    asset: usd_asset(),
                    posting_id: format!("margin_fill_f:{trade_id}"),
                    amount: fee.neg(),
                    kind: "fill_fee".to_owned(),
                    effective_at: instant(m.ts_ms()),
                    order: None,
                },
                Event::Fill {
                    origin: ORIGIN.to_owned(),
                    account: acct,
                    asset: usd_asset(),
                    listing: listing(m.market_ticker()),
                    order_id,
                    trade_id,
                    side,
                    intent: OrderIntent::from_two_way_side(side),
                    price: q_scaled_i64(m.price_centicents(), 10_000),
                    qty: q_scaled_u64(m.count_centicount(), 100),
                    fee,
                },
            ])
        }
        schema::Message::MarginUserOrder(m) => {
            let side = book_side(channel, m.side())?;
            for stamp in [m.expiration_ts_ms(), m.created_ts_ms(), m.last_updated_ts_ms()] {
                optional_integer(channel, stamp)?;
            }
            let sub = optional_integer(channel, m.subaccount_number())?;
            let acct = subaccount_label(account, sub).map_err(err)?;
            let (fill_raw, rem_raw) = (m.fill_count_centicount(), m.remaining_count_centicount());
            let total_raw = fill_raw
                .checked_add(rem_raw)
                .ok_or_else(|| err("margin user_order qty overflow".into()))?;
            let terminal = rem_raw == 0;
            let status = if terminal { "executed_or_closed" } else { "resting" };
            Ok(vec![Event::OrderState {
                origin: ORIGIN.to_owned(),
                account: acct,
                asset: usd_asset(),
                listing: listing(m.ticker()),
                order_id: format_uuid(&m.order_id()),
                client_order_id: m.client_order_id().to_owned(),
                side,
                intent: OrderIntent::from_two_way_side(side),
                limit: q_scaled_i64(m.price_centicents(), 10_000),
                qty: q_scaled_u64(total_raw, 100),
                filled: Some(q_scaled_u64(fill_raw, 100)),
                terminal,
                status: status.to_owned(),
            }])
        }
        schema::Message::MarginOrderGroupUpdates(m) => {
            optional_integer(channel, m.contracts_limit_centicount())?;
            let (kind, detail) = match schema::GroupUpdateKind::of(m.event_type()) {
                Some(schema::GroupUpdateKind::Created) => (LifecycleKind::Activated, "created"),
                Some(schema::GroupUpdateKind::Triggered) => (LifecycleKind::Halted, "triggered"),
                Some(schema::GroupUpdateKind::Reset) => (LifecycleKind::Resumed, "reset"),
                Some(schema::GroupUpdateKind::Deleted) => (LifecycleKind::Halted, "deleted"),
                Some(schema::GroupUpdateKind::LimitUpdated) => (LifecycleKind::Activated, "limit_updated"),
                None => return Err(err(format!("margin sbe unknown groupUpdateKind {}", m.event_type()))),
            };
            Ok(vec![Event::AccountLifecycle {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                target: Agreement::of(Scoped::of(b"kalshi-margin order_group", m.order_group_id().as_bytes())),
                kind,
                detail: detail.to_owned(),
                effective_at: instant(m.ts_ms()),
            }])
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
