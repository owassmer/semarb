//! Kalshi Predictions SBE v1 (`Sec-WebSocket-Protocol: kalshi.predictions.sbe.v1`): what each
//! message of the schema states, as the desk's events.
//!
//! A frame is read by the decoder `build.rs` writes from the archived schema itself
//! (`crate::sbe::kalshi_predictions_sbe`, from
//! `rows/evidence/sources/bc790e3162b8c29ab730aa688764f49991d0e0bdefc707d7adaf42b2e81e4a16.xml`,
//! which `kalshi.json` states as its `sbe_schemas`): the header names the schema and its version,
//! every block is at least the length the schema lays out (a later version's longer block is passed
//! over), every group and piece of data is read whole, and nothing follows the message. Here is
//! only what the fields mean: prices of 10,000 units per dollar and counts of 100 per contract as
//! exact rationals, NO levels in YES price space unless the session asked for YES prices, and each
//! message as the events it states.

use exact::instant::UtcInstant;
use exact::name::{Agreement, Scoped};
use exact::num::{PosMag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Side};
use view::{
    Event, Figure, LevelOp, LevelUpdate, LifecycleKind, OrderIntent, RfqAction, RfqDetails, RfqLegSelection,
};

use crate::message::books::{BinaryBook, BinaryStated};
use crate::num::{unix_millis_instant, usd_asset};
use crate::sbe::kalshi_predictions_sbe as schema;
use crate::sbe::Refusal;
use crate::DecodeError;

const ORIGIN: &str = "kalshi";
/// The channels Kalshi relays a publisher's series on, by Kalshi's own names for them; which
/// publisher each carries is kalshi.json's `relays`.
const CFB_VALUE: &str = "cfbenchmarks_value";
const CFB_VALUE_5HZ: &str = "cfbenchmarks_value_5hz";
const PYTH_VALUE: &str = "pyth_value";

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

/// An `indexNumber8`: Decimal8 the value times 100,000,000, NegativeZero zero, ExtendedFloat the
/// IEEE-754 bits of a value outside the fixed-point range.
fn index_number(value: schema::IndexNumber8<'_>, channel: &str) -> Result<Q, DecodeError> {
    let raw = value.mantissa_or_bits();
    match schema::IndexNumberKind::of(value.kind()) {
        Some(schema::IndexNumberKind::Decimal8) => Ok(q_scaled_i64(raw, 100_000_000)),
        Some(schema::IndexNumberKind::NegativeZero) => Ok(Q::zero()),
        Some(schema::IndexNumberKind::ExtendedFloat) => {
            q_from_ieee754_bits(u64::from_le_bytes(raw.to_le_bytes()), channel)
        }
        None => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("sbe unknown indexNumber8 kind {}", value.kind()),
        )),
    }
}

/// A frame the schema's decoder refuses, as the refusal of this channel's frame.
fn refused(channel: &str, refusal: Refusal) -> DecodeError {
    let why = match refusal {
        Refusal::Schema { schema, version } => {
            format!("unsupported Kalshi SBE header schemaId={schema} version={version}")
        }
        Refusal::Template(template) => format!("unhandled Kalshi SBE templateId {template}"),
        Refusal::Layout(why) => format!("sbe {why}"),
    };
    DecodeError::new(ORIGIN, channel, why)
}

/// Whether a presence flag (`booleanValue`) states its value: a flag that is neither is no
/// booleanValue, and the frame is refused.
fn presence(channel: &str, flag: u8) -> Result<bool, DecodeError> {
    match schema::BooleanValue::of(flag) {
        Some(schema::BooleanValue::True) => Ok(true),
        Some(schema::BooleanValue::False) => Ok(false),
        None => Err(DecodeError::new(ORIGIN, channel, format!("sbe invalid booleanValue {flag}"))),
    }
}

fn optional_integer(channel: &str, value: schema::OptionalInteger<'_>) -> Result<Option<i64>, DecodeError> {
    Ok(presence(channel, value.present())?.then_some(value.value()))
}

/// A mantissa at the schema's constant decimal exponent, exactly.
fn at_exponent(channel: &str, mantissa: i64, exponent: i8) -> Result<Q, DecodeError> {
    let places = u32::try_from(-i32::from(exponent))
        .map_err(|_| DecodeError::new(ORIGIN, channel, format!("sbe positive decimal exponent {exponent}")))?;
    let scale = 10u64
        .checked_pow(places)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("sbe decimal exponent {exponent}")))?;
    Ok(q_scaled_i64(mantissa, scale))
}

fn contracts(channel: &str, value: schema::RfqOptionalContracts<'_>) -> Result<Option<Q>, DecodeError> {
    if !presence(channel, value.present())? {
        return Ok(None);
    }
    at_exponent(channel, value.mantissa(), value.exponent()).map(Some)
}

fn dollars(channel: &str, value: schema::RfqOptionalDollars<'_>) -> Result<Option<Q>, DecodeError> {
    if !presence(channel, value.present())? {
        return Ok(None);
    }
    at_exponent(channel, value.mantissa(), value.exponent()).map(Some)
}

fn price(channel: &str, value: schema::RfqPrice<'_>) -> Result<Q, DecodeError> {
    at_exponent(channel, value.mantissa(), value.exponent())
}

/// An `rfqTimestamp`: none for the zero timestamp a required source field states
/// (`0001-01-01T00:00:00Z`, negative Unix seconds) and for nanoseconds past the second.
fn native_ts(channel: &str, ts: schema::RfqTimestamp<'_>) -> Result<Option<UtcInstant>, DecodeError> {
    let (secs, nanos) = (ts.seconds(), ts.nanoseconds());
    if secs <= 0 || nanos >= 1_000_000_000 {
        return Ok(None);
    }
    let secs_u = u64::try_from(secs)
        .map_err(|_| DecodeError::new(ORIGIN, channel, "negative rfqTimestamp seconds"))?;
    let total_ns = secs_u
        .checked_mul(1_000_000_000)
        .and_then(|v| v.checked_add(u64::from(nanos)))
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "rfqTimestamp nanosecond overflow"))?;
    Ok(Some(view::terms::utc_from_wall_ns(total_ns)))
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

/// One selected leg of a combination: its side (none where the venue writes none), its stated
/// YES settlement, its event and its market.
fn leg(
    channel: &str,
    side: u8,
    settlement: schema::RfqOptionalDollars<'_>,
    event_ticker: &str,
    market_ticker: &str,
) -> Result<RfqLegSelection, DecodeError> {
    let side = match side {
        0 | 255 => None,
        1 => Some(Side::Buy),
        2 => Some(Side::Sell),
        other => {
            return Err(DecodeError::new(ORIGIN, channel, format!("sbe mveSelectedLegs unknown side {other}")))
        }
    };
    Ok(RfqLegSelection {
        event_id: non_empty_str(event_ticker),
        market_id: market_ticker.to_owned(),
        listing: Some(listing(market_ticker)),
        side,
        yes_settlement_value: dollars(channel, settlement)?,
    })
}

/// The batch a batch message's children belong to, stated on each of them; a batch with no
/// children is stated as the batch itself.
fn batched(events: &mut Vec<Event>, batch_id: Option<String>, lone: impl FnOnce(Option<String>) -> Event) {
    if events.is_empty() {
        events.push(lone(batch_id));
    } else if let Some(bid) = batch_id {
        for ev in events.iter_mut() {
            if let Event::RfqSignal { details: Some(ref mut d), .. } = ev {
                d.batch_id = Some(bid.clone());
            }
        }
    }
}

/// A level's price on its side: a YES price as it is; a NO price in YES price space (one dollar
/// less it), unless the session asked for YES prices, where the venue writes it so already.
fn side_price(raw: u16, side: Side, use_yes_price: bool) -> Q {
    let stated = q_centicents_u16(raw);
    match (side, use_yes_price) {
        (Side::Buy, _) | (Side::Sell, true) => stated,
        (Side::Sell, false) => Q::one().sub(&stated),
    }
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
    decode_delivery(channel, account, stream_id, payload, use_yes_price, &mut None)
}

/// One change to a book's level: the side the venue names (YES a bid, NO an ask), the price on it
/// and the signed change in contracts.
#[allow(clippy::too_many_arguments)]
fn delta(
    channel: &str,
    stream_id: u64,
    sequence: Option<u64>,
    raw_price: u16,
    change: i64,
    side: u8,
    ticker: &str,
    use_yes_price: bool,
) -> Result<Vec<Event>, DecodeError> {
    let side = match schema::MarketSide::of(side) {
        Some(schema::MarketSide::Yes) => Side::Buy,
        Some(schema::MarketSide::No) => Side::Sell,
        None => {
            return Err(DecodeError::new(ORIGIN, channel, format!("sbe orderbook delta unknown marketSide {side}")))
        }
    };
    Ok(vec![Event::BookUpdates {
        origin: ORIGIN.to_owned(),
        stream_id,
        listing: listing(ticker),
        updates: vec![LevelUpdate {
            side,
            price: side_price(raw_price, side, use_yes_price),
            qty: q_scaled_i64(change, 100),
            op: LevelOp::AddDelta,
        }],
        sequence,
    }])
}

pub(crate) fn decode_delivery(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
    use_yes_price: bool,
    trade: &mut Option<crate::delivery::TradeDelivery>,
) -> Result<Vec<Event>, DecodeError> {
    let err = |why: String| DecodeError::new(ORIGIN, channel, why);
    let message = schema::decode(payload).map_err(|refusal| refused(channel, refusal))?;
    match message {
        schema::Message::OrderbookSnapshot(m) => {
            if presence(channel, m.market_id_present()).is_err() {
                return Err(err(format!(
                    "sbe orderbook snapshot invalid marketIdPresent {}",
                    m.market_id_present()
                )));
            }
            let mut bids = Vec::with_capacity(m.yes_levels_count());
            for level in m.yes_levels() {
                let px_raw = level.price_centicents();
                if px_raw > 10_000 {
                    return Err(err(format!("sbe yesLevels priceCenticents {px_raw} > 10000")));
                }
                let qty = q_scaled_i64(level.quantity_centicontracts(), 100);
                if qty.is_positive() {
                    bids.push(BookLevel { price: side_price(px_raw, Side::Buy, use_yes_price), qty });
                }
            }
            let mut asks = Vec::with_capacity(m.no_levels_count());
            for level in m.no_levels() {
                let no_px_raw = level.price_centicents();
                if no_px_raw > 10_000 {
                    return Err(err(format!("sbe noLevels priceCenticents {no_px_raw} > 10000")));
                }
                let qty = q_scaled_i64(level.quantity_centicontracts(), 100);
                if qty.is_positive() {
                    asks.push(BookLevel { price: side_price(no_px_raw, Side::Sell, use_yes_price), qty });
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
        schema::Message::OrderbookDelta(m) => delta(
            channel,
            stream_id,
            m.seq(),
            m.price_centicents(),
            m.delta_centicontracts(),
            m.side(),
            m.market_ticker(),
            use_yes_price,
        ),
        schema::Message::OwnerOrderbookDelta(m) => delta(
            channel,
            stream_id,
            m.seq(),
            m.price_centicents(),
            m.delta_centicontracts(),
            m.side(),
            m.market_ticker(),
            use_yes_price,
        ),
        schema::Message::Trade(m) => {
            let qty = q_scaled_i64(m.count_centicount(), 100);
            let cents = m.yes_price_centicents();
            if cents > 10_000 || !qty.is_positive() {
                return Err(err("invalid trade price or quantity".into()));
            }
            let is_block = match schema::BooleanValue::of(m.is_block_trade()) {
                Some(schema::BooleanValue::False) => false,
                Some(schema::BooleanValue::True) => true,
                None => return Err(err("invalid block-trade flag".into())),
            };
            let trade_uuid = m.trade_id();
            let ticker = m.market_ticker();
            if !is_block && trade_uuid != [0; 16] && !ticker.is_empty() {
                *trade = crate::delivery::TradeDelivery::from_millis(
                    stream_id,
                    m.sid(),
                    m.seq(),
                    m.event_ts_ms(),
                    m.sending_ts_ms(),
                );
            }
            let side = match schema::MarketSide::of(m.taker_outcome_side()) {
                Some(schema::MarketSide::Yes) => Some(Side::Buy),
                Some(schema::MarketSide::No) => Some(Side::Sell),
                None => {
                    return Err(err(format!("sbe trade unknown takerOutcomeSide {}", m.taker_outcome_side())))
                }
            };
            Ok(vec![Event::TradePrint {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                side,
                price: q_centicents_u16(cents),
                qty,
                trade_id: format_uuid(&trade_uuid),
                event_ts: sending_ts_opt(m.event_ts_ms()),
                sending_ts: sending_ts_opt(m.sending_ts_ms()),
            }])
        }
        schema::Message::Ticker(m) => {
            let bid_sz = q_scaled_i64(m.yes_bid_size_centicount(), 100);
            let ask_sz = q_scaled_i64(m.yes_ask_size_centicount(), 100);
            let mut bids = Vec::new();
            let mut asks = Vec::new();
            if bid_sz.is_positive() {
                bids.push(BookLevel { price: q_centicents_u16(m.yes_bid_centicents()), qty: bid_sz });
            }
            if ask_sz.is_positive() {
                asks.push(BookLevel { price: q_centicents_u16(m.yes_ask_centicents()), qty: ask_sz });
            }
            Ok(vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(m.market_ticker()),
                extent: BookExtent::Top,
                bids,
                asks,
                sequence: m.seq(),
            }])
        }
        schema::Message::Fill(m) => {
            let subaccount = presence(channel, m.subaccount_present())?.then_some(m.subaccount());
            let account = crate::kalshi::subaccount_identity(channel, account, subaccount)?;
            let ticker = m.market_ticker();
            let event_ts_ms = m.event_ts_ms();
            let yes_price = q_scaled_i64(m.yes_price_centicents(), 10_000);
            let (side, order_intent, price) = match schema::MarketSide::of(m.purchased_side()) {
                Some(schema::MarketSide::Yes) => (Side::Buy, OrderIntent::BuyLong, yes_price.clone()),
                Some(schema::MarketSide::No) => (Side::Sell, OrderIntent::BuyShort, Q::one().sub(&yes_price)),
                None => return Err(err(format!("sbe fill unknown purchasedSide {}", m.purchased_side()))),
            };
            let qty = q_scaled_i64(m.count_centicontracts(), 100);
            let fee = q_scaled_i64(m.fee_cost_microdollars(), 1_000_000);
            let trade_id = format_uuid(&m.trade_id());
            let order_id = format_uuid(&m.order_id());
            let effective_at = if event_ts_ms > 0 {
                Some(unix_millis_instant("kalshi", event_ts_ms))
            } else {
                None
            };
            // What the fee is a function of, for the declared Kalshi fee formula and fold: the
            // order, whether the fill took liquidity (isTaker), the count, the yes price, and the
            // price of the purchased side (the fill's price, the outlay the accumulator rounds).
            let role = match schema::BooleanValue::of(m.is_taker()) {
                Some(schema::BooleanValue::False) => view::TermRole::Maker,
                Some(schema::BooleanValue::True) => view::TermRole::Taker,
                None => return Err(err(format!("sbe fill isTaker is {}", m.is_taker()))),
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
        schema::Message::UserOrder(m) => {
            for stamp in [m.created_ts_ms(), m.last_updated_ts_ms(), m.expiration_ts_ms()] {
                optional_integer(channel, stamp)?;
            }
            let subaccount = optional_integer(channel, m.subaccount_number())?;
            let account = crate::kalshi::subaccount_identity(channel, account, subaccount)?;
            let yes_price = q_scaled_i64(m.yes_price_centicents(), 10_000);
            let (side, order_intent, limit) = match schema::MarketSide::of(m.outcome_side()) {
                Some(schema::MarketSide::Yes) => (Side::Buy, OrderIntent::BuyLong, yes_price),
                Some(schema::MarketSide::No) => (Side::Sell, OrderIntent::BuyShort, Q::one().sub(&yes_price)),
                None => return Err(err(format!("sbe user_order unknown outcomeSide {}", m.outcome_side()))),
            };
            let (status, terminal) = match schema::UserOrderStatus::of(m.status()) {
                Some(schema::UserOrderStatus::Resting) => ("resting", false),
                Some(schema::UserOrderStatus::Canceled) => ("canceled", true),
                Some(schema::UserOrderStatus::Executed) => ("executed", true),
                Some(schema::UserOrderStatus::Unknown) => ("unknown", false),
                None => return Err(err(format!("sbe user_order unknown status {}", m.status()))),
            };
            Ok(vec![Event::OrderState {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                listing: listing(m.ticker()),
                order_id: format_uuid(&m.order_id()),
                client_order_id: m.client_order_id().to_owned(),
                side,
                intent: order_intent,
                limit,
                qty: q_scaled_u64(m.initial_count_centi(), 100),
                filled: Some(q_scaled_u64(m.fill_count_centi(), 100)),
                terminal,
                status: status.to_owned(),
            }])
        }
        schema::Message::MarketPosition(m) => {
            let subaccount = optional_integer(channel, m.subaccount())?;
            let account = crate::kalshi::subaccount_identity(channel, account, subaccount)?;
            Ok(vec![Event::PositionAttested {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                listing: listing(m.market_ticker()),
                asset: Some(usd_asset()),
                qty: q_scaled_i64(m.position_centicount(), 100),
                basis: view::PositionBasis {
                    principal: Some(q_scaled_i64(m.position_cost_microdollars(), 1_000_000)),
                    position_fee_cost: Some(q_scaled_i64(m.position_fee_cost_microdollars(), 1_000_000)),
                    fees_paid: Some(q_scaled_i64(m.fees_paid_microdollars(), 1_000_000)),
                    ..view::PositionBasis::default()
                },
                realized_pnl: Some(q_scaled_i64(m.realized_pnl_microdollars(), 1_000_000)),
                unrealized_pnl: None,
            }])
        }
        schema::Message::OrderGroupUpdates(m) => {
            optional_integer(channel, m.contracts_limit_centicount())?;
            let (kind, detail) = match schema::GroupUpdateKind::of(m.event_type()) {
                Some(schema::GroupUpdateKind::Created) => (LifecycleKind::Activated, "created"),
                Some(schema::GroupUpdateKind::Triggered) => (LifecycleKind::Halted, "triggered"),
                Some(schema::GroupUpdateKind::Reset) => (LifecycleKind::Resumed, "reset"),
                Some(schema::GroupUpdateKind::Deleted) => (LifecycleKind::Halted, "deleted"),
                Some(schema::GroupUpdateKind::LimitUpdated) => (LifecycleKind::Activated, "limit_updated"),
                None => return Err(err(format!("sbe order_group unknown eventType {}", m.event_type()))),
            };
            let ts_ms = m.ts_ms();
            let effective_at = if ts_ms > 0 {
                Some(unix_millis_instant("kalshi", ts_ms))
            } else {
                None
            };
            Ok(vec![Event::AccountLifecycle {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                target: Agreement::of(Scoped::of(b"kalshi order_group", m.order_group_id().as_bytes())),
                kind,
                detail: detail.to_owned(),
                effective_at,
            }])
        }
        schema::Message::RfqCreated(m) => {
            let native_ts = native_ts(channel, m.created_ts())?;
            let qty = contracts(channel, m.contracts_fp())?;
            let target_cost = dollars(channel, m.target_cost_dollars())?;
            let mut legs = Vec::with_capacity(m.mve_selected_legs_count());
            for entry in m.mve_selected_legs() {
                let entry = entry.map_err(|refusal| refused(channel, refusal))?;
                legs.push(leg(
                    channel,
                    entry.side(),
                    entry.yes_settlement_value_dollars(),
                    entry.event_ticker(),
                    entry.market_ticker(),
                )?);
            }
            let ticker = if m.market_ticker().is_empty() { m.event_ticker() } else { m.market_ticker() };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: m.id().to_owned(),
                action: RfqAction::Created,
                side: None,
                qty,
                // `targetCostDollars` is a spend budget, NEVER a unit bid/ask price.
                price: None,
                details: Some(Box::new(RfqDetails {
                    batch_id: non_empty_str(m.rfq_batch_id()),
                    collection_id: non_empty_str(m.mve_collection_ticker()),
                    allowed_leg_misses: m.allowed_leg_misses(),
                    legs,
                    target_cost,
                    native_ts,
                    sending_ts: sending_ts_opt(m.sending_ts_ms()),
                    ..RfqDetails::default()
                })),
            }])
        }
        schema::Message::RfqDeleted(m) => {
            let native_ts = native_ts(channel, m.deleted_ts())?;
            let qty = contracts(channel, m.contracts_fp())?;
            let target_cost = dollars(channel, m.target_cost_dollars())?;
            let ticker = if m.market_ticker().is_empty() { m.event_ticker() } else { m.market_ticker() };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: m.id().to_owned(),
                action: RfqAction::Deleted,
                side: None,
                qty,
                price: None,
                details: Some(Box::new(RfqDetails {
                    batch_id: non_empty_str(m.rfq_batch_id()),
                    target_cost,
                    native_ts,
                    sending_ts: sending_ts_opt(m.sending_ts_ms()),
                    ..RfqDetails::default()
                })),
            }])
        }
        schema::Message::QuoteCreated(m) => {
            let native_ts = native_ts(channel, m.created_ts())?;
            let yes_bid = price(channel, m.yes_bid_dollars())?;
            let no_bid = price(channel, m.no_bid_dollars())?;
            let yes_qty = contracts(channel, m.yes_contracts_offered_fp())?;
            let no_qty = contracts(channel, m.no_contracts_offered_fp())?;
            let target_cost = dollars(channel, m.rfq_target_cost_dollars())?;
            let subaccount = optional_integer(channel, m.subaccount())?;
            let ticker = if m.market_ticker().is_empty() { m.event_ticker() } else { m.market_ticker() };
            let id = if m.rfq_id().is_empty() { m.quote_id() } else { m.rfq_id() };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: id.to_owned(),
                action: RfqAction::QuoteCreated,
                side: None,
                qty: yes_qty.clone(),
                price: Some(yes_bid.clone()),
                details: Some(Box::new(RfqDetails {
                    quote_id: non_empty_str(m.quote_id()),
                    target_cost,
                    yes_bid: Some(yes_bid),
                    yes_qty,
                    no_bid: Some(no_bid),
                    no_qty,
                    native_ts,
                    sending_ts: sending_ts_opt(m.sending_ts_ms()),
                    subaccount,
                    ..RfqDetails::default()
                })),
            }])
        }
        schema::Message::QuoteAccepted(m) => {
            let qty = contracts(channel, m.contracts_accepted_fp())?;
            let yes_bid = price(channel, m.yes_bid_dollars())?;
            let no_bid = price(channel, m.no_bid_dollars())?;
            let yes_qty = contracts(channel, m.yes_contracts_offered_fp())?;
            let no_qty = contracts(channel, m.no_contracts_offered_fp())?;
            let target_cost = dollars(channel, m.rfq_target_cost_dollars())?;
            let subaccount = optional_integer(channel, m.subaccount())?;
            let side = match m.accepted_side() {
                0 | 255 => None,
                1 => Some(Side::Buy),
                2 => Some(Side::Sell),
                other => return Err(err(format!("sbe quote_accepted unknown side {other}"))),
            };
            let ticker = if m.market_ticker().is_empty() { m.event_ticker() } else { m.market_ticker() };
            let id = if m.rfq_id().is_empty() { m.quote_id() } else { m.rfq_id() };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: id.to_owned(),
                action: RfqAction::QuoteAccepted,
                side,
                qty,
                price: Some(yes_bid.clone()),
                details: Some(Box::new(RfqDetails {
                    quote_id: non_empty_str(m.quote_id()),
                    target_cost,
                    yes_bid: Some(yes_bid),
                    yes_qty,
                    no_bid: Some(no_bid),
                    no_qty,
                    sending_ts: sending_ts_opt(m.sending_ts_ms()),
                    subaccount,
                    ..RfqDetails::default()
                })),
            }])
        }
        schema::Message::QuoteExecuted(m) => {
            let native_ts = native_ts(channel, m.executed_ts())?;
            let subaccount = optional_integer(channel, m.subaccount())?;
            let id = if m.rfq_id().is_empty() { m.quote_id() } else { m.rfq_id() };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(m.market_ticker()),
                rfq_id: id.to_owned(),
                action: RfqAction::QuoteExecuted,
                side: None,
                qty: None,
                price: None,
                details: Some(Box::new(RfqDetails {
                    quote_id: non_empty_str(m.quote_id()),
                    batch_id: non_empty_str(m.rfq_batch_id()),
                    order_id: non_empty_str(m.order_id()),
                    client_order_id: non_empty_str(m.client_order_id()),
                    native_ts,
                    sending_ts: sending_ts_opt(m.sending_ts_ms()),
                    subaccount,
                    ..RfqDetails::default()
                })),
            }])
        }
        schema::Message::RfqBatchCreated(m) => {
            let native_ts = native_ts(channel, m.created_ts())?;
            let allowed_leg_misses = m.allowed_leg_misses();
            let sending_ts = sending_ts_opt(m.sending_ts_ms());
            let mut shared_legs = Vec::with_capacity(m.legs_count());
            for entry in m.legs() {
                let entry = entry.map_err(|refusal| refused(channel, refusal))?;
                shared_legs.push(leg(
                    channel,
                    entry.side(),
                    entry.yes_settlement_value_dollars(),
                    entry.event_ticker(),
                    entry.market_ticker(),
                )?);
            }
            let mut events = Vec::with_capacity(m.rfqs_count().max(1));
            for (child_idx, entry) in m.rfqs().enumerate() {
                let entry = entry.map_err(|refusal| refused(channel, refusal))?;
                let qty = contracts(channel, entry.contracts_fp())?;
                let target_cost = dollars(channel, entry.target_cost_dollars())?;
                let mut child_legs = Vec::with_capacity(entry.leg_indices_count());
                for index in entry.leg_indices() {
                    let raw_idx = index.index();
                    let leg_pos = usize::try_from(raw_idx)
                        .map_err(|_| err(format!("sbe rfq_batch_created negative leg index {raw_idx}")))?;
                    let leg = shared_legs.get(leg_pos).ok_or_else(|| {
                        err(format!(
                            "sbe rfq_batch_created leg index {leg_pos} >= shared_legs {}",
                            shared_legs.len()
                        ))
                    })?;
                    child_legs.push(leg.clone());
                }
                let ticker = if entry.market_ticker().is_empty() { entry.event_ticker() } else { entry.market_ticker() };
                let child_u32 = u32::try_from(child_idx)
                    .map_err(|_| err("sbe rfq_batch_created child index overflow".into()))?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(ticker),
                    rfq_id: entry.id().to_owned(),
                    action: RfqAction::Created,
                    side: None,
                    qty,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_child_index: Some(child_u32),
                        collection_id: non_empty_str(entry.mve_collection_ticker()),
                        allowed_leg_misses,
                        legs: child_legs,
                        target_cost,
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts.clone(),
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_id = m.id();
            batched(&mut events, non_empty_str(batch_id), |batch_opt| Event::RfqSignal {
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
                    sending_ts,
                    ..RfqDetails::default()
                })),
            });
            Ok(events)
        }
        schema::Message::RfqBatchDeleted(m) => {
            let native_ts = native_ts(channel, m.deleted_ts())?;
            let sending_ts = sending_ts_opt(m.sending_ts_ms());
            let mut events = Vec::with_capacity(m.rfq_ids_count().max(1));
            for (child_idx, entry) in m.rfq_ids().enumerate() {
                let entry = entry.map_err(|refusal| refused(channel, refusal))?;
                let child_u32 = u32::try_from(child_idx)
                    .map_err(|_| err("sbe rfq_batch_deleted child index overflow".into()))?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(""),
                    rfq_id: entry.rfq_id().to_owned(),
                    action: RfqAction::Deleted,
                    side: None,
                    qty: None,
                    price: None,
                    details: Some(Box::new(RfqDetails {
                        batch_child_index: Some(child_u32),
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts.clone(),
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_id = m.id();
            batched(&mut events, non_empty_str(batch_id), |batch_opt| Event::RfqSignal {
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
                    sending_ts,
                    ..RfqDetails::default()
                })),
            });
            Ok(events)
        }
        schema::Message::BatchQuoteCreated(m) => {
            let native_ts = native_ts(channel, m.created_ts())?;
            let subaccount = optional_integer(channel, m.subaccount())?;
            let sending_ts = sending_ts_opt(m.sending_ts_ms());
            let mut events = Vec::with_capacity(m.quotes_count().max(1));
            for (child_idx, entry) in m.quotes().enumerate() {
                let entry = entry.map_err(|refusal| refused(channel, refusal))?;
                let yes_bid = price(channel, entry.yes_bid_dollars())?;
                let no_bid = price(channel, entry.no_bid_dollars())?;
                let yes_qty = contracts(channel, entry.yes_contracts_offered_fp())?;
                let no_qty = contracts(channel, entry.no_contracts_offered_fp())?;
                let target_cost = dollars(channel, entry.rfq_target_cost_dollars())?;
                let ticker = if entry.market_ticker().is_empty() { entry.event_ticker() } else { entry.market_ticker() };
                let id = if entry.rfq_id().is_empty() { entry.quote_id() } else { entry.rfq_id() };
                let child_u32 = u32::try_from(child_idx)
                    .map_err(|_| err("sbe batch_quote_created child index overflow".into()))?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(ticker),
                    rfq_id: id.to_owned(),
                    action: RfqAction::QuoteCreated,
                    side: None,
                    qty: yes_qty.clone(),
                    price: Some(yes_bid.clone()),
                    details: Some(Box::new(RfqDetails {
                        quote_id: non_empty_str(entry.quote_id()),
                        batch_child_index: Some(child_u32),
                        target_cost,
                        yes_bid: Some(yes_bid),
                        yes_qty,
                        no_bid: Some(no_bid),
                        no_qty,
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts.clone(),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_qid = m.batch_quote_id();
            let batch_opt = non_empty_str(m.rfq_batch_id()).or_else(|| non_empty_str(batch_qid));
            batched(&mut events, batch_opt, |batch_opt| Event::RfqSignal {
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
                    sending_ts,
                    subaccount,
                    ..RfqDetails::default()
                })),
            });
            Ok(events)
        }
        schema::Message::RfqBatchBestQuotes(m) => {
            let native_ts = native_ts(channel, m.updated_ts())?;
            let subaccount = optional_integer(channel, m.subaccount())?;
            let sending_ts = sending_ts_opt(m.sending_ts_ms());
            let mut events = Vec::with_capacity(m.rfqs_count().max(1));
            for (child_idx, entry) in m.rfqs().enumerate() {
                let entry = entry.map_err(|refusal| refused(channel, refusal))?;
                let yes_bid = dollars(channel, entry.yes_bid_dollars())?;
                let no_bid = dollars(channel, entry.no_bid_dollars())?;
                let qty = contracts(channel, entry.contracts_fp())?;
                let yes_qty = contracts(channel, entry.yes_contracts_offered_fp())?;
                let no_qty = contracts(channel, entry.no_contracts_offered_fp())?;
                let target_cost = dollars(channel, entry.rfq_target_cost_dollars())?;
                let ticker = if entry.market_ticker().is_empty() { entry.event_ticker() } else { entry.market_ticker() };
                let child_u32 = u32::try_from(child_idx)
                    .map_err(|_| err("sbe rfq_batch_best_quotes child index overflow".into()))?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(ticker),
                    rfq_id: entry.rfq_id().to_owned(),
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
                        sending_ts: sending_ts.clone(),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_id = m.rfq_batch_id();
            batched(&mut events, non_empty_str(batch_id), |batch_opt| Event::RfqSignal {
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
                    sending_ts,
                    subaccount,
                    ..RfqDetails::default()
                })),
            });
            Ok(events)
        }
        schema::Message::BatchQuoteAccepted(m) => {
            let native_ts = native_ts(channel, m.accepted_ts())?;
            let subaccount = optional_integer(channel, m.subaccount())?;
            let sending_ts = sending_ts_opt(m.sending_ts_ms());
            let side = match schema::MarketSide::of(m.accepted_side()) {
                Some(schema::MarketSide::Yes) => Some(Side::Buy),
                Some(schema::MarketSide::No) => Some(Side::Sell),
                None => return Err(err(format!("sbe batch_quote_accepted side {}", m.accepted_side()))),
            };
            let mut events = Vec::with_capacity(m.quotes_count().max(1));
            for (child_idx, entry) in m.quotes().enumerate() {
                let entry = entry.map_err(|refusal| refused(channel, refusal))?;
                let qty = contracts(channel, entry.contracts_accepted_fp())?;
                let yes_bid = price(channel, entry.yes_bid_dollars())?;
                let no_bid = price(channel, entry.no_bid_dollars())?;
                let yes_qty = contracts(channel, entry.yes_contracts_offered_fp())?;
                let no_qty = contracts(channel, entry.no_contracts_offered_fp())?;
                let target_cost = dollars(channel, entry.rfq_target_cost_dollars())?;
                let ticker = if entry.market_ticker().is_empty() { entry.event_ticker() } else { entry.market_ticker() };
                let id = if entry.rfq_id().is_empty() { entry.quote_id() } else { entry.rfq_id() };
                let child_u32 = u32::try_from(child_idx)
                    .map_err(|_| err("sbe batch_quote_accepted child index overflow".into()))?;
                events.push(Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(ticker),
                    rfq_id: id.to_owned(),
                    action: RfqAction::QuoteAccepted,
                    side,
                    qty,
                    price: Some(yes_bid.clone()),
                    details: Some(Box::new(RfqDetails {
                        quote_id: non_empty_str(entry.quote_id()),
                        batch_child_index: Some(child_u32),
                        target_cost,
                        yes_bid: Some(yes_bid),
                        yes_qty,
                        no_bid: Some(no_bid),
                        no_qty,
                        native_ts: native_ts.clone(),
                        sending_ts: sending_ts.clone(),
                        subaccount,
                        ..RfqDetails::default()
                    })),
                });
            }
            let batch_qid = m.batch_quote_id();
            let batch_opt = non_empty_str(m.rfq_batch_id()).or_else(|| non_empty_str(batch_qid));
            batched(&mut events, batch_opt, |batch_opt| Event::RfqSignal {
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
                    sending_ts,
                    subaccount,
                    ..RfqDetails::default()
                })),
            });
            Ok(events)
        }
        schema::Message::RfqBatchExecuted(m) => {
            let native_ts = native_ts(channel, m.executed_ts())?;
            let subaccount = optional_integer(channel, m.subaccount())?;
            let executed: Vec<&str> = m
                .executed_rfq_ids()
                .map(|entry| entry.map(|entry| entry.rfq_id()))
                .collect::<Result<_, _>>()
                .map_err(|refusal| refused(channel, refusal))?;
            executed_batch(channel, &executed, native_ts, m.sending_ts_ms(), subaccount, m.rfq_batch_id(), m.client_batch_id())
        }
        schema::Message::BatchQuoteExecuted(m) => {
            let native_ts = native_ts(channel, m.executed_ts())?;
            let subaccount = optional_integer(channel, m.subaccount())?;
            let executed: Vec<&str> = m
                .executed_rfq_ids()
                .map(|entry| entry.map(|entry| entry.rfq_id()))
                .collect::<Result<_, _>>()
                .map_err(|refusal| refused(channel, refusal))?;
            executed_batch(channel, &executed, native_ts, m.sending_ts_ms(), subaccount, m.batch_quote_id(), m.rfq_batch_id())
        }
        schema::Message::CfBenchmarksValue(m) => {
            let received_at_ms = m.received_at_ms();
            let value = index_number(m.value_usd(), channel)?;
            let trailing = m.avg60s_data();
            let avg_val = index_number(trailing.value(), channel)?;
            let avg_win_size = trailing.window_size();
            let avg_win_end = trailing.window_end_ts_exclusive();
            // The quarter-hour final-minute average, present only in the minute before a
            // quarter-hour close: over (close - 60 s, close] as it accumulates, each tick's under
            // the statistic of its own count, and the close tick's (60) the whole minute's.
            let mut quarter = Vec::new();
            for entry in m.last60s_windowed_average15min() {
                let window = entry.window();
                let ticks = window.window_size();
                let statistic = crate::relay::quarter_hour_statistic(u64::from(ticks)).ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, format!("a quarter-hour average of {ticks} ticks, more than its minute holds"))
                })?;
                quarter.push((index_number(window.value(), channel)?, window.window_end_ts_exclusive(), statistic));
            }
            let index = m.index_id();
            // The value's own instant is the end of its trailing window (the schema's valueUsd).
            let valid_at = if avg_win_end > 0 {
                Some(unix_millis_instant("cfbenchmarks", avg_win_end))
            } else if received_at_ms > 0 {
                Some(unix_millis_instant("cfbenchmarks", received_at_ms))
            } else {
                None
            };
            let mut events = vec![crate::relay::spot(ORIGIN, CFB_VALUE, index, value, valid_at.clone())?];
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
                )?);
            }
            for (average, end, statistic) in quarter {
                events.push(crate::relay::average(
                    ORIGIN,
                    CFB_VALUE,
                    index,
                    &statistic,
                    average,
                    Some(unix_millis_instant("cfbenchmarks", end)),
                )?);
            }
            Ok(events)
        }
        schema::Message::CfBenchmarksValue5Hz(m) => {
            let value = index_number(m.value_usd(), channel)?;
            let (source_ts_ms, received_at_ms) = (m.source_ts_ms(), m.received_at_ms());
            let valid_at = if source_ts_ms > 0 {
                Some(unix_millis_instant("cfbenchmarks", source_ts_ms))
            } else if received_at_ms > 0 {
                Some(unix_millis_instant("cfbenchmarks", received_at_ms))
            } else {
                None
            };
            Ok(vec![crate::relay::spot(ORIGIN, CFB_VALUE_5HZ, m.index_id(), value, valid_at)?])
        }
        schema::Message::PythValue(m) => {
            let value = index_number(m.value_usd(), channel)?;
            let (source_ts_ms, received_at_ms) = (m.source_ts_ms(), m.received_at_ms());
            let valid_at = if source_ts_ms > 0 {
                Some(unix_millis_instant("pyth", source_ts_ms))
            } else if received_at_ms > 0 {
                Some(unix_millis_instant("pyth", received_at_ms))
            } else {
                None
            };
            Ok(vec![crate::relay::spot(ORIGIN, PYTH_VALUE, m.underlying_ticker(), value, valid_at)?])
        }
    }
}

/// A level's price on its side in units of 10,000 per dollar: as written for a YES level, and
/// for a NO level its YES-space complement, unless the session asked for YES prices.
fn side_units(raw: u16, side: Side, use_yes_price: bool) -> i64 {
    let stated = i64::from(raw);
    match (side, use_yes_price) {
        (Side::Buy, _) | (Side::Sell, true) => stated,
        (Side::Sell, false) => 10_000 - stated,
    }
}

/// One change to a book's level, into `out`, as [`delta`] states it.
#[allow(clippy::too_many_arguments)]
fn delta_book(
    channel: &str,
    raw_price: u16,
    change: i64,
    side: u8,
    ticker: &str,
    sequence: Option<u64>,
    use_yes_price: bool,
    out: &mut BinaryBook,
) -> Result<(), DecodeError> {
    let side = match schema::MarketSide::of(side) {
        Some(schema::MarketSide::Yes) => Side::Buy,
        Some(schema::MarketSide::No) => Side::Sell,
        None => {
            return Err(DecodeError::new(ORIGIN, channel, format!("sbe orderbook delta unknown marketSide {side}")))
        }
    };
    out.states(BinaryStated::Update, "kalshi market", ticker, sequence);
    out.updates.push((
        side,
        LevelOp::AddDelta,
        Figure::from_units(side_units(raw_price, side, use_yes_price), 4),
        Figure::from_units(change, 2),
    ));
    Ok(())
}

/// The book one frame states, read from the schema's integers straight to figures into `out`: a
/// snapshot's levels, or a delta's change, each price 10,000 units per dollar and each size 100 per
/// contract; nothing for any other message. It refuses a frame wherever [`decode_delivery`]
/// refuses its book; a frame of another message it reads for its layout alone.
pub(crate) fn read_books(channel: &str, payload: &[u8], use_yes_price: bool, out: &mut BinaryBook) -> Result<(), DecodeError> {
    let err = |why: String| DecodeError::new(ORIGIN, channel, why);
    match schema::decode(payload).map_err(|refusal| refused(channel, refusal))? {
        schema::Message::OrderbookSnapshot(m) => {
            if presence(channel, m.market_id_present()).is_err() {
                return Err(err(format!(
                    "sbe orderbook snapshot invalid marketIdPresent {}",
                    m.market_id_present()
                )));
            }
            out.states(BinaryStated::Snapshot, "kalshi market", m.market_ticker(), m.seq());
            for level in m.yes_levels() {
                let px_raw = level.price_centicents();
                if px_raw > 10_000 {
                    return Err(err(format!("sbe yesLevels priceCenticents {px_raw} > 10000")));
                }
                out.bids.push((
                    Figure::from_units(side_units(px_raw, Side::Buy, use_yes_price), 4),
                    Figure::from_units(level.quantity_centicontracts(), 2),
                ));
            }
            for level in m.no_levels() {
                let no_px_raw = level.price_centicents();
                if no_px_raw > 10_000 {
                    return Err(err(format!("sbe noLevels priceCenticents {no_px_raw} > 10000")));
                }
                out.asks.push((
                    Figure::from_units(side_units(no_px_raw, Side::Sell, use_yes_price), 4),
                    Figure::from_units(level.quantity_centicontracts(), 2),
                ));
            }
            Ok(())
        }
        schema::Message::OrderbookDelta(m) => delta_book(
            channel,
            m.price_centicents(),
            m.delta_centicontracts(),
            m.side(),
            m.market_ticker(),
            m.seq(),
            use_yes_price,
            out,
        ),
        schema::Message::OwnerOrderbookDelta(m) => delta_book(
            channel,
            m.price_centicents(),
            m.delta_centicontracts(),
            m.side(),
            m.market_ticker(),
            m.seq(),
            use_yes_price,
            out,
        ),
        schema::Message::Trade(_)
        | schema::Message::Ticker(_)
        | schema::Message::Fill(_)
        | schema::Message::UserOrder(_)
        | schema::Message::MarketPosition(_)
        | schema::Message::OrderGroupUpdates(_)
        | schema::Message::RfqCreated(_)
        | schema::Message::RfqDeleted(_)
        | schema::Message::QuoteCreated(_)
        | schema::Message::QuoteAccepted(_)
        | schema::Message::QuoteExecuted(_)
        | schema::Message::RfqBatchCreated(_)
        | schema::Message::RfqBatchDeleted(_)
        | schema::Message::BatchQuoteCreated(_)
        | schema::Message::RfqBatchBestQuotes(_)
        | schema::Message::BatchQuoteAccepted(_)
        | schema::Message::RfqBatchExecuted(_)
        | schema::Message::BatchQuoteExecuted(_)
        | schema::Message::CfBenchmarksValue(_)
        | schema::Message::CfBenchmarksValue5Hz(_)
        | schema::Message::PythValue(_) => Ok(()),
    }
}

/// An executed batch: each executed RFQ, and the batch it belongs to (`primary`, else
/// `secondary`); a batch that executed none is stated as the batch itself.
fn executed_batch(
    channel: &str,
    executed: &[&str],
    native_ts: Option<UtcInstant>,
    sending_ts_ms: i64,
    subaccount: Option<i64>,
    primary: &str,
    secondary: &str,
) -> Result<Vec<Event>, DecodeError> {
    let sending_ts = sending_ts_opt(sending_ts_ms);
    let mut events = Vec::with_capacity(executed.len().max(1));
    for (child_idx, rfq_id) in executed.iter().enumerate() {
        let child_u32 = u32::try_from(child_idx)
            .map_err(|_| DecodeError::new(ORIGIN, channel, "sbe rfq_batch_executed child index overflow"))?;
        events.push(Event::RfqSignal {
            origin: ORIGIN.to_owned(),
            listing: listing(""),
            rfq_id: (*rfq_id).to_owned(),
            action: RfqAction::QuoteExecuted,
            side: None,
            qty: None,
            price: None,
            details: Some(Box::new(RfqDetails {
                batch_child_index: Some(child_u32),
                native_ts: native_ts.clone(),
                sending_ts: sending_ts.clone(),
                subaccount,
                ..RfqDetails::default()
            })),
        });
    }
    let batch_opt = non_empty_str(primary).or_else(|| non_empty_str(secondary));
    batched(&mut events, batch_opt, |batch_opt| Event::RfqSignal {
        origin: ORIGIN.to_owned(),
        listing: listing(""),
        rfq_id: primary.to_owned(),
        action: RfqAction::QuoteExecuted,
        side: None,
        qty: None,
        price: None,
        details: Some(Box::new(RfqDetails {
            batch_id: batch_opt,
            native_ts,
            sending_ts,
            subaccount,
            ..RfqDetails::default()
        })),
    });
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
        out.extend_from_slice(&schema::SCHEMA_ID.to_le_bytes());
        out.extend_from_slice(&schema::VERSION.to_le_bytes());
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

    /// Kalshi's quarter-hour final-minute average is stated under the statistic of its own count:
    /// the close tick's (60) as the whole minute's, an earlier tick's (14) as the average of its
    /// 14 seconds and never as the minute's, and a count the minute cannot hold is refused.
    #[test]
    fn a_quarter_hour_average_is_stated_by_its_own_count() {
        let frame = |ticks: u32| -> Vec<u8> {
            let index = |out: &mut Vec<u8>, units: i64| {
                out.push(0);
                out.extend_from_slice(&units.to_le_bytes());
            };
            let mut out = Vec::new();
            push_header(&mut out, 78, schema::CfBenchmarksValue::TEMPLATE);
            push_delivery(&mut out, 1, 2, 1_797_223_441_000, 0);
            out.extend_from_slice(&1_797_223_441_000i64.to_le_bytes());
            index(&mut out, 4_716_857_000_000);
            index(&mut out, 4_716_900_000_000);
            out.extend_from_slice(&60u32.to_le_bytes());
            out.extend_from_slice(&1_797_223_381_000i64.to_le_bytes());
            out.extend_from_slice(&1_797_223_441_000i64.to_le_bytes());
            out.extend_from_slice(&29u16.to_le_bytes());
            out.extend_from_slice(&1u32.to_le_bytes());
            index(&mut out, 4_716_857_000_000);
            out.extend_from_slice(&ticks.to_le_bytes());
            out.extend_from_slice(&1_797_223_440_000i64.to_le_bytes());
            out.extend_from_slice(&1_797_223_441_000i64.to_le_bytes());
            push_utf8(&mut out, "BRTI");
            push_utf8(&mut out, "{}");
            out
        };
        let labels = |ticks: u32| -> Vec<String> {
            decode_sbe("ws/v2", "k", 9, &frame(ticks))
                .expect("a CF value")
                .into_iter()
                .filter_map(|event| if let Event::StreamTick { stream_label, .. } = event { Some(stream_label) } else { None })
                .collect()
        };
        assert!(labels(60).iter().any(|label| label == crate::relay::QUARTER_HOUR_60_OPEN_CLOSED));
        let partial = labels(14);
        assert!(partial.iter().any(|label| label == "trailing_mean 14 start_open_end_closed quarter_hour round 8"));
        assert!(!partial.iter().any(|label| label == crate::relay::QUARTER_HOUR_60_OPEN_CLOSED));
        assert!(decode_sbe("ws/v2", "k", 9, &frame(61)).is_err());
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
            push_header(&mut fill, 121, schema::Fill::TEMPLATE);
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
            push_header(&mut order, 173, schema::UserOrder::TEMPLATE);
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
            push_header(&mut position, 105, schema::MarketPosition::TEMPLATE);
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
        push_header(&mut trade, 68, schema::Trade::TEMPLATE);
        push_delivery(&mut trade, 2, 77, 1_796_957_000_050, 0);
        trade.extend_from_slice(&250i64.to_le_bytes()); // 2.50 contracts
        trade.extend_from_slice(&1_796_957_000_000i64.to_le_bytes());
        trade.extend_from_slice(&4_325u16.to_le_bytes()); // $0.4325
        trade.push(1); // YES
        trade.push(0); // not block
        trade.extend_from_slice(&[0x12u8; 16]);
        push_utf8(&mut trade, "KXBTC-26DEC-T100K");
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
        push_header(&mut delta, 75, schema::OrderbookDelta::TEMPLATE);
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
        push_header(&mut delta, 75, schema::OrderbookDelta::TEMPLATE);
        push_delivery(&mut delta, 1, 99, 1_796_957_000_000, 0);
        delta.extend_from_slice(&1u64.to_le_bytes()); // clock
        delta.extend_from_slice(&[0u8; 16]); // market_id
        delta.extend_from_slice(&3_800u16.to_le_bytes()); // NO price $0.38 -> YES ask $0.62
        delta.extend_from_slice(&(-150i64).to_le_bytes()); // -1.50 contracts
        delta.push(2); // NO
        delta.extend_from_slice(&1_796_957_000_000i64.to_le_bytes());
        push_utf8(&mut delta, "KXBTC-26DEC-T100K");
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
        push_header(&mut cfb, 57, schema::CfBenchmarksValue5Hz::TEMPLATE);
        push_delivery(&mut cfb, 2, 1, 1_796_957_000_000, 0);
        cfb.extend_from_slice(&1_796_956_999_800i64.to_le_bytes()); // sourceTsMs
        cfb.extend_from_slice(&1_796_956_999_900i64.to_le_bytes()); // receivedAtMs
        cfb.push(0); // Decimal8
        cfb.extend_from_slice(&262_530_000i64.to_le_bytes()); // 2.62530000
        push_utf8(&mut cfb, "NEARUSD_RTI");
        push_utf8(&mut cfb, "{}");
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

    /// The socket's books read straight from the schema's integers state the figures the events
    /// state as rationals, level for level, in both price modes (a level of no size the event
    /// leaves out, and the ladder drops it from the integers too).
    #[test]
    fn books_from_the_schema_integers_equal_the_events_figures() {
        let mut snapshot = Vec::new();
        push_header(&mut snapshot, 57, schema::OrderbookSnapshot::TEMPLATE);
        push_delivery(&mut snapshot, 3, 41, 1_796_957_000_000, 0);
        snapshot.extend_from_slice(&9u64.to_le_bytes()); // clock
        snapshot.push(1); // marketIdPresent
        snapshot.extend_from_slice(&[0x5a; 16]);
        snapshot.extend_from_slice(&10u16.to_le_bytes());
        snapshot.extend_from_slice(&3u32.to_le_bytes());
        for (price, qty) in [(4_300u16, 1_250i64), (4_200, 0), (100, 7)] {
            snapshot.extend_from_slice(&price.to_le_bytes());
            snapshot.extend_from_slice(&qty.to_le_bytes());
        }
        snapshot.extend_from_slice(&10u16.to_le_bytes());
        snapshot.extend_from_slice(&2u32.to_le_bytes());
        for (price, qty) in [(5_500u16, 300i64), (10_000, 200)] {
            snapshot.extend_from_slice(&price.to_le_bytes());
            snapshot.extend_from_slice(&qty.to_le_bytes());
        }
        push_utf8(&mut snapshot, "KXBOOK-26DEC-T1");
        let mut change = Vec::new();
        push_header(&mut change, 75, schema::OrderbookDelta::TEMPLATE);
        push_delivery(&mut change, 3, 42, 1_796_957_000_000, 0);
        change.extend_from_slice(&10u64.to_le_bytes());
        change.extend_from_slice(&[0x5a; 16]);
        change.extend_from_slice(&3_800u16.to_le_bytes());
        change.extend_from_slice(&(-150i64).to_le_bytes());
        change.push(2);
        change.extend_from_slice(&1_796_957_000_000i64.to_le_bytes());
        push_utf8(&mut change, "KXBOOK-26DEC-T1");
        let positive = |levels: &[(Figure, Figure)]| -> Vec<(Figure, Figure)> {
            levels.iter().copied().filter(|(_, qty)| qty.sign == std::cmp::Ordering::Greater).collect()
        };
        for use_yes_price in [false, true] {
            let mut book = BinaryBook::default();
            read_books("ws/v2", &snapshot, use_yes_price, &mut book).expect("snapshot book");
            let events = decode_sbe_with_price_mode("ws/v2", "k", 9, &snapshot, use_yes_price).expect("snapshot");
            let [Event::BookSnapshot { listing: stated, bids, asks, sequence, .. }] = events.as_slice() else {
                panic!("one snapshot");
            };
            let figures = |levels: &[BookLevel]| -> Vec<(Figure, Figure)> {
                levels.iter().map(|level| (Figure::of(&level.price), Figure::of(&level.qty))).collect()
            };
            assert_eq!(book.stated, Some(BinaryStated::Snapshot));
            assert_eq!((book.registry.as_bytes(), book.code.as_bytes()), (stated.id().registry(), stated.id().code()));
            assert_eq!(book.sequence, *sequence);
            assert_eq!(positive(&book.bids), figures(bids));
            assert_eq!(positive(&book.asks), figures(asks));

            let mut book = BinaryBook::default();
            read_books("ws/v2", &change, use_yes_price, &mut book).expect("delta book");
            let events = decode_sbe_with_price_mode("ws/v2", "k", 9, &change, use_yes_price).expect("delta");
            let [Event::BookUpdates { updates, sequence, .. }] = events.as_slice() else {
                panic!("one batch");
            };
            assert_eq!(book.stated, Some(BinaryStated::Update));
            assert_eq!(book.sequence, *sequence);
            let stated: Vec<_> = updates.iter().map(|u| (u.side, u.op, Figure::of(&u.price), Figure::of(&u.qty))).collect();
            assert!(book.updates == stated);
        }
        // A price past a dollar is refused by both readings.
        let mut bad = snapshot.clone();
        let at = 8 + 57 + 6;
        bad[at..at + 2].copy_from_slice(&10_001u16.to_le_bytes());
        assert!(decode_sbe("ws/v2", "k", 9, &bad).is_err());
        assert!(read_books("ws/v2", &bad, false, &mut BinaryBook::default()).is_err());
    }

    #[test]
    fn sbe_rfq_and_quote_preserve_combo_legs_misses_budget_and_both_sides() {
        let mut rfq = Vec::new();
        push_header(&mut rfq, 95, schema::RfqCreated::TEMPLATE);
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
        push_header(&mut batch, 77, schema::RfqBatchCreated::TEMPLATE);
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
        push_header(&mut qm, 160, schema::QuoteCreated::TEMPLATE);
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
