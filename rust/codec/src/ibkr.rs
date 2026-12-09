//! Strict IBKR TWS v228 protobuf wire decoder (`[4-byte BE msg_id][protobuf body]`).
//!
//! Message IDs in TWS API v201+ protobuf framing are `base_id + 200`:
//! - `204` (`4 + 200`): `ErrorMessage`
//! - `209` (`9 + 200`): `NextValidId`
//! - `215` (`15 + 200`): `ManagedAccounts`
//! - `263` (`63 + 200`): `AccountSummary` (tag = AvailableFunds / NetLiquidation / TotalCashValue)
//! - `264` (`64 + 200`): `AccountSummaryEnd`
//! - `261` (`61 + 200`): `Position`
//! - `262` (`62 + 200`): `PositionEnd`

use exact::num::Q;
use view::Event;

use crate::num::{asset, parse_q_str};
use crate::DecodeError;

const ORIGIN: &str = "ibkr";

pub const MSG_ERROR: u32 = 204;
pub const MSG_NEXT_VALID_ID: u32 = 209;
pub const MSG_MANAGED_ACCOUNTS: u32 = 215;
pub const MSG_POSITION: u32 = 261;
pub const MSG_POSITION_END: u32 = 262;
pub const MSG_ACCOUNT_SUMMARY: u32 = 263;
pub const MSG_ACCOUNT_SUMMARY_END: u32 = 264;

/// Decoded IBKR TWS v228 control/session message info useful for the live TWS worker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TwsControl {
    NextValidId(u64),
    ManagedAccounts(String),
    AccountSummaryEnd(u64),
    PositionEnd,
    Error { code: u64, message: String },
    Other(u32),
}

/// Inspect the 4-byte message ID and control fields of a TWS v228 frame.
pub fn inspect_control(payload: &[u8]) -> Result<TwsControl, DecodeError> {
    if payload.len() < 4 {
        return Err(DecodeError::new(ORIGIN, "tws", "TWS frame shorter than 4 bytes"));
    }
    let msg_id = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    let body = &payload[4..];
    match msg_id {
        MSG_NEXT_VALID_ID => {
            let mut order_id: u64 = 0;
            for (field, val) in parse_proto_fields(body)? {
                if field == 1 {
                    if let ProtoVal::Varint(v) = val {
                        order_id = v;
                    }
                }
            }
            Ok(TwsControl::NextValidId(order_id))
        }
        MSG_MANAGED_ACCOUNTS => {
            let mut accounts = String::new();
            for (field, val) in parse_proto_fields(body)? {
                if field == 1 {
                    if let ProtoVal::Bytes(b) = val {
                        accounts = String::from_utf8_lossy(b).into_owned();
                    }
                }
            }
            Ok(TwsControl::ManagedAccounts(accounts))
        }
        MSG_ACCOUNT_SUMMARY_END => {
            let mut req_id: u64 = 0;
            for (field, val) in parse_proto_fields(body)? {
                if field == 1 {
                    if let ProtoVal::Varint(v) = val {
                        req_id = v;
                    }
                }
            }
            Ok(TwsControl::AccountSummaryEnd(req_id))
        }
        MSG_POSITION_END => Ok(TwsControl::PositionEnd),
        MSG_ERROR => {
            let mut code: u64 = 0;
            let mut message = String::new();
            for (field, val) in parse_proto_fields(body)? {
                match (field, val) {
                    (3, ProtoVal::Varint(v)) => code = v,
                    (4, ProtoVal::Bytes(b)) => message = String::from_utf8_lossy(b).into_owned(),
                    _ => {}
                }
            }
            Ok(TwsControl::Error { code, message })
        }
        other => Ok(TwsControl::Other(other)),
    }
}

/// Encode a TWS v228 `ReqAccountSummary` (msg_id = 62 + 200 = 262) protobuf frame requesting
/// AvailableFunds, NetLiquidation, and TotalCashValue.
pub fn encode_req_account_summary(req_id: u32) -> Vec<u8> {
    let mut out = Vec::with_capacity(64);
    out.extend_from_slice(&(62u32 + 200).to_be_bytes());
    // field 1: reqId (varint)
    out.push(0x08);
    encode_varint(u64::from(req_id), &mut out);
    // field 2: group = "All"
    encode_str_field(2, "All", &mut out);
    // field 3: tags
    encode_str_field(3, "AvailableFunds,NetLiquidation,TotalCashValue", &mut out);
    out
}

/// Encode a TWS v228 `ReqPositions` (msg_id = 61 + 200 = 261) frame.
pub fn encode_req_positions() -> Vec<u8> {
    (61u32 + 200).to_be_bytes().to_vec()
}

pub fn decode(channel: &str, account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    if payload.len() < 4 {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "TWS frame shorter than 4-byte message ID",
        ));
    }
    let msg_id = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    let body = &payload[4..];
    match msg_id {
        MSG_ACCOUNT_SUMMARY => {
            let mut acct = account.to_owned();
            let mut tag = String::new();
            let mut value_str = String::new();
            let mut currency = String::new();
            for (field, val) in parse_proto_fields(body)? {
                match (field, val) {
                    (2, ProtoVal::Bytes(b)) => acct = String::from_utf8_lossy(b).into_owned(),
                    (3, ProtoVal::Bytes(b)) => tag = String::from_utf8_lossy(b).into_owned(),
                    (4, ProtoVal::Bytes(b)) => value_str = String::from_utf8_lossy(b).into_owned(),
                    (5, ProtoVal::Bytes(b)) => currency = String::from_utf8_lossy(b).into_owned(),
                    _ => {}
                }
            }
            if tag == "AvailableFunds" && !value_str.is_empty() && !currency.is_empty() {
                let amount = parse_q_str(ORIGIN, channel, "AvailableFunds", &value_str)?;
                return Ok(vec![Event::BalanceAttested {
                    origin: ORIGIN.to_owned(),
                    account: acct,
                    asset: asset(&currency),
                    balance: amount.clone(),
                    available: amount,
                    hold: Q::zero(),
                }]);
            }
            Ok(Vec::new())
        }
        MSG_ERROR
        | MSG_NEXT_VALID_ID
        | MSG_MANAGED_ACCOUNTS
        | MSG_POSITION
        | MSG_POSITION_END
        | MSG_ACCOUNT_SUMMARY_END => Ok(Vec::new()),
        _ => Ok(Vec::new()),
    }
}

enum ProtoVal<'a> {
    Varint(u64),
    Bytes(&'a [u8]),
    Fixed64,
    Fixed32,
}

fn parse_proto_fields(mut data: &[u8]) -> Result<Vec<(u32, ProtoVal<'_>)>, DecodeError> {
    let mut out = Vec::new();
    while !data.is_empty() {
        let (tag, rest) = read_varint(data)?;
        data = rest;
        let field_num = u32::try_from(tag >> 3)
            .map_err(|_| DecodeError::new(ORIGIN, "tws", "protobuf field number overflow"))?;
        let wire_type = tag & 0x07;
        match wire_type {
            0 => {
                let (v, rest) = read_varint(data)?;
                data = rest;
                out.push((field_num, ProtoVal::Varint(v)));
            }
            1 => {
                if data.len() < 8 {
                    return Err(DecodeError::new(ORIGIN, "tws", "truncated fixed64"));
                }
                data = &data[8..];
                out.push((field_num, ProtoVal::Fixed64));
            }
            2 => {
                let (len, rest) = read_varint(data)?;
                let len = usize::try_from(len)
                    .map_err(|_| DecodeError::new(ORIGIN, "tws", "bytes length overflow"))?;
                if rest.len() < len {
                    return Err(DecodeError::new(ORIGIN, "tws", "truncated protobuf bytes"));
                }
                let (slice, tail) = rest.split_at(len);
                data = tail;
                out.push((field_num, ProtoVal::Bytes(slice)));
            }
            5 => {
                if data.len() < 4 {
                    return Err(DecodeError::new(ORIGIN, "tws", "truncated fixed32"));
                }
                data = &data[4..];
                out.push((field_num, ProtoVal::Fixed32));
            }
            other => {
                return Err(DecodeError::new(
                    ORIGIN,
                    "tws",
                    format!("unsupported protobuf wire type {other}"),
                ))
            }
        }
    }
    Ok(out)
}

fn read_varint(data: &[u8]) -> Result<(u64, &[u8]), DecodeError> {
    let mut val: u64 = 0;
    let mut shift: u32 = 0;
    for (idx, &b) in data.iter().enumerate() {
        if shift >= 64 {
            return Err(DecodeError::new(ORIGIN, "tws", "varint overflow"));
        }
        val |= u64::from(b & 0x7F) << shift;
        if (b & 0x80) == 0 {
            return Ok((val, &data[idx + 1..]));
        }
        shift += 7;
    }
    Err(DecodeError::new(ORIGIN, "tws", "truncated varint"))
}

fn encode_varint(mut val: u64, out: &mut Vec<u8>) {
    loop {
        let low = u8::try_from(val & 0x7F).expect("7 bits fit u8");
        val >>= 7;
        if val == 0 {
            out.push(low);
            break;
        }
        out.push(low | 0x80);
    }
}

fn encode_str_field(field_num: u32, text: &str, out: &mut Vec<u8>) {
    let tag = (u64::from(field_num) << 3) | 2;
    encode_varint(tag, out);
    encode_varint(u64::try_from(text.len()).expect("len fits u64"), out);
    out.extend_from_slice(text.as_bytes());
}
