//! Pure declarative loader for `rows/sources/<origin>.json` venue term files.
//!
//! Emits canonical [`view::Event::VenueTermDeclared`] events carrying each term's archived
//! document SHA-256 digest, verbatim passage (`from..through`), and `[effective_from, effective_until)`
//! UTC validity window so document-stated venue terms enter [`view::View`] through the exact same
//! event path as live payload terms. Zero compiled catalog, zero runtime schema interpreter.

use std::fs;
use std::path::{Path, PathBuf};

use exact::amount::Rounding;
use exact::num::{PosQ, Sign, Q};
use exact::schema::Digest;
use serde_json::Value;
use view::{
    ContractSpecRule, Event, FeeFormulaSpec, OrderEndpointConfig, OrderEndpointRule,
    OrderFeeFoldSpec, OrderTransport, RateSource, RebateSpec, RebateTiming, TermCitation,
    TermCondition, TermRole, TermScope, VenueTermRecord, VenueTermRule,
};

use crate::num::{parse_q_value, parse_rfc3339};
use crate::DecodeError;

fn parse_hex_digest(origin: &str, field: &str, hex: &str) -> Result<Digest, DecodeError> {
    Digest::from_lower_hex(hex.as_bytes()).ok_or_else(|| {
        DecodeError::new(
            origin,
            "venue/terms",
            format!("{field} must be 64 lower-hex chars"),
        )
    })
}

fn parse_pos_q(origin: &str, field: &str, v: &Value) -> Result<PosQ, DecodeError> {
    let q = parse_q_value(origin, "venue/terms", field, v)?;
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Ok(size),
        Q::Zero | Q::Of { sign: Sign::Neg, .. } => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("{field} must be strictly positive"),
        )),
    }
}

fn parse_rounding(origin: &str, field: &str, s: &str) -> Result<Rounding, DecodeError> {
    match s {
        "up" => Ok(Rounding::Up),
        "down" => Ok(Rounding::Down),
        "half_up" => Ok(Rounding::HalfUp),
        "half_even" => Ok(Rounding::HalfEven),
        other => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("unsupported rounding {other:?} in {field}"),
        )),
    }
}

fn parse_rate_source(origin: &str, v: &Value) -> Result<RateSource, DecodeError> {
    let obj = v
        .as_object()
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rate must be an object"))?;
    let src = obj
        .get("source")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rate missing source"))?;
    match src {
        "const" => {
            let val = obj
                .get("value")
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "const rate missing value"))?;
            Ok(RateSource::Const(parse_q_value(
                origin,
                "venue/terms",
                "rate.value",
                val,
            )?))
        }
        "listing_param" => {
            let p = obj
                .get("param")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "listing_param missing param")
                })?;
            Ok(RateSource::ListingParam(p.to_owned()))
        }
        "listing_param_scaled" => {
            let p = obj
                .get("param")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "listing_param_scaled missing param")
                })?;
            let f = obj.get("factor").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "listing_param_scaled missing factor")
            })?;
            Ok(RateSource::ListingParamScaled {
                param: p.to_owned(),
                factor: parse_q_value(origin, "venue/terms", "rate.factor", f)?,
            })
        }
        "account_param" => {
            let p = obj
                .get("param")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "account_param missing param")
                })?;
            Ok(RateSource::AccountParam(p.to_owned()))
        }
        other => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("unsupported rate source {other:?}"),
        )),
    }
}

fn parse_scope(origin: &str, v: &Value) -> Result<TermScope, DecodeError> {
    let obj = v
        .as_object()
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "scope must be an object"))?;
    let role = match obj.get("role") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => match s.as_str() {
            "taker" => Some(TermRole::Taker),
            "maker" => Some(TermRole::Maker),
            other => {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("unsupported scope role {other:?}"),
                ))
            }
        },
        Some(_) => {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                "scope.role must be string or null",
            ))
        }
    };
    let mut when = Vec::new();
    if let Some(arr) = obj.get("when").and_then(Value::as_array) {
        for item in arr {
            let term = item
                .get("term")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "when item missing term"))?;
            let vals_arr = item
                .get("in")
                .and_then(Value::as_array)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "when item missing in"))?;
            let mut values = Vec::with_capacity(vals_arr.len());
            for sv in vals_arr {
                let s = sv.as_str().ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "when.in entries must be strings")
                })?;
                values.push(s.to_owned());
            }
            when.push(TermCondition {
                term: term.to_owned(),
                values,
            });
        }
    }
    Ok(TermScope { role, when })
}

fn parse_rule(origin: &str, v: &Value) -> Result<VenueTermRule, DecodeError> {
    let obj = v
        .as_object()
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rule must be an object"))?;
    let kind = obj
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rule missing kind"))?;
    match kind {
        "fee_formula" => {
            let formula = obj
                .get("formula")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "fee_formula missing formula"))?;
            let spec = match formula {
                "zero" => FeeFormulaSpec::Zero,
                "quadratic" => {
                    let rate = parse_rate_source(
                        origin,
                        obj.get("rate").ok_or_else(|| {
                            DecodeError::new(origin, "venue/terms", "quadratic missing rate")
                        })?,
                    )?;
                    let trade_rounding = match obj.get("trade_rounding") {
                        None | Some(Value::Null) => None,
                        Some(tr) => {
                            let mode = tr
                                .get("mode")
                                .and_then(Value::as_str)
                                .ok_or_else(|| {
                                    DecodeError::new(
                                        origin,
                                        "venue/terms",
                                        "trade_rounding missing mode",
                                    )
                                })?;
                            let qv = tr.get("quantum").ok_or_else(|| {
                                DecodeError::new(
                                    origin,
                                    "venue/terms",
                                    "trade_rounding missing quantum",
                                )
                            })?;
                            Some((
                                parse_rounding(origin, "trade_rounding.mode", mode)?,
                                parse_pos_q(origin, "trade_rounding.quantum", qv)?,
                            ))
                        }
                    };
                    FeeFormulaSpec::Quadratic {
                        rate,
                        trade_rounding,
                    }
                }
                "notional" => {
                    let rate = parse_rate_source(
                        origin,
                        obj.get("rate").ok_or_else(|| {
                            DecodeError::new(origin, "venue/terms", "notional missing rate")
                        })?,
                    )?;
                    let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "notional missing rounding")
                    })?;
                    let qv = obj.get("quantum").ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "notional missing quantum")
                    })?;
                    FeeFormulaSpec::Notional {
                        rate,
                        rounding: parse_rounding(origin, "rounding", r_str)?,
                        quantum: parse_pos_q(origin, "quantum", qv)?,
                    }
                }
                "per_contract" => {
                    let rate = parse_rate_source(
                        origin,
                        obj.get("rate").ok_or_else(|| {
                            DecodeError::new(origin, "venue/terms", "per_contract missing rate")
                        })?,
                    )?;
                    let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "per_contract missing rounding")
                    })?;
                    let qv = obj.get("quantum").ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "per_contract missing quantum")
                    })?;
                    FeeFormulaSpec::PerContract {
                        rate,
                        rounding: parse_rounding(origin, "rounding", r_str)?,
                        quantum: parse_pos_q(origin, "quantum", qv)?,
                    }
                }
                "min_ticket_per_contract" => {
                    let rate = parse_rate_source(
                        origin,
                        obj.get("rate").ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "min_ticket_per_contract missing rate",
                            )
                        })?,
                    )?;
                    let min_fee = parse_q_value(
                        origin,
                        "venue/terms",
                        "min_fee",
                        obj.get("min_fee").ok_or_else(|| {
                            DecodeError::new(origin, "venue/terms", "missing min_fee")
                        })?,
                    )?;
                    let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "missing rounding")
                    })?;
                    let qv = obj.get("quantum").ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "missing quantum")
                    })?;
                    FeeFormulaSpec::MinTicketPerContract {
                        rate,
                        min_fee,
                        rounding: parse_rounding(origin, "rounding", r_str)?,
                        quantum: parse_pos_q(origin, "quantum", qv)?,
                    }
                }
                "min_ticket_notional" => {
                    let rate = parse_rate_source(
                        origin,
                        obj.get("rate").ok_or_else(|| {
                            DecodeError::new(origin, "venue/terms", "missing rate")
                        })?,
                    )?;
                    let min_fee = parse_q_value(
                        origin,
                        "venue/terms",
                        "min_fee",
                        obj.get("min_fee").ok_or_else(|| {
                            DecodeError::new(origin, "venue/terms", "missing min_fee")
                        })?,
                    )?;
                    let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "missing rounding")
                    })?;
                    let qv = obj.get("quantum").ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "missing quantum")
                    })?;
                    FeeFormulaSpec::MinTicketNotional {
                        rate,
                        min_fee,
                        rounding: parse_rounding(origin, "rounding", r_str)?,
                        quantum: parse_pos_q(origin, "quantum", qv)?,
                    }
                }
                "flat_ticket" => {
                    let fee = parse_q_value(
                        origin,
                        "venue/terms",
                        "fee",
                        obj.get("fee").ok_or_else(|| {
                            DecodeError::new(origin, "venue/terms", "flat_ticket missing fee")
                        })?,
                    )?;
                    FeeFormulaSpec::FlatTicket { fee }
                }
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported fee formula {other:?}"),
                    ))
                }
            };
            Ok(VenueTermRule::FeeFormula(spec))
        }
        "order_fee_fold" => {
            let mode = obj
                .get("mode")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "order_fee_fold missing mode"))?;
            let spec = match mode {
                "per_fill" => OrderFeeFoldSpec::PerFill,
                "fee_accumulator" => OrderFeeFoldSpec::FeeAccumulator,
                "cumulative_cap" => {
                    let r_str = obj.get("rounding").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "cumulative_cap missing rounding")
                    })?;
                    let qv = obj.get("quantum").ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "cumulative_cap missing quantum")
                    })?;
                    let empirical = obj
                        .get("empirical_buy_per_price_level")
                        .and_then(Value::as_bool)
                        .ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "cumulative_cap missing empirical_buy_per_price_level bool",
                            )
                        })?;
                    OrderFeeFoldSpec::CumulativeCap {
                        rounding: parse_rounding(origin, "rounding", r_str)?,
                        quantum: parse_pos_q(origin, "quantum", qv)?,
                        empirical_buy_per_price_level: empirical,
                    }
                }
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported order_fee_fold mode {other:?}"),
                    ))
                }
            };
            Ok(VenueTermRule::OrderFeeFold(spec))
        }
        "rebate" => {
            let rate = parse_q_value(
                origin,
                "venue/terms",
                "rebate.rate",
                obj.get("rate")
                    .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rebate missing rate"))?,
            )?;
            let r_str = obj
                .get("rounding")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rebate missing rounding"))?;
            let qv = obj
                .get("quantum")
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rebate missing quantum"))?;
            let timing_str = obj
                .get("timing")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(origin, "venue/terms", "rebate missing timing"))?;
            let timing = match timing_str {
                "in_arrears_daily" => RebateTiming::InArrearsDaily,
                "at_fill" => RebateTiming::AtFill,
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported rebate timing {other:?}"),
                    ))
                }
            };
            Ok(VenueTermRule::Rebate(RebateSpec {
                rate,
                rounding: parse_rounding(origin, "rebate.rounding", r_str)?,
                quantum: parse_pos_q(origin, "rebate.quantum", qv)?,
                timing,
            }))
        }
        "balance_precision" => {
            let asset = obj
                .get("asset")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "balance_precision missing asset")
                })?;
            let qv = obj.get("quantum").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "balance_precision missing quantum")
            })?;
            Ok(VenueTermRule::BalancePrecision {
                asset: asset.to_owned(),
                quantum: parse_pos_q(origin, "balance_precision.quantum", qv)?,
            })
        }
        "least_fill" => {
            let qv = obj.get("quantum").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "least_fill missing quantum")
            })?;
            Ok(VenueTermRule::LeastFill {
                quantum: parse_pos_q(origin, "least_fill.quantum", qv)?,
            })
        }
        "price_tick" => {
            let qv = obj.get("quantum").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", "price_tick missing quantum")
            })?;
            Ok(VenueTermRule::PriceTick {
                quantum: parse_pos_q(origin, "price_tick.quantum", qv)?,
            })
        }
        "contract_spec" => {
            let is_binary = obj
                .get("is_binary")
                .and_then(Value::as_bool)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "contract_spec missing is_binary")
                })?;
            let full_payout = match obj.get("full_payout") {
                None | Some(Value::Null) => None,
                Some(fp) => Some(parse_q_value(
                    origin,
                    "venue/terms",
                    "contract_spec.full_payout",
                    fp,
                )?),
            };
            let contract_size = match obj.get("contract_size") {
                None | Some(Value::Null) => None,
                Some(cs) => Some(parse_q_value(
                    origin,
                    "venue/terms",
                    "contract_spec.contract_size",
                    cs,
                )?),
            };
            let short_unbounded = obj
                .get("short_unbounded")
                .and_then(Value::as_bool)
                .ok_or_else(|| {
                    DecodeError::new(
                        origin,
                        "venue/terms",
                        "contract_spec missing short_unbounded",
                    )
                })?;
            let admits_sell = obj
                .get("admits_sell")
                .and_then(Value::as_bool)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "contract_spec missing admits_sell")
                })?;
            Ok(VenueTermRule::ContractSpec(ContractSpecRule {
                is_binary,
                full_payout,
                contract_size,
                short_unbounded,
                admits_sell,
            }))
        }
        "order_endpoints" => {
            let transport_str = obj
                .get("transport")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "order_endpoints missing transport")
                })?;
            let transport = match transport_str {
                "http1_tls" => OrderTransport::Http1Tls,
                "tws_proto" => OrderTransport::TwsProto,
                other => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        format!("unsupported order transport {other:?}"),
                    ))
                }
            };
            let default_host = obj
                .get("default_host")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "order_endpoints missing default_host")
                })?
                .to_owned();
            let ack_channel = match obj.get("ack_channel") {
                None | Some(Value::Null) => None,
                Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
                Some(_) => {
                    return Err(DecodeError::new(
                        origin,
                        "venue/terms",
                        "order_endpoints ack_channel must be non-empty string or null",
                    ))
                }
            };
            let mut idempotency_body_keys = Vec::new();
            if let Some(k_arr) = obj.get("idempotency_body_keys").and_then(Value::as_array) {
                for kv in k_arr {
                    let s = kv.as_str().ok_or_else(|| {
                        DecodeError::new(
                            origin,
                            "venue/terms",
                            "idempotency_body_keys entries must be strings",
                        )
                    })?;
                    idempotency_body_keys.push(s.to_owned());
                }
            }
            let arr = obj
                .get("endpoints")
                .and_then(Value::as_array)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", "order_endpoints missing endpoints")
                })?;
            let mut out = Vec::with_capacity(arr.len());
            for ep in arr {
                let method = ep
                    .get("method")
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(origin, "venue/terms", "endpoint missing method"))?;
                let path = ep
                    .get("path")
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(origin, "venue/terms", "endpoint missing path"))?;
                let is_cancel = ep
                    .get("is_cancel")
                    .and_then(Value::as_bool)
                    .ok_or_else(|| {
                        DecodeError::new(origin, "venue/terms", "endpoint missing is_cancel")
                    })?;
                let mut allowed_query_keys = Vec::new();
                if let Some(q_arr) = ep.get("allowed_query_keys").and_then(Value::as_array) {
                    for qk in q_arr {
                        let s = qk.as_str().ok_or_else(|| {
                            DecodeError::new(
                                origin,
                                "venue/terms",
                                "endpoint allowed_query_keys entries must be strings",
                            )
                        })?;
                        allowed_query_keys.push(s.to_owned());
                    }
                }
                out.push(OrderEndpointRule {
                    method: method.to_owned(),
                    path: path.to_owned(),
                    is_cancel,
                    allowed_query_keys,
                });
            }
            Ok(VenueTermRule::OrderEndpoints(OrderEndpointConfig {
                transport,
                default_host,
                ack_channel,
                idempotency_body_keys,
                endpoints: out,
            }))
        }
        other => Err(DecodeError::new(
            origin,
            "venue/terms",
            format!("unsupported rule kind {other:?}"),
        )),
    }
}

/// Decode one venue term JSON file (`rows/sources/<origin>.json`) into canonical
/// [`Event::VenueTermDeclared`] events.
pub fn decode_venue_terms(bytes: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(bytes)
        .map_err(|err| DecodeError::new("terms", "venue/terms", format!("json: {err}")))?;
    let version = val
        .get("schema_version")
        .and_then(Value::as_u64)
        .ok_or_else(|| DecodeError::new("terms", "venue/terms", "missing schema_version"))?;
    if version != 1 {
        return Err(DecodeError::new(
            "terms",
            "venue/terms",
            format!("unsupported schema_version {version}"),
        ));
    }
    let origin = val
        .get("origin")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new("terms", "venue/terms", "missing origin"))?;
    let terms = val
        .get("terms")
        .and_then(Value::as_array)
        .ok_or_else(|| DecodeError::new(origin, "venue/terms", "missing terms array"))?;

    let mut events = Vec::with_capacity(terms.len());
    for t in terms {
        let id = t
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(origin, "venue/terms", "term missing id"))?;
        if id.is_empty() {
            return Err(DecodeError::new(origin, "venue/terms", "empty term id"));
        }
        let effective_from = match t.get("effective_from") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) => Some(parse_rfc3339(origin, s).ok_or_else(|| {
                DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: invalid effective_from {s:?}"),
                )
            })?),
            Some(_) => {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: effective_from must be RFC3339 string or null"),
                ))
            }
        };
        let effective_until = match t.get("effective_until") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) => Some(parse_rfc3339(origin, s).ok_or_else(|| {
                DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: invalid effective_until {s:?}"),
                )
            })?),
            Some(_) => {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: effective_until must be RFC3339 string or null"),
                ))
            }
        };
        let prov_arr = t
            .get("provenance")
            .and_then(Value::as_array)
            .ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", format!("{id}: missing provenance"))
            })?;
        if prov_arr.is_empty() {
            return Err(DecodeError::new(
                origin,
                "venue/terms",
                format!("{id}: provenance must be non-empty"),
            ));
        }
        let mut provenance = Vec::with_capacity(prov_arr.len());
        for c in prov_arr {
            let doc_key = c
                .get("doc_key")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", format!("{id}: citation missing doc_key"))
                })?;
            let sha_str = c
                .get("sha256")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", format!("{id}: citation missing sha256"))
                })?;
            let file = c
                .get("file")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", format!("{id}: citation missing file"))
                })?;
            let from = c
                .get("from")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", format!("{id}: citation missing from"))
                })?;
            let through = c
                .get("through")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(origin, "venue/terms", format!("{id}: citation missing through"))
                })?;
            if from.is_empty() || through.is_empty() {
                return Err(DecodeError::new(
                    origin,
                    "venue/terms",
                    format!("{id}: citation from/through must be non-empty"),
                ));
            }
            provenance.push(TermCitation {
                doc_key: doc_key.to_owned(),
                sha256: parse_hex_digest(origin, "provenance.sha256", sha_str)?,
                file: file.to_owned(),
                from: from.to_owned(),
                through: through.to_owned(),
            });
        }
        let why = t
            .get("why")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(origin, "venue/terms", format!("{id}: missing why")))?;
        let scope = parse_scope(
            origin,
            t.get("scope").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", format!("{id}: missing scope"))
            })?,
        )?;
        let rule = parse_rule(
            origin,
            t.get("rule").ok_or_else(|| {
                DecodeError::new(origin, "venue/terms", format!("{id}: missing rule"))
            })?,
        )?;
        events.push(Event::VenueTermDeclared(VenueTermRecord {
            id: id.to_owned(),
            origin: origin.to_owned(),
            effective_from,
            effective_until,
            provenance,
            why: why.to_owned(),
            scope,
            rule,
        }));
    }
    Ok(events)
}

/// Load and decode one venue term JSON file from disk.
pub fn load_venue_terms_file(path: &Path) -> Result<Vec<Event>, DecodeError> {
    let bytes = fs::read(path).map_err(|err| {
        DecodeError::new(
            "terms",
            "venue/terms",
            format!("read {}: {err}", path.display()),
        )
    })?;
    decode_venue_terms(&bytes)
}

/// Load and decode every `*.json` file under `dir` in deterministic filename order.
pub fn load_venue_terms_dir(dir: &Path) -> Result<Vec<Event>, DecodeError> {
    let entries = fs::read_dir(dir).map_err(|err| {
        DecodeError::new(
            "terms",
            "venue/terms",
            format!("read_dir {}: {err}", dir.display()),
        )
    })?;
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|err| {
            DecodeError::new("terms", "venue/terms", format!("dir entry: {err}"))
        })?;
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) == Some("json") {
            paths.push(path);
        }
    }
    paths.sort();
    let mut all = Vec::new();
    for path in paths {
        let mut evs = load_venue_terms_file(&path)?;
        all.append(&mut evs);
    }
    Ok(all)
}

/// Locate the workspace `rows/sources` directory (`SEMARB_SOURCES_DIR` first, else walking up from
/// `current_dir` / `CARGO_MANIFEST_DIR`).
pub fn locate_sources_dir() -> Option<PathBuf> {
    if let Ok(env_dir) = std::env::var("SEMARB_SOURCES_DIR") {
        let p = PathBuf::from(env_dir);
        if p.is_dir() {
            return Some(p);
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut cur = Some(cwd.as_path());
        while let Some(dir) = cur {
            let cand = dir.join("rows/sources");
            if cand.is_dir() {
                return Some(cand);
            }
            cur = dir.parent();
        }
    }
    let manifest_rel = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    if manifest_rel.is_dir() {
        return Some(manifest_rel);
    }
    None
}
