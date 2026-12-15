//! Lossless custody serialization of source-bound native liquidity reservations.
//!
//! Local inventory indices never enter the WAL. Native and canonical route names, exact prices,
//! the authoritative source observation and the complete mirror-term identity survive replay.
//! Fractions use sign and base-2^64 numerator/denominator limbs, without decimal rounding.

use exact::name::{Agreement, Scoped};
use exact::num::{Mag, PosMag, Sign, Q};
use exact::schema::Side;
use serde_json::{json, Value};
use view::liquidity::{
    BookObservation, NativeRouteKey, RecordedLiquidityReservation, RecordedRouteUse,
};
use view::{SharedResourceKey, VenueTermRecord, VenueTermRule, View};

fn limbs(value: &Mag) -> Vec<u64> {
    (0..value.limb_len()).map(|i| value.limb_at(i)).collect()
}

pub fn exact_number(value: &Q) -> Value {
    match value {
        Q::Zero => json!({"negative":false,"numerator":[],"denominator":[1]}),
        Q::Of { sign, size } => json!({"negative":matches!(sign,Sign::Neg),
            "numerator":limbs(size.numer().as_mag()),"denominator":limbs(size.denom().as_mag())}),
    }
}

pub fn read_exact_number(value: &Value) -> Result<Q, String> {
    fn magnitude(value: &Value) -> Result<Mag, String> {
        let words = value
            .as_array()
            .ok_or("invalid_rational_limbs")?
            .iter()
            .map(|v| v.as_u64().ok_or_else(|| "invalid_rational_limb".to_owned()))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Mag::from_limbs(words))
    }
    let negative = value
        .get("negative")
        .and_then(Value::as_bool)
        .ok_or("missing_rational_sign")?;
    let numerator = magnitude(&value["numerator"])?;
    let denominator =
        PosMag::from_mag(magnitude(&value["denominator"])?).ok_or("zero_rational_denominator")?;
    let result = Q::from_ratio(
        if negative { Sign::Neg } else { Sign::Pos },
        numerator,
        denominator,
    );
    if exact_number(&result) != *value {
        return Err("noncanonical_rational_encoding".to_owned());
    }
    Ok(result)
}

fn name(value: &Agreement) -> Value {
    json!({"registry":value.id().registry(),"code":value.id().code()})
}

fn read_name(value: &Value) -> Result<Agreement, String> {
    fn bytes(value: &Value) -> Result<Vec<u8>, String> {
        value
            .as_array()
            .ok_or("invalid_scoped_name")?
            .iter()
            .map(|v| {
                let n = v.as_u64().ok_or("invalid_name_byte")?;
                u8::try_from(n).map_err(|_| "invalid_name_byte".to_owned())
            })
            .collect()
    }
    let registry = bytes(&value["registry"])?;
    let code = bytes(&value["code"])?;
    if registry.is_empty() || code.is_empty() {
        return Err("empty_scoped_name".to_owned());
    }
    Ok(Agreement::of(Scoped::of(&registry, &code)))
}

fn side(value: Side) -> &'static str {
    match value {
        Side::Buy => "buy",
        Side::Sell => "sell",
    }
}
fn read_side(value: &Value) -> Result<Side, String> {
    match value.as_str() {
        Some("buy") => Ok(Side::Buy),
        Some("sell") => Ok(Side::Sell),
        _ => Err("invalid_liquidity_side".to_owned()),
    }
}
fn text(value: &Value, key: &str) -> Result<String, String> {
    value
        .get(key)
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .ok_or_else(|| format!("missing_liquidity_{key}"))
}
fn number(value: &Value, key: &str) -> Result<u64, String> {
    value
        .get(key)
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("invalid_liquidity_{key}"))
}

pub fn native_key(value: &NativeRouteKey) -> Value {
    json!({"origin":value.origin,"listing":name(&value.listing),"side":side(value.side),"price":exact_number(&value.price)})
}
fn read_native(value: &Value) -> Result<NativeRouteKey, String> {
    Ok(NativeRouteKey {
        origin: text(value, "origin")?,
        listing: read_name(&value["listing"])?,
        side: read_side(&value["side"])?,
        price: read_exact_number(&value["price"])?,
    })
}
pub fn resource_key(value: &SharedResourceKey) -> Value {
    json!({"origin":value.origin,"listing":name(&value.canonical_listing),"side":side(value.canonical_side),"price":exact_number(&value.canonical_price)})
}
fn read_resource(value: &Value) -> Result<SharedResourceKey, String> {
    let key = read_native(value)?;
    Ok(SharedResourceKey {
        origin: key.origin,
        canonical_listing: key.listing,
        canonical_side: key.side,
        canonical_price: key.price,
    })
}
pub fn observation(value: &BookObservation) -> Value {
    json!({"origin":value.origin,"listing":name(&value.listing),"stream_id":value.stream_id,
        "epoch":value.epoch,"cut":value.cut,"sequence":value.sequence})
}
fn read_observation(value: &Value) -> Result<BookObservation, String> {
    let sequence = match value.get("sequence") {
        Some(Value::Null) => None,
        Some(v) => Some(v.as_u64().ok_or("invalid_source_sequence")?),
        None => return Err("missing_source_sequence".to_owned()),
    };
    Ok(BookObservation {
        origin: text(value, "origin")?,
        listing: read_name(&value["listing"])?,
        stream_id: number(value, "stream_id")?,
        epoch: number(value, "epoch")?,
        cut: number(value, "cut")?,
        sequence,
    })
}

pub fn mirror_term_identity(term: &VenueTermRecord) -> Result<Value, String> {
    let VenueTermRule::SharedBookMirror(rule) = &term.rule else {
        return Err("reservation_term_is_not_book_mirror".to_owned());
    };
    let provenance = term.provenance.iter().map(|p| {
        let key = crate::provenance::document_key(&p.version.source)?;
        Ok(json!({"doc_key":key,"sha256":p.version.digest.bytes(),
            "file":p.file,"from":p.from,"through":p.through}))
    }).collect::<Result<Vec<_>, String>>()?;
    Ok(json!({"origin":term.origin,"id":term.id,
        "effective_from":term.effective_from.as_ref().map(|t|exact_number(&t.ticks_ns().to_q())),
        "effective_until":term.effective_until.as_ref().map(|t|exact_number(&t.ticks_ns().to_q())),
        "scope":{"role":term.scope.role.map(|r|format!("{r:?}")),
            "conditions":term.scope.when.iter().map(|c|json!({"term":c.term,"values":c.values})).collect::<Vec<_>>()},
        "rule":{"canonical_suffix":rule.canonical_suffix,"mirror_suffix":rule.mirror_suffix,"full_payout":exact_number(&rule.full_payout)},
        "provenance":provenance }))
}

pub fn encode_reservation(reservation: &RecordedLiquidityReservation) -> Result<Value, String> {
    let mut uses = Vec::with_capacity(reservation.uses.len());
    for used in &reservation.uses {
        let mirror = used
            .mirror_term
            .as_ref()
            .map(mirror_term_identity)
            .transpose()?;
        uses.push(json!({"native":native_key(&used.native),"resource":resource_key(&used.resource),
            "observation":observation(&used.observation),"quantity":exact_number(&used.quantity),"mirror_term":mirror}));
    }
    let mut value = json!({"schema":1,"cut":reservation.cut,"uses":uses});
    if let Some(id) = &reservation.solicitation {
        if id.is_empty() || !uses.is_empty() {
            return Err("invalid_bilateral_reservation".into());
        }
        value["solicitation"] = json!(id);
    }
    Ok(value)
}

/// Decode the persisted reservation against the declarations present at the WAL cut. A changed
/// rule with the same textual identifier cannot be substituted for the recorded rule body.
pub fn decode_reservation(
    value: &Value,
    view: &View,
    intent_cut: u64,
) -> Result<RecordedLiquidityReservation, String> {
    if value.get("schema").and_then(Value::as_u64) != Some(1) {
        return Err("unsupported_liquidity_schema".to_owned());
    }
    let cut = number(value, "cut")?;
    if cut > intent_cut {
        return Err("future_liquidity_cut".to_owned());
    }
    let raw = value
        .get("uses")
        .and_then(Value::as_array)
        .ok_or("missing_liquidity_uses")?;
    let mut uses = Vec::with_capacity(raw.len());
    for used in raw {
        let native = read_native(&used["native"])?;
        let resource = read_resource(&used["resource"])?;
        let observation = read_observation(&used["observation"])?;
        let quantity = read_exact_number(&used["quantity"])?;
        if !quantity.is_positive() {
            return Err("nonpositive_liquidity_use".to_owned());
        }
        if observation.cut >= cut
            || observation.origin != resource.origin
            || observation.listing != resource.canonical_listing
        {
            return Err("liquidity_observation_identity_mismatch".to_owned());
        }
        let mirror_term = match used.get("mirror_term") {
            Some(Value::Null) => None,
            Some(identity) => {
                let origin = text(identity, "origin")?;
                let id = text(identity, "id")?;
                let term = view
                    .venue_terms()
                    .get(&(origin, id))
                    .ok_or("missing_recorded_mirror_term")?;
                if mirror_term_identity(term)? != *identity {
                    return Err("recorded_mirror_term_changed".to_owned());
                }
                Some(term.clone())
            }
            None => return Err("missing_mirror_identity_field".to_owned()),
        };
        uses.push(RecordedRouteUse {
            native,
            resource,
            observation,
            quantity,
            mirror_term,
        });
    }
    let solicitation = value.get("solicitation")
        .map(|id| id.as_str().map(str::to_owned).ok_or("invalid_rfq_identity"))
        .transpose()?;
    let reservation = RecordedLiquidityReservation { cut, uses, solicitation };
    if encode_reservation(&reservation)? != *value {
        return Err("noncanonical_liquidity_reservation".to_owned());
    }
    Ok(reservation)
}

/// A legacy intent can lack resource evidence; its cash reserve still survives, and resource
/// admission then reports that missing evidence instead of silently supplying an empty use.
pub fn reservation_from_intent(
    payload: &[u8],
    view: &View,
    intent_cut: u64,
) -> Result<Option<RecordedLiquidityReservation>, String> {
    let payload: Value = serde_json::from_slice(payload).map_err(|e| format!("intent_json:{e}"))?;
    match payload.get("liquidity") {
        Some(value) => decode_reservation(value, view, intent_cut).map(Some),
        None => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn arbitrary_exact_fractions_round_trip_and_ambiguous_encodings_are_refused() {
        let values = [
            Q::zero(),
            Q::one(),
            Q::from_u64_ratio(Sign::Neg, 1, PosMag::from_u64(3).expect("3")),
            Q::from_ratio(
                Sign::Pos,
                Mag::from_limbs(vec![19, u64::MAX, 7]),
                PosMag::from_u64(97).expect("97"),
            ),
        ];
        for value in values {
            assert!(read_exact_number(&exact_number(&value)).expect("roundtrip") == value);
        }
        for bad in [
            json!({"negative":false,"numerator":[1],"denominator":[]}),
            json!({"negative":true,"numerator":[],"denominator":[1]}),
            json!({"negative":false,"numerator":[2],"denominator":[6]}),
        ] {
            assert!(read_exact_number(&bad).is_err());
        }
    }

    #[test]
    fn full_source_identity_survives_wal_and_future_source_is_refused() {
        let listing = Agreement::of(Scoped::of(b"contracts", b"native"));
        let reservation = RecordedLiquidityReservation {
            solicitation: None,
            cut: 8,
            uses: vec![RecordedRouteUse {
                native: NativeRouteKey {
                    origin: "exchange".to_owned(),
                    listing: listing.clone(),
                    side: Side::Buy,
                    price: Q::one(),
                },
                resource: SharedResourceKey {
                    origin: "exchange".to_owned(),
                    canonical_listing: listing.clone(),
                    canonical_side: Side::Buy,
                    canonical_price: Q::one(),
                },
                observation: BookObservation {
                    origin: "exchange".to_owned(),
                    listing,
                    stream_id: 31,
                    epoch: 2,
                    cut: 7,
                    sequence: Some(91),
                },
                quantity: Q::from_u64(3),
                mirror_term: None,
            }],
        };
        let json = encode_reservation(&reservation).expect("encode");
        assert!(decode_reservation(&json, &View::new(), 8).expect("decode") == reservation);
        let mut changed = json.clone();
        changed["uses"][0]["observation"]["cut"] = json!(8);
        assert!(decode_reservation(&changed, &View::new(), 8).is_err());
        assert!(decode_reservation(&json, &View::new(), 7).is_err());
    }
}
