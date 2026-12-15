//! A predictive reading of the issuer's collection rule while its empirical
//! reading is unresolved. The cash alternatives always come from the settlement.
//! No forecast here adds a payoff to, or prunes a payoff from, the contract.
use super::{BTreeMap, BTreeSet, Path, Series};
use crate::outcome::{
    observation::{key, whole, ClaimRegions},
    Resolution,
};
use exact::{
    name::{Quantity, Scoped},
    num::Q,
    schema::ParamValue,
};
use view::{
    terms::{Fixing, Operator, PublishedSeries},
    Listing,
};

fn number(word: &str) -> Option<u64> {
    match word {
        "a" | "one" => Some(1),
        "sixty" => Some(60),
        value => {
            let Ok(n) = value.parse() else { return None };
            Some(n)
        }
    }
}

pub(in crate::outcome::observation) struct Prediction {
    pub fixing: Fixing,
    pub tail: u64,
    pub running_maximum: Option<(bool, i64)>,
    pub regions: Option<ClaimRegions>,
}

fn field<'a>(listing: &'a Listing, parameter: &[u8]) -> Option<&'a ParamValue> {
    let mut entries = listing
        .params
        .iter()
        .filter(|p| p.quantity.id().code() == parameter);
    let value = &entries.next()?.value;
    entries.next().is_none().then_some(value)
}

pub(super) fn named<'a>(listing: &'a Listing, parameter: &[u8]) -> Option<&'a [u8]> {
    match field(listing, parameter)? {
        ParamValue::Quantity { quantity } => Some(quantity.id().code()),
        ParamValue::Inline { text, .. } => Some(text.bytes()),
        ParamValue::Asset { asset } => Some(asset.id().code()),
        ParamValue::Scalar { .. } | ParamValue::Instant { .. }
        | ParamValue::Flag { .. } | ParamValue::Legs { .. } | ParamValue::Agreement { .. }
        | ParamValue::Source { .. } => None,
    }
}

fn scalar(listing: &Listing, parameter: &[u8]) -> Option<Q> {
    let ParamValue::Scalar { value } = field(listing, parameter)? else {
        return None;
    };
    Some(value.clone())
}

fn binary(full: &Q, lower: Option<Q>, upper: Option<Q>, inclusive: bool) -> Option<ClaimRegions> {
    if !full.is_positive() {
        return None;
    }
    let (knots, inside) = match (lower, upper) {
        (Some(a), Some(b)) if a.compare(&b) == exact::num::Cmp::Less => {
            (vec![a, b], vec![false, true, true, true, false])
        }
        (Some(a), Some(b)) if a == b => (vec![a], vec![false, true, false]),
        (Some(a), None) => (vec![a], vec![false, inclusive, true]),
        (None, Some(b)) => (vec![b], vec![true, inclusive, false]),
        _ => return None,
    };
    let cells = inside
        .into_iter()
        .map(|inside| {
            let amount = if inside { full.clone() } else { Q::zero() };
            vec![Some(Resolution::Determined(amount))]
        })
        .collect();
    Some(ClaimRegions { knots, cells })
}

/// The issuer can describe a grid point either by the point itself or by
/// the strict comparator at its neighbor. Preserve the side of the tie.
fn includes_strike(listing: &Listing, up: bool, strike: &Q, places: u64) -> Option<bool> {
    let ParamValue::Inline { text, .. } = field(listing, b"description")? else {
        return None;
    };
    let Ok(body) = std::str::from_utf8(text.bytes()) else {
        return None;
    };
    let direction = if up { " is above " } else { " is below " };
    let (_, predicate) = body.split_once(direction)?;
    let (price, _) = predicate.split_once(" at any point")?;
    if price == "the price specified in the title" {
        return Some(false);
    }
    let ("", digits) = price.split_once('$')? else {
        return None;
    };
    let Ok(amount) = intake::forecast::number(&digits.replace(',', "")) else {
        return None;
    };
    if amount == *strike {
        return Some(false);
    }
    let Ok(precision) = u32::try_from(places) else {
        return None;
    };
    let Ok(scale) = crate::outcome::observation::ten_pow(precision) else {
        return None;
    };
    let difference = if up {
        strike.sub(&amount)
    } else {
        amount.sub(strike)
    };
    (difference.mul(&scale.to_q()) == Q::one()).then_some(true)
}

pub(in crate::outcome::observation) fn read(
    listing: &Listing,
    paths: &BTreeMap<Series, Path>,
    full: Option<&Q>,
) -> Option<Prediction> {
    let mut texts = Vec::new();
    let mut until = None;
    let mut precision = BTreeSet::new();
    let mut index = None;
    for p in &listing.params {
        match (p.quantity.id().code(), &p.value) {
            (
                b"primary rules" | b"secondary rules" | b"description",
                ParamValue::Inline { text, .. },
            ) => {
                let Ok(body) = std::str::from_utf8(text.bytes()) else {
                    return None;
                };
                texts.push(body.to_ascii_lowercase());
            }
            (b"window_end", ParamValue::Instant { value }) => {
                if until.is_some_and(|prior| prior != value) {
                    return None;
                }
                until = Some(value);
            }
            (b"index_symbol", ParamValue::Quantity { quantity }) => {
                if index.is_some_and(|id| id != quantity.id().code()) {
                    return None;
                }
                index = Some(quantity.id().code());
            }
            (b"price_decimals" | b"custom_strike.round_digits", ParamValue::Scalar { .. }) => {
                let Ok(digits) = whole(&p.value) else {
                    return None;
                };
                let Ok(places) = u64::try_from(digits) else {
                    return None;
                };
                precision.insert(places);
            }
            _ => {}
        }
    }
    let end = until.or_else(|| {
        let ParamValue::Instant { value } = field(listing, b"close time")? else {
            return None;
        };
        Some(value)
    })?;
    // Issuer-native predictions below require the explicitly typed price
    // predicate. Generic measured claims instead supply their own regions.
    if full.is_some() && field(listing, b"asset_price_market_type").is_none() {
        return None;
    }
    let words: Vec<_> = texts
        .iter()
        .flat_map(|body| {
            body.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '%')
                .filter(|word| !word.is_empty())
        })
        .collect();
    let has = |word: &str| words.contains(&word);
    // classified(wire_fact): rest/events_open 104833 and 118231 express the publisher and comparator as sequences of whole words (tests/settlement.json).
    let phrase = |parts: &[&str]| words.windows(parts.len()).any(|s| s == parts);
    let trimmed = has("trimmed") && has("mean");
    let mut spans = BTreeSet::new();
    for pair in words.windows(2) {
        let scale = match pair[1] {
            "seconds" | "second" => 1,
            "minute" | "minutes" => 60,
            _ => continue,
        };
        if let Some(n) = number(pair[0]) {
            spans.insert(n.checked_mul(scale)?);
        }
        if pair[0] == "last" && pair[1] == "minute" {
            spans.insert(scale);
        }
    }
    let mut counts = BTreeSet::new();
    for group in words.windows(3) {
        if group[1] == "decimal" && group[2] == "places" {
            precision.insert(number(group[0])?);
        }
        if group[2] == "prices" {
            if let Some(n) = number(group[0]) {
                counts.insert(n);
            }
        }
    }
    if spans.len() != 1 || precision.len() != 1 {
        return None;
    }
    if !trimmed
        && (!has("average")
            || !(has("before") || has("preceding"))
            || counts != spans
            || !has("nearest")
            || !has("rounded"))
    {
        return None;
    }
    let seconds = spans.pop_first()?;
    let places = precision.pop_first()?;
    let tail = if trimmed {
        let mut percentages = BTreeMap::new();
        for pair in words.windows(2) {
            if let Some((percent, "")) = pair[1].split_once('%') {
                if percentages.insert(pair[0], number(percent)?).is_some() {
                    return None;
                }
            }
        }
        let percent = *percentages.get("top")?;
        // classified(wire_fact): symmetric trimming must retain a nonempty central fraction.
        const HALF_PERCENTAGE: u64 = 50;
        if percentages.get("bottom") != Some(&percent)
            || percent >= HALF_PERCENTAGE
            || percent == 0
            || seconds.checked_mul(percent)? % 100 != 0
        {
            return None;
        }
        seconds * percent / 100
    } else {
        0
    };
    let mut sources = paths.keys().filter(|series| {
        let Ok(id) = std::str::from_utf8(&series.id) else {
            return false;
        };
        let Ok(publisher) = std::str::from_utf8(&series.publisher.1) else {
            return false;
        };
        let name = publisher.to_ascii_lowercase();
        let name: Vec<_> = name.split_whitespace().collect();
        !name.is_empty()
            && phrase(&name)
            && (index == Some(series.id.as_slice()) || has(&id.to_ascii_lowercase()))
    });
    let series = sources.next()?;
    if sources.next().is_some() || index.is_some_and(|id| id != series.id) {
        return None;
    }
    let parameter = |name: &[u8]| key(b"parameter", name);
    let quantity = |code: &[u8]| ParamValue::Quantity {
        quantity: Quantity::of(Scoped::of(b"observation value", code)),
    };
    let count = |n| ParamValue::Scalar {
        value: Q::from_u64(n),
    };
    let Ok(id) = String::from_utf8(series.id.clone()) else {
        return None;
    };
    let fixing = Fixing {
        series: PublishedSeries {
            publisher: series.publisher.clone(),
            id,
        },
        operators: vec![
            Operator {
                op: key(b"operator", b"trailing_mean"),
                params: BTreeMap::from([
                    (
                        parameter(b"end"),
                        ParamValue::Instant { value: end.clone() },
                    ),
                    (parameter(b"seconds"), count(seconds)),
                    (parameter(b"interval"), quantity(b"start_closed_end_open")),
                ]),
            },
            Operator {
                op: key(b"operator", b"round"),
                params: BTreeMap::from([
                    (parameter(b"places"), count(places)),
                    (parameter(b"mode"), quantity(b"nearest")),
                ]),
            },
        ],
    };
    let mut running_maximum = None;
    let mut inclusive = true;
    let mut regions = None;
    let beginning = || {
        let ParamValue::Instant { value } = field(listing, b"window_start")? else {
            return None;
        };
        let (Ok(start), Ok(end)) = (super::instant_ns(value), super::instant_ns(end)) else {
            return None;
        };
        if start >= end || start.rem_euclid(1_000_000) != 0 {
            return None;
        }
        let Ok(ms) = i64::try_from(start.div_euclid(1_000_000)) else {
            return None;
        };
        Some(ms)
    };
    if let Some(scale) = full {
        let exposure = super::exposures().get(series)?;
        let kind = named(listing, b"asset_price_market_type")?;
        if named(listing, b"asset_price_currency")? != exposure.counter.as_bytes()
            || !named(listing, b"asset_symbol")?.eq_ignore_ascii_case(exposure.base.as_bytes())
        {
            return None;
        }
        let sides = (
            named(listing, b"long_side_description")?,
            named(listing, b"short_side_description")?,
        );
        let relative = kind == b"ASSET_PRICE_MARKET_TYPE_UP_DOWN";
        if !matches!(sides, (b"Yes", b"No")) && !(relative && matches!(sides, (b"Up", b"Down"))) {
            return None;
        }
        let lower = scalar(listing, b"range_lower");
        let upper = scalar(listing, b"range_upper");
        let strike = scalar(listing, b"strike");
        let (lo, hi) = match (kind, lower, upper, strike) {
            (b"ASSET_PRICE_MARKET_TYPE_RANGE", low, high, None) => {
                let valid = matches!(
                    (
                        named(listing, b"range_kind")?,
                        low.is_some(),
                        high.is_some()
                    ),
                    (b"ASSET_PRICE_RANGE_KIND_INTERIOR", true, true)
                        | (b"ASSET_PRICE_RANGE_KIND_ABOVE", true, false)
                        | (b"ASSET_PRICE_RANGE_KIND_BELOW", false, true)
                );
                if !valid || has("crosses") {
                    return None;
                }
                (low, high)
            }
            (b"ASSET_PRICE_MARKET_TYPE_ABOVE_BELOW", None, None, Some(k))
                if phrase(&["at", "or", "above"]) && !has("below") =>
            {
                (Some(k), None)
            }
            (b"ASSET_PRICE_MARKET_TYPE_UP_DOWN", None, None, None)
                if phrase(&["settle", "to", "up", "if"])
                    && phrase(&["settle", "to", "down"])
                    && phrase(&["greater", "than", "or", "equal", "to", "the", "price", "at"])
                    && phrase(&["beginning", "and", "at", "the", "end"])
                    && !has("less")
                    && !trimmed =>
            {
                // Use the issuer's stated starting fixing. An exchange spot
                // observation cannot stand in for the preceding rounded mean.
                beginning()?;
                let baseline = scalar(listing, b"price_to_beat")?;
                if !baseline.is_positive() {
                    return None;
                }
                (Some(baseline), None)
            }
            (b"ASSET_PRICE_MARKET_TYPE_ONE_TOUCH", None, None, Some(k))
                if (has("crosses") || has("exceeds")) && has("any") && trimmed =>
            {
                let upward = match named(listing, b"direction")? {
                    b"ASSET_PRICE_DIRECTION_UP" if has("above") && !has("below") => true,
                    b"ASSET_PRICE_DIRECTION_DOWN" if has("below") && !has("above") => false,
                    _ => return None,
                };
                inclusive = includes_strike(listing, upward, &k, places)?;
                running_maximum = Some((upward, beginning()?));
                if upward {
                    (Some(k), None)
                } else {
                    (None, Some(k))
                }
            }
            _ => return None,
        };
        regions = Some(binary(scale, lo, hi, inclusive)?);
    } else if has("crosses") || has("any") && trimmed {
        return None;
    }
    Some(Prediction {
        fixing,
        tail,
        running_maximum,
        regions,
    })
}

#[test]
fn declared_side_text_and_opening_currency_reach_the_prediction_driver() {
    let fold = intake::Fold::declared().expect("declarations");
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/polymarket-us/catalog");
    for (file, channel, long, short) in [
        ("rest_markets_list.json", "rest/markets", "Chargers", "Titans"),
        ("rest_events_price_range.json", "rest/events", "Yes", "No"),
    ] {
        let record: serde_json::Value = serde_json::from_slice(&std::fs::read(root.join(file)).unwrap()).unwrap();
        let payload = serde_json::to_vec(&record["payload"]).unwrap();
        let events = fold.codecs().decode("polymarket-us", channel, "", 1, &payload).unwrap();
        let Some(view::Event::ListingDeclared { listing, constituting_source, params, legs }) =
            events.into_iter().next() else { panic!("missing recorded listing") };
        let listing = Listing {
            agreement: listing, constituting_source, params, legs,
            records: Vec::new(), obligations: Vec::new(),
        };
        assert_eq!(named(&listing, b"long_side_description"), Some(long.as_bytes()));
        assert_eq!(named(&listing, b"short_side_description"), Some(short.as_bytes()));
        if channel == "rest/events" {
            assert_eq!(named(&listing, b"asset_price_currency"), Some(b"USD".as_slice()));
        }
    }
}
