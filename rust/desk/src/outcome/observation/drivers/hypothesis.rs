//! Bind a listing's fixing and payoff geometry strictly from declared `View`
//! contract metadata and tracked publisher series identifiers — zero hardcoded
//! English phrase-template parsers, zero static venue/ticker lookup tables.
use super::{BTreeMap, BTreeSet, Path, Series};
use crate::outcome::{
    observation::{key, whole, Agreement as ObservedAgreement, ClaimRegions, Closure},
    Resolution,
};
use exact::{
    name::{Quantity, Scoped},
    num::Q,
    schema::ParamValue,
    unit::{Dimension, UnitSpec},
};
use view::{
    terms::{Fixing, Operator, PublishedSeries},
    Listing,
};

pub(in crate::outcome::observation) struct Prediction {
    pub fixing: Fixing,
    pub tail: u64,
    pub running_maximum: Option<(bool, i64)>,
    pub regions: Option<ClaimRegions>,
}

#[derive(Clone)]
struct IndexedSeries {
    series: Series,
    counter_asset: Option<Vec<u8>>,
    publisher_words: Vec<Vec<u8>>,
    observed_window: Option<(u64, Closure)>,
}

/// Pre-indexed lookup over all tracked publisher series for O(1)-per-token
/// metadata binding across the full reachable universe.
pub(in crate::outcome::observation) struct SeriesIndex {
    by_id_lower: BTreeMap<Vec<u8>, Vec<IndexedSeries>>,
}

impl SeriesIndex {
    pub(in crate::outcome::observation) fn build(
        paths: &BTreeMap<Series, Path>,
        units: &BTreeMap<Series, UnitSpec>,
        agreements: &BTreeMap<(Series, i64, Closure), ObservedAgreement>,
    ) -> Self {
        // Infer observed venue trailing-mean windows purely from recorded
        // publisher-vs-venue statistic agreements on the same series.
        let mut windows = BTreeMap::<Series, Vec<(u64, Closure)>>::new();
        for (s, seconds, closure) in agreements.keys() {
            if let Ok(sec) = u64::try_from(*seconds) {
                if sec > 0 {
                    windows.entry(s.clone()).or_default().push((sec, *closure));
                }
            }
        }
        let mut by_id_lower = BTreeMap::<Vec<u8>, Vec<IndexedSeries>>::new();
        for s in paths.keys() {
            let counter_asset = units.get(s).and_then(|u| match u.numerator() {
                Dimension::Asset { asset } => Some(asset.id().code().to_ascii_uppercase()),
                Dimension::Nanoseconds
                | Dimension::Ratio
                | Dimension::Probability
                | Dimension::Count => None,
            });
            let publisher_words = match std::str::from_utf8(&s.publisher.1) {
                Ok(txt) => txt
                    .split_whitespace()
                    .filter(|w| !w.is_empty())
                    .map(|w| w.to_ascii_lowercase().into_bytes())
                    .collect(),
                Err(_) => Vec::new(),
            };
            let observed_window = windows.get(s).and_then(|list| {
                let first_sec = list.first()?.0;
                if !list.iter().all(|(sec, _)| *sec == first_sec) {
                    return None;
                }
                let closure = if list
                    .iter()
                    .any(|(_, c)| *c == Closure::StartClosedEndOpen)
                {
                    Closure::StartClosedEndOpen
                } else {
                    list[0].1
                };
                Some((first_sec, closure))
            });
            by_id_lower
                .entry(s.id.to_ascii_lowercase())
                .or_default()
                .push(IndexedSeries {
                    series: s.clone(),
                    counter_asset,
                    publisher_words,
                    observed_window,
                });
        }
        Self { by_id_lower }
    }

    pub(in crate::outcome::observation) fn is_empty(&self) -> bool {
        self.by_id_lower.is_empty()
    }

    fn lookup_exact(&self, raw_id: &[u8]) -> Option<&IndexedSeries> {
        let list = self.by_id_lower.get(&raw_id.to_ascii_lowercase())?;
        (list.len() == 1).then(|| &list[0])
    }
}

fn field<'a>(listing: &'a Listing, label: &[u8]) -> Option<&'a ParamValue> {
    let mut entries = listing
        .params
        .iter()
        .filter(|p| p.quantity.id().code() == label);
    let value = &entries.next()?.value;
    entries.next().is_none().then_some(value)
}

pub(super) fn named<'a>(listing: &'a Listing, label: &[u8]) -> Option<&'a [u8]> {
    match field(listing, label)? {
        ParamValue::Quantity { quantity } => Some(quantity.id().code()),
        ParamValue::Inline { text, .. } => Some(text.bytes()),
        ParamValue::Asset { asset } => Some(asset.id().code()),
        ParamValue::Scalar { .. }
        | ParamValue::Instant { .. }
        | ParamValue::Flag { .. }
        | ParamValue::Legs { .. }
        | ParamValue::Agreement { .. }
        | ParamValue::Source { .. } => None,
    }
}

fn scalar(listing: &Listing, label: &[u8]) -> Option<Q> {
    let ParamValue::Scalar { value } = field(listing, label)? else {
        return None;
    };
    Some(value.clone())
}

fn instant_param<'a>(listing: &'a Listing, label: &[u8]) -> Option<&'a exact::instant::UtcInstant> {
    let ParamValue::Instant { value } = field(listing, label)? else {
        return None;
    };
    Some(value)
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

fn sampled(
    target: &Series,
    end: &exact::instant::UtcInstant,
    seconds: u64,
    places: Option<u64>,
    closure: Closure,
) -> Option<Fixing> {
    let param_key = |label: &[u8]| key(b"parameter", label);
    let interval = match closure {
        Closure::StartClosedEndOpen => b"start_closed_end_open".as_slice(),
        Closure::StartOpenEndClosed => b"start_open_end_closed".as_slice(),
    };
    let quantity = |label: &[u8]| ParamValue::Quantity {
        quantity: Quantity::of(Scoped::of(b"observation value", label)),
    };
    let count = |n| ParamValue::Scalar {
        value: Q::from_u64(n),
    };
    let Ok(id) = String::from_utf8(target.id.clone()) else {
        return None;
    };
    let mut operators = vec![Operator {
        op: key(b"operator", b"trailing_mean"),
        params: BTreeMap::from([
            (param_key(b"end"), ParamValue::Instant { value: end.clone() }),
            (param_key(b"seconds"), count(seconds)),
            (param_key(b"interval"), quantity(interval)),
        ]),
    }];
    if let Some(places) = places {
        operators.push(Operator {
            op: key(b"operator", b"round"),
            params: BTreeMap::from([
                (param_key(b"places"), count(places)),
                (param_key(b"mode"), quantity(b"nearest")),
            ]),
        });
    }
    Some(Fixing {
        series: PublishedSeries {
            publisher: target.publisher.clone(),
            id,
        },
        operators,
    })
}

/// Parse an exact structured `<seconds>s` duration tag (e.g. `assetPriceTerms.ranges[0].span`).
fn parse_seconds_tag(raw: &[u8]) -> Option<u64> {
    let Ok(text) = std::str::from_utf8(raw) else {
        return None;
    };
    let (digits, "") = text.rsplit_once('s')? else {
        return None;
    };
    let Ok(n) = digits.parse::<u64>() else {
        return None;
    };
    (n > 0).then_some(n)
}

/// Extract rounding places strictly from structured scalar parameters.
fn declared_places(listing: &Listing) -> Option<u64> {
    let mut found = BTreeSet::new();
    for p in &listing.params {
        if matches!(
            p.quantity.id().code(),
            b"price_decimals" | b"custom_strike.round_digits"
        ) {
            let Ok(digits) = whole(&p.value) else {
                return None;
            };
            let Ok(places) = u64::try_from(digits) else {
                return None;
            };
            found.insert(places);
        }
    }
    (found.len() == 1).then(|| found.pop_first()).flatten()
}

/// Split text into whole identifier tokens preserving `.`, `/`, `_`, `-` inside
/// published series identifiers (e.g., `FX.USD/CAD`, `Metal.Index.1OZGOLD/USD`, `SOLUSD_RTI`).
fn identifier_tokens(body: &str) -> impl Iterator<Item = &str> {
    body.split(|c: char| !c.is_alphanumeric() && !matches!(c, '.' | '/' | '_' | '-'))
        .map(|tok| {
            // Strip trailing/leading sentence punctuation `.` or `-` without touching interior delimiters.
            let bytes = tok.as_bytes();
            let mut start = 0;
            let mut end = bytes.len();
            while start < end && matches!(bytes[start], b'.' | b'-' | b'/') {
                start += 1;
            }
            while end > start && matches!(bytes[end - 1], b'.' | b'-' | b'/') {
                end -= 1;
            }
            &tok[start..end]
        })
        .filter(|tok| !tok.is_empty())
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        // classified(wire_fact): RFC 3986 percent-encoding hex digit offset
        b'a'..=b'f' => Some(b - b'a' + 10),
        // classified(wire_fact): RFC 3986 percent-encoding hex digit offset
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Decode RFC 3986 `%XX` sequences (e.g. `Metal.Index.1OZGOLD%2FUSD` -> `Metal.Index.1OZGOLD/USD`).
fn percent_decode_ascii(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0usize;
    // classified(wire_fact): RFC 3986 hex nibble shift
    let nibble_shift = 4_u32;
    // classified(wire_fact): RFC 3986 `%XX` escape length
    let escape_len = 3_usize;
    while i < raw.len() {
        if raw[i] == b'%' && i + escape_len <= raw.len() {
            if let (Some(hi), Some(lo)) = (hex_nibble(raw[i + 1]), hex_nibble(raw[i + 2])) {
                out.push((hi << nibble_shift) | lo);
                i += escape_len;
                continue;
            }
        }
        out.push(raw[i]);
        i += 1;
    }
    out
}

/// Resolve a unique tracked series from structured params or exact whole-token
/// identifier + publisher presence (matching System One's `observed.rs` convention).
fn resolve_series<'a>(listing: &Listing, index: &'a SeriesIndex) -> Option<&'a IndexedSeries> {
    for label in [b"index_symbol".as_slice(), b"underlying_ticker".as_slice()] {
        if let Some(raw) = named(listing, label) {
            return index.lookup_exact(raw);
        }
    }
    // Check explicit settlement_sources URL/code params first if emitted (including
    // RFC 3986 percent-encoded URL path segments like `Metal.Index.1OZGOLD%2FUSD`).
    let mut source_hits: Vec<&IndexedSeries> = Vec::new();
    for p in &listing.params {
        if matches!(
            p.quantity.id().code(),
            b"settlement_sources" | b"settlement_source" | b"settlement source"
        ) {
            let bytes = match &p.value {
                ParamValue::Source { source } => source.id().code(),
                ParamValue::Quantity { quantity } => quantity.id().code(),
                ParamValue::Inline { text, .. } => text.bytes(),
                ParamValue::Scalar { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Agreement { .. } => continue,
            };
            if let Ok(text) = std::str::from_utf8(bytes) {
                for seg in text.split(|c: char| {
                    c.is_whitespace() || matches!(c, '/' | '?' | '&' | '#' | ';' | ',')
                }) {
                    if seg.is_empty() {
                        continue;
                    }
                    let decoded = percent_decode_ascii(seg.as_bytes());
                    if let Some(hit) = index.lookup_exact(&decoded) {
                        if !source_hits.iter().any(|h| h.series == hit.series) {
                            source_hits.push(hit);
                        }
                    }
                }
                for tok in identifier_tokens(text) {
                    if let Some(hit) = index.lookup_exact(tok.as_bytes()) {
                        if !source_hits.iter().any(|h| h.series == hit.series) {
                            source_hits.push(hit);
                        }
                    }
                }
            }
        }
    }
    if source_hits.len() == 1 {
        return Some(source_hits[0]);
    }
    if source_hits.len() > 1 {
        return None;
    }
    // Scan declared governing rule parameters for a unique tracked series identifier
    // accompanied by its publisher's words. Zero English sentence templates.
    let mut id_candidates: Vec<&IndexedSeries> = Vec::new();
    let mut word_set = BTreeSet::<Vec<u8>>::new();
    let mut saw_rule = false;
    for p in &listing.params {
        if !matches!(
            p.quantity.id().code(),
            b"primary rules" | b"secondary rules"
        ) {
            continue;
        }
        let ParamValue::Inline { text, .. } = &p.value else {
            continue;
        };
        let Ok(body) = std::str::from_utf8(text.bytes()) else {
            return None;
        };
        saw_rule = true;
        for tok in identifier_tokens(body) {
            let lower = tok.to_ascii_lowercase().into_bytes();
            if let Some(matches) = index.by_id_lower.get(&lower) {
                for hit in matches {
                    if !id_candidates.iter().any(|h| h.series == hit.series) {
                        id_candidates.push(hit);
                    }
                }
            }
            for sub in tok.split(|c: char| !c.is_alphanumeric()) {
                if !sub.is_empty() {
                    word_set.insert(sub.to_ascii_lowercase().into_bytes());
                }
            }
        }
    }
    if !saw_rule || id_candidates.is_empty() {
        return None;
    }
    let mut confirmed = id_candidates.into_iter().filter(|cand| {
        !cand.publisher_words.is_empty()
            && cand
                .publisher_words
                .iter()
                .all(|w| word_set.contains(w))
    });
    let chosen = confirmed.next()?;
    if confirmed.next().is_some() {
        return None;
    }
    Some(chosen)
}

/// Pure structured metadata binding for listings declaring typed asset-price terms.
fn read_structured_asset_price(
    listing: &Listing,
    index: &SeriesIndex,
    scale: &Q,
) -> Option<Prediction> {
    let kind = named(listing, b"asset_price_market_type")?;
    let sym = named(listing, b"index_symbol")?;
    let indexed = index.lookup_exact(sym)?;
    if let (Some(declared_ccy), Some(series_ccy)) = (
        named(listing, b"asset_price_currency"),
        indexed.counter_asset.as_deref(),
    ) {
        if !declared_ccy.eq_ignore_ascii_case(series_ccy) {
            return None;
        }
    }
    let end = instant_param(listing, b"window_end")
        .or_else(|| instant_param(listing, b"close time"))?;
    let places = declared_places(listing);
    let sides = (
        named(listing, b"long_side_description")?,
        named(listing, b"short_side_description")?,
    );
    let is_up_down = kind == b"ASSET_PRICE_MARKET_TYPE_UP_DOWN";
    if !matches!(sides, (b"Yes", b"No")) && !(is_up_down && matches!(sides, (b"Up", b"Down"))) {
        return None;
    }
    let beginning = || {
        let start = instant_param(listing, b"window_start")?;
        let (Ok(s_ns), Ok(e_ns)) = (super::instant_ns(start), super::instant_ns(end)) else {
            return None;
        };
        // classified(wire_fact): nanoseconds in a millisecond
        let ns_per_ms = 1_000_000_i128;
        if s_ns >= e_ns || s_ns.rem_euclid(ns_per_ms) != 0 {
            return None;
        }
        let Ok(ms) = i64::try_from(s_ns.div_euclid(ns_per_ms)) else {
            return None;
        };
        Some(ms)
    };
    let lower = scalar(listing, b"range_lower");
    let upper = scalar(listing, b"range_upper");
    let strike = scalar(listing, b"strike");
    let mut running_maximum = None;
    let (lo, hi) = match (kind, lower, upper, strike) {
        (b"ASSET_PRICE_MARKET_TYPE_RANGE", low, high, None) => {
            let valid = matches!(
                (named(listing, b"range_kind")?, low.is_some(), high.is_some()),
                (b"ASSET_PRICE_RANGE_KIND_INTERIOR", true, true)
                    | (b"ASSET_PRICE_RANGE_KIND_ABOVE", true, false)
                    | (b"ASSET_PRICE_RANGE_KIND_BELOW", false, true)
            );
            if !valid {
                return None;
            }
            (low, high)
        }
        (b"ASSET_PRICE_MARKET_TYPE_ABOVE_BELOW", None, None, Some(k)) => (Some(k), None),
        (b"ASSET_PRICE_MARKET_TYPE_UP_DOWN", None, None, None) => {
            beginning()?;
            let baseline = scalar(listing, b"price_to_beat")?;
            if !baseline.is_positive() {
                return None;
            }
            (Some(baseline), None)
        }
        (b"ASSET_PRICE_MARKET_TYPE_ONE_TOUCH", None, None, Some(k)) => {
            let upward = match named(listing, b"direction")? {
                b"ASSET_PRICE_DIRECTION_UP" => true,
                b"ASSET_PRICE_DIRECTION_DOWN" => false,
                _ => return None,
            };
            running_maximum = Some((upward, beginning()?));
            if upward {
                (Some(k), None)
            } else {
                (None, Some(k))
            }
        }
        _ => return None,
    };
    // Prefer declared live-window span or observed venue statistic window; fall back to
    // 60s for structured asset-price windows (1s only when explicitly declared).
    // classified(venue_cited): structured asset-price contracts default to 60s trailing window when span omitted
    let default_seconds = 60_u64;
    let (seconds, closure) = if named(listing, b"assetPriceTerms.ranges[0].bucket")
        == Some(b"ASSET_PRICE_BUCKET_1S")
    {
        match named(listing, b"assetPriceTerms.ranges[0].span").and_then(parse_seconds_tag) {
            Some(sec) => (sec, Closure::StartClosedEndOpen),
            None => match indexed.observed_window {
                Some(w) => w,
                None => (default_seconds, Closure::StartClosedEndOpen),
            },
        }
    } else {
        match indexed.observed_window {
            Some(w) => w,
            None => (default_seconds, Closure::StartClosedEndOpen),
        }
    };
    let fixing = sampled(&indexed.series, end, seconds, places, closure)?;
    let regions = binary(scale, lo, hi, true)?;
    Some(Prediction {
        fixing,
        tail: 0,
        running_maximum,
        regions: Some(regions),
    })
}

pub(in crate::outcome::observation) fn read(
    listing: &Listing,
    index: &SeriesIndex,
    has_measured_award: bool,
    full: Option<&Q>,
) -> Option<Prediction> {
    if index.is_empty() {
        return None;
    }
    if let Some(scale) = full {
        return read_structured_asset_price(listing, index, scale);
    }
    if !has_measured_award {
        return None;
    }
    let end = instant_param(listing, b"window_end")
        .or_else(|| instant_param(listing, b"close time"))
        .or_else(|| instant_param(listing, b"occurrence_datetime"))?;
    // Fail closed on multi-day early-closing contracts (e.g. one-touch barriers)
    // unless System One or structured asset_price_market_type establishes the barrier.
    let can_close_early = matches!(
        field(listing, b"can_close_early"),
        Some(ParamValue::Flag { value: true })
    );
    if can_close_early {
        if let Some(open) = instant_param(listing, b"open_time") {
            if let (Ok(open_ns), Ok(end_ns)) = (super::instant_ns(open), super::instant_ns(end)) {
                // classified(estimated_band): 24-hour ceiling distinguishing short terminal windows from multi-day early-closing barriers
                let day_ns: i128 = 86_400_000_000_000;
                if end_ns > open_ns + day_ns {
                    return None;
                }
            }
        }
    }
    let indexed = resolve_series(listing, index)?;
    let places = declared_places(listing);
    let (seconds, closure) = match indexed.observed_window {
        Some(w) => w,
        None => (1, Closure::StartOpenEndClosed),
    };
    let fixing = sampled(&indexed.series, end, seconds, places, closure)?;
    Some(Prediction {
        fixing,
        tail: 0,
        running_maximum: None,
        regions: None,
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
        let record: serde_json::Value =
            serde_json::from_slice(&std::fs::read(root.join(file)).unwrap()).unwrap();
        let payload = serde_json::to_vec(&record["payload"]).unwrap();
        let events = fold
            .codecs()
            .decode("polymarket-us", channel, "", 1, &payload)
            .unwrap();
        let Some(view::Event::ListingDeclared {
            listing,
            constituting_source,
            params,
            legs,
        }) = events.into_iter().next()
        else {
            panic!("missing recorded listing");
        };
        let listing = Listing {
            agreement: listing,
            constituting_source,
            params,
            legs,
            records: Vec::new(),
            obligations: Vec::new(),
        };
        assert_eq!(
            named(&listing, b"long_side_description"),
            Some(long.as_bytes())
        );
        assert_eq!(
            named(&listing, b"short_side_description"),
            Some(short.as_bytes())
        );
        if channel == "rest/events" {
            assert_eq!(
                named(&listing, b"asset_price_currency"),
                Some(b"USD".as_slice())
            );
        }
    }
}
