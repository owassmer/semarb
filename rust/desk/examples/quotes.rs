//! `quotes TAPE BLOBS ORIGIN [NAME=VALUE]` prints the top of book a capture holds for every
//! listing of ORIGIN, as of the end of the tape's last run, read from the tape itself: market
//! segments included, so it reads what the capture recorded on the box it runs on. With
//! NAME=VALUE it prints only listings whose declared parameter NAME states VALUE (for example
//! `exchange=FORECASTX`).
//!
//! It folds the last run's records of ORIGIN, with every origin's declarations and governing
//! documents (a listing's terms rest on them) and the run's own boundaries, up to the run's stop
//! (which retires every session's books); other origins' frames are counted and not decoded,
//! since no line here reads them. One JSON line per listing with a
//! quote or a book: its code, best bid and ask with their sizes, the receipt cut and wall time of
//! the quote, the venue's last lifecycle notice for it, and its declared parameters. It sends
//! nothing and reads no key.
use std::path::Path;

use exact::num::Q;
use exact::schema::ParamValue;
use intake::Fold;
use serde_json::{json, Value};
use tape::blob::BlobStore;
use tape::record::{Record, Seq};
use tape::store::TapeReader;

fn decimal(q: &Q) -> String {
    match intake::order_wire::format_q_decimal_ceil(&q.abs(), 6) {
        Ok(text) if q.is_negative() => format!("-{text}"),
        Ok(text) => text,
        Err(reason) => format!("unprintable: {reason}"),
    }
}

fn param(value: &ParamValue) -> Value {
    match value {
        ParamValue::Scalar { value } => json!(decimal(value)),
        ParamValue::Quantity { quantity } => json!(String::from_utf8_lossy(quantity.id().code())),
        ParamValue::Asset { asset } => json!(String::from_utf8_lossy(asset.id().code())),
        ParamValue::Agreement { agreement } => {
            json!(String::from_utf8_lossy(agreement.id().code()))
        }
        ParamValue::Flag { value } => json!(value),
        ParamValue::Instant { .. } => json!("an instant"),
        ParamValue::Legs { items } => json!(format!("{} legs", items.len())),
        ParamValue::Source { source } => json!(String::from_utf8_lossy(source.id().code())),
        ParamValue::Inline { .. } => json!("inline text"),
    }
}

fn main() -> Result<(), String> {
    let usage = "quotes TAPE BLOBS ORIGIN [NAME=VALUE]";
    let mut args = std::env::args().skip(1);
    let dir = args.next().ok_or(usage)?;
    let blobs = args.next().ok_or(usage)?;
    let origin = args.next().ok_or(usage)?;
    let filter = match args.next() {
        Some(pair) => Some(
            pair.split_once('=')
                .map(|(name, value)| (name.to_owned(), value.to_owned()))
                .ok_or(usage)?,
        ),
        None => None,
    };
    let dir = Path::new(&dir);
    // The last run's boundary, read from the permanent records alone.
    let mut boundaries =
        TapeReader::open_with_rolling_limit(dir, 0).map_err(|err| err.to_string())?;
    let mut began = None;
    while let Some(env) = boundaries.read_next().map_err(|err| err.to_string())? {
        if matches!(env.record, Record::Began { .. }) {
            began = Some(env.seq.0);
        }
    }
    let began = began.ok_or("the tape holds no run")?;
    let mut reader = TapeReader::open_at_run_with_rolling_limit(dir, Seq(began), u64::MAX)
        .map_err(|err| err.to_string())?;
    let mut fold = Fold::with_blob_store(BlobStore::new(blobs.into()));
    let (mut folded, mut passed) = (0u64, 0u64);
    while let Some(env) = reader.read_next().map_err(|err| err.to_string())? {
        // A stop retires every session's books: the run's quotes are those it held before it.
        if matches!(env.record, Record::Stopped { .. }) {
            break;
        }
        let keep = match &env.record {
            Record::Frame {
                origin: from,
                channel,
                ..
            } => {
                *from == origin || channel == "venue/terms" || from == "governing-document"
            }
            Record::Began { .. } | Record::Word { .. } => true,
            Record::Stopped { .. } => false,
            Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. } => false,
        };
        if keep {
            folded += 1;
            let _ = fold.take(&env);
        } else {
            passed += 1;
            fold.folded_mut().view.advance(
                env.seq.0,
                view::Stamp {
                    wall_ns: env.stamp.wall_ns,
                    monotonic_ns: env.stamp.monotonic_ns,
                },
            );
        }
    }
    let view = fold.view();
    let market = fold.market();
    let mut printed = 0u64;
    for listing in view
        .listings()
        .iter()
        .filter(|listing| listing.agreement.id().registry() == origin.as_bytes())
    {
        if let Some((name, value)) = &filter {
            let states = listing.params.iter().any(|p| {
                p.quantity.id().code() == name.as_bytes() && param(&p.value) == json!(value)
            });
            if !states {
                continue;
            }
        }
        let quote = market.top(&origin, &listing.agreement);
        let book = market.book(&origin, &listing.agreement);
        if quote.is_none() && book.is_none() {
            continue;
        }
        let level = |level: Option<exact::schema::BookLevel>| {
            level.map(|l| {
                json!({
                    "price": decimal(&l.price),
                    "size": decimal(&l.qty),
                })
            })
        };
        printed += 1;
        println!(
            "{}",
            json!({
                "code": String::from_utf8_lossy(listing.agreement.id().code()),
                "top": quote.map(|q| json!({
                    "bid": level(q.bids.first()), "ask": level(q.asks.first()),
                    "cut": q.cut, "wall_ns": q.updated_at.wall_ns,
                })),
                "book": book.map(|b| json!({
                    "bid": level(b.bids.first()), "ask": level(b.asks.first()),
                })),
                "lifecycle": view.lifecycle(&origin, &listing.agreement).map(|l| l.detail.clone()),
                "params": listing.params.iter().map(|p| (
                    String::from_utf8_lossy(p.quantity.id().code()).into_owned(), param(&p.value),
                )).collect::<std::collections::BTreeMap<_, _>>(),
            })
        );
    }
    eprintln!(
        "quotes: run began {began}; {folded} records folded, {passed} of other origins passed; \
         {printed} listings with a quote or book; state at cut {}",
        view.cut_u64()
    );
    Ok(())
}
