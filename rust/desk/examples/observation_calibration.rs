//! How well the observation head's laws are calibrated on recorded paths.
//!
//! `observation_calibration FRAMES.jsonl...` reads the CF Benchmarks frames Kalshi relayed, as
//! `.agents/tools/cfb_extract.py` writes them from a tape's ledgers, feeds every index's 1 Hz
//! values to the head as its publisher's ticks, and for every index and octave of lead runs the
//! head's trials over the whole path. For each it prints the trials, those the tape did not
//! record whole, and at a set of levels the share of trials whose realized 60-second mean fell at
//! or below the band's upper and lower distribution functions' quantile there. A calibrated band
//! has the upper share at most the level and the lower share at least it.

use desk::outcome::observation::{octave, Head, Series};
use exact::{
    instant::{Precision, UtcInstant},
    name::{Clock, Party, Quantity, Scoped},
    num::{Int, Mag, PosMag, PosQ, Q, Sign},
    schema::ParamValue,
    unit::{Denominator, Dimension, UnitSpec},
};
use serde_json::Value;
use std::collections::BTreeMap;
use view::{
    terms::{Fixing, Operator, PublishedSeries},
    Event,
};

fn instant(ms: i64) -> UtcInstant {
    let sign = if ms < 0 { Sign::Neg } else { Sign::Pos };
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", b"cfbenchmarks")),
        Int::of(sign, Mag::from_u128(u128::from(ms.unsigned_abs()) * 1_000_000)),
        Precision::of(PosMag::from_u64(1_000_000).expect("positive")),
    )
}

fn fixing(index: &str, end_ms: i64) -> Fixing {
    let p = |n: &[u8]| (b"parameter".to_vec(), n.to_vec());
    let name = |code: &[u8]| ParamValue::Quantity {
        quantity: Quantity::of(Scoped::of(b"observation value", code)),
    };
    Fixing {
        series: PublishedSeries {
            publisher: (b"publisher".to_vec(), b"cf benchmarks".to_vec()),
            id: index.to_owned(),
        },
        operators: vec![
            Operator {
                op: (b"operator".to_vec(), b"trailing_mean".to_vec()),
                params: [
                    (p(b"end"), ParamValue::Instant { value: instant(end_ms) }),
                    (p(b"seconds"), ParamValue::Scalar { value: Q::from_u64(60) }),
                    (p(b"interval"), name(b"start_closed_end_open")),
                ]
                .into_iter()
                .collect(),
            },
            Operator {
                op: (b"operator".to_vec(), b"round".to_vec()),
                params: [
                    (p(b"places"), ParamValue::Scalar { value: Q::from_u64(2) }),
                    (p(b"mode"), name(b"nearest")),
                ]
                .into_iter()
                .collect(),
            },
        ],
    }
}

fn main() -> Result<(), String> {
    let files: Vec<String> = std::env::args().skip(1).collect();
    if files.is_empty() {
        return Err("usage: observation_calibration FRAMES.jsonl...".into());
    }
    // Every 1 Hz value, by index and instant.
    let mut values: BTreeMap<String, BTreeMap<i64, Q>> = BTreeMap::new();
    for file in &files {
        let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
        for line in text.lines() {
            let r: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
            if r["t"] != 32 || r["raw"]["type"] != "value" {
                continue;
            }
            let index = r["index"].as_str().ok_or("index")?.to_owned();
            let ms = r["raw"]["time"].as_i64().ok_or("time")?;
            let value = intake::forecast::number(r["raw"]["value"].as_str().ok_or("value")?)?;
            values.entry(index).or_default().insert(ms, value);
        }
    }
    let usd = UnitSpec::of(
        Dimension::Asset {
            asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
        },
        Denominator::One,
        PosQ::one(),
    );
    let mut head = Head::new(&desk::outcome::credal::total_risk());
    let mut last: BTreeMap<String, i64> = BTreeMap::new();
    for (index, path) in &values {
        for (ms, value) in path {
            head.observe(&Event::StreamTick {
                party: Party::of(Scoped::of(b"publisher", b"cf benchmarks")),
                quantity: Quantity::of(Scoped::of(b"cf benchmarks", index.as_bytes())),
                stream_label: index.clone(),
                value: value.clone(),
                unit: usd.clone(),
                valid_at: Some(instant(*ms)),
            })?;
        }
        if let Some(ms) = path.keys().next_back() {
            last.insert(index.clone(), *ms);
        }
    }
    let levels = [0.001, 0.01, 0.05, 0.25, 0.5, 0.75, 0.95, 0.99, 0.999];
    println!("index octave lead_s trials unresolved | level: upper_share lower_share ...");
    for (index, end) in &last {
        let series = Series {
            publisher: (b"publisher".to_vec(), b"cf benchmarks".to_vec()),
            id: index.as_bytes().to_vec(),
        };
        let span_s = head.paths.get(&series).map(|p| p.len()).ok_or("path")?;
        for k in 0..16u32 {
            let lead_ms = if k == 0 { 1000 } else { 3 * (1i64 << (k - 1)) * 1000 };
            if lead_ms / 1000 > i64::try_from(span_s).map_err(|e| e.to_string())? / 2 {
                break;
            }
            // StartClosedEndOpen `[end - 60s, end)` has last second at `end - 1s`: add 1000 ms so
            // the final unpublished second sits `lead_ms` after `end`.
            let calibrated = match head.law(&fixing(index, end + lead_ms + 1000), &instant(*end)) {
                Ok(c) => c,
                Err(why) => {
                    println!("{index} {k} refused: {why}");
                    continue;
                }
            };
            let s = &calibrated.stratum;
            assert_eq!(octave(lead_ms), k);
            let mut line = format!(
                "{index} {k} {} {} {} |",
                lead_ms / 1000,
                s.trials,
                s.unresolved
            );
            for level in levels {
                let (at, upper, lower) = s.shares(level);
                line.push_str(&format!(" {at:.4}: {upper:.4} {lower:.4}"));
            }
            println!("{line}");
        }
    }
    Ok(())
}
