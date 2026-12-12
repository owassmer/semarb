//! Paired fixing forecast before the subject books. Project only the
//! registered physical quote streams; never inspect a derivative price,
//! previous forecast, final, or even whether a market traded.
use exact::name::{Agreement, Scoped};
use intake::Fold;
use latent::factor::surface::{Region, Sample, Series, Window};
use serde::Deserialize;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use tape::{
    blob::{digest_hex, sha256_bytes},
    record::{encode_envelope, Record},
    store::TapeReader,
};
use view::Event;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    first_close_s: u64,
    period_s: u64,
    lead_s: u64,
    fixing_offsets_s: Vec<u64>,
    min_span_s: u64,
    max_gap_s: u64,
    lookbacks_s: Vec<u64>,
    roles: Vec<Role>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Role {
    id: String,
    publisher: String,
    channel: String,
    source: [String; 2],
}
fn ns(s: u64) -> Result<u64, String> {
    s.checked_mul(1_000_000_000)
        .ok_or_else(|| "time overflow".into())
}
#[derive(Default)]
struct History {
    levels: Series,
    reference: Vec<(u64, f64)>,
    records: Vec<u64>,
}
impl History {
    fn price(
        &self,
        p: &Plan,
        open: u64,
        low: u64,
        cut: u64,
        schedule: &[Sample],
    ) -> Result<serde_json::Value, String> {
        let mut prior = low;
        let mut sum = 0.0;
        let max_gap_ns = ns(p.max_gap_s)?;
        for &(at, level) in &self.reference {
            if at < prior || at - prior > max_gap_ns {
                return Err("reference gap".into());
            }
            prior = at;
            sum += level;
        }
        if self.reference.is_empty()
            || open - prior > max_gap_ns
            || prior - self.reference[0].0 < ns(p.min_span_s)?
        {
            return Err("reference incomplete".into());
        }
        let threshold =
            sum / f64::from(u32::try_from(self.reference.len()).map_err(|_| "sample count")?);
        let mut prices = Vec::new();
        for &seconds in &p.lookbacks_s {
            let w = Window {
                lookback_ns: ns(seconds)?,
                max_gap_ns,
                min_span_ns: ns(p.min_span_s)?,
            };
            let s = self
                .levels
                .project(cut, &w, schedule)
                .map_err(|e| format!("{e:?}"))?;
            let prob = s
                .probability(Region {
                    lower: Some(threshold),
                    upper: None,
                    inside: true,
                })
                .map_err(|e| format!("{e:?}"))?;
            prices.push(json!({"window":seconds,"p":prob,"first_ns":s.first_ns,"last_ns":s.last_ns,"location":s.mean,"variance":s.variance}));
        }
        Ok(
            json!({"prices":prices,"reference":threshold,"n":self.reference.len(),"records":self.records}),
        )
    }
}

pub(super) fn run(args: &[String]) -> Result<(), String> {
    let [dir, plan, close] = args else {
        return Err(super::USAGE.into());
    };
    let data = std::fs::read(plan).map_err(|e| e.to_string())?;
    let p: Plan = serde_json::from_slice(&data).map_err(|e| e.to_string())?;
    let target: u64 = close.parse().map_err(|_| "clock")?;
    if p.roles.is_empty()
        || p.period_s == 0
        || p.lead_s >= p.period_s
        || target < p.first_close_s
        || !(target - p.first_close_s).is_multiple_of(p.period_s)
        || p.lookbacks_s.is_empty()
        || p.fixing_offsets_s.is_empty()
        || p.fixing_offsets_s[0] >= p.lead_s
        || p.fixing_offsets_s.windows(2).any(|s| s[0] <= s[1])
    {
        return Err("invalid schedule".into());
    }
    let cut = ns(target.checked_sub(p.lead_s).ok_or("invalid cut")?)?;
    let open = ns(target.checked_sub(p.period_s).ok_or("invalid opening")?)?;
    let low = open
        .checked_sub(ns(p.fixing_offsets_s[0])?)
        .ok_or("reference clock")?;
    let start = low.min(
        cut.checked_sub(ns(*p.lookbacks_s.iter().max().ok_or("lookback")?)?)
            .ok_or("lookback clock")?
            .checked_sub(ns(p.max_gap_s)?)
            .ok_or("minimum clock")?,
    );
    let schedule = p
        .fixing_offsets_s
        .iter()
        .map(|t| {
            Ok(Sample {
                at_ns: ns(target - *t)?,
                weight: 1.0,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut histories = BTreeMap::new();
    let mut channels = BTreeSet::new();
    for r in &p.roles {
        if histories.insert(&r.id, History::default()).is_some() || r.id.is_empty() {
            return Err("ambiguous role".into());
        }
        channels.insert((&r.publisher, &r.channel));
    }
    let mut reader = TapeReader::open(Path::new(dir)).map_err(|e| e.to_string())?;
    let mut fold = Fold::with_blob_store(reader.blob_store());
    let mut tape = None;
    let mut previous = 0;
    let mut seq = 0;
    loop {
        let env = reader
            .read_next()
            .map_err(|e| e.to_string())?
            .ok_or("source watermark not reached")?;
        let now = env.stamp.wall_ns;
        if env.seq.0 != seq || now < previous {
            return Err("discontinuous clock or prefix".into());
        }
        if seq == 0 {
            tape = Some(digest_hex(&sha256_bytes(
                &encode_envelope(&env).map_err(|e| e.to_string())?,
            )));
        }
        if now >= cut {
            break;
        }
        previous = now;
        seq += 1;
        if now < start {
            continue;
        }
        let Record::Frame {
            origin, channel, ..
        } = &env.record
        else {
            continue;
        };
        if !channels.contains(&(origin, channel)) {
            continue;
        }
        let out = fold.take_projected(&env, |e| {
            matches!(
                e,
                Event::BookSnapshot {
                    extent: exact::schema::BookExtent::Top,
                    ..
                }
            )
        });
        if let Some(e) = out.decode_error {
            return Err(format!("{e:?}"));
        }
        for r in &p.roles {
            if &r.publisher != origin || &r.channel != channel {
                continue;
            }
            let source = Agreement::of(Scoped::of(r.source[0].as_bytes(), r.source[1].as_bytes()));
            let h = histories.get_mut(&r.id).ok_or("unknown role")?;
            if let Some(q) = fold
                .view()
                .top_quote(origin, &source)
                .filter(|q| q.cut == env.seq.0)
            {
                let x = h.levels.observe_top(q).map_err(|e| format!("{e:?}"))?;
                if (low..open).contains(&now) {
                    h.reference.push((now, x));
                }
                h.records.push(q.cut);
            }
        }
    }
    let mut rows = BTreeMap::new();
    for (role, h) in histories {
        rows.insert(
            role,
            match h.price(&p, open, low, cut, &schedule) {
                Ok(q) => q,
                Err(e) => json!({"error":e}),
            },
        );
    }
    println!(
        "{}",
        json!({"plan":digest_hex(&sha256_bytes(&data)),"tape":tape,"cut":seq,"before_ns":cut,"close":target,"forecasts":rows})
    );
    Ok(())
}
