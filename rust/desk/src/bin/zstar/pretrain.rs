//! Historical initialization through the same public decoder as live issuance.
//! Each receipt contains a full archive page. Sequence numbers and zero clocks
//! here are local to decoding. They confer no live standing or training cut.
use exact::num::Q;
use exact::unit::{Denominator, Dimension};
use intake::Fold;
use proposer::q_to_ratio_string;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read, Write};
use std::time::Instant;
use tape::blob::{digest_hex, sha256_bytes};
use tape::clock::Stamp;
use tape::record::{Direction, Envelope, Record, Seq};
use view::Event;

#[path = "pretrain/learn.rs"]
mod learn;
#[path = "pretrain/reference.rs"]
mod reference;

#[derive(Deserialize)]
struct Page {
    stream: String,
    page: usize,
    origin: String,
    channel: String,
    key: String,
    count: usize,
    roles: String,
    bytes: usize,
    sha256: String,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Row {
    Page(Page),
    Seal { totals: BTreeMap<char, u64> },
}

#[derive(Default, Deserialize, Serialize, PartialEq, Eq)]
struct Coverage {
    rows: u64,
    without_final: u64,
    preliminary: u64,
    other_unit: u64,
    by_asset: BTreeMap<String, BTreeMap<String, u64>>,
}

#[derive(Deserialize, Serialize, PartialEq, Eq)]
struct Census {
    manifest: String,
    pages: usize,
    roles: BTreeMap<char, Coverage>,
}

struct Observation<'a> {
    role: char,
    declaration: &'a Event,
    asset: String,
    amount: Q,
}

fn io(error: std::io::Error) -> String {
    error.to_string()
}

fn as_f64(count: u64) -> f64 {
    let hi = u32::try_from(count >> 32).expect("high limb");
    let lo = u32::try_from(count & u64::from(u32::MAX)).expect("low limb");
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

fn digest(raw: &[u8]) -> String {
    digest_hex(&sha256_bytes(raw))
}

fn publish(path: &str, bytes: &[u8]) -> Result<(), String> {
    let mut file = File::create_new(path).map_err(io)?;
    file.write_all(bytes).map_err(io)?;
    file.sync_all().map_err(io)
}

impl Page {
    fn decode(
        &self,
        raw: Vec<u8>,
        census: &mut Census,
        observe: &mut impl FnMut(Observation<'_>) -> Result<(), String>,
    ) -> Result<(), String> {
        if self.sha256 != digest(&raw) || self.roles.len() != self.count || self.count == 0 {
            return Err("archive receipt mismatch".into());
        }
        let input: serde_json::Value = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
        let rows = input["markets"].as_array().ok_or("missing markets")?;
        if rows.len() != self.count {
            return Err("source population mismatch".into());
        }
        let frame = Envelope {
            seq: Seq(0),
            stamp: Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            record: Record::Frame {
                origin: self.origin.clone(),
                channel: self.channel.clone(),
                payload: raw,
                stream_id: 0,
                kind: 200,
                direction: Direction::In,
                account: String::new(),
            },
        };
        // Isolated pages have no receipt-ordered world state. Preserve the
        // declaration and label as separate typed events.
        let result = Fold::declared()
            .map_err(|e| e.to_string())?
            .take_projected(&frame, |_| false);
        if let Some(e) = result.decode_error {
            return Err(e.to_string());
        }
        let mut fixes = BTreeMap::new();
        let mut listings = Vec::new();
        for event in &result.events {
            if let Event::ListingDeclared { listing, .. } = event {
                listings.push((listing, event));
            }
            if let Event::Determination { listing, .. } = event {
                if fixes
                    .insert(view::scoped_key(listing.id()), event)
                    .is_some()
                {
                    return Err("repeated determination in a single receipt".into());
                }
            }
        }
        if listings.len() != self.count {
            return Err(format!("{} of {} declarations", listings.len(), self.count));
        }
        for ((name, declaration), (row, role)) in listings
            .into_iter()
            .zip(rows.iter().zip(self.roles.chars()))
        {
            if row[&self.key].as_str().map(str::as_bytes) != Some(name.id().code()) {
                return Err("declaration address differs from raw record".into());
            }
            let coverage = census.roles.entry(role).or_default();
            coverage.rows += 1;
            let Some(Event::Determination {
                value,
                unit,
                preliminary,
                ..
            }) = fixes.remove(&view::scoped_key(name.id()))
            else {
                coverage.without_final += 1;
                continue;
            };
            if *preliminary {
                coverage.preliminary += 1;
                continue;
            }
            let (
                Dimension::Asset { asset },
                Denominator::Of {
                    dimension: Dimension::Count,
                },
            ) = (unit.numerator(), unit.denominator())
            else {
                coverage.other_unit += 1;
                continue;
            };
            let asset =
                serde_json::to_string(&view::scoped_key(asset.id())).map_err(|e| e.to_string())?;
            let amount = unit.quantity(value);
            *coverage
                .by_asset
                .entry(asset.clone())
                .or_default()
                .entry(q_to_ratio_string(&amount))
                .or_default() += 1;
            observe(Observation {
                role,
                declaration,
                asset,
                amount,
            })?;
        }
        if !fixes.is_empty() {
            return Err("orphaned determination".into());
        }
        Ok(())
    }
}

fn replay(
    manifest: &str,
    mut payloads: impl Read,
    mut observe: impl FnMut(Observation<'_>) -> Result<(), String>,
) -> Result<Census, String> {
    let bytes = fs::read(manifest).map_err(io)?;
    let mut census = Census {
        manifest: digest(&bytes),
        pages: 0,
        roles: BTreeMap::new(),
    };
    let mut offsets = BTreeMap::new();
    let mut sealed = false;
    let start = Instant::now();
    for line in BufReader::new(bytes.as_slice()).lines() {
        if sealed {
            return Err("trailing archive data".into());
        }
        let record: Row = serde_json::from_str(&line.map_err(io)?).map_err(|e| e.to_string())?;
        match record {
            Row::Page(page) => {
                let offset = offsets.entry(page.stream.clone()).or_insert(0);
                if page.page != *offset || !page.roles.bytes().all(|r| b"FLECUDR".contains(&r)) {
                    return Err("unbound archive assignment".into());
                }
                *offset += 1;
                let mut raw = vec![0u8; page.bytes];
                payloads.read_exact(&mut raw).map_err(io)?;
                page.decode(raw, &mut census, &mut observe)
                    .map_err(|e| format!("{} page {}: {e}", page.stream, page.page))?;
                census.pages += 1;
                if census.pages.is_multiple_of(500) {
                    eprintln!(
                        "pages={} rows={} seconds={:.1}",
                        census.pages,
                        census.roles.values().map(|r| r.rows).sum::<u64>(),
                        start.elapsed().as_secs_f64()
                    );
                }
            }
            Row::Seal { totals } => {
                let counts = census
                    .roles
                    .iter()
                    .map(|(a, b)| (*a, b.rows))
                    .collect::<BTreeMap<_, _>>();
                if totals != counts || counts.is_empty() {
                    return Err("incomplete source inventory".into());
                }
                sealed = true;
            }
        }
    }
    if !sealed || payloads.read(&mut [0u8]).map_err(io)? != 0 {
        return Err("missing archive seal or excess bytes".into());
    }
    Ok(census)
}

pub(super) fn run(args: &[String]) -> Result<(), String> {
    match args {
        [manifest, mode, out] if mode == "census" => {
            let census = replay(manifest, std::io::stdin().lock(), |_| Ok(()))?;
            publish(out, &serde_json::to_vec(&census).map_err(|e| e.to_string())?)?;
            println!("pages={} manifest={}", census.pages, census.manifest);
            Ok(())
        }
        [manifest, mode, census, args @ ..] => learn::run(manifest, census, mode, args),
        _ => Err("usage: zstar pretrain COHORTS census NEW.json | fit CENSUS SEED RATE BATCH NEW_DIR | evaluate CENSUS MODEL_DIR NEW.json".into())
    }
}
