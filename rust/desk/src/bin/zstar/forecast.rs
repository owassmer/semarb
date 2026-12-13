//! Shadow-only native forecast journal. All conclusions use physical WAL receipts.
use desk::settlement::journal::{Entry, Issuer, Journal};
use desk::settlement::score::{LogLoss, Score};
use exact::schema::BookLevel;
use latent::Latent;
use proposer::q_to_ratio_string as ratio;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use tape::blob::digest_hex;

fn evidence_path(entry: &Entry) -> Result<Vec<Value>, String> {
    let issued = &entry.forecast;
    let effects = entry.effects.effects();
    let receipts = std::iter::once(entry.issue.seq)
        .chain(entry.resolved.iter().flatten().map(|(seq, _)| *seq))
        .collect::<std::collections::BTreeSet<_>>();
    let mut path = Vec::new();
    for receipt in receipts {
        let cut = receipt.checked_add(1).ok_or("evidence cut overflow")?;
        let visible = entry.revealed(cut)?;
        let mass = visible
            .mass(&issued.probabilities)
            .map_err(|e| e.to_string())?;
        let mut activations = serde_json::Map::new();
        for id in &effects {
            let event = std::collections::BTreeMap::from([(*id, true)]);
            let range = entry
                .effects
                .bounds(&visible, &issued.probabilities, &event)?;
            activations.insert(
                digest_hex(id),
                json!(range.map(|(lo, hi)| [ratio(&lo), ratio(&hi)])),
            );
        }
        path.push(json!({
            "cut":cut,
            "joint_rows":visible.rows().collect::<Vec<_>>(),
            "issued_mass":ratio(&mass),
            "activation_bounds":activations
        }));
    }
    Ok(path)
}

fn level(l: &BookLevel) -> Value {
    json!({"price":ratio(&l.price),"size":ratio(&l.qty)})
}
fn score_json(score: Score) -> Value {
    let log = match score.log_loss {
        LogLoss::Infinite => json!("infinite"),
        LogLoss::Finite(l) => json!([ratio(&l.lower), ratio(&l.upper)]),
    };
    json!({"brier":ratio(&score.brier),"log_loss":log})
}
fn read(path: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| e.to_string())
}
fn model(path: &str) -> Result<Latent, String> {
    Latent::from_bytes(&read(path)?).map_err(|e| e.to_string())
}

pub fn run(cmd: &str, args: &[String]) -> Result<(), String> {
    let blobs = std::env::var_os("SEMARB_BLOB_DIR").map(PathBuf::from);
    match (cmd, args) {
        ("initialize", [seed, path]) => {
            use std::io::Write;
            let bytes = Latent::new(seed.parse().map_err(|_| "invalid seed")?)
                .to_bytes()
                .map_err(|e| e.to_string())?;
            let mut file = std::fs::File::create_new(path).map_err(|e| e.to_string())?;
            file.write_all(&bytes)
                .and_then(|()| file.sync_all())
                .map_err(|e| e.to_string())?;
        }
        ("condition", [dir, file, domain, profile, panel]) => {
            let mut journal = Issuer::open(Path::new(dir), model(file)?, blobs)?;
            let query = serde_json::from_slice(&read(domain)?).map_err(|e| e.to_string())?;
            let prior: intake::forecast::MarketPrior =
                serde_json::from_slice(&read(profile)?).map_err(|e| e.to_string())?;
            let data = read(panel)?;
            if tape::blob::sha256_bytes(&data) != prior.sha256 {
                return Err("unexpected training evidence".into());
            }
            journal
                .desk()
                .blob_store()
                .put(&data)
                .map_err(|e| e.to_string())?;
            journal.advance()?;
            let seq = journal.submit(query, None, None, Some(prior))?;
            println!("recorded:{seq}");
        }
        ("forecast", [dir, file, domain, ..]) if args.len() <= 4 => {
            let mut journal = Issuer::open(Path::new(dir), model(file)?, blobs)?;
            let query = serde_json::from_slice(&read(domain)?).map_err(|e| e.to_string())?;
            let family = match args.get(3) {
                Some(path) => {
                    Some(serde_json::from_slice(&read(path)?).map_err(|e| e.to_string())?)
                }
                None => None,
            };
            journal.advance()?;
            let seq = journal.submit(query, family, None, None)?;
            println!("recorded:{seq}");
        }
        ("learn", [dir, file, rate]) => {
            let mut journal = Journal::open(Path::new(dir), model(file)?, blobs)?;
            let n =
                journal.train_through_tail(rate.parse().map_err(|_| "invalid learning rate")?)?;
            let weights = journal.desk().latent().ok_or("no model")?;
            let bytes = weights.to_bytes().map_err(|e| e.to_string())?;
            let sha = journal
                .desk()
                .blob_store()
                .put(&bytes)
                .map_err(|e| e.to_string())?;
            println!(
                "{}",
                json!({"model_sha256":digest_hex(&sha),"weights_sha256":digest_hex(weights.digest()),"lessons":n,"cut":journal.desk().view().cut_u64()})
            );
        }
        ("score", [dir, terms]) => {
            let mut journal = Journal::audit(Path::new(dir), blobs)?;
            let terms = terms.parse().map_err(|_| "invalid log series order")?;
            journal.catch_up()?;
            for entry in journal.entries() {
                let issue = &entry.issue;
                let books:Vec<_>=entry.markets.iter().map(|m|json!({"claim":m.claim,"origin":m.origin,"seq":m.seq,"bid":m.bid.as_ref().map(level),"ask":m.ask.as_ref().map(level)})).collect();
                let mut report = json!({"manifest_sha256":digest_hex(&issue.manifest_sha256),"issued_seq":issue.seq,"issued_wall_ns":issue.wall_ns,"manifest":issue.manifest,"books":books,"first_usable":entry.first_usable,"resolved":entry.resolved.iter().map(|r|r.as_ref().map(|(seq,q)|json!([seq,ratio(q)]))).collect::<Vec<_>>()});
                if issue
                    .manifest
                    .observation
                    .as_ref()
                    .is_none_or(|o| o.menu.as_ref().is_none_or(|m| m.residual_grade.is_none()))
                {
                    report["evidence_path"] = json!(evidence_path(entry)?);
                }
                if let Some(grades) = entry.scoring_grade()? {
                    let score = Score::joint(&entry.forecast, &grades, terms)?;
                    report["joint"] = score_json(score);
                    if let Some(market) = &issue.manifest.market {
                        let mut controls = json!({});
                        for (name, wire) in [
                            ("max_entropy", &market.max_entropy),
                            ("pairwise", &market.pairwise),
                            ("empirical", &market.empirical),
                        ] {
                            let p = wire
                                .iter()
                                .map(|v| intake::forecast::number(v))
                                .collect::<Result<Vec<_>, _>>()?;
                            let s = Score::distribution(
                                &entry.forecast.domain.outcomes,
                                &p,
                                &grades,
                                terms,
                            )?;
                            controls[name] = score_json(s);
                        }
                        report["comparators"] = controls;
                    }
                }
                println!("{report}");
            }
            eprintln!(
                "verified_issues={} duplicate_receipts={}",
                journal.entries().len(),
                journal.duplicates()
            );
        }
        _ => return Err(super::USAGE.into()),
    }
    Ok(())
}
