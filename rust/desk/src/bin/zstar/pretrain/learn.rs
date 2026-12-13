use super::*;
use latent::archive::{Comparison, Origin, Trainer};
use latent::Latent;
use reference::Reference;
use serde_json::{json, Value};

#[derive(Serialize, Deserialize)]
struct Schedule {
    seed: u64,
    rate: f64,
    batch: usize,
}

#[derive(Default, Serialize)]
struct Scores {
    comparisons: u64,
    outside_reference: u64,
    reference_nats: f64,
    model_nats: f64,
}

enum Phase {
    Fit(Box<Trainer>),
    Score(Box<Latent>),
}

struct Run {
    schedule: Schedule,
    reference: BTreeMap<String, Reference>,
    phase: Phase,
    batch: Vec<Comparison>,
    roles: Vec<char>,
    scores: BTreeMap<char, Scores>,
}

impl Run {
    fn start(schedule: Schedule, counts: &Census, phase: Phase) -> Result<Self, String> {
        let fit = counts.roles.get(&'F').ok_or("no historical population")?;
        let reference = fit
            .by_asset
            .iter()
            .map(|(asset, observations)| Ok((asset.clone(), Reference::from_counts(observations)?)))
            .collect::<Result<_, String>>()?;
        if schedule.batch == 0 {
            return Err("empty training batch".into());
        }
        Ok(Self {
            schedule,
            reference,
            phase,
            batch: Vec::new(),
            roles: Vec::new(),
            scores: BTreeMap::new(),
        })
    }

    fn push(&mut self, case: Observation<'_>) -> Result<(), String> {
        let selected = match self.phase {
            Phase::Fit(_) => case.role == 'F',
            Phase::Score(_) => matches!(case.role, 'L' | 'E' | 'U' | 'C'),
        };
        if !selected {
            return Ok(());
        }
        let scores = self.scores.entry(case.role).or_default();
        let paired = match self.reference.get(&case.asset) {
            Some(r) => r.compare(self.schedule.seed, &case)?,
            None => None,
        };
        let Some((example, loss)) = paired else {
            scores.outside_reference += 1;
            return Ok(());
        };
        scores.reference_nats += loss;
        scores.comparisons += 1;
        self.batch.push(example);
        self.roles.push(case.role);
        if self.batch.len() == self.schedule.batch {
            self.flush()?;
        }
        Ok(())
    }

    fn flush(&mut self) -> Result<(), String> {
        if self.batch.is_empty() {
            return Ok(());
        }
        match &mut self.phase {
            Phase::Fit(optimizer) => {
                let loss = optimizer.step(&self.batch).map_err(|e| e.to_string())?;
                let n = u64::try_from(self.batch.len()).map_err(|_| "batch overflow")?;
                self.scores.entry('F').or_default().model_nats += f64::from(loss) * as_f64(n);
            }
            Phase::Score(model) => {
                let losses = model
                    .archive_losses(&self.batch)
                    .map_err(|e| e.to_string())?;
                if losses.len() != self.roles.len() {
                    return Err("unscored native comparisons".into());
                }
                for (role, loss) in self.roles.iter().zip(losses) {
                    self.scores.entry(*role).or_default().model_nats += f64::from(loss);
                }
            }
        }
        self.batch.clear();
        self.roles.clear();
        Ok(())
    }

    fn complete(mut self, manifest: &str, census: Census, path: &str) -> Result<(), String> {
        let actual = replay(manifest, std::io::stdin().lock(), |case| self.push(case))?;
        if actual != census {
            return Err("archive population changed under training".into());
        }
        self.flush()?;
        let training = json!({
            "schedule":self.schedule,
            "manifest":census.manifest,
            "fit":census.roles.get(&'F'),
            "estimator":digest(&fs::read(std::env::current_exe().map_err(io)?).map_err(io)?),
        });
        let mut receipt = json!({"scores":self.scores});
        match self.phase {
            Phase::Fit(optimizer) => {
                let provenance = Origin {
                    training: sha256_bytes(
                        &serde_json::to_vec(&training).map_err(|e| e.to_string())?,
                    ),
                    available_ns: tape::clock::now().wall_ns,
                };
                let model = optimizer.finish(provenance).map_err(|e| e.to_string())?;
                let bytes = model.to_bytes().map_err(|e| e.to_string())?;
                let restored = Latent::from_bytes(&bytes).map_err(|e| e.to_string())?;
                if restored.archive_origin() != Some(provenance)
                    || restored.digest() != model.digest()
                {
                    return Err("initialization replay mismatch".into());
                }
                let root = std::path::Path::new(path);
                fs::create_dir(root).map_err(io)?;
                let store = tape::blob::BlobStore::new(root.join("blobs"));
                let model_id = store.put(&bytes).map_err(io)?;
                if store.get_verified(&model_id).map_err(io)? != bytes {
                    return Err("archived model storage mismatch".into());
                }
                receipt["training"] = training;
                receipt["available_ns"] = json!(provenance.available_ns);
                receipt["initial_model"] = json!(model_id);
                receipt["model_sha256"] = json!(digest_hex(&model_id));
                receipt["weights_sha256"] = json!(digest_hex(model.digest()));
                let out = root.join("training.json");
                save(&out, &receipt)?;
            }
            Phase::Score(model) => {
                receipt["manifest"] = json!(census.manifest);
                receipt["weights_sha256"] = json!(digest_hex(model.digest()));
                save(std::path::Path::new(path), &receipt)?;
            }
        }
        println!("{}", receipt["scores"]);
        Ok(())
    }
}

fn save(path: &std::path::Path, row: &Value) -> Result<(), String> {
    publish(
        path.to_str().ok_or("invalid output path")?,
        &serde_json::to_vec(row).map_err(|e| e.to_string())?,
    )
}

pub(super) fn run(manifest: &str, path: &str, mode: &str, args: &[String]) -> Result<(), String> {
    let census: Census =
        serde_json::from_slice(&fs::read(path).map_err(io)?).map_err(|e| e.to_string())?;
    if digest(&fs::read(manifest).map_err(io)?) != census.manifest {
        return Err("foreign training census".into());
    }
    let (schedule, phase, target) = match (mode, args) {
        ("fit", [seed, rate, batch, output]) => {
            let config = Schedule {
                seed: seed.parse().map_err(|_| "archive seed")?,
                rate: rate.parse().map_err(|_| "step size")?,
                batch: batch.parse().map_err(|_| "minibatch")?,
            };
            let trainer = Trainer::start(config.seed, config.rate).map_err(|e| e.to_string())?;
            (config, Phase::Fit(Box::new(trainer)), output)
        }
        ("evaluate", [folder, output]) => {
            let root = std::path::Path::new(folder);
            let receipt: Value =
                serde_json::from_slice(&fs::read(root.join("training.json")).map_err(io)?)
                    .map_err(|e| e.to_string())?;
            let id: [u8; 32] = serde_json::from_value(receipt["initial_model"].clone())
                .map_err(|e| e.to_string())?;
            let bytes = tape::blob::BlobStore::new(root.join("blobs"))
                .get_verified(&id)
                .map_err(io)?;
            let model = Latent::from_bytes(&bytes).map_err(|e| e.to_string())?;
            let registered = &receipt["training"];
            let training =
                sha256_bytes(&serde_json::to_vec(registered).map_err(|e| e.to_string())?);
            if model
                .archive_origin()
                .is_none_or(|o| o.training != training)
                || registered["manifest"] != census.manifest
                || registered["fit"] != json!(census.roles.get(&'F'))
            {
                return Err("model was trained on another population".into());
            }
            let config = serde_json::from_value(registered["schedule"].clone())
                .map_err(|e| e.to_string())?;
            (config, Phase::Score(Box::new(model)), output)
        }
        _ => {
            return Err(
                "expected fit CENSUS SEED RATE BATCH NEW_DIR or evaluate CENSUS MODEL_DIR NEW.json"
                    .into(),
            )
        }
    };
    Run::start(schedule, &census, phase)?.complete(manifest, census, target)
}
