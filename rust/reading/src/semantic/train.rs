//! Differential-LR end-to-end trainer, zero-leakage prospective family splits,
//! and self-checking atomic SHA-256 checkpoints for System One (`SemanticGraph`).
//!
//! Design laws:
//! - Zero arbitrary gradient caps: every loss term is naturally scaled (mean log-loss over
//!   canonical partitions and cosine-normalized contrast over established role pairs).
//! - Zero silent observation truncation: minibatching cycles across every distinct
//!   observation without discarding evidence.
//! - True differential learning rates via `GradientsParams::from_module`: pretrained
//!   GLiNER2.5 backbone (`model.reader`) and compositional heads (`model.heads`) have
//!   independent `AdamW` optimizers, supporting both full end-to-end training and
//!   controlled frozen-backbone (`backbone_lr == 0.0`) ablations on the exact same pipeline.
//! - Never silently falls back from CUDA to CPU when `cuda:N` is requested without `cuda`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;

use burn::module::Module;
use burn::optim::{AdamWConfig, GradientsParams, ModuleOptimizer};
use burn::prelude::*;
use burn::store::ModuleRecord;
use burn::tensor::Bytes;
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::processor::Processor;
use crate::safetensors::hex;
use crate::semantic::graph::GraphChoice;
use crate::semantic::model::{GraphEvaluation, SemanticGraph, ShardEvaluation};
use crate::semantic::shard::{
    parse_receipt, BodyRecord, CausalShard, FamilyPartition, Name, RoleContrastExample,
    SlotChoiceExample, VerifiedManifest,
};

const CHECKPOINT_HEADER: &[u8] = b"semarb system-one 1\n";

/// Select execution device explicitly; never silently fall back to CPU when CUDA is requested.
pub fn device(name: &str) -> Result<Device, String> {
    if name == "flex" {
        return Ok(Device::flex().autodiff());
    }
    #[cfg(feature = "cuda")]
    if let Some(("cuda", index)) = name.split_once(':') {
        let idx = index
            .parse::<usize>()
            .map_err(|_| format!("invalid CUDA device index `{index}`"))?;
        return Ok(Device::cuda(idx).autodiff());
    }
    Err(format!("unsupported device `{name}` in this build"))
}

/// Immutable provenance of a System One training checkpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticLineage {
    pub steps: u64,
    pub train_cut: u64,
    pub tokenizer: [u8; 32],
    pub config: [u8; 32],
    pub initial_weights: [u8; 32],
    pub shard_manifest: [u8; 32],
    pub holdout_digest: [u8; 32],
}

fn hash_file(path: &Path) -> Result<[u8; 32], String> {
    let mut hasher = Sha256::new();
    let mut file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    std::io::copy(&mut file, &mut hasher).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(hasher.finalize().into())
}

impl SemanticLineage {
    fn initial(reader_dir: &Path, processor: &Processor) -> Result<Self, String> {
        Ok(Self {
            steps: 0,
            train_cut: 0,
            tokenizer: *processor.digest(),
            config: hash_file(&reader_dir.join("config.json"))?,
            initial_weights: hash_file(&reader_dir.join("model.safetensors"))?,
            shard_manifest: [0u8; 32],
            holdout_digest: [0u8; 32],
        })
    }
}

/// Metrics emitted by a single minibatch optimizer step.
#[derive(Clone, Debug)]
pub struct StepStats {
    pub step: u64,
    pub loss: f32,
    pub slot_choices: usize,
    pub role_contrasts: usize,
    /// Graph choices by task.
    pub graph_choices: BTreeMap<String, usize>,
    pub encoded_layers: usize,
    pub encoded_descriptors: usize,
    pub backbone_tensors_updated: usize,
    pub head_tensors_updated: usize,
}

/// Zero-leakage family-disjoint split generated strictly from family identities before
/// opening any labels.
#[derive(Clone, Debug)]
pub struct ProspectiveSplit {
    pub train: FamilyPartition,
    /// The held-out issuer families, where any is held out.
    pub unseen_sources: Option<FamilyPartition>,
    /// The held-out constructions on seen sources, where any is held out.
    pub unseen_constructions: Option<FamilyPartition>,
    pub total_sources: usize,
    pub heldout_sources: usize,
    pub total_constructions: usize,
    pub heldout_constructions: usize,
    pub holdout_digest: [u8; 32],
}

fn bucket_bps(seed: &str, kind: &str, key: &str) -> u64 {
    let mut h = Sha256::new();
    h.update(seed.as_bytes());
    h.update(b"\0");
    h.update(kind.as_bytes());
    h.update(b"\0");
    h.update(key.as_bytes());
    let digest: [u8; 32] = h.finalize().into();
    let prefix: [u8; 8] = [
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ];
    u64::from_le_bytes(prefix) % 10_000
}

/// Deterministically partition all constituting source families and construction templates
/// visible before `eval_cut_ns` using SHA-256 hashing of `(seed, kind, identity)` BEFORE
/// reading any compatibility labels.
///
/// Guarantees:
/// - `train` excludes EVERY held-out source AND EVERY held-out construction.
/// - `unseen_sources` tests strictly cross-issuer / cross-rulebook generalization.
/// - `unseen_constructions` tests novel constructions on seen sources, disjoint from both.
pub fn prospective_family_split(
    shard_dir: &Path,
    manifest: &VerifiedManifest,
    eval_cut_ns: u64,
    holdout_bps: u64,
    seed: &str,
) -> Result<ProspectiveSplit, String> {
    if eval_cut_ns == 0 {
        return Err("eval_cut_ns must be strictly positive".into());
    }
    // classified(wire_fact): basis-point scale denominator (10_000 bps = 100%)
    if holdout_bps >= 10_000 {
        return Err("holdout_bps must be strictly below 10000".into());
    }
    let mut all_sources = BTreeSet::<Name>::new();
    let mut all_constructions = BTreeSet::<String>::new();

    for channel in ["choices", "revisions", "cases"] {
        let path = shard_dir.join(&manifest.files[channel].path);
        let file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        for (idx, line) in BufReader::new(file).lines().enumerate() {
            let line = line.map_err(|e| format!("{}:{}: {e}", path.display(), idx + 1))?;
            let v: Value = serde_json::from_str(&line)
                .map_err(|e| format!("{}:{}: {e}", path.display(), idx + 1))?;
            let usable = parse_receipt(v.get("usable_from").ok_or("record missing usable_from")?)?;
            if usable.cut_ns >= eval_cut_ns {
                continue;
            }
            let fam = v.get("families").ok_or("record missing families")?;
            if let Some(sources) = fam.get("sources").and_then(Value::as_array) {
                for s in sources {
                    let registry = s
                        .get("registry")
                        .and_then(Value::as_str)
                        .ok_or("family source missing registry")?;
                    let code = s
                        .get("code")
                        .and_then(Value::as_str)
                        .ok_or("family source missing code")?;
                    all_sources.insert(Name {
                        registry: registry.to_owned(),
                        code: code.to_owned(),
                    });
                }
            }
            if let Some(construction) = fam.get("construction").and_then(Value::as_str) {
                all_constructions.insert(construction.to_owned());
            }
        }
    }

    let mut heldout_sources = BTreeSet::new();
    for s in &all_sources {
        let key = format!("{}:{}", s.registry, s.code);
        if bucket_bps(seed, "source", &key) < holdout_bps {
            heldout_sources.insert(s.clone());
        }
    }
    let mut heldout_constructions = BTreeSet::new();
    for c in &all_constructions {
        if bucket_bps(seed, "construction", c) < holdout_bps {
            heldout_constructions.insert(c.clone());
        }
    }

    // Commit to exact holdout membership in SHA-256 digest.
    let mut h = Sha256::new();
    h.update(seed.as_bytes());
    h.update(holdout_bps.to_le_bytes());
    for s in &heldout_sources {
        h.update(b"S");
        h.update(s.registry.as_bytes());
        h.update(b":");
        h.update(s.code.as_bytes());
        h.update(b"\n");
    }
    for c in &heldout_constructions {
        h.update(b"C");
        h.update(c.as_bytes());
        h.update(b"\n");
    }
    let holdout_digest: [u8; 32] = h.finalize().into();

    let train = FamilyPartition {
        include_sources: BTreeSet::new(),
        exclude_sources: heldout_sources.clone(),
        include_constructions: BTreeSet::new(),
        exclude_constructions: heldout_constructions.clone(),
    };
    // A partition that includes nothing admits everything, so an empty held-out set is no
    // evaluation partition at all.
    let unseen_sources = (!heldout_sources.is_empty()).then(|| FamilyPartition {
        include_sources: heldout_sources.clone(),
        exclude_sources: BTreeSet::new(),
        include_constructions: BTreeSet::new(),
        exclude_constructions: BTreeSet::new(),
    });
    let unseen_constructions = (!heldout_constructions.is_empty()).then(|| FamilyPartition {
        include_sources: BTreeSet::new(),
        exclude_sources: heldout_sources.clone(),
        include_constructions: heldout_constructions.clone(),
        exclude_constructions: BTreeSet::new(),
    });

    Ok(ProspectiveSplit {
        train,
        unseen_sources,
        unseen_constructions,
        total_sources: all_sources.len(),
        heldout_sources: heldout_sources.len(),
        total_constructions: all_constructions.len(),
        heldout_constructions: heldout_constructions.len(),
        holdout_digest,
    })
}

/// Differential-LR end-to-end trainer for `SemanticGraph`.
pub struct SemanticTrainer {
    pub model: SemanticGraph,
    pub processor: Processor,
    backbone_opt: ModuleOptimizer,
    heads_opt: ModuleOptimizer,
    lineage: SemanticLineage,
    device: Device,
}

fn write_part(w: &mut File, h: &mut Sha256, bytes: &[u8]) -> Result<(), String> {
    w.write_all(bytes).map_err(|e| e.to_string())?;
    h.update(bytes);
    Ok(())
}

fn write_blob(w: &mut File, h: &mut Sha256, blob: Bytes) -> Result<(), String> {
    write_part(w, h, &blob.len().to_le_bytes())?;
    write_part(w, h, &blob)
}

fn read_fixed<const N: usize>(f: &mut File, h: &mut Sha256) -> Result<[u8; N], String> {
    let mut buf = [0u8; N];
    f.read_exact(&mut buf).map_err(|e| e.to_string())?;
    h.update(buf);
    Ok(buf)
}

fn read_blob(f: &mut File, h: &mut Sha256) -> Result<Bytes, String> {
    let len = usize::from_le_bytes(read_fixed(f, h)?);
    let len_u64 = u64::try_from(len).map_err(|_| "checkpoint blob length overflow")?;
    let file_len = f.metadata().map_err(|e| e.to_string())?.len();
    if len_u64 > file_len {
        return Err("invalid checkpoint blob length".into());
    }
    let mut data = Vec::new();
    data.try_reserve_exact(len).map_err(|e| e.to_string())?;
    f.take(len_u64)
        .read_to_end(&mut data)
        .map_err(|e| e.to_string())?;
    if data.len() != len {
        return Err("truncated checkpoint blob".into());
    }
    h.update(&data);
    Ok(Bytes::from_bytes_vec(data))
}

impl SemanticTrainer {
    /// Initialize a fresh trainable `SemanticGraph` + dual `AdamW` optimizers from a verified
    /// GLiNER2.5 checkpoint directory on `device`.
    pub fn new(reader_dir: &Path, device: Device, weight_decay: f32) -> Result<Self, String> {
        if !weight_decay.is_finite() || weight_decay < 0.0 {
            return Err("invalid weight_decay".into());
        }
        let processor = Processor::load(reader_dir).map_err(|e| e.to_string())?;
        let lineage = SemanticLineage::initial(reader_dir, &processor)?;
        let model = SemanticGraph::load(reader_dir, device.clone())?.train();
        let backbone_opt = AdamWConfig::new().with_weight_decay(weight_decay).init();
        let heads_opt = AdamWConfig::new().with_weight_decay(weight_decay).init();
        Ok(Self {
            model,
            processor,
            backbone_opt,
            heads_opt,
            lineage,
            device,
        })
    }

    pub fn lineage(&self) -> &SemanticLineage {
        &self.lineage
    }

    pub fn device(&self) -> &Device {
        &self.device
    }

    /// Execute one differential-LR optimizer step over a minibatch slice.
    ///
    /// Pass `backbone_lr == 0.0` for controlled frozen-backbone ablations on the exact same
    /// training pipeline, or positive `backbone_lr` for full end-to-end backbone+head updates.
    #[allow(clippy::too_many_arguments)]
    pub fn step_minibatch(
        &mut self,
        bodies: &BTreeMap<String, BodyRecord>,
        slot_choices: &[SlotChoiceExample],
        role_contrasts: &[RoleContrastExample],
        extra_choices: &[GraphChoice],
        backbone_lr: f64,
        head_lr: f64,
    ) -> Result<StepStats, String> {
        if !backbone_lr.is_finite() || !head_lr.is_finite() || backbone_lr < 0.0 || head_lr <= 0.0 {
            return Err("invalid differential learning rates".into());
        }
        let step_out = self.model.forward_slice(
            &self.processor,
            bodies,
            slot_choices,
            role_contrasts,
            extra_choices,
        )?;
        let Some(total) = step_out.total_loss()? else {
            return Err("minibatch produced no observed supervision".into());
        };
        let loss_vals = total
            .clone()
            .try_into_vec_as::<f32>()
            .map_err(|e| format!("loss readback: {e:?}"))?;
        let loss = *loss_vals.first().ok_or("empty loss tensor")?;
        if !loss.is_finite() {
            return Err(format!("non-finite loss {loss}"));
        }

        let mut grads = total.backward();
        let backbone_grads = GradientsParams::from_module(&mut grads, &self.model.reader);
        let head_grads = GradientsParams::from_module(&mut grads, &self.model.heads);
        let backbone_tensors_updated = if backbone_lr > 0.0 {
            backbone_grads.len()
        } else {
            0
        };
        let head_tensors_updated = head_grads.len();
        if head_tensors_updated == 0 {
            return Err("detached head objective".into());
        }

        self.model.heads = self
            .heads_opt
            .step(head_lr, self.model.heads.clone(), head_grads);
        if backbone_lr > 0.0 {
            if backbone_tensors_updated == 0 {
                return Err("detached backbone objective".into());
            }
            self.model.reader =
                self.backbone_opt
                    .step(backbone_lr, self.model.reader.clone(), backbone_grads);
        }
        self.lineage.steps = self
            .lineage
            .steps
            .checked_add(1)
            .ok_or("step count overflow")?;

        let count_of = |l: &Option<crate::governance::supervision::Loss>| match l {
            Some(x) => x.observed,
            None => 0,
        };
        Ok(StepStats {
            step: self.lineage.steps,
            loss,
            slot_choices: count_of(&step_out.slot_choice),
            role_contrasts: count_of(&step_out.role_contrast),
            graph_choices: step_out
                .graph_choices
                .iter()
                .map(|(task, l)| (task.clone(), l.observed))
                .collect(),
            encoded_layers: step_out.encoded_layers,
            encoded_descriptors: step_out.encoded_descriptors,
            backbone_tensors_updated,
            head_tensors_updated,
        })
    }

    /// Run one full training epoch over every supervision target of `shard`: slot choices with
    /// their templates' role contrasts, amendment choices and determination lessons. Step `i`
    /// takes the `i`-th minibatch of each task, so every step mixes every task that still has
    /// targets and no target is repeated or left out within an epoch.
    ///
    /// When `obs_stride` is `Some(k)`, rotates across ALL observations of every choice using
    /// `(epoch * k) % total_obs` so every observation trains across epochs without ever
    /// permanently discarding observations.
    #[allow(clippy::too_many_arguments)]
    pub fn train_epoch(
        &mut self,
        shard: &CausalShard,
        epoch: usize,
        batch_choices: usize,
        obs_stride: Option<usize>,
        backbone_lr: f64,
        head_lr: f64,
    ) -> Result<Vec<StepStats>, String> {
        if batch_choices == 0 {
            return Err("batch_choices must be positive".into());
        }
        if let Some(k) = obs_stride {
            if k == 0 {
                return Err("obs_stride must be positive when set".into());
            }
        }
        if shard.slot_choices.is_empty()
            && shard.amendment_choices.is_empty()
            && shard.determination_choices.is_empty()
        {
            return Err("training shard holds no supervision target".into());
        }
        let contrasts_by_template: BTreeMap<&str, Vec<&RoleContrastExample>> = {
            let mut map = BTreeMap::<&str, Vec<&RoleContrastExample>>::new();
            for rc in &shard.role_contrasts {
                map.entry(rc.template.as_str()).or_default().push(rc);
            }
            map
        };
        let slot_chunks: Vec<&[SlotChoiceExample]> =
            shard.slot_choices.chunks(batch_choices).collect();
        let amendment_chunks: Vec<&[GraphChoice]> =
            shard.amendment_choices.chunks(batch_choices).collect();
        let determination_chunks: Vec<&[GraphChoice]> =
            shard.determination_choices.chunks(batch_choices).collect();
        let steps = slot_chunks
            .len()
            .max(amendment_chunks.len())
            .max(determination_chunks.len());
        let mut results = Vec::with_capacity(steps);
        for i in 0..steps {
            let mut rotated_choices = Vec::new();
            let mut batch_contrasts = Vec::new();
            if let Some(chunk) = slot_chunks.get(i) {
                let mut seen_templates = BTreeSet::new();
                for ch in *chunk {
                    let mut entry = ch.clone();
                    if let Some(k) = obs_stride {
                        if entry.occurrences.len() > k {
                            let total = entry.occurrences.len();
                            let offset =
                                epoch.checked_mul(k).ok_or("epoch stride overflow")? % total;
                            let mut window = Vec::with_capacity(k);
                            for j in 0..k {
                                window.push(entry.occurrences[(offset + j) % total].clone());
                            }
                            entry.occurrences = window;
                        }
                    }
                    if seen_templates.insert(entry.template.clone()) {
                        if let Some(rcs) = contrasts_by_template.get(entry.template.as_str()) {
                            for rc in rcs {
                                batch_contrasts.push((*rc).clone());
                            }
                        }
                    }
                    rotated_choices.push(entry);
                }
            }
            let mut graphs: Vec<GraphChoice> = Vec::new();
            for chunks in [&amendment_chunks, &determination_chunks] {
                if let Some(chunk) = chunks.get(i) {
                    graphs.extend(chunk.iter().cloned());
                }
            }
            let stats = self.step_minibatch(
                &shard.bodies,
                &rotated_choices,
                &batch_contrasts,
                &graphs,
                backbone_lr,
                head_lr,
            )?;
            results.push(stats);
        }
        Ok(results)
    }

    /// Evaluate prospectively on `shard` without updating any parameters.
    pub fn evaluate(&self, shard: &CausalShard) -> Result<ShardEvaluation, String> {
        self.model.evaluate_shard(&self.processor, shard)
    }

    /// Evaluate prospectively on `shard.amendment_choices` without updating any parameters.
    pub fn evaluate_amendments(&self, shard: &CausalShard) -> Result<GraphEvaluation, String> {
        self.model
            .evaluate_graph_choices(&self.processor, &shard.bodies, &shard.amendment_choices)
    }

    /// Evaluate prospectively on `shard.determination_choices`: how much probability the
    /// reader puts, from a listing's texts alone, on the payout programs its issuer's
    /// determination admits.
    pub fn evaluate_determinations(&self, shard: &CausalShard) -> Result<GraphEvaluation, String> {
        self.model.evaluate_graph_choices(
            &self.processor,
            &shard.bodies,
            &shard.determination_choices,
        )
    }

    /// Atomically persist model weights, both optimizers, and exact provenance committed
    /// under a trailing SHA-256 digest.
    pub fn save(
        &mut self,
        path: &Path,
        train_cut: u64,
        shard_manifest: [u8; 32],
        holdout_digest: [u8; 32],
    ) -> Result<[u8; 32], String> {
        if self.lineage.steps == 0 {
            return Err("cannot checkpoint zero optimizer steps".into());
        }
        let mut tmp_name = path.as_os_str().to_owned();
        tmp_name.push(format!(".{}.tmp", std::process::id()));
        let tmp = Path::new(&tmp_name);
        let mut file = File::options()
            .create_new(true)
            .write(true)
            .open(tmp)
            .map_err(|e| format!("{}: {e}", tmp.display()))?;
        let mut write_all = || -> Result<[u8; 32], String> {
            let mut h = Sha256::new();
            for slice in [
                CHECKPOINT_HEADER,
                &self.lineage.steps.to_le_bytes(),
                &train_cut.to_le_bytes(),
                &self.lineage.tokenizer,
                &self.lineage.config,
                &self.lineage.initial_weights,
                &shard_manifest,
                &holdout_digest,
            ] {
                write_part(&mut file, &mut h, slice)?;
            }
            write_blob(
                &mut file,
                &mut h,
                self.model
                    .clone()
                    .into_record()
                    .into_bytes()
                    .map_err(|e| e.to_string())?,
            )?;
            write_blob(
                &mut file,
                &mut h,
                self.backbone_opt.into_bytes().map_err(|e| e.to_string())?,
            )?;
            write_blob(
                &mut file,
                &mut h,
                self.heads_opt.into_bytes().map_err(|e| e.to_string())?,
            )?;
            let digest: [u8; 32] = h.finalize().into();
            file.write_all(&digest)
                .and_then(|()| file.sync_all())
                .map_err(|e| e.to_string())?;
            fs::rename(tmp, path).map_err(|e| e.to_string())?;
            self.lineage.train_cut = train_cut;
            self.lineage.shard_manifest = shard_manifest;
            self.lineage.holdout_digest = holdout_digest;
            Ok(digest)
        };
        let result = write_all();
        if result.is_err() {
            let _ = fs::remove_file(tmp);
        }
        result
    }

    /// Restore a verified checkpoint, failing closed on any byte corruption, trailing bytes,
    /// or changed tokenizer/config/initial weights.
    pub fn resume(
        reader_dir: &Path,
        device: Device,
        path: &Path,
        weight_decay: f32,
    ) -> Result<(Self, [u8; 32]), String> {
        let mut file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut h = Sha256::new();
        if read_fixed::<{ CHECKPOINT_HEADER.len() }>(&mut file, &mut h)? != CHECKPOINT_HEADER {
            return Err("unknown System One checkpoint header".into());
        }
        let steps = u64::from_le_bytes(read_fixed(&mut file, &mut h)?);
        let train_cut = u64::from_le_bytes(read_fixed(&mut file, &mut h)?);
        let mut trainer = Self::new(reader_dir, device, weight_decay)?;
        for expected in [
            trainer.lineage.tokenizer,
            trainer.lineage.config,
            trainer.lineage.initial_weights,
        ] {
            if read_fixed::<32>(&mut file, &mut h)? != expected {
                return Err("reader tokenizer, config, or initial weights changed".into());
            }
        }
        let shard_manifest = read_fixed::<32>(&mut file, &mut h)?;
        let holdout_digest = read_fixed::<32>(&mut file, &mut h)?;
        let model_bytes = read_blob(&mut file, &mut h)?;
        let backbone_opt_bytes = read_blob(&mut file, &mut h)?;
        let heads_opt_bytes = read_blob(&mut file, &mut h)?;
        let digest: [u8; 32] = h.finalize().into();
        let mut suffix = [0u8; 32];
        file.read_exact(&mut suffix).map_err(|e| e.to_string())?;
        if digest != suffix || steps == 0 || file.read(&mut [0u8]).map_err(|e| e.to_string())? != 0
        {
            return Err("invalid checkpoint digest or trailing bytes".into());
        }
        let record = ModuleRecord::from_bytes(model_bytes).map_err(|e| e.to_string())?;
        trainer.model = trainer
            .model
            .try_load_record(record)
            .map_err(|e| e.to_string())?
            .train();
        trainer.backbone_opt = trainer
            .backbone_opt
            .from_bytes(backbone_opt_bytes)
            .map_err(|e| e.to_string())?;
        trainer.heads_opt = trainer
            .heads_opt
            .from_bytes(heads_opt_bytes)
            .map_err(|e| e.to_string())?;
        trainer.lineage.steps = steps;
        trainer.lineage.train_cut = train_cut;
        trainer.lineage.shard_manifest = shard_manifest;
        trainer.lineage.holdout_digest = holdout_digest;
        Ok((trainer, digest))
    }

    /// Lowercase hex SHA-256 of the shard's `manifest.json` bytes for lineage binding.
    pub fn manifest_digest(shard_dir: &Path) -> Result<[u8; 32], String> {
        hash_file(&shard_dir.join("manifest.json"))
    }

    /// Format any 32-byte digest as lowercase hex.
    pub fn hex_digest(digest: &[u8; 32]) -> String {
        hex(digest)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn sha(bytes: &[u8]) -> String {
        let d: [u8; 32] = Sha256::digest(bytes).into();
        hex(&d)
    }

    fn write_jsonl(dir: &Path, name: &str, rows: &[Value]) -> Value {
        let mut raw = Vec::new();
        for row in rows {
            raw.extend_from_slice(&serde_json::to_vec(row).expect("json"));
            raw.push(b'\n');
        }
        fs::write(dir.join(name), &raw).expect("write jsonl");
        json!({
            "path": name,
            "lines": rows.len(),
            "bytes": raw.len(),
            "sha256": sha(&raw),
        })
    }

    #[test]
    fn prospective_family_split_is_deterministic_disjoint_and_validates_inputs() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "semarb-split-test-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("mkdir");
        let schema_doc = b"# schema 4\n";
        fs::write(dir.join("SCHEMA.md"), schema_doc).expect("schema");

        let rec = |seq: u64, cut_ns: u64| {
            json!({"tape": "t1", "seq": seq, "wall_ns": cut_ns, "cut_ns": cut_ns})
        };
        let mut choices = Vec::new();
        for i in 0u64..12 {
            let src = json!({"registry": "issuer", "code": format!("src-{i}")});
            let con = format!("con-{i}");
            choices.push(json!({
                "record": "choice",
                "id": format!("ch-{i}"),
                "version": 1,
                "usable_from": rec(i + 1, 1000 + i),
                "families": {"sources": [src], "parents": [], "construction": con},
            }));
        }
        let revisions = vec![json!({
            "record": "revision",
            "id": "rev-extra",
            "usable_from": rec(20, 2000),
            "families": {
                "sources": [{"registry": "issuer", "code": "src-rev-only"}],
                "parents": [],
                "construction": null,
            },
        })];
        let manifest = json!({
            "schema": 4,
            "tapes": [{"tape": "t1", "from": rec(1, 1000), "through": rec(20, 2000)}],
            "schema_doc": {"path": "SCHEMA.md", "sha256": sha(schema_doc)},
            "files": {
                "bodies": write_jsonl(&dir, "bodies.jsonl", &[]),
                "texts": write_jsonl(&dir, "texts.jsonl", &[]),
                "occurrences": write_jsonl(&dir, "occurrences.jsonl", &[]),
                "propositions": write_jsonl(&dir, "propositions.jsonl", &[]),
                "templates": write_jsonl(&dir, "templates.jsonl", &[]),
                "choices": write_jsonl(&dir, "choices.jsonl", &choices),
                "cases": write_jsonl(&dir, "cases.jsonl", &[]),
                "revisions": write_jsonl(&dir, "revisions.jsonl", &revisions),
            },
        });
        fs::write(
            dir.join("manifest.json"),
            serde_json::to_vec_pretty(&manifest).expect("manifest"),
        )
        .expect("write manifest");

        let verified = VerifiedManifest::open_and_verify(&dir).expect("verify");
        let full_cut = verified.full_exclusive_cut().expect("cut");
        let split_a =
            prospective_family_split(&dir, &verified, full_cut, 3000, "seed-v1").expect("split a");
        let split_b =
            prospective_family_split(&dir, &verified, full_cut, 3000, "seed-v1").expect("split b");
        assert_eq!(split_a.holdout_digest, split_b.holdout_digest);
        // Includes the revision-only source (`src-rev-only`) plus all 12 choice sources.
        assert_eq!(split_a.total_sources, 13);
        assert_eq!(split_a.total_constructions, 12);
        // Train partition MUST exclude every held-out source and every held-out construction.
        let unseen_sources = split_a.unseen_sources.as_ref().expect("held-out sources");
        let unseen_constructions = split_a
            .unseen_constructions
            .as_ref()
            .expect("held-out constructions");
        for s in &unseen_sources.include_sources {
            assert!(split_a.train.exclude_sources.contains(s));
            assert!(unseen_constructions.exclude_sources.contains(s));
        }
        for c in &unseen_constructions.include_constructions {
            assert!(split_a.train.exclude_constructions.contains(c));
        }
        // Earlier cut excludes the revision-only source at cut_ns=2000.
        let earlier =
            prospective_family_split(&dir, &verified, 1500, 3000, "seed-v1").expect("earlier");
        assert_eq!(earlier.total_sources, 12);

        // Adversarial controls: zero cut_ns and holdout_bps >= 10_000 fail closed.
        assert!(prospective_family_split(&dir, &verified, 0, 3000, "seed-v1").is_err());
        assert!(prospective_family_split(&dir, &verified, full_cut, 10_000, "seed-v1").is_err());

        // Device selection: Flex works; unknown device refuses fail-closed.
        assert!(device("flex").is_ok());
        assert!(device("bogus:0").is_err());

        let _ = fs::remove_dir_all(&dir);
    }
}
