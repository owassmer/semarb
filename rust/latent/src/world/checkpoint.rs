//! A single self-checking, atomic checkpoint (Format 6: `"semarb world 6\n"`).
//! Burn restores the saved ParamIds before loading Adam moments. Never continue with a fresh
//! optimizer by accident.
//!
//! Pillar 6 additions:
//! - `Lineage` persists `(trained_tape, through, max_maturity_wall_ns)` for strict cross-tape
//!   wall-clock causality (`obs.tape == trained_tape => obs.cut > through`;
//!   `obs.tape != trained_tape => obs.at.wall_ns > max_maturity_wall_ns`).
//! - Persists the streaming `LatentManifold` (`mean`, diagonal + rank-16 Oja sketch) inside the
//!   checkpoint commitment for out-of-support Mahalanobis epistemic novelty detection.
//! - Refuses older Format 5 checkpoints explicitly by name.

use super::epistemic::LatentManifold;
use super::{Processor, Trainer};
use burn::{module::Module, prelude::Device, store::ModuleRecord, tensor::Bytes};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io::{Read, Write},
    path::Path,
};

const HEADER: &[u8] = b"semarb world 6\n";
const PREFIX: &[u8] = b"semarb world ";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lineage {
    pub architecture: super::Architecture,
    /// Identity digest of the tape the model trained on (for cross-tape causality).
    pub trained_tape: Option<[u8; 32]>,
    pub through: Option<u64>,
    /// Maximum wall-clock maturity timestamp (ns) of all training evidence observed so far.
    pub max_maturity_wall_ns: Option<u64>,
    pub steps: u64,
    pub tokenizer: [u8; 32],
    pub config: [u8; 32],
    pub initial: [u8; 32],
    pub prefix: [u8; 32],
    pub prior: Option<[u8; 32]>,
}

fn hash_file(p: &Path) -> Result<[u8; 32], String> {
    let mut hash = Sha256::new();
    let mut file = File::open(p).map_err(|e| e.to_string())?;
    std::io::copy(&mut file, &mut hash).map_err(|e| e.to_string())?;
    Ok(hash.finalize().into())
}

impl Lineage {
    /// `initial` is the digest of the reader's weights file, as its loader computed it.
    pub(super) fn new(
        reader: &Path,
        p: &Processor,
        architecture: super::Architecture,
        initial: [u8; 32],
    ) -> Result<Self, String> {
        Ok(Self {
            architecture,
            trained_tape: None,
            through: None,
            max_maturity_wall_ns: None,
            steps: 0,
            tokenizer: *p.digest(),
            config: hash_file(&reader.join("config.json"))?,
            initial,
            prefix: [0; 32],
            prior: None,
        })
    }
}

fn write_part(w: &mut File, h: &mut Sha256, bytes: &[u8]) -> Result<(), String> {
    w.write_all(bytes).map_err(|e| e.to_string())?;
    h.update(bytes);
    Ok(())
}

fn write_blob(w: &mut File, h: &mut Sha256, b: Bytes) -> Result<(), String> {
    write_part(w, h, &b.len().to_le_bytes())?;
    write_part(w, h, &b)
}

fn write_raw_blob(w: &mut File, h: &mut Sha256, b: &[u8]) -> Result<(), String> {
    write_part(w, h, &b.len().to_le_bytes())?;
    write_part(w, h, b)
}

fn read<const N: usize>(f: &mut File, h: &mut Sha256) -> Result<[u8; N], String> {
    let mut x = [0; N];
    f.read_exact(&mut x).map_err(|e| e.to_string())?;
    h.update(x);
    Ok(x)
}

fn raw_bytes(f: &mut File, h: &mut Sha256) -> Result<Vec<u8>, String> {
    let len = usize::from_le_bytes(read(f, h)?);
    let l = u64::try_from(len).map_err(|_| "length")?;
    if l > f.metadata().map_err(|e| e.to_string())?.len() {
        return Err("invalid record length".into());
    }
    let mut x = Vec::new();
    x.try_reserve_exact(len).map_err(|e| e.to_string())?;
    f.take(l).read_to_end(&mut x).map_err(|e| e.to_string())?;
    if x.len() != len {
        return Err("short record".into());
    }
    h.update(&x);
    Ok(x)
}

fn bytes(f: &mut File, h: &mut Sha256) -> Result<Bytes, String> {
    Ok(Bytes::from_bytes_vec(raw_bytes(f, h)?))
}

fn check_header(head: &[u8; HEADER.len()]) -> Result<(), String> {
    if head == HEADER {
        return Ok(());
    }
    if &head[..PREFIX.len()] == PREFIX {
        if let Ok(line) = std::str::from_utf8(head) {
            if let Some((first, _)) = line.split_once('\n') {
                if let Some((_, ver)) = first.rsplit_once(' ') {
                    return Err(format!(
                        "state checkpoint of format {ver} refused; this build requires semarb world 6"
                    ));
                }
            }
        }
    }
    Err("unknown state checkpoint".into())
}

impl Trainer {
    /// Save an untrained step-0 checkpoint (e.g. after unlabeled corpus whitening via
    /// `set_reading_moments`). Strictly enforces `steps == 0`, `through == None`,
    /// `trained_tape == None`, and `max_maturity_wall_ns == None` so it remains 100% causal
    /// and prospective on every tape.
    pub fn save_untrained(&mut self, path: &Path) -> Result<[u8; 32], String> {
        if self.lineage.steps != 0
            || self.lineage.through.is_some()
            || self.lineage.trained_tape.is_some()
            || self.lineage.max_maturity_wall_ns.is_some()
        {
            return Err("save_untrained requires a step-0 checkpoint with no training evidence".into());
        }
        self.write_checkpoint(path, 0, [0; 32], false)
    }

    pub fn save(
        &mut self,
        path: &Path,
        through: u64,
        prefix: [u8; 32],
    ) -> Result<[u8; 32], String> {
        if self.lineage.steps == 0 || self.lineage.through.is_none_or(|cut| through < cut) {
            return Err("cannot publish untrained or future weights".into());
        }
        self.write_checkpoint(path, through, prefix, true)
    }

    fn write_checkpoint(
        &mut self,
        path: &Path,
        through: u64,
        prefix: [u8; 32],
        trained: bool,
    ) -> Result<[u8; 32], String> {
        let mut name = path.as_os_str().to_owned();
        name.push(format!(".{}.tmp", std::process::id()));
        let tmp = Path::new(&name);
        let mut file = File::options()
            .create_new(true)
            .write(true)
            .open(tmp)
            .map_err(|e| e.to_string())?;
        let mut save = || -> Result<[u8; 32], String> {
            let mut h = Sha256::new();
            for slice in [
                HEADER,
                &through.to_le_bytes(),
                &self.lineage.steps.to_le_bytes(),
                &self.lineage.architecture.width.to_le_bytes(),
                &self.lineage.architecture.heads.to_le_bytes(),
                &self.lineage.architecture.blocks.to_le_bytes(),
                &self.lineage.architecture.scales.to_le_bytes(),
                &self.lineage.architecture.neighbors.to_le_bytes(),
                &self.lineage.architecture.probes.to_le_bytes(),
                &self.lineage.architecture.recall.to_le_bytes(),
                &self.lineage.tokenizer,
                &self.lineage.config,
                &self.lineage.initial,
                &prefix,
            ] {
                write_part(&mut file, &mut h, slice)?;
            }
            match self.lineage.trained_tape {
                Some(tape) => {
                    write_part(&mut file, &mut h, &[1])?;
                    write_part(&mut file, &mut h, &tape)?;
                }
                None => write_part(&mut file, &mut h, &[0])?,
            }
            match self.lineage.max_maturity_wall_ns {
                Some(wall) => {
                    write_part(&mut file, &mut h, &[1])?;
                    write_part(&mut file, &mut h, &wall.to_le_bytes())?;
                }
                None => write_part(&mut file, &mut h, &[0])?,
            }
            match self.lineage.prior {
                Some(digest) => {
                    write_part(&mut file, &mut h, &[1])?;
                    write_part(&mut file, &mut h, &digest)?;
                }
                None => write_part(&mut file, &mut h, &[0])?,
            }
            write_raw_blob(&mut file, &mut h, &self.manifold.encode())?;
            let mut net_to_save = self.net.clone();
            if net_to_save.reader.dtype()? != reading::governance::FloatDType::F32 {
                net_to_save.set_reader_dtype(reading::governance::FloatDType::F32);
            }
            write_blob(
                &mut file,
                &mut h,
                net_to_save
                    .into_record()
                    .into_bytes()
                    .map_err(|e| e.to_string())?,
            )?;
            write_blob(
                &mut file,
                &mut h,
                self.opt.into_bytes().map_err(|e| e.to_string())?,
            )?;
            let digest: [u8; 32] = h.finalize().into();
            file.write_all(&digest)
                .and_then(|()| file.sync_all())
                .map_err(|e| e.to_string())?;
            fs::rename(tmp, path).map_err(|e| e.to_string())?;
            if trained {
                self.lineage.through = Some(through);
                self.lineage.prefix = prefix;
            }
            Ok(digest)
        };
        let out = save();
        if out.is_err() {
            let _ = fs::remove_file(tmp);
        }
        out
    }

    pub fn resume(reader: &Path, device: Device, path: &Path) -> Result<(Self, [u8; 32]), String> {
        let mut f = File::open(path).map_err(|e| e.to_string())?;
        let mut h = Sha256::new();
        let head = read::<{ HEADER.len() }>(&mut f, &mut h)?;
        check_header(&head)?;
        let through = u64::from_le_bytes(read(&mut f, &mut h)?);
        let steps = u64::from_le_bytes(read(&mut f, &mut h)?);
        let architecture = super::Architecture {
            width: usize::from_le_bytes(read(&mut f, &mut h)?),
            heads: usize::from_le_bytes(read(&mut f, &mut h)?),
            blocks: usize::from_le_bytes(read(&mut f, &mut h)?),
            scales: usize::from_le_bytes(read(&mut f, &mut h)?),
            neighbors: usize::from_le_bytes(read(&mut f, &mut h)?),
            probes: usize::from_le_bytes(read(&mut f, &mut h)?),
            recall: usize::from_le_bytes(read(&mut f, &mut h)?),
        };
        let mut trainer = Self::new(reader, device, architecture)?;
        for expected in [
            trainer.lineage.tokenizer,
            trainer.lineage.config,
            trainer.lineage.initial,
        ] {
            if read::<32>(&mut f, &mut h)? != expected {
                return Err("reader configuration, tokenizer or initial weights changed".into());
            }
        }
        let prefix = read(&mut f, &mut h)?;
        let trained_tape = match read::<1>(&mut f, &mut h)?[0] {
            0 => None,
            1 => Some(read(&mut f, &mut h)?),
            _ => return Err("invalid trained_tape marker in checkpoint".into()),
        };
        let max_maturity_wall_ns = match read::<1>(&mut f, &mut h)?[0] {
            0 => None,
            1 => Some(u64::from_le_bytes(read(&mut f, &mut h)?)),
            _ => return Err("invalid max_maturity_wall_ns marker in checkpoint".into()),
        };
        if steps == 0 {
            if through != 0
                || prefix != [0; 32]
                || trained_tape.is_some()
                || max_maturity_wall_ns.is_some()
            {
                return Err("step-0 checkpoint cannot carry training lineage".into());
            }
            trainer.lineage.through = None;
        } else {
            trainer.lineage.through = Some(through);
        }
        trainer.lineage.steps = steps;
        trainer.lineage.prefix = prefix;
        trainer.lineage.trained_tape = trained_tape;
        trainer.lineage.max_maturity_wall_ns = max_maturity_wall_ns;
        trainer.lineage.prior = match read::<1>(&mut f, &mut h)?[0] {
            0 => None,
            1 => Some(read(&mut f, &mut h)?),
            _ => return Err("invalid prior marker in checkpoint".into()),
        };
        let manifold_bytes = raw_bytes(&mut f, &mut h)?;
        trainer.manifold = LatentManifold::decode(&manifold_bytes, architecture.width)?;
        let weights = bytes(&mut f, &mut h)?;
        let moments = bytes(&mut f, &mut h)?;
        let digest: [u8; 32] = h.finalize().into();
        let mut suffix = [0; 32];
        f.read_exact(&mut suffix).map_err(|e| e.to_string())?;
        if digest != suffix || f.read(&mut [0]).map_err(|e| e.to_string())? != 0 {
            return Err("invalid checkpoint commitment".into());
        }
        let record = ModuleRecord::from_bytes(weights).map_err(|e| e.to_string())?;
        trainer.net = trainer
            .net
            .try_load_record(record)
            .map_err(|e| e.to_string())?
            .train();
        trainer.opt = trainer.opt.from_bytes(moments).map_err(|e| e.to_string())?;
        Ok((trainer, digest))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legacy_format_5_checkpoint_is_refused_by_name() {
        let mut legacy = [0u8; HEADER.len()];
        legacy.copy_from_slice(b"semarb world 5\n");
        let err = check_header(&legacy).expect_err("format 5 must be refused");
        assert_eq!(
            err,
            "state checkpoint of format 5 refused; this build requires semarb world 6"
        );
    }
}
