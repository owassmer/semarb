//! Readings that outlive a run (`NEIGHBORHOOD.md`, "Readings").
//!
//! A text's reading — its tokens read by the reader and scored by the learned pooling head — is
//! stored as the associative log-sum-exp triple `(max_logit, sum_exp, weighted_sum)` where:
//! - `max_logit = max_t l_t`,
//! - `sum_exp = sum_t exp(l_t - max_logit)`,
//! - `weighted_sum = sum_t exp(l_t - max_logit) * h_t`.
//!
//! Combining any unordered set of passages for a subject (`[title, subtitle, disclaimer,
//! cited_clauses]`) merges their triples under the global maximum logit, yielding exact global
//! softmax attention across every token of every passage: permutation-invariant, associative,
//! zero extra encoder forward passes, and boilerplate disclaimers automatically receive negligible
//! weight instead of `1/N` document averaging.
//!
//! A reading is keyed under the digest of the coder's precision-bound reader and pooling weights
//! and the digest of the token IDs. The first reading stored is canonical; corrupt, truncated, or
//! format-mismatched files are refused explicitly.

use super::history::Text;
use burn::tensor::ElementConversion;
use reading::encoder::HIDDEN;
use sha2::{Digest, Sha256};
use std::{
    io::ErrorKind,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

/// What a stored reading's file begins with (Format 2: associative `(max_logit, sum_exp, weighted_sum)`).
const MAGIC: &[u8; 16] = b"zstar-reading-2\0";
/// Legacy v1 magic refused explicitly by name.
const LEGACY_V1_MAGIC: &[u8; 16] = b"zstar-reading-1\0";
// classified(wire_fact): SHA-256 digests are 32 bytes, an f32 is 4 bytes, plus max_logit and sum_exp (2 f32s)
/// A stored reading's file: the magic, the coder's digest, the tokens' digest,
/// `(max_logit, sum_exp, weighted_sum)`, and the SHA-256 seal of everything before it.
const LEN: usize = MAGIC.len() + 32 + 32 + 4 + 4 + 4 * HIDDEN + 32;

/// Writes of this process, so two of its writers never share a staging file.
static WRITES: AtomicU64 = AtomicU64::new(0);

/// Associative attention-pooling sufficient statistics for one passage's tokens.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PooledReading {
    /// Maximum pooling logit across all tokens of this passage.
    pub max_logit: f32,
    /// `sum_t exp(logit_t - max_logit)` (strictly positive and finite).
    pub sum_exp: f32,
    /// `sum_t exp(logit_t - max_logit) * h_t`.
    pub weighted_sum: [f32; HIDDEN],
}

impl PooledReading {
    /// Exact pooled hidden vector for this single passage alone (`weighted_sum / sum_exp`).
    pub fn pooled_vector(&self) -> [f32; HIDDEN] {
        combine_readings(&[self])
    }
}

/// Summary statistics from an unlabeled corpus whitening pass over a Format-2 reading store.
#[derive(Clone, Debug)]
pub struct CorpusWhitening {
    pub mean: Vec<f32>,
    pub inv_std: Vec<f32>,
    pub readings: u64,
    pub sample_size: usize,
    pub raw_mean_pairwise_cosine: f64,
    pub whitened_mean_pairwise_cosine: f64,
}

// classified(measured_machine): variance stabilization floor matching LayerNorm/whitening conditioning
const CORPUS_WHITEN_VAR_EPS: f64 = 1e-4;
// classified(measured_machine): maximum inverse standard deviation bounding degenerate dimensions
const CORPUS_WHITEN_MAX_INV_STD: f64 = 10.0;
// classified(objective_output): deterministic reservoir size for before/after pairwise cosine diagnostic
const WHITEN_COSINE_SAMPLE: usize = 256;
// classified(measured_machine): L2 norm stabilization floor for cosine similarity calculation
const COSINE_NORM_EPS: f64 = 1e-12;

fn mean_pairwise_cosine(vecs: &[[f64; HIDDEN]]) -> f64 {
    // classified(wire_fact): pairwise cosine requires at least 2 distinct vectors
    if vecs.len() < 2 {
        return 0.0;
    }
    let mut unit: Vec<[f64; HIDDEN]> = Vec::with_capacity(vecs.len());
    for v in vecs {
        let norm = v
            .iter()
            .map(|x| x * x)
            .sum::<f64>()
            .add_eps_sqrt();
        let mut u = [0.0f64; HIDDEN];
        for (dst, &src) in u.iter_mut().zip(v.iter()) {
            *dst = src / norm;
        }
        unit.push(u);
    }
    let mut sum = 0.0f64;
    let mut pairs: u64 = 0;
    for i in 0..unit.len() {
        for j in (i + 1)..unit.len() {
            let dot: f64 = unit[i].iter().zip(unit[j].iter()).map(|(a, b)| a * b).sum();
            sum += dot;
            pairs += 1;
        }
    }
    if pairs == 0 {
        0.0
    } else if let Ok(p) = u32::try_from(pairs) {
        sum / f64::from(p)
    } else {
        0.0
    }
}

trait AddEpsSqrt {
    fn add_eps_sqrt(self) -> f64;
}
impl AddEpsSqrt for f64 {
    fn add_eps_sqrt(self) -> f64 {
        (self + COSINE_NORM_EPS).sqrt()
    }
}

/// Compute exact online `f64` Welford `(mean, inv_std)` over all unique unlabeled Format-2
/// readings stored under `(root, coder)` (strictly deterministic sorted traversal).
pub fn compute_store_whitening(root: &Path, coder: [u8; 32]) -> Result<CorpusWhitening, String> {
    let store = Store::open(root, coder)?;
    let mut mean = [0.0f64; HIDDEN];
    let mut m2 = [0.0f64; HIDDEN];
    let mut count: u64 = 0;
    let mut sample: Vec<[f64; HIDDEN]> = Vec::with_capacity(WHITEN_COSINE_SAMPLE);
    store.for_each_reading(|reading| {
        let pooled = reading.pooled_vector();
        count = count.checked_add(1).ok_or("reading count overflow")?;
        let n_f = f64::from(u32::try_from(count.min(u64::from(u32::MAX))).map_err(|_| "count")?);
        let mut v64 = [0.0f64; HIDDEN];
        for d in 0..HIDDEN {
            let x = f64::from(pooled[d]);
            v64[d] = x;
            let delta = x - mean[d];
            mean[d] += delta / n_f;
            let delta2 = x - mean[d];
            m2[d] += delta * delta2;
        }
        if sample.len() < WHITEN_COSINE_SAMPLE {
            sample.push(v64);
        }
        Ok(())
    })?;
    if count == 0 {
        return Err(format!(
            "no Format-2 readings found in store {} for coder {}",
            root.display(),
            hex(&coder)
        ));
    }
    let denom = if count > 1 {
        f64::from(u32::try_from((count - 1).min(u64::from(u32::MAX))).map_err(|_| "count")?)
    } else {
        1.0
    };
    let mut mean_f32 = Vec::with_capacity(HIDDEN);
    let mut inv_std_f32 = Vec::with_capacity(HIDDEN);
    let mut inv_std_f64 = [0.0f64; HIDDEN];
    for d in 0..HIDDEN {
        let var = (m2[d] / denom).max(0.0);
        let inv = (var + CORPUS_WHITEN_VAR_EPS)
            .sqrt()
            .recip()
            .min(CORPUS_WHITEN_MAX_INV_STD);
        inv_std_f64[d] = inv;
        mean_f32.push(mean[d].elem::<f32>());
        inv_std_f32.push(inv.elem::<f32>());
    }
    let raw_cos = mean_pairwise_cosine(&sample);
    let whitened_sample: Vec<[f64; HIDDEN]> = sample
        .iter()
        .map(|v| {
            let mut out = [0.0f64; HIDDEN];
            for d in 0..HIDDEN {
                out[d] = (v[d] - mean[d]) * inv_std_f64[d];
            }
            out
        })
        .collect();
    let whitened_cos = mean_pairwise_cosine(&whitened_sample);
    Ok(CorpusWhitening {
        mean: mean_f32,
        inv_std: inv_std_f32,
        readings: count,
        sample_size: sample.len(),
        raw_mean_pairwise_cosine: raw_cos,
        whitened_mean_pairwise_cosine: whitened_cos,
    })
}

/// Exact associative global-softmax pooling across any unordered set of passages.
///
/// Mathematically identical to concatenating all tokens across all passages and computing a single
/// softmax attention pool over all tokens. Returns all-zero for an empty slice.
pub fn combine_readings(readings: &[&PooledReading]) -> [f32; HIDDEN] {
    if readings.is_empty() {
        return [0.0f32; HIDDEN];
    }
    let mut max_logit = f64::NEG_INFINITY;
    for r in readings {
        let m = f64::from(r.max_logit);
        if m > max_logit {
            max_logit = m;
        }
    }
    let mut total_z = 0.0f64;
    let mut acc = [0.0f64; HIDDEN];
    for r in readings {
        let scale = (f64::from(r.max_logit) - max_logit).exp();
        total_z += scale * f64::from(r.sum_exp);
        for (slot, &w) in acc.iter_mut().zip(&r.weighted_sum) {
            *slot += scale * f64::from(w);
        }
    }
    let mut out = [0.0f32; HIDDEN];
    if total_z > 0.0 && total_z.is_finite() {
        for (slot, &v) in out.iter_mut().zip(&acc) {
            *slot = (v / total_z).elem::<f32>();
        }
    }
    out
}

/// The digest a text's reading is kept under: of its token IDs, in order, as the reader reads
/// them. Two texts of one key read alike only where their tokens agree, so the tokens, not the
/// key, name what was read.
pub fn tokens_digest(text: &Text) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"zstar tokens\0");
    let mut bytes = Vec::with_capacity(4 * text.tokens.len());
    for id in text.tokens.iter() {
        bytes.extend_from_slice(&id.to_le_bytes());
    }
    h.update(&bytes);
    h.finalize().into()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The readings one coder has made, kept on disk.
pub struct Store {
    dir: PathBuf,
    coder: [u8; 32],
}

impl Store {
    /// The readings coder `coder` has made, under `root`.
    pub fn open(root: &Path, coder: [u8; 32]) -> Result<Store, String> {
        let dir = root.join(hex(&coder));
        std::fs::create_dir_all(&dir).map_err(|e| format!("readings {}: {e}", dir.display()))?;
        Ok(Store { dir, coder })
    }

    pub fn coder(&self) -> &[u8; 32] {
        &self.coder
    }

    /// Deterministically traverse and verify every stored Format-2 reading in this store
    /// (sorted by hex token digest, skipping staging temp files beginning with `.`).
    pub fn for_each_reading(
        &self,
        mut visit: impl FnMut(&PooledReading) -> Result<(), String>,
    ) -> Result<u64, String> {
        let mut shards: Vec<(String, PathBuf)> = Vec::new();
        for entry in
            std::fs::read_dir(&self.dir).map_err(|e| format!("readings {}: {e}", self.dir.display()))?
        {
            let entry = entry.map_err(|e| format!("readings {}: {e}", self.dir.display()))?;
            let path = entry.path();
            if !path.is_dir() {
                continue;
            }
            let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
                continue;
            };
            if name.len() == 2 {
                shards.push((name, path));
            }
        }
        shards.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let mut count: u64 = 0;
        for (prefix, shard_dir) in shards {
            let mut files: Vec<(String, PathBuf)> = Vec::new();
            for entry in std::fs::read_dir(&shard_dir)
                .map_err(|e| format!("readings {}: {e}", shard_dir.display()))?
            {
                let entry =
                    entry.map_err(|e| format!("readings {}: {e}", shard_dir.display()))?;
                let path = entry.path();
                if !path.is_file() {
                    continue;
                }
                let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
                    continue;
                };
                if name.as_bytes().first() == Some(&b'.') || name.len() != 62 {
                    continue;
                }
                files.push((name, path));
            }
            files.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            for (suffix, path) in files {
                let full_hex = format!("{prefix}{suffix}");
                let digest = exact::schema::Digest::from_lower_hex(full_hex.as_bytes())
                    .ok_or_else(|| format!("reading {}: non-hex filename", path.display()))?;
                let tokens: [u8; 32] = digest
                    .bytes()
                    .try_into()
                    .map_err(|_| "token digest length".to_owned())?;
                let bytes = std::fs::read(&path)
                    .map_err(|e| format!("reading {}: {e}", path.display()))?;
                let parsed = self
                    .parse(&tokens, &bytes)
                    .map_err(|fault| format!("reading {}: {fault}", path.display()))?;
                visit(&parsed)?;
                count = count.checked_add(1).ok_or("reading count overflow")?;
            }
        }
        Ok(count)
    }

    fn path(&self, tokens: &[u8; 32]) -> PathBuf {
        let name = hex(tokens);
        self.dir.join(&name[..2]).join(&name[2..])
    }

    /// Whether a reading is kept for tokens of digest `tokens`: its file is there.
    pub fn holds(&self, tokens: &[u8; 32]) -> bool {
        self.path(tokens).exists()
    }

    /// The reading kept for tokens of digest `tokens`, where one is.
    pub fn get(&self, tokens: &[u8; 32]) -> Result<Option<PooledReading>, String> {
        let path = self.path(tokens);
        let bytes = match std::fs::read(&path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("reading {}: {e}", path.display())),
        };
        self.parse(tokens, &bytes)
            .map(Some)
            .map_err(|fault| format!("reading {}: {fault}", path.display()))
    }

    /// Keep `reading` for tokens of digest `tokens`, and give the reading kept: this one, or the
    /// one another writer kept first.
    pub fn put(
        &self,
        tokens: &[u8; 32],
        reading: &PooledReading,
    ) -> Result<PooledReading, String> {
        if !reading.max_logit.is_finite()
            || !reading.sum_exp.is_finite()
            || reading.sum_exp <= 0.0
            || reading.weighted_sum.iter().any(|x| !x.is_finite())
        {
            return Err("refusing to store nonfinite or empty pooled reading".into());
        }
        let path = self.path(tokens);
        let shard = path.parent().ok_or("a reading with no directory")?;
        std::fs::create_dir_all(shard).map_err(|e| format!("readings {}: {e}", shard.display()))?;
        let staged = shard.join(format!(
            ".{}.{}.{}",
            hex(tokens),
            std::process::id(),
            WRITES.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::write(&staged, self.encode(tokens, reading))
            .map_err(|e| format!("reading {}: {e}", staged.display()))?;
        let linked = std::fs::hard_link(&staged, &path);
        std::fs::remove_file(&staged).map_err(|e| format!("reading {}: {e}", staged.display()))?;
        match linked {
            Ok(()) => Ok(*reading),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => self
                .get(tokens)?
                .ok_or_else(|| format!("reading {}: kept and then gone", path.display())),
            Err(e) => Err(format!("reading {}: {e}", path.display())),
        }
    }

    fn encode(&self, tokens: &[u8; 32], reading: &PooledReading) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(LEN);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&self.coder);
        bytes.extend_from_slice(tokens);
        bytes.extend_from_slice(&reading.max_logit.to_le_bytes());
        bytes.extend_from_slice(&reading.sum_exp.to_le_bytes());
        for x in &reading.weighted_sum {
            bytes.extend_from_slice(&x.to_le_bytes());
        }
        let sealed: [u8; 32] = Sha256::digest(&bytes).into();
        bytes.extend_from_slice(&sealed);
        bytes
    }

    fn parse(&self, tokens: &[u8; 32], bytes: &[u8]) -> Result<PooledReading, String> {
        if bytes.len() >= LEGACY_V1_MAGIC.len() && &bytes[..LEGACY_V1_MAGIC.len()] == LEGACY_V1_MAGIC
        {
            return Err(
                "legacy zstar-reading-1 format refused; Format 2 associative pooling required"
                    .into(),
            );
        }
        if bytes.len() != LEN {
            return Err(format!("{} bytes, not {LEN}", bytes.len()));
        }
        let (body, sealed) = bytes.split_at(LEN - 32);
        if Sha256::digest(body)[..] != *sealed {
            return Err("contents that are not what its digest states".into());
        }
        let (magic, rest) = body.split_at(MAGIC.len());
        let (coder, rest) = rest.split_at(32);
        let (stated, rest) = rest.split_at(32);
        let (meta, values) = rest.split_at(8);
        if magic != MAGIC {
            return Err("not a reading".into());
        }
        if coder != self.coder || stated != tokens {
            return Err("a reading of another coder or other tokens".into());
        }
        let (meta_floats, meta_left) = meta.as_chunks::<4>();
        if !meta_left.is_empty() || meta_floats.len() != 2 {
            return Err("invalid reading metadata".into());
        }
        let max_logit = f32::from_le_bytes(meta_floats[0]);
        let sum_exp = f32::from_le_bytes(meta_floats[1]);
        if !max_logit.is_finite() || !sum_exp.is_finite() || sum_exp <= 0.0 {
            return Err("nonfinite or nonpositive pooling statistics".into());
        }
        let (floats, left) = values.as_chunks::<4>();
        if !left.is_empty() || floats.len() != HIDDEN {
            return Err("a reading of the wrong width".into());
        }
        let mut weighted_sum = [0f32; HIDDEN];
        for (slot, x) in weighted_sum.iter_mut().zip(floats) {
            *slot = f32::from_le_bytes(*x);
            if !slot.is_finite() {
                return Err("a reading that is not finite".into());
            }
        }
        Ok(PooledReading {
            max_logit,
            sum_exp,
            weighted_sum,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::{
        name::{Scoped, Source},
        schema::{Digest, SourceVersion},
    };
    use std::sync::Arc;

    fn text(tokens: Vec<u32>) -> Text {
        let key = [7u8; 32];
        Text {
            version: SourceVersion {
                source: Source::of(Scoped::of(b"registry", b"test")),
                digest: Digest::from_bytes(&key).expect("32 bytes"),
            },
            key,
            tokens: Arc::new(tokens),
        }
    }

    fn reading(max_logit: f32, sum_exp: f32, seed: f32) -> PooledReading {
        let mut weighted_sum = [0f32; HIDDEN];
        for (i, x) in weighted_sum.iter_mut().enumerate() {
            *x = seed + f32::from(u16::try_from(i).expect("a small index"));
        }
        PooledReading {
            max_logit,
            sum_exp,
            weighted_sum,
        }
    }

    /// A reading kept is the reading read back, the first kept is the one every later writer
    /// gets, and a reading is kept by its tokens, not its key.
    #[test]
    fn the_first_reading_kept_is_the_reading() -> Result<(), String> {
        let root = std::env::temp_dir().join(format!("zstar-readings-v2-{}", std::process::id()));
        let store = Store::open(&root, [1u8; 32])?;
        let a = tokens_digest(&text(vec![1, 2, 3]));
        let b = tokens_digest(&text(vec![1, 2, 4]));
        assert_ne!(a, b, "texts of one key and other tokens are other readings");
        assert_eq!(store.get(&a)?, None);
        let r1 = reading(2.5, 3.0, 0.5);
        let r2 = reading(-1.0, 1.5, 9.0);
        assert_eq!(store.put(&a, &r1)?, r1);
        assert_eq!(store.get(&a)?, Some(r1));
        // A second writer of the same tokens gets the first one's reading.
        assert_eq!(store.put(&a, &r2)?, r1);
        assert_eq!(store.get(&b)?, None);
        // Another coder's readings are its own.
        let other = Store::open(&root, [2u8; 32])?;
        assert_eq!(other.get(&a)?, None);
        std::fs::remove_dir_all(&root).map_err(|e| e.to_string())?;
        Ok(())
    }

    /// Combining multiple passages is permutation-invariant, matches exact single-pass global
    /// token softmax, and downweights low-logit boilerplate passages automatically.
    #[test]
    fn associative_combine_matches_global_softmax_and_suppresses_boilerplate() {
        // Passage 1: informative title (2 tokens with logits 4.0 and 3.0).
        // Passage 2: boilerplate disclaimer (2 tokens with logits -6.0 and -7.0).
        let make_from_tokens = |tokens: &[(f32, f32)]| -> PooledReading {
            let max_l = tokens
                .iter()
                .map(|(l, _)| *l)
                .fold(f32::NEG_INFINITY, f32::max);
            let mut sum_exp = 0.0f32;
            let mut ws = [0.0f32; HIDDEN];
            for &(l, val) in tokens {
                let w = (l - max_l).exp();
                sum_exp += w;
                for (i, slot) in ws.iter_mut().enumerate() {
                    *slot += w * (val + 0.001 * f32::from(u16::try_from(i).expect("idx")));
                }
            }
            PooledReading {
                max_logit: max_l,
                sum_exp,
                weighted_sum: ws,
            }
        };
        let p1_tokens = [(4.0f32, 10.0f32), (3.0, 8.0)];
        let p2_tokens = [(-6.0f32, -50.0f32), (-7.0, -60.0)];
        let p1 = make_from_tokens(&p1_tokens);
        let p2 = make_from_tokens(&p2_tokens);
        let all_tokens = [p1_tokens[0], p1_tokens[1], p2_tokens[0], p2_tokens[1]];
        let single_pass = make_from_tokens(&all_tokens).pooled_vector();
        let ab = combine_readings(&[&p1, &p2]);
        let ba = combine_readings(&[&p2, &p1]);
        for d in 0..HIDDEN {
            assert!((ab[d] - ba[d]).abs() < 1e-6, "permutation invariance at {d}");
            assert!(
                (ab[d] - single_pass[d]).abs() < 1e-5,
                "global softmax equivalence at {d}: {} vs {}",
                ab[d],
                single_pass[d]
            );
        }
        // Informative title dominates despite boilerplate having large opposite values.
        assert!(ab[0] > 9.0, "boilerplate suppressed, got {}", ab[0]);
    }

    /// A file altered, cut short, legacy v1, or stated for other tokens is refused.
    #[test]
    fn a_reading_that_is_not_what_it_states_is_refused() -> Result<(), String> {
        let root =
            std::env::temp_dir().join(format!("zstar-readings-v2-bad-{}", std::process::id()));
        let store = Store::open(&root, [3u8; 32])?;
        let a = tokens_digest(&text(vec![5, 6]));
        store.put(&a, &reading(0.0, 1.0, 1.0))?;
        let path = store.path(&a);
        let good = std::fs::read(&path).map_err(|e| e.to_string())?;
        let mut altered = good.clone();
        altered[MAGIC.len() + 64 + 10] ^= 1;
        std::fs::write(&path, &altered).map_err(|e| e.to_string())?;
        assert!(store.get(&a).is_err());
        std::fs::write(&path, &good[..good.len() - 1]).map_err(|e| e.to_string())?;
        assert!(store.get(&a).is_err());
        // Legacy v1 file refused explicitly by name.
        let mut legacy = vec![0u8; 128];
        legacy[..LEGACY_V1_MAGIC.len()].copy_from_slice(LEGACY_V1_MAGIC);
        std::fs::write(&path, &legacy).map_err(|e| e.to_string())?;
        let err = store.get(&a).expect_err("legacy v1 must be refused");
        assert_eq!(
            err,
            format!(
                "reading {}: legacy zstar-reading-1 format refused; Format 2 associative pooling required",
                path.display()
            )
        );
        // The same bytes under another tokens' name.
        let b = tokens_digest(&text(vec![5, 7]));
        let moved = store.path(&b);
        std::fs::create_dir_all(moved.parent().ok_or("a parent")?).map_err(|e| e.to_string())?;
        std::fs::write(&moved, &good).map_err(|e| e.to_string())?;
        assert!(store.get(&b).is_err());
        std::fs::remove_dir_all(&root).map_err(|e| e.to_string())?;
        Ok(())
    }
}
