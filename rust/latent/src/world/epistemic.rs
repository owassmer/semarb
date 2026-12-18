//! Pillar 6: Explicit out-of-support epistemic novelty detection (`ACCEPTANCE.md` §E1) and
//! deterministic bootstrap weights for randomized-prior residual head ensembles.
//!
//! Tracks exact streaming first/second moments (`mean`, `m2_diag`) plus a compact rank-`R` Oja
//! covariance subspace over training latent states `z in R^W`, persisted inside `"semarb world 6\n"`
//! checkpoints. Computes dimension-normalized Mahalanobis distance in microseconds and couples
//! with `recall_max_sim`, `head_tv_spread`, and `missing_sources` so unseen regimes automatically
//! widen credal radii `K` without ever touching certified support `Gamma`.

use burn::tensor::ElementConversion;
use sha2::{Digest, Sha256};

// classified(measured_machine): number of lightweight randomized-prior residual head ensemble members
pub const ENSEMBLE_HEADS: usize = 5;

// classified(measured_machine): rank of online Oja covariance sketch for latent manifold novelty
pub(super) const SKETCH_RANK: usize = 16;

// classified(measured_machine): variance regularization floor preventing division by zero in Mahalanobis
const VAR_FLOOR: f64 = 1e-4;

// classified(measured_machine): EMA learning-rate floor (~100-observation window) tracking current-weight latent manifold without stale step-0 drift
const MANIFOLD_MIN_STEP: f64 = 0.01;

// classified(measured_machine): default in-support novelty baseline before sufficient training count
const MIN_COUNT_FOR_MANIFOLD: u64 = 8;

/// Explicit out-of-support epistemic novelty coordinates emitted on every `Estimate` and `Issue`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Epistemic {
    /// Dimension-normalized Mahalanobis distance of `z` from the training latent manifold
    /// (`~1.0` in-distribution; grows monotonically out of support; `0.0` before manifold init).
    pub mahalanobis_z: f32,
    /// Maximum whitened recall similarity among recalled neighbors (`[-1, 1]`, `0.0` if none).
    pub recall_max_sim: f32,
    /// Maximum pairwise Total Variation distance across the `M = 5` ensemble head replicas (`[0, 1]`).
    pub head_tv_spread: f32,
    /// Number of missing/unresolved governing sources at the observation cut.
    pub missing_sources: u32,
}

/// Streaming latent-state manifold statistics `(mu_z, diag + rank-R covariance sketch)` updated
/// strictly on training batches inside `Trainer` and serialized in the checkpoint.
#[derive(Clone, Debug, PartialEq)]
pub struct LatentManifold {
    width: usize,
    count: u64,
    mean: Vec<f64>,
    m2_diag: Vec<f64>,
    /// Rank-`SKETCH_RANK` approximate principal directions `[SKETCH_RANK][width]`, unit-norm rows.
    basis: Vec<Vec<f64>>,
    /// Running explained variance along each basis direction.
    basis_var: [f64; SKETCH_RANK],
}

impl LatentManifold {
    pub fn new(width: usize) -> Self {
        let mut basis = Vec::with_capacity(SKETCH_RANK);
        for r in 0..SKETCH_RANK {
            let mut row = vec![0.0f64; width];
            if width > 0 {
                row[r % width] = 1.0;
            }
            basis.push(row);
        }
        Self {
            width,
            count: 0,
            mean: vec![0.0; width],
            m2_diag: vec![0.0; width],
            basis,
            basis_var: [0.0; SKETCH_RANK],
        }
    }

    pub fn count(&self) -> u64 {
        self.count
    }

    pub fn width(&self) -> usize {
        self.width
    }

    /// Observe one training batch of latent states `zs` (row-major `[batch, width]`).
    pub fn update_batch(&mut self, zs: &[f32]) -> Result<(), String> {
        if self.width == 0 || !zs.len().is_multiple_of(self.width) {
            return Err("latent manifold width mismatch".into());
        }
        let mut centered = vec![0.0f64; self.width];
        for row in zs.chunks_exact(self.width) {
            self.count = self.count.checked_add(1).ok_or("manifold count overflow")?;
            let n = u64_to_f64(self.count);
            let step = (1.0 / n).max(MANIFOLD_MIN_STEP);
            for (i, &val) in row.iter().enumerate() {
                let x = f64::from(val);
                if !x.is_finite() {
                    continue;
                }
                if self.count == 1 {
                    self.mean[i] = x;
                    self.m2_diag[i] = 0.0;
                    centered[i] = 0.0;
                } else {
                    let delta = x - self.mean[i];
                    self.mean[i] += step * delta;
                    let delta2 = x - self.mean[i];
                    self.m2_diag[i] = (1.0 - step) * self.m2_diag[i] + step * (delta * delta2);
                    centered[i] = delta2;
                }
            }
            // Deflated rank-R Oja update on centered residuals.
            let mut residual = centered.clone();
            for r in 0..SKETCH_RANK {
                let proj: f64 = self.basis[r]
                    .iter()
                    .zip(&residual)
                    .map(|(u, x)| u * x)
                    .sum();
                self.basis_var[r] += step * (proj * proj - self.basis_var[r]);
                let mut norm_sq = 0.0f64;
                for (u, &x) in self.basis[r].iter_mut().zip(&residual) {
                    *u += step * proj * (x - proj * *u);
                    norm_sq += *u * *u;
                }
                if norm_sq > VAR_FLOOR {
                    let inv = 1.0 / norm_sq.sqrt();
                    for u in &mut self.basis[r] {
                        *u *= inv;
                    }
                }
                let updated_proj: f64 = self.basis[r]
                    .iter()
                    .zip(&residual)
                    .map(|(u, x)| u * x)
                    .sum();
                for (x, &u) in residual.iter_mut().zip(&self.basis[r]) {
                    *x -= updated_proj * u;
                }
            }
        }
        Ok(())
    }

    /// Compute dimension-normalized Mahalanobis distance `sqrt((z - mu)^T Sigma^-1 (z - mu) / W)`
    /// decomposing `z - mu` into the tracked rank-`R` principal subspace + orthogonal diagonal
    /// complement.
    pub fn mahalanobis(&self, z: &[f32]) -> Result<f32, String> {
        if z.len() != self.width {
            return Err("latent vector width mismatch".into());
        }
        if self.count < MIN_COUNT_FOR_MANIFOLD || self.width == 0 {
            return Ok(0.0);
        }
        let mut residual: Vec<f64> = z
            .iter()
            .zip(&self.mean)
            .map(|(&v, &m)| f64::from(v) - m)
            .collect();
        let mut quad = 0.0f64;
        for r in 0..SKETCH_RANK {
            let proj: f64 = self.basis[r]
                .iter()
                .zip(&residual)
                .map(|(u, x)| u * x)
                .sum();
            let var = self.basis_var[r].max(VAR_FLOOR);
            quad += (proj * proj) / var;
            for (x, &u) in residual.iter_mut().zip(&self.basis[r]) {
                *x -= proj * u;
            }
        }
        for (i, &r_i) in residual.iter().enumerate() {
            let var = self.m2_diag[i].max(VAR_FLOOR);
            quad += (r_i * r_i) / var;
        }
        let w = u64_to_f64(u64::try_from(self.width).map_err(|_| "width")?);
        let dist = (quad / w).max(0.0).sqrt();
        Ok(if dist.is_finite() {
            dist.elem::<f32>()
        } else {
            0.0
        })
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.width.to_le_bytes());
        out.extend_from_slice(&self.count.to_le_bytes());
        for &v in &self.mean {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for &v in &self.m2_diag {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for row in &self.basis {
            for &v in row {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        for &v in &self.basis_var {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }

    pub fn decode(bytes: &[u8], expected_width: usize) -> Result<Self, String> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
            let end = pos.checked_add(n).ok_or("manifold offset overflow")?;
            let slice = bytes.get(*pos..end).ok_or("truncated latent manifold")?;
            *pos = end;
            Ok(slice)
        };
        let width = usize::from_le_bytes(
            take(&mut pos, std::mem::size_of::<usize>())?
                .try_into()
                .map_err(|_| "width bytes")?,
        );
        if width != expected_width {
            return Err("latent manifold width differs from architecture".into());
        }
        let count = u64::from_le_bytes(
            take(&mut pos, 8)?.try_into().map_err(|_| "count bytes")?,
        );
        let mut read_f64s = |len: usize| -> Result<Vec<f64>, String> {
            let mut out = Vec::with_capacity(len);
            for _ in 0..len {
                let v = f64::from_le_bytes(
                    take(&mut pos, 8)?.try_into().map_err(|_| "f64 bytes")?,
                );
                if !v.is_finite() {
                    return Err("nonfinite latent manifold value".into());
                }
                out.push(v);
            }
            Ok(out)
        };
        let mean = read_f64s(width)?;
        let m2_diag = read_f64s(width)?;
        let mut basis = Vec::with_capacity(SKETCH_RANK);
        for _ in 0..SKETCH_RANK {
            basis.push(read_f64s(width)?);
        }
        let bv = read_f64s(SKETCH_RANK)?;
        let mut basis_var = [0.0f64; SKETCH_RANK];
        basis_var.copy_from_slice(&bv);
        if pos != bytes.len() {
            return Err("trailing bytes in latent manifold".into());
        }
        Ok(Self {
            width,
            count,
            mean,
            m2_diag,
            basis,
            basis_var,
        })
    }
}

/// Deterministic Exponential(1)-like bootstrap multiplier in `{0.0, 1.0, 2.0}` (mean `1.0`) for
/// ensemble head `member` on observation `cut`, keeping training 100% deterministic across runs
/// while inducing genuine bootstrap diversity across the `M = 5` ensemble heads.
pub(super) fn bootstrap_weight(cut: u64, member: usize) -> f32 {
    let mut h = Sha256::new();
    h.update(b"zstar ensemble bootstrap v6\0");
    h.update(cut.to_le_bytes());
    h.update(member.to_le_bytes());
    let d: [u8; 32] = h.finalize().into();
    // classified(measured_machine): 4-way discrete Poisson(1)-like bootstrap weights {0, 1, 1, 2} with mean 1.0
    match d[0] & 3 {
        0 => 0.0,
        1 | 2 => 1.0,
        _ => 2.0,
    }
}

/// Maximum pairwise Total Variation distance across a slice of discrete probability distributions
/// (each summing to 1).
pub(super) fn max_pairwise_tv(distributions: &[Vec<f32>]) -> f32 {
    let mut best = 0.0f32;
    // classified(measured_machine): TV(p, q) = 0.5 * sum |p_i - q_i|
    const HALF: f32 = 0.5;
    for i in 0..distributions.len() {
        for j in (i + 1)..distributions.len() {
            let l1: f32 = distributions[i]
                .iter()
                .zip(&distributions[j])
                .map(|(a, b)| (a - b).abs())
                .sum();
            let tv = HALF * l1;
            if tv.is_finite() && tv > best {
                best = tv;
            }
        }
    }
    best.clamp(0.0, 1.0)
}

fn u64_to_f64(x: u64) -> f64 {
    // classified(wire_fact): 2^32 radix for u64 high-word reconstruction
    const RADIX32: f64 = 4_294_967_296.0;
    let hi = u32::try_from(x >> 32).expect("high 32 bits fit in u32");
    let lo = u32::try_from(x & 0xFFFF_FFFF).expect("low 32 bits fit in u32");
    f64::from(hi) * RADIX32 + f64::from(lo)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn manifold_mahalanobis_grows_monotonically_out_of_support_and_roundtrips() {
        let mut m = LatentManifold::new(8);
        for k in 0..64u64 {
            let base = if k % 2 == 0 { 0.1f32 } else { -0.1f32 };
            let row = [base, -base, 0.05, -0.05, base * 0.5, 0.0, 0.02, -0.02];
            m.update_batch(&row).expect("update");
        }
        let near = [0.05f32, -0.05, 0.05, -0.05, 0.02, 0.0, 0.02, -0.02];
        let mid = [0.5f32, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5];
        let far = [5.0f32, 5.0, 5.0, 5.0, 5.0, 5.0, 5.0, 5.0];
        let d_near = m.mahalanobis(&near).expect("near");
        let d_mid = m.mahalanobis(&mid).expect("mid");
        let d_far = m.mahalanobis(&far).expect("far");
        assert!(d_near < d_mid && d_mid < d_far, "{d_near} < {d_mid} < {d_far}");

        let encoded = m.encode();
        let decoded = LatentManifold::decode(&encoded, 8).expect("decode");
        assert_eq!(m, decoded);
    }
}
