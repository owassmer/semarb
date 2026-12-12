//! Invert predictable, conditional tests on the very same native rows as valuation.
//! Under a persistent true h, its capital is a nonnegative supermartingale; by
//! Ville, the probability of ever discarding h is at most risk. This is conditional
//! on the protocol containing such an h. New domains do not inherit that premise.
use exact::certificate::{check_grow_step, Verdict};
use exact::growth_certificate::ProjectedCredalDomain;
use exact::num::{Cmp, Q};
pub use intake::forecast::NativeDomain;
use intake::forecast::{number, Hypothesis, Manifest};
use tape::record::Seq;

/// Sequence numbers are relative to one immutable tape origin, not UTC or market time.
#[derive(Clone)]
pub struct IssuedLaw {
    pub tape: [u8; 32],
    pub seq: u64,
    pub wall_ns: u64,
    pub manifest_sha256: [u8; 32],
    pub manifest: Manifest,
}

/// Complete observable settlement vector in factor/claim order. First usable
/// evidence (including provisional determinations) need not be the final receipt.
#[derive(Clone)]
pub struct CalibrationStep {
    pub issue: IssuedLaw,
    pub first_usable: u64,
    pub resolved: Vec<(u64, Q)>,
}

/// A replay witness, not an admission capability. The consumer must bind the
/// protocol, contiguous tape, recorded manifests and native domains independently.
pub struct ShadowAssessment {
    pub current: IssuedLaw,
    pub history: Vec<CalibrationStep>,
}

pub struct Survivor {
    pub id: [u8; 32],
    pub wealth: Q,
    pub domain: ProjectedCredalDomain,
}

fn parse(v: &[String]) -> Result<Vec<Q>, String> {
    v.iter().map(|s| number(s)).collect()
}
struct Test {
    vertices: Vec<Vec<Q>>,
    e: Vec<Q>,
    floor: Q,
}
impl Test {
    fn read(h: &Hypothesis, n: usize) -> Result<Self, String> {
        let test = Self {
            vertices: h
                .vertices
                .iter()
                .map(|v| parse(v))
                .collect::<Result<_, _>>()?,
            e: parse(&h.e)?,
            floor: number(&h.floor)?,
        };
        if test.e.len() != n || n == 0 {
            return Err("misaligned calibration bet".into());
        }
        // Even today's ungraded factors must be valid before being used.
        test.update(&Q::one(), 0)?;
        Ok(test)
    }
    fn update(&self, prior: &Q, row: usize) -> Result<Q, String> {
        let multiplier = self.floor.add(&Q::one().sub(&self.floor).mul(&self.e[row]));
        let next = prior.mul(&multiplier);
        if prior.is_zero() {
            return Ok(next);
        }
        match check_grow_step(&self.vertices, &self.e, &self.floor, row, prior, &next) {
            Verdict::Established { checked } => Ok(checked.next_wealth),
            Verdict::Refuted { .. } => Err("refuted calibration e-factor".into()),
            Verdict::Rejected { .. } => Err("invalid calibration witness".into()),
        }
    }
    fn domain(&self) -> ProjectedCredalDomain {
        // Lift coordinates are barycentric weights. Every native row, including a
        // probability-zero row, retains its original position for hard solvency.
        ProjectedCredalDomain {
            a: vec![vec![Q::one(); self.vertices.len()]],
            b: vec![Q::one()],
            projection: (0..self.e.len())
                .map(|i| self.vertices.iter().map(|v| v[i].clone()).collect())
                .collect(),
        }
    }
}

impl IssuedLaw {
    pub fn check_identity(&self) -> Result<(), String> {
        self.manifest.validate(Seq(self.seq), self.wall_ns)?;
        let bytes = serde_json::to_vec(&self.manifest).map_err(|e| e.to_string())?;
        if tape::blob::sha256_bytes(&bytes) != self.manifest_sha256 {
            return Err("issue digest mismatch".into());
        }
        Ok(())
    }
}

impl ShadowAssessment {
    /// K is the union over surviving conditional kernels, *not* their independent
    /// marginals. Keep the kernel identity fixed through a policy trajectory.
    pub fn invert(&self, compiled: &NativeDomain, cut: u64) -> Result<Vec<Survivor>, String> {
        self.invert_with_reading(compiled, cut, None)
    }

    pub fn invert_with_reading(
        &self,
        compiled: &NativeDomain,
        cut: u64,
        reading: Option<&intake::forecast::Reading>,
    ) -> Result<Vec<Survivor>, String> {
        self.current.check_identity()?;
        if self.current.manifest.cut != cut
            || self.current.manifest.domain != *compiled
            || self.current.manifest.reading.as_ref() != reading
        {
            return Err("native evidence mismatch".into());
        }
        let target = self
            .current
            .manifest
            .calibration
            .as_ref()
            .ok_or("no calibration protocol")?;
        let risk = number(&target.risk)?;
        if !risk.is_positive() || risk.compare(&Q::one()) != Cmp::Less {
            return Err("invalid test risk".into());
        }
        let ids: Vec<_> = target.hypotheses.iter().map(|h| h.id).collect();
        if ids.is_empty() || ids.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err("noncanonical hypothesis family".into());
        }
        let mut wealth = vec![Q::one(); ids.len()];
        let mut previous = None;
        let mut latest = None;
        for step in &self.history {
            let issue = &step.issue;
            issue.check_identity()?;
            let m = &issue.manifest;
            let test = m
                .calibration
                .as_ref()
                .ok_or("missing precommitted factors")?;
            if issue.tape != self.current.tape
                || test.protocol != target.protocol
                || test.previous != previous
                || test.risk != target.risk
                || !test.hypotheses.iter().map(|h| h.id).eq(ids.iter().copied())
            {
                return Err("disconnected test family".into());
            }
            if latest.is_some_and(|s| s >= m.cut)
                || issue.seq >= step.first_usable
                || step.resolved.len() != m.domain.claims().count()
                || step
                    .resolved
                    .iter()
                    .any(|(seq, _)| *seq < step.first_usable || *seq >= cut)
            {
                return Err("overlap, missing grade or lookahead".into());
            }
            let outcomes = m.domain.payouts()?;
            let compatible: Vec<_> = outcomes
                .iter()
                .enumerate()
                .filter_map(|(i, row)| {
                    row.iter()
                        .eq(step.resolved.iter().map(|(_, q)| q))
                        .then_some(i)
                })
                .collect();
            for (h, w) in test.hypotheses.iter().zip(&mut wealth) {
                let bet = Test::read(h, outcomes.len())?;
                // A coarsened observation can only reduce the e-factor. Never pick
                // the most profitable explanation of an ambiguous observed payout.
                let mut worst = None;
                for &i in &compatible {
                    if worst.is_none_or(|j| bet.e[i].compare(&bet.e[j]) == Cmp::Less) {
                        worst = Some(i);
                    }
                }
                let row = worst.ok_or("settlement outside native domain")?;
                if w.mul(&risk).compare(&Q::one()) == Cmp::Less {
                    *w = bet.update(w, row)?;
                }
            }
            latest = step.resolved.iter().map(|(seq, _)| *seq).max();
            previous = Some(issue.manifest_sha256);
        }
        if previous != target.previous {
            return Err("missing calibration prefix".into());
        }
        let mut out = Vec::new();
        for (h, w) in target.hypotheses.iter().zip(wealth) {
            let bet = Test::read(h, compiled.rows.len())?;
            if w.mul(&risk).compare(&Q::one()) == Cmp::Less {
                out.push(Survivor {
                    id: h.id,
                    wealth: w,
                    domain: bet.domain(),
                });
            }
        }
        if out.is_empty() {
            return Err("all conditional hypotheses refuted".into());
        }
        Ok(out)
    }
}
