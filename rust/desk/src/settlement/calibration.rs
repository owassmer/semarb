//! Invert predictable, conditional tests on the very same native rows as valuation.
//! The null for h is conditional on all information at each commitment. Test
//! only the available part of its unit e-process, never the same stake twice.
//! Under h, available evidence plus the conditional values of outstanding
//! returns is a nonnegative supermartingale: opening adds at most its stake
//! in conditional expectation; revelation transfers value without creating it.
//! Available evidence alone is a lower bound, NOT itself a supermartingale.
//! Ville therefore controls its first crossing too, even with dependent labels,
//! delays and overlapping horizons. This requires a true persistent h and a
//! precommitted sampling protocol; new domains do not inherit those premises.
use exact::certificate::{check_grow_step, Verdict};
use exact::growth_certificate::ProjectedCredalDomain;
use exact::num::{Cmp, Q};
pub use intake::forecast::NativeDomain;
use intake::forecast::{number, Hypothesis, Manifest};
use std::collections::BTreeMap;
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

/// What has actually been determined by the exclusive economic cut. A
/// preliminary determination starts the clock but does not earn a return.
#[derive(Clone)]
pub struct CalibrationStep {
    pub issue: IssuedLaw,
    pub first_usable: Option<u64>,
    pub resolved: Vec<Option<(u64, Q)>>,
}

impl CalibrationStep {
    /// An observed component can already refute the support. Do not infer a
    /// settlement for any other component, even if just one row remains.
    fn observation(&self, cut: u64) -> Result<(Vec<usize>, Option<u64>), String> {
        let domain = &self.issue.manifest.domain;
        if self
            .first_usable
            .is_some_and(|s| s <= self.issue.seq || s >= cut)
            || self.resolved.len() != domain.claims().count()
            || self
                .resolved
                .iter()
                .flatten()
                .any(|(s, _)| *s >= cut || self.first_usable.is_none_or(|first| *s < first))
        {
            return Err("missing grade coordinate or lookahead".into());
        }
        let rows = domain.payouts()?;
        let compatible: Vec<_> = rows
            .iter()
            .enumerate()
            .filter_map(|(i, row)| {
                row.iter()
                    .zip(&self.resolved)
                    .all(|(q, grade)| grade.as_ref().is_none_or(|(_, value)| q == value))
                    .then_some(i)
            })
            .collect();
        let compatible = if let Some(residual) = self
            .issue
            .manifest
            .observation
            .as_ref()
            .and_then(|o| o.menu.as_ref()?.residual_grade)
        {
            if residual >= rows.len() {
                return Err("missing adverse scoring grade".into());
            }
            // A partial determination may rule out every ordinary cell, but
            // it cannot release the calibration stake before the last grade.
            if compatible.is_empty() {
                vec![residual]
            } else {
                compatible
            }
        } else if compatible.is_empty() {
            return Err("settlement outside native domain".into());
        } else {
            compatible
        };
        let release = self.resolved.iter().try_fold(0, |last, grade| {
            grade.as_ref().map(|(seq, _)| last.max(*seq))
        });
        Ok((compatible, release))
    }
}

/// A replay witness, not an admission capability. The consumer must bind the
/// protocol, contiguous tape, recorded manifests and native domains independently.
pub struct ShadowAssessment {
    pub current: IssuedLaw,
    pub history: Vec<CalibrationStep>,
}

pub struct Survivor {
    pub id: [u8; 32],
    /// Available test wealth at the cut. No unsettled principal or return.
    pub wealth: Q,
    pub pending_stake: Q,
    /// Completed positive stakes, not an independent sample count.
    pub settled_stakes: usize,
    pub domain: ProjectedCredalDomain,
}

/// Dimensionless statistical evidence only. This has no funding or order
/// authority. In serial use each release exactly recovers check_grow_step.
struct Evidence {
    available: Q,
    pending_stake: Q,
    settled_stakes: usize,
    releases: BTreeMap<u64, Q>,
}

impl Evidence {
    fn new() -> Self {
        Self {
            available: Q::one(),
            pending_stake: Q::zero(),
            settled_stakes: 0,
            releases: BTreeMap::new(),
        }
    }

    /// Release in observation order, not forecast order. The balance can
    /// increase only on releases. After crossing we never place another bet,
    /// so an exclusion cannot be reversed by a late losing observation.
    fn survives_at(&mut self, cut: u64, risk: &Q) -> bool {
        while self
            .releases
            .first_key_value()
            .is_some_and(|(&s, _)| s < cut)
        {
            if let Some((_, credit)) = self.releases.pop_first() {
                self.available = self.available.add(&credit);
            }
        }
        self.available.mul(risk).compare(&Q::one()) == Cmp::Less
    }

    fn commit(
        &mut self,
        test: &Test,
        compatible: &[usize],
        release: Option<u64>,
    ) -> Result<(), String> {
        let retained = self.available.mul(&test.floor);
        let stake = self.available.sub(&retained);
        if stake.is_zero() {
            return Ok(());
        }
        if let Some(seq) = release {
            // Indistinguishable worlds may only lower the factor. Compute the
            // eventual return in replay, but make it inaccessible until seq.
            let row = compatible
                .iter()
                .copied()
                .reduce(|a, b| {
                    if test.e[b].compare(&test.e[a]) == Cmp::Less {
                        b
                    } else {
                        a
                    }
                })
                .ok_or("settlement outside native domain")?;
            let credit = test.update(&self.available, row)?.sub(&retained);
            let due = self.releases.entry(seq).or_insert_with(Q::zero);
            *due = due.add(&credit);
            self.settled_stakes += 1;
        } else {
            self.pending_stake = self.pending_stake.add(&stake);
        }
        self.available = retained;
        Ok(())
    }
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
        let mut evidence: Vec<_> = ids.iter().map(|_| Evidence::new()).collect();
        let mut previous = None;
        let mut last_issue = None;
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
            if issue.seq >= cut || last_issue.is_some_and(|(s, c)| s >= issue.seq || c > m.cut) {
                return Err("noncausal calibration issue order".into());
            }
            let (compatible, release) = step.observation(cut)?;
            for (h, process) in test.hypotheses.iter().zip(&mut evidence) {
                // Validate even pending bets, zero stakes and excluded hypotheses.
                let bet = Test::read(h, m.domain.rows.len())?;
                if process.survives_at(m.cut, &risk) {
                    process.commit(&bet, &compatible, release)?;
                }
            }
            last_issue = Some((issue.seq, m.cut));
            previous = Some(issue.manifest_sha256);
        }
        if previous != target.previous {
            return Err("missing calibration prefix".into());
        }
        let mut out = Vec::new();
        for (h, mut process) in target.hypotheses.iter().zip(evidence) {
            let bet = Test::read(h, compiled.rows.len())?;
            if process.survives_at(cut, &risk) {
                out.push(Survivor {
                    id: h.id,
                    wealth: process.available,
                    pending_stake: process.pending_stake,
                    settled_stakes: process.settled_stakes,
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
