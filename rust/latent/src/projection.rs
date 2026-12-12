//! Relative-entropy projection onto public event probabilities. Statistical read
//! only: a midpoint target is not a payout constraint or a fill. All native rows
//! stay present. Float iteration proposes a law; rational elimination enforces
//! every declared marginal exactly, or the read fails.
use crate::LatentError;
use exact::num::{Cmp, Mag, PosMag, PosQ, Sign, Q};

#[derive(Clone)]
pub struct Moment {
    pub event: Vec<bool>,
    pub mass: Q,
}

#[derive(Clone)]
pub struct Conditioning {
    pub counts: Vec<u64>,
    pub moments: Vec<Moment>,
    pub sweeps: usize,
}

pub(crate) fn real(q: &Q) -> Result<f64, LatentError> {
    fn value(m: &Mag) -> f64 {
        let mut x = 0.0;
        for i in (0..m.limb_len()).rev() {
            let v = m.limb_at(i);
            for u in [v >> 32, v & 0xffff_ffff] {
                x = x * 4294967296.0 + f64::from(u32::try_from(u).expect("half limb"));
            }
        }
        x
    }
    let x = match q {
        Q::Zero => return Ok(0.0),
        Q::Of {
            size,
            sign: Sign::Pos,
        } => value(size.numer().as_mag()) / value(size.denom().as_mag()),
        Q::Of {
            sign: Sign::Neg, ..
        } => return Err(LatentError::Range("negative mass")),
    };
    if !x.is_finite() || x <= 0.0 {
        return Err(LatentError::Range(
            "probability outside numerical precision",
        ));
    }
    Ok(x)
}

pub(crate) fn dyadic(x: f64) -> Result<Q, LatentError> {
    if x == 0.0 {
        return Ok(Q::zero());
    }
    if !x.is_normal() || !(0.0..=1.0).contains(&x) {
        return Err(LatentError::Range("numerical mass"));
    }
    let bits = x.to_bits();
    let n = (bits & ((1 << 52) - 1)) | (1 << 52);
    let mut k = 1075 - (bits >> 52);
    let mut d = PosMag::one();
    while k > 0 {
        let step = k.min(63);
        d = d.mul(&PosMag::from_u64(1u64 << step).expect("power of two"));
        k -= step;
    }
    Ok(Q::from_u64_ratio(Sign::Pos, n, d))
}

/// Convert a nonnegative measure to integral weights once. Repeated marginal
/// sums then require no pairwise products or reductions of large denominators.
struct Measure {
    units: Vec<Mag>,
    scale: PosMag,
}
impl Measure {
    fn of(masses: &[Q]) -> Result<Self, LatentError> {
        let mut scale = PosMag::one();
        for q in masses {
            if let Q::Of { size, sign } = q {
                if *sign == Sign::Neg {
                    return Err(LatentError::Range("negative measure"));
                }
                let d = size.denom();
                if d != &scale && !scale.as_mag().div_rem(d).rem.is_zero() {
                    let reduced = PosQ::of(d.clone(), scale.clone());
                    scale = scale.mul(reduced.numer());
                }
            }
        }
        let mut units = Vec::with_capacity(masses.len());
        for q in masses {
            let value = match q {
                Q::Zero => Mag::zero(),
                Q::Of { size, .. } => {
                    let dr = scale.as_mag().div_rem(size.denom());
                    if !dr.rem.is_zero() {
                        return Err(LatentError::Range("invalid common scale"));
                    }
                    dr.quot.mul(size.numer().as_mag())
                }
            };
            units.push(value);
        }
        Ok(Self { units, scale })
    }
    fn units(&self, mask: &[bool]) -> Mag {
        self.units
            .iter()
            .zip(mask)
            .filter(|(_, on)| **on)
            .fold(Mag::zero(), |s, (v, _)| s.add(v))
    }
    fn selected(&self, mask: &[bool]) -> Q {
        Q::from_ratio(Sign::Pos, self.units(mask), self.scale.clone())
    }
    fn matches(&self, m: &Moment) -> bool {
        let n = self.units(&m.event);
        match &m.mass {
            Q::Zero => n.is_zero(),
            Q::Of { sign, size } => {
                *sign == Sign::Pos
                    && n.mul(size.denom().as_mag())
                        == self.scale.as_mag().mul(size.numer().as_mag())
            }
        }
    }
}

/// Solve A delta = b - A p with dependent rows retained for consistency
/// checks. Choose the most massive independent columns to absorb roundoff.
fn close(p: &[f64], moments: &[Moment]) -> Result<Vec<Q>, LatentError> {
    let n = p.len();
    let mut q = p
        .iter()
        .copied()
        .map(dyadic)
        .collect::<Result<Vec<_>, _>>()?;
    let mut rows = Vec::new();
    let unit = Moment {
        event: vec![true; n],
        mass: Q::one(),
    };
    let initial = Measure::of(&q)?;
    for m in std::iter::once(&unit).chain(moments) {
        let mut a = m
            .event
            .iter()
            .map(|&b| Q::from_u64(u64::from(b)))
            .collect::<Vec<_>>();
        a.push(m.mass.sub(&initial.selected(&m.event)));
        rows.push(a);
    }
    let mut cols = (0..n).collect::<Vec<_>>();
    cols.sort_by(|&i, &j| p[j].total_cmp(&p[i]));
    let mut pivots = Vec::new();
    for j in cols {
        if p[j] == 0.0 {
            break;
        }
        let k = pivots.len();
        let Some(i) = (k..rows.len()).find(|&i| !rows[i][j].is_zero()) else {
            continue;
        };
        rows.swap(i, k);
        let Q::Of { sign, size } = rows[k][j].clone() else {
            unreachable!()
        };
        if sign != Sign::Pos || size != PosQ::one() {
            for x in &mut rows[k] {
                if !x.is_zero() {
                    *x = x.over(sign, &size);
                }
            }
        }
        let pivot = rows[k].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i == k || row[j].is_zero() {
                continue;
            }
            let c = row[j].clone();
            for (v, u) in row.iter_mut().zip(&pivot) {
                if !u.is_zero() {
                    *v = v.sub(&c.mul(u));
                }
            }
        }
        pivots.push(j);
        if pivots.len() == rows.len() {
            break;
        }
    }
    for (i, j) in pivots.into_iter().enumerate() {
        let correction = &rows[i][n];
        if real(&correction.abs())? > 1e-10 {
            return Err(LatentError::Range("ill-conditioned marginal repair"));
        }
        q[j] = q[j].add(correction);
    }
    let final_measure = Measure::of(&q)?;
    if !std::iter::once(&unit)
        .chain(moments)
        .all(|m| final_measure.matches(m))
    {
        return Err(LatentError::Range("infeasible exact marginals"));
    }
    Ok(q)
}

pub fn project(prior: &[Q], moments: &[Moment], sweeps: usize) -> Result<Vec<Q>, LatentError> {
    if prior.is_empty()
        || moments.iter().any(|m| {
            m.event.len() != prior.len()
                || m.mass.is_negative()
                || m.mass.compare(&Q::one()) == Cmp::Greater
        })
    {
        return Err(LatentError::Range("projection dimensions or mass"));
    }
    // Order by the event indicators in panel role order, not by wire row
    // position. Identical moment columns are one cell for the projection;
    // distribute its exact mass back in proportion to the original base law.
    let mut cells = std::collections::BTreeMap::<Vec<bool>, Vec<usize>>::new();
    for i in 0..prior.len() {
        if prior[i].is_negative() {
            return Err(LatentError::Range("negative prior mass"));
        }
        cells
            .entry(moments.iter().map(|m| m.event[i]).collect())
            .or_default()
            .push(i);
    }
    let groups: Vec<_> = cells.into_values().collect();
    let base = groups
        .iter()
        .map(|g| g.iter().fold(Q::zero(), |s, &i| s.add(&prior[i])))
        .collect::<Vec<_>>();
    let ordered = moments
        .iter()
        .map(|m| Moment {
            event: groups.iter().map(|g| m.event[g[0]]).collect(),
            mass: m.mass.clone(),
        })
        .collect::<Vec<_>>();
    let mass = project_cells(&base, &ordered, sweeps)?;
    let mut result = vec![Q::zero(); prior.len()];
    for ((group, sum), q) in groups.iter().zip(base).zip(mass) {
        if group.len() == 1 {
            result[group[0]] = q;
            continue;
        }
        match sum {
            Q::Zero if q.is_zero() => {}
            Q::Zero => return Err(LatentError::Range("mass outside base support")),
            Q::Of { sign, size } => {
                let ratio = q.over(sign, &size);
                for &i in group {
                    result[i] = prior[i].mul(&ratio);
                }
            }
        }
    }
    Ok(result)
}

fn project_cells(prior: &[Q], moments: &[Moment], sweeps: usize) -> Result<Vec<Q>, LatentError> {
    let mut p = prior.iter().map(real).collect::<Result<Vec<_>, _>>()?;
    let total = p.iter().sum::<f64>();
    if !total.is_finite() || total <= 0.0 {
        return Err(LatentError::Range("empty empirical support"));
    }
    for v in &mut p {
        *v /= total;
    }
    let targets = moments
        .iter()
        .map(|m| Ok((real(&m.mass)?, real(&Q::one().sub(&m.mass))?)))
        .collect::<Result<Vec<_>, LatentError>>()?;
    for _ in 0..sweeps {
        for (m, &(yes, no)) in moments.iter().zip(&targets) {
            let mut sums = [0.0; 2];
            for (v, &on) in p.iter().zip(&m.event) {
                sums[usize::from(on)] += v;
            }
            for (v, &on) in p.iter_mut().zip(&m.event) {
                let target = if on { yes } else { no };
                if target == 0.0 {
                    *v = 0.0;
                } else if sums[usize::from(on)] > 0.0 {
                    *v *= target / sums[usize::from(on)];
                }
            }
        }
        if moments.iter().zip(&targets).all(|(m, (t, _))| {
            (p.iter()
                .zip(&m.event)
                .filter(|(_, on)| **on)
                .map(|(v, _)| *v)
                .sum::<f64>()
                - t)
                .abs()
                < 1e-14
        }) {
            return close(&p, moments);
        }
    }
    Err(LatentError::Range("marginal projection did not converge"))
}

impl Conditioning {
    pub fn historical(&self) -> Vec<Q> {
        // Twice the Jeffreys-smoothed cell counts. The common scale cancels.
        self.counts
            .iter()
            .map(|&n| Q::from_u64(n).mul(&Q::from_u64(2)).add(&Q::one()))
            .collect()
    }

    pub fn condition(&self, density: &[Q]) -> Result<Vec<Q>, LatentError> {
        if density.len() != self.counts.len() {
            return Err(LatentError::Range("prior alignment"));
        }
        let weights = self
            .historical()
            .into_iter()
            .zip(density)
            .map(|(n, d)| n.mul(d))
            .collect::<Vec<_>>();
        project(&weights, &self.moments, self.sweeps)
    }

    /// Maximum-entropy control constrained by all univariate and bivariate
    /// event frequencies, followed by the same marginal projection as the model.
    pub fn pairwise(&self) -> Result<Vec<Q>, LatentError> {
        let counts = self.historical();
        if self.moments.iter().any(|m| m.event.len() != counts.len()) {
            return Err(LatentError::Range("unaligned pairwise moments"));
        }
        let Q::Of { size: total, .. } = counts.iter().fold(Q::zero(), |s, x| s.add(x)) else {
            return Err(LatentError::Range("empty historical law"));
        };
        let integral = Measure::of(&counts)?;
        let mut stats = Vec::new();
        for (i, left) in self.moments.iter().enumerate() {
            for right in &self.moments[..=i] {
                let event = left
                    .event
                    .iter()
                    .zip(&right.event)
                    .map(|(&a, &b)| a && b)
                    .collect::<Vec<_>>();
                let mass = integral.selected(&event).over(Sign::Pos, &total);
                stats.push(Moment { event, mass });
            }
        }
        let pairs = project(&vec![Q::one(); counts.len()], &stats, self.sweeps)?;
        project(&pairs, &self.moments, self.sweeps)
    }

    /// Differentiate the entropy projection implicitly. Subtract the weighted
    /// projection of the score onto the moment span. Thus no optimizer update
    /// can buy a better grade just by moving the externally anchored marginals.
    pub(crate) fn score_gradient(
        &self,
        law: &[Q],
        excluded: &[bool],
    ) -> Result<(f64, Vec<f64>), LatentError> {
        if law.len() != excluded.len()
            || law.len() != self.counts.len()
            || self.moments.iter().any(|m| m.event.len() != law.len())
        {
            return Err(LatentError::Range("unaligned score gradient"));
        }
        let p = law.iter().map(real).collect::<Result<Vec<_>, _>>()?;
        let mass = p
            .iter()
            .zip(excluded)
            .filter(|(_, off)| !**off)
            .map(|(p, _)| p)
            .sum::<f64>();
        if mass <= 0.0 {
            return Err(LatentError::Range("zero-likelihood observation"));
        }
        let mut residual = excluded
            .iter()
            .map(|&off| if off { 1.0 } else { 1.0 - 1.0 / mass })
            .collect::<Vec<_>>();
        let dot = |a: &[f64], b: &[f64]| {
            a.iter()
                .zip(b)
                .zip(&p)
                .map(|((x, y), v)| x * y * v)
                .sum::<f64>()
        };
        let mut basis = vec![vec![1.0; p.len()]];
        for m in &self.moments {
            let mut v = m
                .event
                .iter()
                .map(|&b| f64::from(u8::from(b)))
                .collect::<Vec<_>>();
            for b in &basis {
                let c = dot(&v, b);
                for (x, y) in v.iter_mut().zip(b) {
                    *x -= c * y;
                }
            }
            let norm = dot(&v, &v).sqrt();
            if norm > 1e-12 {
                for x in &mut v {
                    *x /= norm;
                }
                basis.push(v);
            }
        }
        for b in &basis {
            let c = dot(&residual, b);
            for (x, y) in residual.iter_mut().zip(b) {
                *x -= c * y;
            }
        }
        Ok((
            mass.ln(),
            residual.iter().zip(p).map(|(x, q)| -x * q).collect(),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn q(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).unwrap())
    }
    fn pair() -> Conditioning {
        // Both opening touches from the 02:18:30Z Kalshi control.
        Conditioning {
            counts: vec![5, 1, 1, 5],
            moments: vec![
                Moment {
                    event: vec![false, false, true, true],
                    mass: q(63, 200),
                },
                Moment {
                    event: vec![false, true, false, true],
                    mass: q(53, 200),
                },
            ],
            sweeps: 1000,
        }
    }
    #[test]
    fn exact_marginals_and_inconsistent_events() {
        let mut c = pair();
        let flat = vec![Q::one(); 4];
        let law = c.condition(&flat).unwrap();
        for m in &c.moments {
            let sum = law
                .iter()
                .zip(&m.event)
                .filter(|(_, on)| **on)
                .fold(Q::zero(), |s, (x, _)| s.add(x));
            assert!(sum == m.mass);
        }
        assert!(law[3].compare(&q(63 * 53, 40000)) == Cmp::Greater);
        c.counts.reverse();
        for m in &mut c.moments {
            m.event.reverse();
        }
        assert!(c.condition(&flat).unwrap().iter().rev().eq(law.iter()));
        c.moments.push(c.moments[0].clone());
        assert!(c.condition(&flat).is_ok());
        c.moments[2].mass = q(1, 2);
        assert!(c.condition(&flat).is_err());
        assert!(project(&[q(1, 3), q(2, 3)], &[], 1).unwrap() == [q(1, 3), q(2, 3)]);
    }
    #[test]
    fn projected_log_likelihood_gradient_matches_central_difference() {
        let c = pair();
        let mut density = vec![Q::one(); 4];
        let law = c.condition(&density).unwrap();
        let (value, g) = c.score_gradient(&law, &[false, true, true, true]).unwrap();
        assert_eq!(value, real(&law[0]).unwrap().ln());
        assert!(g[0].abs() > 0.01);
        for j in 0..4 {
            density[j] = q(100001, 100000);
            let hi = real(&c.condition(&density).unwrap()[0]).unwrap().ln();
            density[j] = q(99999, 100000);
            let lo = real(&c.condition(&density).unwrap()[0]).unwrap().ln();
            density[j] = Q::one();
            assert!(((hi - lo) / 2e-5 - g[j]).abs() < 1e-7);
        }
    }
}
