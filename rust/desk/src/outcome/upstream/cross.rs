//! Price the consequences of a forecast on all linked settlements. Γ supplies the
//! relation (including review and refunds), K supplies mass. No parity assumption.
use super::{Cmp, Key, Law, Refusal, Resolution, Q};
use crate::outcome::menu::Scoped;
use std::collections::BTreeMap;

struct Mass<'a> {
    outcome: &'a Resolution,
    lower: Q,
    upper: Q,
}

impl<'a> Mass<'a> {
    fn at(masses: &'a [Self], outcome: &'a Resolution) -> Self {
        let mut bound = Self {
            outcome,
            lower: Q::zero(),
            upper: Q::one(),
        };
        for m in masses.iter().filter(|m| m.outcome == outcome) {
            bound.lower = bound.lower.max(&m.lower);
            bound.upper = bound.upper.min(&m.upper);
        }
        bound
    }

    fn consistent(&self) -> bool {
        self.lower.compare(&self.upper) != Cmp::Greater
    }
}

/// For event A on the target, a source resolution may force A, exclude A,
/// or permit both. The sharp lower bound is the larger of the forced mass
/// and the mass which cannot fit outside A. Apply the same rule to its complement.
fn image<'a>(
    pairs: impl Iterator<Item = (&'a Resolution, &'a Resolution)>,
    prices: &[Mass<'a>],
    target: &Resolution,
) -> Result<(Q, Q), Refusal> {
    let mut support: Vec<(&Resolution, bool, bool)> = Vec::new();
    for (source, value) in pairs {
        let inside = value == target;
        if let Some((_, yes, no)) = support.iter_mut().find(|(r, _, _)| *r == source) {
            *yes |= inside;
            *no |= !inside;
        } else {
            support.push((source, inside, !inside));
        }
    }
    if prices
        .iter()
        .any(|p| p.lower.is_positive() && !support.iter().any(|s| s.0 == p.outcome))
    {
        return Err("upstream: positive mass outside joint settlement support");
    }
    let (mut forced, mut excluded) = (Q::zero(), Q::zero());
    let (mut possible, mut outside) = (Q::zero(), Q::zero());
    let (mut min, mut max) = (Q::zero(), Q::zero());
    for (source, yes, no) in support {
        let m = Mass::at(prices, source);
        if !m.consistent() {
            return Err("upstream: conflicting forecast intervals");
        }
        min = min.add(&m.lower);
        max = max.add(&m.upper);
        if yes {
            possible = possible.add(&m.upper);
        } else {
            excluded = excluded.add(&m.lower);
        }
        if no {
            outside = outside.add(&m.upper);
        } else {
            forced = forced.add(&m.lower);
        }
    }
    if min.compare(&Q::one()) == Cmp::Greater || max.compare(&Q::one()) == Cmp::Less {
        return Err("upstream: forecast does not admit unit mass on settlement support");
    }
    Ok((
        forced.max(&Q::one().sub(&outside)),
        possible.min(&Q::one().sub(&excluded)),
    ))
}

pub(in crate::outcome) fn project(
    scoped: &Scoped,
    laws: &mut Vec<Law>,
    dependencies: &mut BTreeMap<(String, Key), Vec<view::QuoteGuard>>,
    branches: &mut [super::super::observation::ConditionalLaw],
    mut refuse: impl FnMut(&str),
) {
    let direct = dependencies.clone();
    let mut outputs = BTreeMap::<_, Vec<_>>::new();
    let mut sources = BTreeMap::<(&String, &Key), Vec<Mass<'_>>>::new();
    for law in laws.iter() {
        if let Law::World { at, lower, upper } = law {
            if let [(origin, listing, outcome)] = at.as_slice() {
                sources.entry((origin, listing)).or_default().push(Mass {
                    outcome,
                    lower: lower.clone(),
                    upper: upper.clone(),
                });
            }
        }
    }
    let mut derived = Vec::new();
    for menu in &scoped.menus {
        let domain = &menu.domain;
        let mut anchors = Vec::new();
        for (i, claim) in domain.claims.iter().enumerate() {
            if let Some(bounds) = sources.get(&(&claim.origin, &claim.listing)) {
                anchors.push((i, bounds));
            }
        }
        if anchors.is_empty() || domain.claims.len() <= 1 {
            continue;
        }
        for (j, target) in domain.claims.iter().enumerate() {
            let own = sources.get(&(&target.origin, &target.listing));
            let mut distinct = Vec::new();
            for world in &domain.worlds {
                let outcome = &world.resolutions[j];
                if distinct.contains(&outcome) {
                    continue;
                }
                distinct.push(outcome);
                let mut bound = Mass::at(
                    match own {
                        Some(v) => v,
                        None => &[],
                    },
                    outcome,
                );
                let mut improved = false;
                let mut inputs = Vec::new();
                for &(i, prices) in &anchors {
                    if i == j {
                        continue;
                    }
                    let pairs = domain
                        .worlds
                        .iter()
                        .map(|w| (&w.resolutions[i], &w.resolutions[j]));
                    let (lo, hi) = match image(pairs, prices, outcome) {
                        Ok(bounds) => bounds,
                        Err(why) => {
                            refuse(why);
                            continue;
                        }
                    };
                    if lo.compare(&bound.lower) == Cmp::Greater
                        || hi.compare(&bound.upper) == Cmp::Less
                    {
                        improved = true;
                        let source = &domain.claims[i];
                        outputs
                            .entry((&source.origin, &source.listing))
                            .or_default()
                            .push((target.origin.clone(), target.listing.clone()));
                        if let Some(guards) =
                            direct.get(&(source.origin.clone(), source.listing.clone()))
                        {
                            inputs.extend(guards);
                        }
                    }
                    bound.lower = bound.lower.max(&lo);
                    bound.upper = bound.upper.min(&hi);
                }
                if !bound.consistent() {
                    refuse("upstream: conflicting cross-claim forecasts");
                } else if improved {
                    let needed = dependencies
                        .entry((target.origin.clone(), target.listing.clone()))
                        .or_default();
                    for input in inputs {
                        if !needed.contains(input) {
                            needed.push(input.clone());
                        }
                    }
                    derived.push(Law::World {
                        at: vec![(
                            target.origin.clone(),
                            target.listing.clone(),
                            outcome.clone(),
                        )],
                        lower: bound.lower,
                        upper: bound.upper,
                    });
                }
            }
        }
    }
    // Only direct laws were used for projection. Withdraw all their derived
    // bounds when the event changes, even if the new marginal is vacuous.
    for branch in branches {
        let mut affected = std::collections::BTreeSet::new();
        for (origin, key) in &branch.claims {
            if let Some(targets) = outputs.get(&(origin, key)) {
                affected.extend(targets.iter().cloned());
            }
        }
        affected.extend(std::mem::take(&mut branch.claims));
        branch.claims = affected.into_iter().collect();
    }
    laws.extend(derived);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn observed_threshold_mass_respects_inversion_nesting_and_independent_void() {
        let csv = include_str!(
            "../../../../../rows/evidence/fixtures/kalshi/cfbenchmarks_brti_0436Z.csv"
        );
        let mut counts = [0_u64; 2];
        for line in csv
            .lines()
            .filter(|line| line.as_bytes().first() != Some(&b'#'))
        {
            let raw = line.split(',').nth(1).unwrap();
            let value = intake::forecast::number(raw).unwrap();
            counts[usize::from(value.compare(&Q::from_u64(47_210)) != Cmp::Less)] += 1;
        }
        assert!(counts[0] > 0 && counts[1] > 0);
        let yes = Resolution::Determined(Q::one());
        let no = Resolution::Determined(Q::zero());
        let void = Resolution::VoidRefund;
        let p =
            intake::forecast::number(&format!("{}/{}", counts[1], counts[0] + counts[1])).unwrap();
        let q = Q::one().sub(&p);
        let bounds = [Mass {
            outcome: &yes,
            lower: p.clone(),
            upper: p.clone(),
        }];
        let inverse = [(&yes, &no), (&no, &yes)];
        assert!(image(inverse.into_iter(), &bounds, &yes).unwrap() == (q.clone(), q.clone()));
        let partial = inverse.into_iter().chain([(&no, &void)]);
        assert!(image(partial, &bounds, &yes).unwrap() == (Q::zero(), q));
        let nested = [(&yes, &yes), (&no, &yes), (&no, &no)];
        assert!(image(nested.into_iter(), &bounds, &yes).unwrap() == (p, Q::one()));
        let independent = nested.into_iter().chain([(&yes, &no)]);
        assert!(image(independent, &bounds, &yes).unwrap() == (Q::zero(), Q::one()));
        assert!(image([(&no, &no)].into_iter(), &bounds, &yes).is_err());
    }
}
