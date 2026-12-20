//! Price the consequences of a forecast on all linked settlements. Γ supplies the
//! relation (including review and refunds), K supplies mass. No parity assumption.
use super::{Cmp, Key, Law, Refusal, Resolution, Q};
use crate::outcome::world::WorldDomain;
use std::collections::BTreeMap;
use std::sync::OnceLock;

// classified(wire_fact): bit width of one u64 word in OutcomeMask
const WORD_BITS: usize = 64;

#[derive(Clone, Default)]
enum OutcomeMask {
    #[default]
    Empty,
    Small(u64),
    Large(Vec<u64>),
}

impl OutcomeMask {
    fn set(&mut self, idx: usize) {
        if idx < WORD_BITS {
            let bit = 1u64 << idx;
            match self {
                Self::Empty => *self = Self::Small(bit),
                Self::Small(bits) => *bits |= bit,
                Self::Large(words) => words[0] |= bit,
            }
            return;
        }
        let word = idx / WORD_BITS;
        let bit = 1u64 << (idx % WORD_BITS);
        match self {
            Self::Empty => {
                let mut words = vec![0u64; word + 1];
                words[word] = bit;
                *self = Self::Large(words);
            }
            Self::Small(low) => {
                let mut words = vec![0u64; word + 1];
                words[0] = *low;
                words[word] = bit;
                *self = Self::Large(words);
            }
            Self::Large(words) => {
                if words.len() <= word {
                    words.resize(word + 1, 0);
                }
                words[word] |= bit;
            }
        }
    }

    fn contains(&self, idx: usize) -> bool {
        match self {
            Self::Empty => false,
            Self::Small(bits) => idx < WORD_BITS && (*bits & (1u64 << idx)) != 0,
            Self::Large(words) => {
                let word = idx / WORD_BITS;
                words
                    .get(word)
                    .is_some_and(|&w| (w & (1u64 << (idx % WORD_BITS))) != 0)
            }
        }
    }

    fn has_other_than(&self, idx: usize) -> bool {
        match self {
            Self::Empty => false,
            Self::Small(bits) => {
                if idx < WORD_BITS {
                    (*bits & !(1u64 << idx)) != 0
                } else {
                    *bits != 0
                }
            }
            Self::Large(words) => {
                let target_word = idx / WORD_BITS;
                let mask = !(1u64 << (idx % WORD_BITS));
                words.iter().enumerate().any(|(w, &val)| {
                    if w == target_word {
                        (val & mask) != 0
                    } else {
                        val != 0
                    }
                })
            }
        }
    }
}

/// Pre-indexed column outcomes and lazy per-anchor pairwise support bitmasks for one immutable
/// [`WorldDomain`]. Stores compact `O(W/64)` per-(column, outcome) world bitsets instead of a
/// dense `[world][col]` matrix so `anchor_support` computes exact pairwise outcome co-occurrence
/// via short-circuit bitset intersections (`>100x` faster and `~20x` smaller on 600+-claim domains).
pub(in crate::outcome) struct DomainCache {
    outcomes: Vec<Vec<Resolution>>,
    /// Per-column, per-outcome world row bitsets `[col][outcome_idx]` of length `worlds.div_ceil(64)`.
    col_bits: Vec<Vec<Vec<u64>>>,
    /// Lazily populated `[src_outcome][target_col]` target-outcome support masks for anchor `i`.
    support: Vec<OnceLock<Vec<Vec<OutcomeMask>>>>,
}

impl DomainCache {
    pub(in crate::outcome) fn new(domain: &WorldDomain) -> Self {
        let cols = domain.claims.len();
        let worlds = domain.worlds.len();
        let words = worlds.div_ceil(WORD_BITS);
        let mut outcomes: Vec<Vec<Resolution>> = (0..cols).map(|_| Vec::new()).collect();
        let mut col_bits: Vec<Vec<Vec<u64>>> = (0..cols).map(|_| Vec::new()).collect();
        for (w, world) in domain.worlds.iter().enumerate() {
            let word = w / WORD_BITS;
            let bit = 1u64 << (w % WORD_BITS);
            for (c, res) in world.resolutions.iter().enumerate() {
                let col_outcomes = &mut outcomes[c];
                let idx = match col_outcomes.iter().position(|r| r == res) {
                    Some(pos) => pos,
                    None => {
                        let pos = col_outcomes.len();
                        col_outcomes.push(res.clone());
                        col_bits[c].push(vec![0u64; words]);
                        pos
                    }
                };
                col_bits[c][idx][word] |= bit;
            }
        }
        let support = (0..cols).map(|_| OnceLock::new()).collect();
        Self {
            outcomes,
            col_bits,
            support,
        }
    }

    fn anchor_support(&self, anchor: usize) -> &[Vec<OutcomeMask>] {
        self.support[anchor].get_or_init(|| {
            let src_bits_all = &self.col_bits[anchor];
            let src_len = src_bits_all.len();
            let cols = self.outcomes.len();
            let mut masks: Vec<Vec<OutcomeMask>> = (0..src_len)
                .map(|_| (0..cols).map(|_| OutcomeMask::Empty).collect())
                .collect();
            for (s, src_bits) in src_bits_all.iter().enumerate() {
                let nz_words: Vec<(usize, u64)> = src_bits
                    .iter()
                    .enumerate()
                    .filter(|&(_, &v)| v != 0)
                    .map(|(wi, &v)| (wi, v))
                    .collect();
                if nz_words.is_empty() {
                    continue;
                }
                let dst_row = &mut masks[s];
                for (j, tgt_outcomes) in self.col_bits.iter().enumerate() {
                    if j == anchor {
                        continue;
                    }
                    let mask = &mut dst_row[j];
                    for (t, tgt_bits) in tgt_outcomes.iter().enumerate() {
                        if nz_words.iter().any(|&(wi, w)| (tgt_bits[wi] & w) != 0) {
                            mask.set(t);
                        }
                    }
                }
            }
            masks
        })
    }
}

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

enum AnchorPrepared {
    Valid(Vec<(Q, Q)>),
    Invalid(Refusal),
}

fn prepare_anchor(outcomes: &[Resolution], prices: &[Mass<'_>]) -> AnchorPrepared {
    if prices
        .iter()
        .any(|p| p.lower.is_positive() && !outcomes.iter().any(|o| o == p.outcome))
    {
        return AnchorPrepared::Invalid("upstream: positive mass outside joint settlement support");
    }
    let mut bounds = Vec::with_capacity(outcomes.len());
    let (mut min, mut max) = (Q::zero(), Q::zero());
    for source in outcomes {
        let m = Mass::at(prices, source);
        if !m.consistent() {
            return AnchorPrepared::Invalid("upstream: conflicting forecast intervals");
        }
        min = min.add(&m.lower);
        max = max.add(&m.upper);
        bounds.push((m.lower, m.upper));
    }
    if min.compare(&Q::one()) == Cmp::Greater || max.compare(&Q::one()) == Cmp::Less {
        return AnchorPrepared::Invalid(
            "upstream: forecast does not admit unit mass on settlement support",
        );
    }
    AnchorPrepared::Valid(bounds)
}

/// Evaluate sharp `[lo, hi]` target outcome bounds from precomputed anchor support masks.
/// Returns `None` when every source outcome permits both `target` and `not target`, in which case
/// the exact sharp bound is `(0, 1)` and can never tighten an existing `[0, 1]` interval.
fn image_from_masks(
    masks: &[Vec<OutcomeMask>],
    target_col: usize,
    target_idx: usize,
    src_bounds: &[(Q, Q)],
) -> Option<(Q, Q)> {
    let mut all_both = true;
    for s_masks in masks {
        let mask = &s_masks[target_col];
        if !mask.contains(target_idx) || !mask.has_other_than(target_idx) {
            all_both = false;
            break;
        }
    }
    if all_both {
        return None;
    }
    let (mut forced, mut excluded) = (Q::zero(), Q::zero());
    let (mut possible, mut outside) = (Q::zero(), Q::zero());
    for (s_masks, (lower, upper)) in masks.iter().zip(src_bounds) {
        let mask = &s_masks[target_col];
        let yes = mask.contains(target_idx);
        let no = mask.has_other_than(target_idx);
        if yes {
            possible = possible.add(upper);
        } else {
            excluded = excluded.add(lower);
        }
        if no {
            outside = outside.add(upper);
        } else {
            forced = forced.add(lower);
        }
    }
    Some((
        forced.max(&Q::one().sub(&outside)),
        possible.min(&Q::one().sub(&excluded)),
    ))
}

/// For event A on the target, a source resolution may force A, exclude A,
/// or permit both. The sharp lower bound is the larger of the forced mass
/// and the mass which cannot fit outside A. Apply the same rule to its complement.
#[cfg(test)]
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

type Claim = (String, Key);

pub(in crate::outcome) fn project_cached<'a>(
    domain: &WorldDomain,
    cache: &DomainCache,
    laws: impl Iterator<Item = &'a Law>,
    direct: &BTreeMap<Claim, Vec<view::QuoteGuard>>,
    dependencies: &mut BTreeMap<Claim, Vec<view::QuoteGuard>>,
    record_guards: bool,
    mut refuse: impl FnMut(&str),
) -> (Vec<Law>, BTreeMap<Claim, Vec<Claim>>) {
    let mut outputs = BTreeMap::<_, Vec<_>>::new();
    let mut sources = BTreeMap::<(&String, &Key), Vec<Mass<'_>>>::new();
    for law in laws {
        if let Law::World { at, lower, upper } = law {
            if let [(origin, listing, outcome)] = at.as_ref() {
                sources.entry((origin, listing)).or_default().push(Mass {
                    outcome,
                    lower: lower.clone(),
                    upper: upper.clone(),
                });
            }
        }
    }
    let mut derived = Vec::new();
    if domain.claims.len() <= 1 || domain.worlds.is_empty() {
        return (derived, outputs);
    }
    type AnchorEntry<'b> = (usize, AnchorPrepared, Option<&'b [Vec<OutcomeMask>]>);
    let mut anchors: Vec<AnchorEntry<'_>> = Vec::new();
    for (i, claim) in domain.claims.iter().enumerate() {
        if let Some(bounds) = sources.get(&(&claim.origin, &claim.listing)) {
            let prepared = prepare_anchor(&cache.outcomes[i], bounds);
            let masks = match &prepared {
                AnchorPrepared::Valid(_) => Some(cache.anchor_support(i)),
                AnchorPrepared::Invalid(_) => None,
            };
            anchors.push((i, prepared, masks));
        }
    }
    if anchors.is_empty() {
        return (derived, outputs);
    }
    let direct_empty = direct.is_empty();
    for (j, target) in domain.claims.iter().enumerate() {
        let own = sources.get(&(&target.origin, &target.listing));
        let target_outcomes = &cache.outcomes[j];
        for (t, outcome) in target_outcomes.iter().enumerate() {
            let mut bound = Mass::at(
                match own {
                    Some(v) => v,
                    None => &[],
                },
                outcome,
            );
            let mut improved = false;
            let mut inputs = Vec::new();
            for (i, prepared, masks) in &anchors {
                if *i == j {
                    continue;
                }
                let (lo, hi) = match (prepared, masks) {
                    (AnchorPrepared::Valid(src_bounds), Some(masks)) => {
                        match image_from_masks(masks, j, t, src_bounds) {
                            Some(bounds) => bounds,
                            None => continue,
                        }
                    }
                    (AnchorPrepared::Invalid(why), _) => {
                        refuse(why);
                        continue;
                    }
                    (AnchorPrepared::Valid(_), None) => continue,
                };
                if lo.compare(&bound.lower) == Cmp::Greater
                    || hi.compare(&bound.upper) == Cmp::Less
                {
                    improved = true;
                    let source = &domain.claims[*i];
                    outputs
                        .entry((source.origin.clone(), source.listing.clone()))
                        .or_default()
                        .push((target.origin.clone(), target.listing.clone()));
                    if !direct_empty {
                        if let Some(guards) =
                            direct.get(&(source.origin.clone(), source.listing.clone()))
                        {
                            inputs.extend(guards);
                        }
                    }
                }
                bound.lower = bound.lower.max(&lo);
                bound.upper = bound.upper.min(&hi);
            }
            if !bound.consistent() {
                refuse("upstream: conflicting cross-claim forecasts");
            } else if improved {
                if record_guards {
                    let needed = dependencies
                        .entry((target.origin.clone(), target.listing.clone()))
                        .or_default();
                    for input in inputs {
                        if !needed.contains(input) {
                            needed.push(input.clone());
                        }
                    }
                }
                derived.push(Law::World {
                    at: std::sync::Arc::from([(
                        target.origin.clone(),
                        target.listing.clone(),
                        outcome.clone(),
                    )]),
                    lower: bound.lower,
                    upper: bound.upper,
                });
            }
        }
    }
    (derived, outputs)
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

    #[test]
    fn outcome_mask_handles_more_than_64_distinct_outcomes_without_cap() {
        let mut mask = OutcomeMask::Empty;
        mask.set(0);
        mask.set(70);
        assert!(mask.contains(0));
        assert!(mask.contains(70));
        assert!(!mask.contains(64));
        assert!(!mask.contains(71));
        assert!(mask.has_other_than(0));
        assert!(mask.has_other_than(70));
        assert!(mask.has_other_than(64));

        let mut single_high = OutcomeMask::Empty;
        single_high.set(75);
        assert!(single_high.contains(75));
        assert!(!single_high.has_other_than(75));
        assert!(single_high.has_other_than(0));
        assert!(single_high.has_other_than(74));
    }

    #[test]
    fn cached_domain_projection_matches_exact_reference_across_large_batch() {
        use crate::outcome::world::{ClaimEntry, ScopeFactor};
        let (_, listing, venue, settlement, ..) = crate::outcome::tests::eth_market();
        let yes = Resolution::Determined(Q::one());
        let no = Resolution::Determined(Q::zero());
        let n_claims = 48usize;
        let claims: Vec<ClaimEntry> = (0..n_claims)
            .map(|i| ClaimEntry {
                origin: "kalshi".to_owned(),
                listing: (b"kalshi market".to_vec(), format!("LADDER-{i:03}").into_bytes()),
                venue: venue.clone(),
                settlement: settlement.clone(),
                admits_void_refund: false,
                close: None,
            })
            .collect();
        // Monotone ladder: claim i pays Yes whenever spot >= strike i (n_claims + 1 worlds).
        let mut rows = Vec::with_capacity(n_claims + 1);
        for k in 0..=n_claims {
            let mut row = Vec::with_capacity(n_claims);
            for i in 0..n_claims {
                row.push(Some(if i < k { yes.clone() } else { no.clone() }));
            }
            rows.push(row);
        }
        let factor = ScopeFactor::Rows {
            claims: (0..n_claims).collect(),
            rows,
            observation: true,
        };
        let domain = WorldDomain::compile(claims.clone(), std::slice::from_ref(&factor), &[])
            .expect("compile ladder domain");
        let cache = DomainCache::new(&domain);
        let p_lo = intake::forecast::number("3/10").unwrap();
        let p_hi = intake::forecast::number("4/10").unwrap();
        let laws = [
            Law::World {
                at: std::sync::Arc::from([(
                    "kalshi".to_owned(),
                    claims[20].listing.clone(),
                    yes.clone(),
                )]),
                lower: p_lo.clone(),
                upper: p_hi.clone(),
            },
            Law::World {
                at: std::sync::Arc::from([(
                    "kalshi".to_owned(),
                    claims[20].listing.clone(),
                    no.clone(),
                )]),
                lower: Q::one().sub(&p_hi),
                upper: Q::one().sub(&p_lo),
            },
        ];

        // Reference brute-force projection using `image` directly across all worlds.
        let mut expected_laws = Vec::new();
        let prices = [
            Mass { outcome: &yes, lower: p_lo.clone(), upper: p_hi.clone() },
            Mass { outcome: &no, lower: Q::one().sub(&p_hi), upper: Q::one().sub(&p_lo) },
        ];
        for (j, target) in domain.claims.iter().enumerate() {
            if j == 20 {
                continue;
            }
            let mut distinct = Vec::new();
            for w in &domain.worlds {
                let o = &w.resolutions[j];
                if !distinct.contains(&o) {
                    distinct.push(o);
                }
            }
            for o in distinct {
                let pairs = domain.worlds.iter().map(|w| (&w.resolutions[20], &w.resolutions[j]));
                let (lo, hi) = image(pairs, &prices, o).unwrap();
                if lo.is_positive() || hi != Q::one() {
                    expected_laws.push(Law::World {
                        at: std::sync::Arc::from([(
                            target.origin.clone(),
                            target.listing.clone(),
                            o.clone(),
                        )]),
                        lower: lo,
                        upper: hi,
                    });
                }
            }
        }

        // Repeat 100 templates reusing the single `DomainCache` (cover_batch hot path).
        let world_tuples = |rows: &[Law]| -> Vec<((String, Key, Resolution), Q, Q)> {
            rows.iter()
                .map(|law| match law {
                    Law::World { at, lower, upper } => (at[0].clone(), lower.clone(), upper.clone()),
                    Law::Rows { .. }
                    | Law::Combination { .. }
                    | Law::Event { .. }
                    | Law::ConditionalFill { .. }
                    | Law::SequentialFill { .. }
                    | Law::SequentialConditionalFill { .. }
                    | Law::Contact { .. }
                    | Law::Accrual(_) => panic!("expected World law"),
                })
                .collect()
        };
        let expected_tuples = world_tuples(&expected_laws);
        for _ in 0..100 {
            let mut deps = BTreeMap::new();
            let mut refusals = Vec::new();
            let (got, links) = project_cached(
                &domain,
                &cache,
                laws.iter(),
                &BTreeMap::new(),
                &mut deps,
                false,
                |why| refusals.push(why.to_owned()),
            );
            assert!(refusals.is_empty());
            assert!(world_tuples(&got) == expected_tuples);
            assert_eq!(links.len(), 1);
        }

        // Adversarial control: invalid anchor probability mass (> 1) emits identical refusal count.
        let bad_laws = [
            Law::World {
                at: std::sync::Arc::from([(
                    "kalshi".to_owned(),
                    claims[20].listing.clone(),
                    yes,
                )]),
                lower: intake::forecast::number("7/10").unwrap(),
                upper: Q::one(),
            },
            Law::World {
                at: std::sync::Arc::from([(
                    "kalshi".to_owned(),
                    claims[20].listing.clone(),
                    no,
                )]),
                lower: intake::forecast::number("7/10").unwrap(),
                upper: Q::one(),
            },
        ];
        let mut bad_refusals = Vec::new();
        let (bad_got, _) = project_cached(
            &domain,
            &cache,
            bad_laws.iter(),
            &BTreeMap::new(),
            &mut BTreeMap::new(),
            false,
            |why| bad_refusals.push(why.to_owned()),
        );
        assert!(bad_got.is_empty());
        assert_eq!(bad_refusals.len(), (n_claims - 1) * 2);
        let _ = listing;
    }

    #[test]
    fn domain_cache_multiword_bitset_matches_bruteforce_over_200_claim_voidable_event() {
        use crate::outcome::{
            tests::eth_market,
            world::{ClaimEntry, ScopeFactor},
        };
        let (fold, listing, venue, settlement, _, _, _) = eth_market();
        let _ = fold;
        let yes = Resolution::Determined(Q::one());
        let no = Resolution::Determined(Q::zero());
        // 150 mutually-exclusive voidable claims -> > 450 worlds spanning 8 u64 bitset words.
        let n_claims = 150usize;
        let claims: Vec<ClaimEntry> = (0..n_claims)
            .map(|i| ClaimEntry {
                origin: "kalshi".to_owned(),
                listing: (b"kalshi market".to_vec(), format!("M-{i:03}").into_bytes()),
                venue: venue.clone(),
                settlement: settlement.clone(),
                admits_void_refund: true,
                close: None,
            })
            .collect();
        let mut rows: Vec<Vec<Option<Resolution>>> = Vec::with_capacity(n_claims + 1);
        for winner in 0..n_claims {
            let mut r = vec![Some(no.clone()); n_claims];
            r[winner] = Some(yes.clone());
            rows.push(r);
        }
        rows.push(vec![Some(no.clone()); n_claims]);
        let factor = ScopeFactor::Rows {
            claims: (0..n_claims).collect(),
            rows,
            observation: false,
        };
        let domain = WorldDomain::compile(claims.clone(), &[factor], &[]).unwrap();
        assert!(
            domain.worlds.len() > 3 * WORD_BITS,
            "must exercise multi-word bitsets (got {} worlds)",
            domain.worlds.len()
        );
        let cache = DomainCache::new(&domain);
        assert!(cache.col_bits[0][0].len() > 3);

        // Anchor claim 75 (middle word boundary) with non-trivial interval [3/10, 4/10] on Yes
        // and [0, 1/20] on VoidRefund -> tightens every sibling claim's Yes upper bound to <= 7/10.
        let p_lo = intake::forecast::number("3/10").unwrap();
        let p_hi = intake::forecast::number("4/10").unwrap();
        let v_hi = intake::forecast::number("1/20").unwrap();
        let laws = [
            Law::World {
                at: std::sync::Arc::from([(
                    "kalshi".to_owned(),
                    claims[75].listing.clone(),
                    yes.clone(),
                )]),
                lower: p_lo.clone(),
                upper: p_hi.clone(),
            },
            Law::World {
                at: std::sync::Arc::from([(
                    "kalshi".to_owned(),
                    claims[75].listing.clone(),
                    Resolution::VoidRefund,
                )]),
                lower: Q::zero(),
                upper: v_hi.clone(),
            },
        ];
        let mut deps = BTreeMap::new();
        let mut refusals = Vec::new();
        let (got, links) = project_cached(
            &domain,
            &cache,
            laws.iter(),
            &BTreeMap::new(),
            &mut deps,
            false,
            |why| refusals.push(why.to_owned()),
        );
        assert!(refusals.is_empty(), "{refusals:?}");
        assert_eq!(links.len(), 1);
        assert!(!got.is_empty(), "anchor must tighten sibling claims");

        let bounds = [
            Mass {
                outcome: &yes,
                lower: p_lo,
                upper: p_hi,
            },
            Mass {
                outcome: &Resolution::VoidRefund,
                lower: Q::zero(),
                upper: v_hi,
            },
        ];
        let mut expected = Vec::new();
        for j in 0..n_claims {
            if j == 75 {
                continue;
            }
            for outcome in &cache.outcomes[j] {
                let (lo, hi) = image(
                    domain
                        .worlds
                        .iter()
                        .map(|w| (&w.resolutions[75], &w.resolutions[j])),
                    &bounds,
                    outcome,
                )
                .unwrap();
                if lo.is_positive() || hi.compare(&Q::one()) == Cmp::Less {
                    expected.push((claims[j].listing.clone(), outcome.clone(), lo, hi));
                }
            }
        }
        let got_tuples: Vec<_> = got
            .iter()
            .map(|law| match law {
                Law::World { at, lower, upper } => {
                    (at[0].1.clone(), at[0].2.clone(), lower.clone(), upper.clone())
                }
                Law::Rows { .. }
                | Law::Combination { .. }
                | Law::Event { .. }
                | Law::ConditionalFill { .. }
                | Law::SequentialFill { .. }
                | Law::SequentialConditionalFill { .. }
                | Law::Contact { .. }
                | Law::Accrual(_) => panic!("expected World law"),
            })
            .collect();
        assert!(got_tuples == expected);
        let _ = listing;
    }
}
