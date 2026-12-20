//! Content-derived 64-bit semantic generation digests (`SemGen`) per claim.
//!
//! Pure deterministic function of [`LoweredJointRelation`] so live ONE-`View` execution
//! and deterministic replay always agree on the exact semantic guard digest of every claim.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::egraph::{ClaimKey, ClauseId, JointFactor, LoweredClaim, LoweredJointRelation, LoweredWall};

fn sha256_nonzero_u64(digest: &[u8; 32]) -> u64 {
    const PREFIX_BYTES: usize = std::mem::size_of::<u64>();
    let mut prefix = [0u8; PREFIX_BYTES];
    prefix.copy_from_slice(&digest[..PREFIX_BYTES]);
    let value = u64::from_le_bytes(prefix);
    if value == 0 {
        1
    } else {
        value
    }
}

pub(crate) fn factor_digest(credal: bool, factor: &JointFactor, scratch: &mut Vec<u8>) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    use view::encoding::Encoded as _;
    scratch.clear();
    scratch.push(u8::from(credal));
    factor.encode(scratch);
    Sha256::digest(scratch).into()
}

pub(crate) fn wall_digest(credal: bool, wall: &LoweredWall, scratch: &mut Vec<u8>) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    use view::encoding::Encoded as _;
    scratch.clear();
    scratch.push(u8::from(credal));
    wall.encode(scratch);
    Sha256::digest(scratch).into()
}

/// Single canonical `SemGen` state hash for one [`LoweredClaim`] given its incident factor and
/// clause wall digests (sorted & deduplicated in-place).
pub(crate) fn claim_semgen(
    row: &LoweredClaim,
    factor_digests: &mut Vec<[u8; 32]>,
    wall_digests: &mut Vec<[u8; 32]>,
    scratch: &mut Vec<u8>,
) -> (u64, u64) {
    use sha2::{Digest, Sha256};
    use view::encoding::Encoded as _;

    let mut hasher = Sha256::new();
    hasher.update(b"semarb/semgen/state/v1");
    scratch.clear();
    row.encode(scratch);
    hasher.update((u64::try_from(scratch.len()).expect("claim bytes fit u64")).to_le_bytes());
    hasher.update(scratch);

    factor_digests.sort_unstable();
    factor_digests.dedup();
    hasher.update(
        (u64::try_from(factor_digests.len()).expect("factor count fits u64")).to_le_bytes(),
    );
    for fd in factor_digests.iter() {
        hasher.update(fd);
    }

    wall_digests.sort_unstable();
    wall_digests.dedup();
    hasher.update(
        (u64::try_from(wall_digests.len()).expect("wall count fits u64")).to_le_bytes(),
    );
    for wd in wall_digests.iter() {
        hasher.update(wd);
    }

    let digest: [u8; 32] = hasher.finalize().into();
    let key_hash = semgen_key_hash(&row.claim.registry, &row.claim.code);
    let state_digest = sha256_nonzero_u64(&digest);
    (key_hash, state_digest)
}

/// Deterministic 64-bit `SemGen` slot key hash for a claim (`(registry, code)`).
/// Identical across live execution, warm restarts, and deterministic cold replay.
pub fn semgen_key_hash(registry: &str, code: &str) -> u64 {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    hasher.update(b"semarb/semgen/key/v1");
    hasher.update((u64::try_from(registry.len()).expect("len fits u64")).to_le_bytes());
    hasher.update(registry.as_bytes());
    hasher.update((u64::try_from(code.len()).expect("len fits u64")).to_le_bytes());
    hasher.update(code.as_bytes());
    let digest: [u8; 32] = hasher.finalize().into();
    sha256_nonzero_u64(&digest)
}

/// Compute content-derived `(key_hash, state_digest)` pairs for every claim in `relation` (or
/// restricted to `filter` when `Some`), hashing each claim row together with all factors naming
/// it and all walls on its clause.
///
/// Pure deterministic function of `LoweredJointRelation`: produces identical digests whether run
/// on the full lowering or on a connected `expand_scope` projection, and whether run live or in
/// deterministic replay.
pub fn semgen_for_claims(
    relation: &LoweredJointRelation,
    filter: Option<&BTreeSet<ClaimKey>>,
) -> BTreeMap<ClaimKey, (u64, u64)> {
    let mut factors_by_claim: HashMap<&ClaimKey, Vec<(bool, usize)>> = HashMap::new();
    for (idx, factor) in relation.factors.iter().enumerate() {
        for claim in &factor.claims {
            if filter.is_some_and(|wanted| !wanted.contains(claim)) {
                continue;
            }
            factors_by_claim.entry(claim).or_default().push((false, idx));
        }
    }
    for (idx, factor) in relation.credal_factors.iter().enumerate() {
        for claim in &factor.claims {
            if filter.is_some_and(|wanted| !wanted.contains(claim)) {
                continue;
            }
            factors_by_claim.entry(claim).or_default().push((true, idx));
        }
    }
    let mut walls_by_clause: HashMap<&ClauseId, Vec<(bool, usize)>> = HashMap::new();
    for (idx, wall) in relation.walls.iter().enumerate() {
        walls_by_clause.entry(&wall.clause).or_default().push((false, idx));
    }
    for (idx, wall) in relation.credal_walls.iter().enumerate() {
        walls_by_clause.entry(&wall.clause).or_default().push((true, idx));
    }

    let mut certified_factor_digests: Vec<Option<[u8; 32]>> = vec![None; relation.factors.len()];
    let mut credal_factor_digests: Vec<Option<[u8; 32]>> = vec![None; relation.credal_factors.len()];
    let mut certified_wall_digests: Vec<Option<[u8; 32]>> = vec![None; relation.walls.len()];
    let mut credal_wall_digests: Vec<Option<[u8; 32]>> = vec![None; relation.credal_walls.len()];

    let mut out = BTreeMap::new();
    let mut scratch = Vec::new();
    let mut factor_digests = Vec::new();
    let mut wall_digests = Vec::new();
    for row in &relation.claims {
        if filter.is_some_and(|wanted| !wanted.contains(&row.claim)) {
            continue;
        }
        factor_digests.clear();
        if let Some(entries) = factors_by_claim.get(&row.claim) {
            for &(credal, idx) in entries {
                let slot = if credal {
                    &mut credal_factor_digests[idx]
                } else {
                    &mut certified_factor_digests[idx]
                };
                let digest = match *slot {
                    Some(cached) => cached,
                    None => {
                        let factor = if credal {
                            &relation.credal_factors[idx]
                        } else {
                            &relation.factors[idx]
                        };
                        let computed = factor_digest(credal, factor, &mut scratch);
                        *slot = Some(computed);
                        computed
                    }
                };
                factor_digests.push(digest);
            }
        }

        wall_digests.clear();
        if let Some(entries) = walls_by_clause.get(&row.clause) {
            for &(credal, idx) in entries {
                let slot = if credal {
                    &mut credal_wall_digests[idx]
                } else {
                    &mut certified_wall_digests[idx]
                };
                let digest = match *slot {
                    Some(cached) => cached,
                    None => {
                        let wall = if credal {
                            &relation.credal_walls[idx]
                        } else {
                            &relation.walls[idx]
                        };
                        let computed = wall_digest(credal, wall, &mut scratch);
                        *slot = Some(computed);
                        computed
                    }
                };
                wall_digests.push(digest);
            }
        }

        let pair = claim_semgen(row, &mut factor_digests, &mut wall_digests, &mut scratch);
        out.insert(row.claim.clone(), pair);
    }
    out
}
