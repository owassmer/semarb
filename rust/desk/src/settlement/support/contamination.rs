//! Complete the registered contamination simplex at the cash boundary.
//! No changes to the public partition or the calibration history. The extra
//! coordinate denotes an adverse envelope, never a claimed settlement.
use super::{
    horizon::{Hypothesis, Settlement},
    ratio, Q,
};
use exact::growth_certificate::probability_law;
use serde_json::json;
use std::collections::BTreeSet;

/// Each consecutive block has one *common* non-contamination part b and
/// one vertex b+ε e_i for each published grade. Check the full identity, not
/// just the diagonal. Append b+ε e_review, never (b+ε e_i)+ε e_review.
/// Barycentric coordinates are shared across action and hold inside each
/// hypothesis, never between survivors.
pub(super) fn lift(
    ids: &[([u8; 32], usize)],
    vertices: &[Vec<Q>],
    epsilon: Option<&Q>,
) -> Result<Settlement, String> {
    let n = vertices.first().ok_or("empty contamination law")?.len();
    if n == 0
        || ids.len() != vertices.len()
        || epsilon.is_some_and(|e| e.is_negative() || Q::one().sub(e).is_negative())
    {
        return Err("invalid contamination coordinates".into());
    }
    let mut families = Vec::new();
    let mut sources = Vec::new();
    let mut seen = BTreeSet::new();
    let mut start = 0;
    while start < ids.len() {
        let id = ids[start].0;
        if !seen.insert(id) {
            return Err("noncontiguous survivor".into());
        }
        let mut end = start;
        while end < ids.len() && ids[end].0 == id {
            if ids[end].1 != end - start
                || vertices[end].len() != n
                || !probability_law(&vertices[end])
            {
                return Err("misaligned contamination vertex".into());
            }
            end += 1;
        }
        let Some(eps) = epsilon else {
            families.push(Hypothesis {
                id,
                vertices: vertices[start..end].to_vec(),
            });
            start = end;
            continue;
        };
        if !(end - start).is_multiple_of(n) {
            return Err("missing contamination endpoint".into());
        }
        let mut family = Vec::new();
        for block in vertices[start..end].chunks_exact(n) {
            let mut residual = block[0].clone();
            residual[0] = residual[0].sub(eps);
            if residual[0].is_negative() {
                return Err("negative ordinary mass".into());
            }
            for (i, v) in block.iter().enumerate() {
                let mut check = v.clone();
                check[i] = check[i].sub(eps);
                if check != residual {
                    return Err("inconsistent contamination basis".into());
                }
                let mut original = v.clone();
                original.push(Q::zero());
                family.push(original);
            }
            residual.push(eps.clone());
            if !probability_law(&residual) {
                return Err("incomplete residual mass".into());
            }
            family.push(residual);
        }
        let index = families.len();
        families.push(Hypothesis {
            id,
            vertices: family,
        });
        sources.push(
            json!({"id":id,"law":index,"registered":end-start,"residual_vertices":(end-start)/n}),
        );
        start = end;
    }
    Ok(Settlement {
        families,
        review: epsilon.map(|eps|
            json!({"scope":"one contamination budget per whole basket; worst action credit and best held credit on unlisted grades", "epsilon":ratio(eps),"survivors":sources}),
        ),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unseen_mixed_loss_spends_the_residual_once() -> Result<(), String> {
        // A mixed buy/sell can lose on (0,1) despite both declared
        // endpoints paying a unit to the pair. Joint support is NOT
        // expanded into independent per-leg masses.
        let eps = intake::forecast::number("1/4")?;
        let base = Q::one().sub(&eps);
        let rows = vec![
            vec![Q::one(), Q::zero()],
            vec![base.clone(), eps.clone()],
            vec![eps.clone(), base.clone()],
            vec![Q::zero(), Q::one()],
        ];
        let ids = vec![([1; 32], 0), ([1; 32], 1), ([2; 32], 0), ([2; 32], 1)];
        let v = lift(&ids, &rows, Some(&eps))?;
        assert!(v.families.len() == 2);
        assert!(v.families[0].vertices[2] == [base.clone(), Q::zero(), eps.clone()]);
        assert!(v.families[1].vertices[2] == [Q::zero(), base, eps.clone()]);
        assert!(v
            .families
            .iter()
            .flat_map(|h| &h.vertices)
            .all(|r| probability_law(r)));
        assert!(lift(&ids[..3], &rows[..3], Some(&eps)).is_err());
        assert!(lift(&ids, &rows, Some(&Q::one())).is_err());
        let plain = lift(&ids[..3], &rows[..3], None)?;
        assert!(plain.review.is_none() && plain.families.len() == 2);
        assert_eq!(plain.families[0].id, ids[0].0);
        assert_eq!(plain.families[1].id, ids[2].0);
        assert!(plain.families[0].vertices == rows[..2]);
        assert!(plain.families[1].vertices == rows[2..3]);
        let mut stale = ids.clone();
        stale[2].1 = 1;
        assert!(lift(&stale, &rows, None).is_err());
        stale[2].1 = 0;
        stale[3] = ids[0];
        assert!(lift(&stale, &rows, None).is_err());
        let mut bad = rows;
        bad.swap(1, 2);
        assert!(lift(&ids, &bad, Some(&eps)).is_err());
        Ok(())
    }
}
