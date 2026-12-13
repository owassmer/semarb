//! Value the remainder of two verified pure plans at every observation.
//! The denominator is the chance of the observation under that same
//! persistent law, summed over all hidden states sharing the observation.
//! Neither an action probability nor a hidden-state indicator enters it.
use super::*;

#[derive(Clone, PartialEq, Eq)]
pub struct Change {
    pub lower_nats: Q,
    pub upper_nats: Q,
    pub reaching_laws: usize,
}

pub(super) fn selected(tree: &Tree, policy: &[Q]) -> Result<Vec<usize>> {
    tree.realization(policy)?;
    let mut columns = BTreeSet::new();
    for (p, &col) in policy.iter().zip(&tree.sequence) {
        if p.is_positive() {
            if *p != Q::one() {
                return Err(invalid("a physical successor needs a pure strategy"));
            }
            columns.insert(col);
        }
    }
    tree.flows
        .iter()
        .map(|flow| {
            flow.columns
                .iter()
                .copied()
                .find(|i| columns.contains(i))
                .ok_or_else(|| invalid("missing observable action"))
        })
        .collect()
}

/// Lower and upper bounds on the worst conditional log improvement.
/// Classes impossible under every law are absent. Crossing two policies
/// with the same command cancels the common accrual before rounding.
pub fn conditional_changes(
    model: &PolicyModel,
    start: usize,
    horizon: &Horizon,
    terms: u64,
    policy: &[Q],
    reference: &[Q],
) -> Result<BTreeMap<u64, Change>> {
    let tree = Tree::compile(model, start, terms, horizon)?;
    let take = selected(&tree, policy)?;
    let keep = selected(&tree, reference)?;
    let mut output = BTreeMap::<u64, Change>::new();
    for (k, (lower, upper)) in tree.lower.iter().zip(&tree.upper).enumerate() {
        let (mut a, mut b) = (lower.clone(), upper.clone());
        let (mut c, mut d) = (lower.clone(), upper.clone());
        let mut delta = vec![(Q::zero(), Q::zero()); lower.len()];
        for (i, flow) in tree.flows.iter().enumerate().rev() {
            let x = take[i];
            let y = keep[i];
            let (lo, hi) = if x == y {
                delta[x].clone()
            } else {
                (a[x].sub(&d[y]), b[x].sub(&c[y]))
            };
            let obs = &tree.observations[i];
            let reach = &obs.reach[k];
            if reach.is_positive() {
                let lower_nats = q_div(&lo, reach)?;
                let upper_nats = q_div(&hi, reach)?;
                output
                    .entry(obs.class)
                    .and_modify(|e| {
                        e.lower_nats = e.lower_nats.min(&lower_nats);
                        e.upper_nats = e.upper_nats.min(&upper_nats);
                        e.reaching_laws += 1;
                    })
                    .or_insert(Change {
                        lower_nats,
                        upper_nats,
                        reaching_laws: 1,
                    });
            }
            if let Some(parent) = flow.parent {
                a[parent] = a[parent].add(&a[x]);
                b[parent] = b[parent].add(&b[x]);
                c[parent] = c[parent].add(&c[y]);
                d[parent] = d[parent].add(&d[y]);
                delta[parent].0 = delta[parent].0.add(&lo);
                delta[parent].1 = delta[parent].1.add(&hi);
            }
        }
    }
    Ok(output)
}
