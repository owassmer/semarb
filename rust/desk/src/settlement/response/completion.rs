//! A separating witness for what the settlement marginal *alone* licenses.
//! No execution subsidy, no beneficial impact on the fixing and identical
//! continuation on no execution are economic premises. A registered execution
//! kernel is a different model: this is not a refutation of that kernel.
use super::{Basket, Law, Responses};
use exact::{growth_certificate::probability_law, num::Q};
use std::collections::BTreeMap;

pub struct HoldCompletion {
    pub hold: usize,
    /// Same whole-law identity and ordering as the issue. Every nonzero
    /// action path has no execution and the same settlement row and clock
    /// endpoint as the corresponding hold path. A censor stays a censor.
    pub laws: Vec<Law>,
}

fn marginal(action: &Basket, p: &[Q]) -> Result<BTreeMap<usize, Q>, String> {
    if action.outcomes.len() != p.len() || !probability_law(p) {
        return Err("invalid path measure".into());
    }
    let mut m = BTreeMap::new();
    for (path, q) in action.outcomes.iter().zip(p) {
        let x = m.entry(path.settlement_row).or_insert_with(Q::zero);
        *x = x.add(q);
    }
    Ok(m)
}

fn construct(actions: &[Basket], laws: &[Law]) -> Result<HoldCompletion, String> {
    let ids = actions
        .iter()
        .enumerate()
        .filter_map(|(i, a)| a.legs.is_empty().then_some(i))
        .collect::<Vec<_>>();
    let [hold] = ids.as_slice() else {
        return Err("need one hold action".into());
    };
    if actions.len() < 2 || laws.is_empty() {
        return Err("no alternative or law".into());
    }
    let base = &actions[*hold];
    let mut out = Vec::new();
    for law in laws {
        if law.probabilities.len() != actions.len() {
            return Err("missing law coordinate".into());
        }
        let p = &law.probabilities[*hold];
        let grades = marginal(base, p)?;
        let mut probabilities = Vec::new();
        for (a, original) in actions.iter().zip(&law.probabilities) {
            if marginal(a, original)? != grades {
                return Err("action changes fixing distribution".into());
            }
            let mut masses = vec![Q::zero(); a.outcomes.len()];
            for (h, mass) in base.outcomes.iter().zip(p) {
                if mass.is_zero() {
                    continue;
                }
                let i = a
                    .outcomes
                    .iter()
                    .position(|o| {
                        o.settlement_row == h.settlement_row
                            && o.elapsed_ns == h.elapsed_ns
                            && o.released == h.released
                            && o.successor == h.successor
                            && o.fills.len() == a.legs.len()
                            && o.fills.iter().all(Vec::is_empty)
                    })
                    .ok_or("no matching no-execution continuation")?;
                masses[i] = masses[i].add(mass);
            }
            if marginal(a, &masses)? != grades {
                return Err("completion changed settlement marginal".into());
            }
            probabilities.push(masses);
        }
        out.push(Law {
            id: law.id,
            vertex: law.vertex,
            probabilities,
        });
    }
    Ok(HoldCompletion {
        hold: *hold,
        laws: out,
    })
}

impl Responses<'_> {
    /// Sufficient counterexample to a strict uniform improvement when the
    /// only licensed restriction on the joint law is its settlement marginal.
    /// An error means the counterexample did not apply, not that a trade wins.
    pub fn hold_completion(&self) -> Result<HoldCompletion, String> {
        construct(self.actions(), self.laws())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::settlement::response::{Leg, Path};
    use exact::schema::Side;
    #[test]
    fn matching_clocks_and_both_grade_masses_are_necessary() {
        let arm = |order: bool| Basket {
            tag: order.to_string(),
            legs: if order {
                vec![Leg {
                    liquidity: crate::settlement::response::Liquidity::Marketable,
                    origin: "control".into(),
                    listing: (vec![1], vec![2]),
                    side: Side::Buy,
                    limit: Q::one(),
                    quantity: Q::one(),
                    condition: "limit_gtc".into(),
                    reduce_only: false,
                    book_seq: None,
                }]
            } else {
                vec![]
            },
            outcomes: (0..2)
                .map(|settlement_row| Path {
                    trajectory: None,
                    fills: if order { vec![vec![]] } else { vec![] },
                    settlement_row,
                    elapsed_ns: 4,
                    released: false,
                    successor: "pending".into(),
                })
                .collect(),
        };
        let mut actions = [arm(false), arm(true)];
        let mut laws = [Law {
            id: [7; 32],
            vertex: 0,
            probabilities: vec![vec![Q::one(), Q::zero()]; 2],
        }];
        let witness = construct(&actions, &laws).unwrap();
        assert!(witness.laws[0].probabilities == laws[0].probabilities);
        actions[1].outcomes[0].released = true;
        assert!(construct(&actions, &laws).is_err());
        actions[1].outcomes[0].released = false;
        laws[0].probabilities[1].reverse();
        assert!(construct(&actions, &laws).is_err());
    }
}
