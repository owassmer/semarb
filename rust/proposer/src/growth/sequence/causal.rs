//! Deterministic interventions without a policy coin. Each root action is
//! evaluated with its own best observable continuation. The LP relaxes only
//! choices at information sets. Its dual prices bound every deterministic
//! continuation on the same face, even at histories of zero realized mass.
use super::*;

#[derive(Clone, Copy)]
pub enum Reference<'a> {
    /// Compare absolute and paired growth with a deterministic cash policy.
    Hold(&'a [Q]),
    /// The certified paired log floor of the first wire under each
    /// persistent law. Reprice only the change in the conditional policy,
    /// relative to carrying that same wire through without a successor.
    Continue {
        fixed: &'a [Q],
        paired_nats: &'a [Q],
        /// A command must be available in every state of the
        /// observation class, including states of zero credal mass.
        admissible: &'a [bool],
    },
}

pub struct Intervention<'a> {
    pub model: &'a PolicyModel,
    pub start: usize,
    pub horizon: &'a Horizon,
    /// Index in model.actions, not a sequence column or public ticket.
    pub first: usize,
    pub reference: Reference<'a>,
}

#[derive(Clone, PartialEq, Eq)]
pub enum DomainProof {
    /// In depth-first order, one subtree per action in this information set.
    Split(usize),
    /// Backward induction against these persistent law weights bounds the face.
    Bound(Vec<Q>),
    /// This face forces a change that fails the subsequent decision
    /// at the indicated information set, even with optimal descendants.
    NoImprovement(usize),
    /// The selected command has no physical implementation in the
    /// indicated model action of a forced observation class.
    Ineligible(usize),
}

#[derive(Clone, PartialEq, Eq)]
pub struct CausalPlan {
    pub first: usize,
    pub log_terms: u64,
    pub action_probability: Vec<Q>,
    pub lower_rate: Q,
    pub upper_rate: Q,
    pub proof: Vec<DomainProof>,
}

type Choices = BTreeMap<usize, usize>;

/// Custody reprices an optional change against leaving the previous
/// order in force. A policy that would lose this comparison at a
/// reached history cannot collect the change in its opening score.
struct Recourse {
    keep: Vec<usize>,
    ineligible: BTreeMap<usize, usize>,
    carrying: Vec<Vec<Q>>,
    taking: Vec<Vec<Q>>,
}

impl Recourse {
    fn new(tree: &Tree, fixed: &[Q], admissible: &[bool]) -> Result<Self> {
        if admissible.len() != tree.sequence.len() {
            return Err(invalid("incomplete physical command domain"));
        }
        let mut ineligible = BTreeMap::new();
        for (index, &column) in tree.sequence.iter().enumerate() {
            if !admissible[index] {
                ineligible.entry(column).or_insert(index);
            }
        }
        let keep = conditional::selected(tree, fixed)?;
        let choices = keep.iter().copied().enumerate().collect();
        let mut carrying = tree.upper.clone();
        for row in &mut carrying {
            tree.roll_up(row, &choices)?;
        }
        Ok(Self {
            keep,
            ineligible,
            carrying,
            taking: tree.lower.clone(),
        })
    }

    /// Only a forced sequence can invalidate an entire subtree. For
    /// each reaching law let every unfixed descendant choose freely,
    /// even differently across laws. A nonpositive result in this
    /// relaxation rules out a strictly positive conditional floor.
    fn blocked(&self, tree: &Tree, choices: &Choices) -> Result<Option<DomainProof>> {
        let mut forced = vec![false; self.taking[0].len()];
        let mut changes = Vec::new();
        for (i, flow) in tree.flows.iter().enumerate() {
            if flow.parent.is_some_and(|p| !forced[p]) {
                continue;
            }
            let action = match flow.columns.as_slice() {
                [only] => *only,
                _ => match choices.get(&i) {
                    Some(&action) => action,
                    None => continue,
                },
            };
            if let Some(&index) = self.ineligible.get(&action) {
                return Ok(Some(DomainProof::Ineligible(index)));
            }
            forced[action] = true;
            if action != self.keep[i] {
                changes.push((i, action));
            }
        }
        if changes.is_empty() {
            return Ok(None);
        }
        let mut reached = vec![false; changes.len()];
        for (k, row) in self.taking.iter().enumerate() {
            let mut best = row.clone();
            tree.roll_up(&mut best, choices)?;
            for (j, &(i, action)) in changes.iter().enumerate() {
                if tree.observations[i].reach[k].is_positive() {
                    reached[j] = true;
                    if !best[action]
                        .sub(&self.carrying[k][self.keep[i]])
                        .is_positive()
                    {
                        return Ok(Some(DomainProof::NoImprovement(i)));
                    }
                }
            }
        }
        Ok(reached.iter().position(|x| !x)
            .map(|j| DomainProof::NoImprovement(changes[j].0)))
    }
}

struct Game {
    tree: Tree,
    root: Choices,
    recourse: Option<Recourse>,
}

impl Game {
    fn blocked(&self, choices: &Choices) -> Result<Option<DomainProof>> {
        match &self.recourse {
            Some(r) => r.blocked(&self.tree, choices),
            None => Ok(None),
        }
    }

    fn executable(&self, policy: &[Q]) -> Result<bool> {
        if self.recourse.is_none() {
            return Ok(true);
        }
        let take = conditional::selected(&self.tree, policy)?;
        Ok(self
            .blocked(&take.into_iter().enumerate().collect())?
            .is_none())
    }
}

fn pure(p: &[Q]) -> bool {
    p.iter().all(|x| x.is_zero() || *x == Q::one())
}

impl Intervention<'_> {
    fn compile(&self, terms: u64) -> Result<Game> {
        let fixed = match self.reference {
            Reference::Hold(hold) => hold,
            Reference::Continue { fixed, paired_nats, .. } => {
                if paired_nats.len() != self.model.laws.len()
                    || fixed.get(self.first) != Some(&Q::one())
                {
                    return Err(invalid("unmatched first decision or missing law price"));
                }
                fixed
            }
        };
        if self
            .model
            .actions
            .get(self.first)
            .is_none_or(|a| a.from_state != self.start)
            || !pure(fixed)
        {
            return Err(invalid(
                "missing initial command or deterministic holding policy",
            ));
        }
        let mut tree = Tree::compile(self.model, self.start, terms, self.horizon)?;
        let hold = tree.realization(fixed)?;
        let recourse = match self.reference {
            Reference::Hold(_) => None,
            Reference::Continue { admissible, .. } => {
                let rule = Recourse::new(&tree, fixed, admissible)?;
                let plan = rule.keep.iter().copied().enumerate().collect();
                if rule.blocked(&tree, &plan)?.is_some() {
                    return Err(invalid("ineligible physical fallback"));
                }
                Some(rule)
            }
        };
        // For each persistent law k,
        // min(G_k, G_k - H_k) = G_k - max(0, H_k).
        // Exactly one unit of realization traverses the root. Charging
        // the contrast there once preserves every subsequent decision
        // and keeps the same law for holding and for the intervention.
        for (k, (lower, upper)) in tree.lower.iter_mut().zip(&mut tree.upper).enumerate() {
            let (lo, hi) = match self.reference {
                Reference::Hold(_) => (
                    q_dot(lower, &hold)?.max(&Q::zero()),
                    q_dot(upper, &hold)?.max(&Q::zero()),
                ),
                Reference::Continue { paired_nats, .. } => {
                    // For a fixed pure policy f, xᵢ−fᵢ is nonpositive
                    // exactly on its chosen sequences. Reverse endpoints
                    // there before subtracting f. All common prefixes
                    // then cancel exactly, including their rounding error.
                    for ((a, b), weight) in lower.iter_mut().zip(upper.iter_mut()).zip(&hold) {
                        if weight.is_positive() {
                            std::mem::swap(a, b);
                        }
                    }
                    (
                        q_dot(upper, &hold)?.sub(&paired_nats[k]),
                        q_dot(lower, &hold)?.sub(&paired_nats[k]),
                    )
                }
            };
            for &column in &tree.flows[0].columns {
                lower[column] = lower[column].sub(&hi);
                upper[column] = upper[column].sub(&lo);
            }
        }
        let root = BTreeMap::from([(0, tree.sequence[self.first])]);
        Ok(Game {
            tree,
            root,
            recourse,
        })
    }

    // For each law and deterministic realization, each sequence weight
    // lies in [0,1]. Sum the upper-minus-lower coefficients to bound
    // roundoff before searching. A coarse series must never be a reason
    // to discard a profitable intervention on a short clock.
    fn refine(&self, mut terms: u64, gap: &Q) -> Result<(Game, u64)> {
        loop {
            let game = self.compile(terms)?;
            let tree = &game.tree;
            let allowance = gap.mul(&tree.horizon);
            let fits = tree.lower.iter().zip(&tree.upper).all(|(low, high)| {
                let width = low
                    .iter()
                    .zip(high)
                    .fold(Q::zero(), |sum, (a, b)| sum.add(&b.sub(a).max(&Q::zero())));
                !width.sub(&allowance).is_positive()
            });
            if fits || gap.is_zero() {
                return Ok((game, terms));
            }
            terms = terms
                .max(1)
                .checked_mul(2)
                .ok_or_else(|| invalid("log precision exhausted"))?;
        }
    }
}

fn split(tree: &Tree, choices: &Choices, at: usize, stack: &mut Vec<Choices>) -> Result<()> {
    let f = tree
        .flows
        .get(at)
        .ok_or_else(|| invalid("unknown causal decision"))?;
    if f.columns.len() < 2 || choices.contains_key(&at) {
        return Err(invalid("redundant causal branch"));
    }
    for &column in f.columns.iter().rev() {
        let mut child = choices.clone();
        child.insert(at, column);
        stack.push(child);
    }
    Ok(())
}

/// Round only for a feasible incumbent. The upper bound comes from the
/// relaxation, never from this deterministic projection.
fn candidate(tree: &Tree, x: &[Q], fixed: &Choices) -> Result<(Vec<Q>, Option<usize>)> {
    let mut policy = vec![Q::zero(); x.len()];
    let mut branch = None;
    for (i, flow) in tree.flows.iter().enumerate() {
        let chosen = match fixed.get(&i) {
            Some(j) => *j,
            None => {
                let mut positive = flow.columns.iter().copied().filter(|&j| x[j].is_positive());
                let first = positive.next();
                if positive.next().is_some() && branch.is_none() {
                    branch = Some(i);
                }
                match first {
                    None => flow.columns[0],
                    Some(_) => *flow
                        .columns
                        .iter()
                        .max_by(|&&a, &&b| q_cmp(&x[a], &x[b]))
                        .ok_or_else(|| invalid("empty information set"))?,
                }
            }
        };
        policy[chosen] = Q::one();
    }
    Ok((
        tree.sequence.iter().map(|&j| policy[j].clone()).collect(),
        branch,
    ))
}

pub fn solve_causal(query: &Intervention<'_>, terms: u64, gap: &Q) -> Result<CausalPlan> {
    if gap.is_negative() {
        return Err(invalid("negative causal precision"));
    }
    let (game, log_terms) = query.refine(terms, gap)?;
    let tree = &game.tree;
    let mut stack = vec![game.root.clone()];
    let mut proof = Vec::new();
    let mut best = match query.reference {
        Reference::Hold(_) => None,
        Reference::Continue { fixed, .. } => Some((tree.lower(fixed)?, fixed.to_vec())),
    };
    let mut ceiling: Option<Q> = None;
    while let Some(choices) = stack.pop() {
        if let Some(reason) = game.blocked(&choices)? {
            proof.push(reason);
            continue;
        }
        let (x, weights) = saddle(&tree.lower, &tree.flows, &choices)?;
        let upper = tree.upper(&weights, &choices)?;
        let (policy, mut branch) = candidate(tree, &x, &choices)?;
        let lower = tree.lower(&policy)?;
        if q_cmp(&lower, &upper).is_gt() {
            return Err(invalid("inverted causal growth interval"));
        }
        if !game.executable(&policy)? {
            // A pure optimum of the relaxation can still be refused
            // after a report. Expose the remaining decisions too.
            if branch.is_none() {
                branch = tree
                    .flows
                    .iter()
                    .enumerate()
                    .position(|(i, f)| f.columns.len() > 1 && !choices.contains_key(&i));
                if branch.is_none() {
                    return Err(invalid("unresolved conditional refusal"));
                }
            }
        } else if best.as_ref().is_none_or(|(v, _)| q_cmp(&lower, v).is_gt()) {
            best = Some((lower, policy));
        }
        if let Some(at) = branch.filter(|_| {
            best.as_ref()
                .is_some_and(|(v, _)| q_cmp(&upper.sub(v), gap).is_gt())
        }) {
            split(tree, &choices, at, &mut stack)?;
            proof.push(DomainProof::Split(at));
        } else {
            ceiling = Some(match ceiling {
                None => upper,
                Some(v) => v.max(&upper),
            });
            proof.push(DomainProof::Bound(weights));
        }
    }
    let (lower_rate, action_probability) = best.ok_or(ProposerError::EmptyWorldSet)?;
    let plan = CausalPlan {
        first: query.first,
        log_terms,
        action_probability,
        lower_rate,
        upper_rate: ceiling.ok_or(ProposerError::EmptyWorldSet)?,
        proof,
    };
    verify_causal(query, terms, gap, &plan)?;
    Ok(plan)
}

/// Reconstruct the paired rewards and check the whole branch cover without
/// calling the optimizer. Missing, duplicated and extra subtrees fail.
pub fn verify_causal(
    query: &Intervention<'_>,
    terms: u64,
    gap: &Q,
    plan: &CausalPlan,
) -> Result<()> {
    if gap.is_negative() {
        return Err(invalid("negative causal precision"));
    }
    let (game, log_terms) = query.refine(terms, gap)?;
    let tree = &game.tree;
    if plan.log_terms != log_terms
        || plan.first != query.first
        || !pure(&plan.action_probability)
        || plan.action_probability.get(plan.first) != Some(&Q::one())
        || !game.executable(&plan.action_probability)?
        || tree.lower(&plan.action_probability)? != plan.lower_rate
        || q_cmp(&plan.lower_rate, &plan.upper_rate).is_gt()
        || q_cmp(&plan.upper_rate.sub(&plan.lower_rate), gap).is_gt()
    {
        return Err(invalid("unverified causal incumbent or growth interval"));
    }
    let mut stack = vec![game.root.clone()];
    let mut ceiling: Option<Q> = None;
    for witness in &plan.proof {
        let face = stack.pop().ok_or_else(|| invalid("extra causal branch"))?;
        match witness {
            DomainProof::Split(at) => split(tree, &face, *at, &mut stack)?,
            DomainProof::NoImprovement(_) | DomainProof::Ineligible(_) => {
                if game.blocked(&face)?.as_ref() != Some(witness) {
                    return Err(invalid("unverified conditional refusal"));
                }
            }
            DomainProof::Bound(weights) => {
                let value = tree.upper(weights, &face)?;
                ceiling = Some(match ceiling {
                    None => value,
                    Some(v) => v.max(&value),
                });
            }
        }
    }
    if !stack.is_empty() || ceiling.as_ref() != Some(&plan.upper_rate) {
        return Err(invalid("incomplete causal upper certificate"));
    }
    Ok(())
}
