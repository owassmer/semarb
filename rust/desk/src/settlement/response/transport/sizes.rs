//! Simultaneous inference on every native quantity through a price limit.
//! At each physical issue, observe one minimum surviving depth per singleton.
//! The outcome for a vector of sizes is the conjunction on that same issue.
//! No interpolation of probabilities across sizes or multiplication of fills.
use super::*;
use exact::name::{Agreement, Scoped};
use exact::num::{Part, PosQ, Sign};

/// For ticket weight w, size k gets w/(k(k+1)). Products over distinct
/// tickets bound the entire nonempty family by exp(sum w)-1 < 2. Charge
/// another half here; the manifest's seed arms have their own allocation.
fn charge(q: &Q, lot: &PosQ) -> Result<Q, String> {
    let k = q.over(Sign::Pos, lot);
    if !k.is_positive() || !matches!(k.floored().part, Part::Whole) {
        return Err("non-integral sweep lot count".into());
    }
    proposer::qmath::q_div(&Q::one(), &k.mul(&k.add(&Q::one()))).map_err(|e| e.to_string())
}

/// For n<=N observations with stake 0<t<=1 even all successes have
/// log product <=N log 2. If alpha*2^N<=1 both tangents in success::bound
/// are nonpositive: the first directly, the second since (1+1/t)log 2>1.
/// This proves zero *certified floor*, not zero success probability.
fn insufficient(alpha: &Q, trials: usize) -> bool {
    if !alpha.is_positive() || !Q::one().sub(alpha).is_positive() {
        return false;
    }
    let mut x = alpha.clone();
    for _ in 0..trials {
        x = x.add(&x);
        if x.compare(&Q::one()) == Cmp::Greater {
            return false;
        }
    }
    true
}

impl Panel {
    /// The original issue's protocol and risk, never a future cohort.
    /// Every implicit vector's trial set is a subset of these issues;
    /// its arm charge and all size charges only decrease alpha.
    pub(crate) fn zero_sweep_floor(&self, r: &Responses<'_>) -> Option<Value> {
        let issue = r.assessment().issue();
        let c = self.issues.get(&issue.seq)?;
        if !c.sweep
            || c.plan != issue.manifest.observation.as_ref()?.plan_sha256
            || c.horizon != r.horizon_ns
        {
            return None;
        }
        let n = self
            .issues
            .range(..issue.seq)
            .filter(|(_, v)| v.plan == c.plan && v.protocol == c.protocol)
            .count();
        // Sparse bets have unbounded stakes. Even one earlier opportunity
        // can supply a positive lower bound; never prune it as low-power.
        if c.transfer.paid_drift.is_some() {
            return (n == 0).then(|| json!({"issue":issue.seq,"prior_trials_at_most":0,"witness":"no prior public trial in registered protocol"}));
        }
        insufficient(&c.alpha,n).then(||json!({"issue":issue.seq,"prior_trials_at_most":n,"alpha_at_most":ratio(&c.alpha),"witness":"alpha * 2^prior_trials <= 1, including all-success history"}))
    }
    pub(super) fn sized(
        &self,
        c: &Commitment,
        r: &Responses<'_>,
        index: usize,
        run: u64,
        pins: &[[u8; 32]],
        tags: &str,
    ) -> Result<Transport, String> {
        let assessment = r.assessment();
        let issue = assessment.issue();
        let action = r.actions().get(index).ok_or("missing sweep")?;
        let inputs: Vec<(String, String)> =
            serde_json::from_str(tags).map_err(|e| e.to_string())?;
        if !c.sweep
            || c.run != run
            || inputs.len() != action.legs.len()
            || sized_tag(&inputs)? != action.tag
        {
            return Err("unregistered sweep query".into());
        }
        let native = c.native.as_ref().ok_or("non-native sweep")?;
        let mut books = BTreeSet::new();
        let mut quantities = BTreeMap::new();
        let mut weight =
            proposer::qmath::q_div(&Q::one(), &Q::from_u64(2)).map_err(|e| e.to_string())?;
        let mut previous = None;
        let mut thresholds = Vec::new();
        let view = assessment.view();
        let time = view.current_utc().ok_or("absent sweep clock")?;
        let menu = issue
            .manifest
            .observation
            .as_ref()
            .and_then(|o| o.menu.as_ref())
            .ok_or("no native sweep menu")?;
        for ((label, raw), leg) in inputs.iter().zip(&action.legs) {
            let arm = c.arms.get(label).ok_or("unknown sweep singleton")?;
            let book = native
                .get(label)
                .ok_or("sweep ticket lacks physical authority")?;
            if !books.insert(book) || arm.observation_ns != c.transfer.observation_ns() {
                return Err("sweep overlaps physical liquidity".into());
            }
            let [(original, Liquidity::Marketable)] =
                arm.binding.as_ref().map_err(Clone::clone)?.as_slice()
            else {
                return Err("sweep requires one marketable ticket".into());
            };
            let mut expected = original.clone();
            let qty = number(raw)?;
            if qty.compare(&original.quantity) == Cmp::Greater {
                return Err("quantity beyond issued limit".into());
            }
            expected.quantity = qty.clone();
            if expected != Instruction::from(leg) || leg.liquidity != Liquidity::Marketable {
                return Err("changed sweep instruction".into());
            }
            let ordinal = menu
                .orders
                .iter()
                .position(|o| {
                    o.origin == original.origin
                        && o.buy == original.buy
                        && o.limit == ratio(&original.limit)
                        && o.quantity == ratio(&original.quantity)
                        && Some(o.book_seq) == original.book_seq
                        && menu
                            .members(&issue.manifest.domain)
                            .nth(o.claim)
                            .is_some_and(|id| view::scoped_key(id.id()) == original.listing)
                })
                .ok_or("sweep outside issued roster")?;
            if previous.is_some_and(|last| last >= ordinal) {
                return Err("noncanonical sweep order".into());
            }
            previous = Some(ordinal);
            let lot = if let Some(d) =
                menu.delivery(&issue.manifest.domain, menu.orders[ordinal].claim)
            {
                d.lot_size()?
            } else {
                let key = &leg.listing;
                let listing = view
                    .listing(&Agreement::of(Scoped::of(&key.0, &key.1)))
                    .ok_or("missing sweep claim")?;
                crate::decide::venue_terms_at(view, &leg.origin, "", &listing, &time)?.least_fill
            };
            weight = weight.mul(&arm.weight).mul(&charge(&qty, &lot)?);
            thresholds.push((arm.id, raw));
            quantities.insert(label.clone(), qty);
        }
        let id = sha256_bytes(
            &serde_json::to_vec(&("sized opportunity v1", c.protocol, thresholds))
                .map_err(|e| e.to_string())?,
        );
        let labels = inputs.into_iter().map(|(tag, _)| tag).collect::<Vec<_>>();
        let trials = self.intersection(issue.seq, &labels, c, id, Some(&quantities))?;
        let mut result = c.price(
            &trials,
            issue.manifest.cut,
            pins,
            Sample {
                id: &id,
                weight: &weight,
                observation_ns: &c.transfer.observation_ns(),
                rules: action.legs.iter().map(|l| &l.liquidity).collect(),
                discount: c
                    .transfer
                    .discount_for(action.legs.iter().map(|l| l.origin.as_str()))?,
            },
        )?;
        result.receipt["size_query"] = json!(action
            .legs
            .iter()
            .map(|l| ratio(&l.quantity))
            .collect::<Vec<_>>());
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn zero_floor_bound_includes_equality_but_not_an_earned_positive_floor() {
        let alpha = number("1/16").unwrap();
        assert!(insufficient(&alpha, 4));
        for n in 0..=4 {
            for hits in 0..=n {
                assert!(success::bound(n, hits, &alpha).unwrap().is_zero());
            }
        }
        assert!(!insufficient(&alpha, 5));
        assert!(!insufficient(&alpha, 32));
        assert!(success::bound(32, 32, &alpha).unwrap().is_positive());
    }
    #[test]
    fn fractional_lots_and_simultaneous_charge() {
        let Q::Of { size: lot, .. } = number("1/100").unwrap() else {
            panic!("positive quantum")
        };
        let mut sum = Q::zero();
        for k in 1..=12 {
            sum = sum.add(&charge(&lot.to_q().mul(&Q::from_u64(k)), &lot).unwrap());
        }
        assert!(sum == number("12/13").unwrap());
        assert!(charge(&number("1/200").unwrap(), &lot).is_err());
        assert!(charge(&Q::zero(), &lot).is_err());
    }
}
