//! Simultaneous inference on every native quantity through a price limit.
//! Observe surviving depth for a take or strict through-flow for a post.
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

impl Panel {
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
            if !books.insert(book) {
                return Err("sweep overlaps physical liquidity".into());
            }
            let [(original, liquidity)] = arm.binding.as_ref().map_err(Clone::clone)?.as_slice()
            else {
                return Err("sweep requires one bound ticket".into());
            };
            let mut expected = original.clone();
            let qty = number(raw)?;
            if qty.compare(&original.quantity) == Cmp::Greater {
                return Err("quantity beyond issued limit".into());
            }
            expected.quantity = qty.clone();
            if expected != Instruction::from(leg) || &leg.liquidity != liquidity {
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
        let observation_ns = c.joint_clock(&labels)?;
        let trials = self.intersection(issue.seq, &labels, c, id, Some(&quantities))?;
        let mut result = c.price(
            &trials,
            issue.manifest.cut,
            pins,
            Sample {
                id: &id,
                weight: &weight,
                observation_ns: &observation_ns,
                rules: action.legs.iter().map(|l| &l.liquidity).collect(),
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
