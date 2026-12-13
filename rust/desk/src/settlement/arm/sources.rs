//! Attribute each selected instruction to the verified public tickets already
//! in its forecast prefix. This is an incidence relation, not an estimator:
//! observations supply neither additional liquidity nor independent trials.
use super::*;
use crate::settlement::calibration::IssuedLaw;
use exact::name::{Agreement, Scoped};
use intake::admission::{Issue, Slot, Sources, Ticket};
use std::collections::BTreeMap;
use std::sync::Arc;
use view::View;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Quote {
    origin: String,
    listing: view::Key,
    buy: bool,
    limit: String,
    condition: String,
    reduce_only: bool,
    book: u64,
}

impl Quote {
    fn of(order: &Instruction) -> Option<Self> {
        Some(Self {
            origin: order.origin.clone(),
            listing: order.listing.clone(),
            buy: order.buy,
            limit: ratio(&order.limit),
            condition: order.condition.clone(),
            reduce_only: order.reduce_only,
            book: order.book_seq?,
        })
    }
}

/// Matching price and quantity is insufficient. The authority, epoch,
/// mirror binding, declaration and governing terms must still be the same.
fn current(original: &View, now: &View, origin: &str, listing: &view::Key, cut: u64) -> bool {
    let claim = Agreement::of(Scoped::of(&listing.0, &listing.1));
    let (Some(then), Some(at)) = (original.current_utc(), now.current_utc()) else {
        return false;
    };
    if !matches!(crate::economic::surface::physical_retirement(original, now, &claim, origin, cut), Ok(None)) {
        return false;
    }
    let (Some(a), Some(b)) = (original.listing(&claim), now.listing(&claim)) else {
        return false;
    };
    match (
        crate::economic::shadow::delivery(original, &a),
        crate::economic::shadow::delivery(now, &b),
    ) {
        (Ok(Some(first)), Ok(Some(second))) => {
            return first.origin == origin && first == second
                && original.venue_term_records(origin, &first.term_id)
                    == now.venue_term_records(origin, &first.term_id)
        }
        (Ok(None), Ok(None)) => {}
        _ => return false,
    }
    let (Ok(first), Ok(second)) = (
        crate::decide::venue_terms_at(original, origin, "", &a, &then),
        crate::decide::venue_terms_at(now, origin, "", &b, &at),
    ) else {
        return false;
    };
    a.records == b.records
        && first == second
        && first.term_ids_used.iter().all(|term| {
            original.venue_term_records(origin, term)
                == now.venue_term_records(origin, term)
        })
}

struct Offer {
    issue: Arc<Issue>,
    slot: Slot,
    quantity: Q,
    sweep: bool,
}

fn citation(law: &IssuedLaw) -> Result<Issue, String> {
    let manifest = &law.manifest;
    let obs = manifest.observation.as_ref().ok_or("missing issued rule")?;
    Ok(Issue {
        seq: law.seq,
        evidence_cut: manifest.cut,
        manifest_sha256: law.manifest_sha256,
        before_ns: obs.before_ns.min(manifest.close_wall_ns),
        tickets: Vec::new(),
    })
}

#[derive(Default)]
pub(crate) struct Issuances {
    offers: BTreeMap<Quote, Vec<Offer>>,
}

impl Issuances {
    /// Called in evidence-cut order, only after independent original-prefix
    /// reconstruction, population validation and current publication recheck.
    /// A leg of a conditional strategy isn't a standalone order offer.
    pub(crate) fn register(
        &mut self,
        view: &View,
        response: &Responses<'_>,
        sweep: bool,
    ) -> Result<(), String> {
        let law = response.assessment().issue();
        let issue = Arc::new(citation(law)?);
        let menu = law
            .manifest
            .observation
            .as_ref()
            .and_then(|o| o.menu.as_ref());
        // All limits on one physical book share its freshness check. The
        // cache lives exactly as long as this pair of immutable prefixes.
        let mut active = BTreeMap::new();
        for (index, action) in response.actions().iter().enumerate() {
            let [leg] = action.legs.as_slice() else {
                continue;
            };
            if action.outcomes.iter().any(|o| o.trajectory.is_some()) {
                continue;
            }
            let slot = if let Some(m) = menu {
                let Some(j) = index.checked_sub(1).filter(|j| *j < m.orders.len()) else {
                    continue;
                };
                if m.alternatives[j] != [j] {
                    return Err("changed singleton slot".into());
                }
                Slot::Menu(j)
            } else {
                Slot::Basket {
                    tag: action.tag.clone(),
                    position: 0,
                }
            };
            if let Some(cut) = leg.book_seq {
                let column = (leg.origin.as_str(), &leg.listing, cut);
                if !*active.entry(column).or_insert_with(|| {
                    current(response.assessment().view(), view, &leg.origin, &leg.listing, cut)
                }) {
                    continue;
                }
                let key = Quote::of(&Instruction::from(leg)).ok_or("slot lost its physical quote")?;
                self.offers.entry(key).or_default().push(Offer {
                    issue: issue.clone(),
                    slot,
                    quantity: leg.quantity.clone(),
                    sweep,
                });
            }
        }
        Ok(())
    }

    /// Select only exact native occurrences. The current policy, not a
    /// constituent's calibration or time horizon, must license the full arm.
    pub(crate) fn bind(
        &self,
        view: &View,
        response: &Responses<'_>,
        arm: &PublicArm,
        slots: Option<&[usize]>,
        program: usize,
        run: u64,
    ) -> Result<Sources, String> {
        let law = response.assessment().issue();
        let mut whole = citation(law)?;
        let at = view.current_utc().ok_or("missing roster clock")?;
        let now = view
            .last_stamp()
            .ok_or("missing observation time")?
            .wall_ns
            .checked_add(view.clock_uncertainty_ns().ok_or("missing uncertainty")?)
            .ok_or("clock overflow")?;
        let mut sources = BTreeMap::new();
        if slots.is_some_and(|v| v.len() != arm.instructions.len())
            || law.tape != arm.tape
            || whole.evidence_cut <= run
        {
            return Err("invalid action provenance".into());
        }
        for (leg, order) in arm.instructions.iter().enumerate() {
            let key = Quote::of(order).ok_or("selected ticket has no physical quote")?;
            let claim = Agreement::of(Scoped::of(&key.listing.0, &key.listing.1));
            let book = view
                .execution_book(&key.origin, &claim, &at)
                .ok_or("missing current ticket")?;
            if book.authority.cut != key.book {
                return Err("retired constituent book".into());
            }
            let slot = match slots {
                Some(indices) => Slot::Menu(indices[leg]),
                None => Slot::Basket {
                    tag: arm.tag.clone(),
                    position: leg,
                },
            };
            let ticket = Ticket {
                slot,
                leg,
                book_seq: key.book,
                quantity: ratio(&order.quantity),
                limit: key.limit.clone(),
                buy: key.buy,
                condition: key.condition.clone(),
                reduce_only: key.reduce_only,
                listing: key.listing.clone(),
                origin: key.origin.clone(),
                canonical_listing: view::scoped_key(book.authority.listing.id()),
            };
            for offer in self.offers.get(&key).into_iter().flatten() {
                let prior = offer.issue.as_ref();
                if prior.seq >= whole.evidence_cut
                    || prior.evidence_cut <= run
                    || prior.before_ns <= now
                    || (order.quantity != offer.quantity
                        && (!offer.sweep || order.quantity.sub(&offer.quantity).is_positive()))
                {
                    continue;
                }
                let use_of = sources.entry(prior.seq).or_insert_with(|| prior.clone());
                // Equivalent slots are one physical claim, never an extra leg.
                if use_of.tickets.last().is_none_or(|t| t.leg != leg) {
                    use_of.tickets.push(Ticket {
                        slot: offer.slot.clone(),
                        ..ticket.clone()
                    });
                }
            }
            whole.tickets.push(ticket);
        }
        sources.insert(whole.seq, whole);
        Ok(Sources {
            tape: arm.tape,
            realization: arm.realization(),
            program,
            arm_tag: arm.tag.clone(),
            issues: sources.into_values().collect(),
        })
    }
}
