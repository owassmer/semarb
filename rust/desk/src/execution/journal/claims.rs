//! Intervention rights are attached to the public books actually assigned,
//! not to all alternatives of a forecast. The current view separately owns
//! liquidity reservations, cash, and the lifetime of each uncertain wire.
use super::Feedback;
use intake::admission::{Sources, Ticket};

impl Feedback {
    fn spent(&self, seq: u64, ticket: &Ticket, before: u64) -> bool {
        self.committed
            .get(&(seq, ticket.origin.clone(), ticket.canonical_listing.clone()))
            .is_some_and(|decision| *decision < before)
    }

    /// A new law can reprice a book after a prior action. An already spent
    /// source is not an additional grant. Conversely a commitment *after*
    /// that evidence cut must invalidate the pending choice, not silently
    /// disappear from its required source set when the selector replays it.
    pub(crate) fn at_issuance(&self, sources: &mut Sources) -> Result<(), String> {
        let law = sources.law()?;
        let (latest, cut) = (law.seq, law.evidence_cut);
        sources.issues.retain_mut(|issue| {
            if issue.seq == latest {
                return true;
            }
            issue
                .tickets
                .retain(|ticket| !self.spent(issue.seq, ticket, cut));
            !issue.tickets.is_empty()
        });
        Ok(())
    }

    pub(crate) fn used(&self, sources: &Sources, cut: u64) -> bool {
        sources
            .issues
            .iter()
            .any(|issue| issue.tickets.iter().any(|t| self.spent(issue.seq, t, cut)))
    }

    pub(super) fn consume(&mut self, sources: &Sources, seq: u64) -> Result<(), String> {
        // Verify the entire write set before inserting its first key. The
        // exact joint decision has already been replayed at its own cut;
        // this second check covers intervening receipts up to the append.
        if sources.law()?.seq >= seq
            || sources.issues.iter().any(|issue| {
                issue.tickets.is_empty()
                    || issue.tickets.iter().any(|t| {
                        self.committed.contains_key(&(
                            issue.seq,
                            t.origin.clone(),
                            t.canonical_listing.clone(),
                        ))
                    })
            })
        {
            return Err("conflicting or late whole-action commitment".into());
        }
        for issue in &sources.issues {
            for t in &issue.tickets {
                self.committed.insert(
                    (issue.seq, t.origin.clone(), t.canonical_listing.clone()),
                    seq,
                );
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use intake::admission::{Issue, Slot};

    fn ticket(i: u8, leg: usize) -> Ticket {
        let key = (b"public".to_vec(), vec![i]);
        Ticket {
            slot: Slot::Menu(usize::from(i)),
            leg,
            book_seq: 1,
            quantity: "1".into(),
            limit: "1/2".into(),
            buy: true,
            condition: "limit_ioc".into(),
            reduce_only: false,
            listing: key.clone(),
            origin: "venue".into(),
            canonical_listing: key,
        }
    }
    fn issue(seq: u8, tickets: Vec<Ticket>) -> Issue {
        Issue {
            seq: u64::from(seq),
            evidence_cut: u64::from(seq) - 1,
            manifest_sha256: [seq; 32],
            before_ns: 100,
            tickets,
        }
    }
    fn basket(issues: Vec<Issue>) -> Sources {
        Sources {
            tape: [1; 32],
            program: 1,
            arm_tag: "combined".into(),
            realization: [2; 32],
            issues,
        }
    }

    #[test]
    fn a_delayed_conflict_cannot_partly_spend_a_composite_or_erase_an_independent_ticket() {
        let a = ticket(1, 0);
        let b = ticket(2, 1);
        let both = basket(vec![
            issue(5, vec![a.clone()]),
            issue(9, vec![b.clone()]),
            issue(13, vec![a.clone(), b.clone()]),
        ]);
        let mut owner = Feedback::default();
        owner.consume(&both, 16).unwrap();
        assert!(!owner.used(&both, 16));
        assert!(owner.used(&both, 17));
        for source in &both.issues {
            for t in &source.tickets {
                assert!(owner.spent(source.seq, t, 17));
            }
        }
        let mut mirror = b.clone();
        mirror.listing.1.push(44);
        assert!(owner.spent(9, &mirror, 17));
        assert!(!owner.spent(9, &a, 17));
        let mut conflict = basket(vec![
            issue(7, vec![a.clone()]),
            issue(9, vec![b.clone()]),
            issue(15, vec![a.clone(), b.clone()]),
        ]);
        owner.at_issuance(&mut conflict).unwrap();
        assert_eq!(conflict.issues.len(), 3);
        assert!(owner.consume(&conflict, 18).is_err());
        assert!(!owner.spent(7, &a, 19));
        assert!(!owner.spent(15, &b, 19));
        let mut next = basket(vec![
            issue(9, vec![a.clone(), b.clone()]),
            issue(19, vec![a.clone(), b.clone()]),
        ]);
        owner.at_issuance(&mut next).unwrap();
        assert_eq!(next.issues[0].tickets, vec![a]);
        owner.consume(&next, 20).unwrap();
        assert_eq!(owner.committed.len(), 7);
    }
}
