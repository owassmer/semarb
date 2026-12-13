//! Private continuation evidence. A receipt changes the next funding problem
//! at its own physical cut, irrespective of the intervention's grading date.
//! Never infer release from an order status, or carry money here: View owns
//! the reserve and keeper folds. A shared discharge is one edge to many WALs.
use super::*;
use intake::execution::DecisionKey;

#[derive(Default)]
pub(super) struct Capital {
    decisions: BTreeMap<u64, DecisionKey>,
    // Native client names are unique only within an origin and account.
    // The WAL can be appended strictly after the decision it cites.
    instructions: BTreeMap<ReserveKey, (u64, u64, usize)>,
    changes: BTreeMap<u64, Vec<Change>>,
    // A fill can arrive before its order-to-client join. Keep both the
    // original sequence and the first cut at which attribution was possible.
    reports: BTreeMap<(u64, usize), BTreeMap<u64, u64>>,
}

#[derive(Clone, Serialize)]
struct Intent {
    wal: u64,
    decision_leg: Option<(u64, usize)>,
}

#[derive(Serialize)]
#[serde(tag = "event", rename_all = "snake_case")]
enum Change {
    Reserved {
        intent: Intent,
        digest: [u8; 32],
    },
    Dispatch {
        intent: Intent,
        outcome: &'static str,
        still_reserved: bool,
    },
    Released {
        intents: Vec<Intent>,
        available: u64,
        inventory: u64,
    },
    Retracted {
        intents: Vec<Intent>,
        released_at: u64,
    },
}

impl Capital {
    pub(super) fn report(&mut self, leg: (u64, usize), seq: u64, known_at: u64) {
        self.reports
            .entry(leg)
            .or_default()
            .entry(seq)
            .or_insert(known_at);
    }

    pub(super) fn committed(&mut self, key: &DecisionKey) {
        self.decisions.insert(key.seq, key.clone());
    }

    fn record(&mut self, seq: u64, event: Change) {
        let intents = match &event {
            Change::Reserved { intent, .. } | Change::Dispatch { intent, .. } => {
                std::slice::from_ref(intent)
            }
            Change::Released { intents, .. } | Change::Retracted { intents, .. } => {
                intents.as_slice()
            }
        };
        for intent in intents {
            if let Some(leg) = intent.decision_leg {
                self.report(leg, seq, seq);
            }
        }
        self.changes.entry(seq).or_default().push(event);
    }
}

impl Index {
    fn intent(&self, key: &ReserveKey, audit: &DecisionAudit) -> Option<Intent> {
        Some(Intent {
            wal: self.clients.get(key)?.submit?.seq,
            decision_leg: audit.leg_by_client.get(key).copied(),
        })
    }

    pub(super) fn reservation(
        &mut self,
        key: &ReserveKey,
        audit: &DecisionAudit,
    ) -> Result<(), String> {
        let intent = self.intent(key, audit).ok_or("reservation lacks intent")?;
        let digest = self.clients[key].wal.ok_or("missing WAL digest")?;
        if let Some((decision, leg)) = intent.decision_leg {
            let capital = &mut self.feedback.capital;
            if capital.decisions.contains_key(&decision)
                && capital.instructions.insert(key.clone(), (intent.wal, decision, leg)).is_some()
            {
                return Err("duplicate economic instruction".into());
            }
        }
        self.feedback
            .capital
            .record(intent.wal, Change::Reserved { intent, digest });
        Ok(())
    }

    pub(super) fn dispatch_evidence(
        &mut self,
        key: &ReserveKey,
        outcome: DispatchOutcome,
        seq: u64,
        audit: &DecisionAudit,
        view: &View,
    ) {
        // Unattributed native order reports do not acquire a decision edge.
        if let Some(intent) = self.intent(key, audit) {
            let outcome = match outcome {
                DispatchOutcome::PreSendRefused => "pre_send_refused",
                DispatchOutcome::VenueRejected => "venue_rejected",
                DispatchOutcome::Accepted => "accepted",
                DispatchOutcome::WireUncertain => "wire_uncertain",
            };
            self.feedback.capital.record(
                seq,
                Change::Dispatch {
                    intent,
                    outcome,
                    still_reserved: view.open_reserves().contains_key(key),
                },
            );
        }
    }

    pub(super) fn releases(
        &mut self,
        seq: u64,
        audit: &DecisionAudit,
        view: &View,
    ) -> Result<(), String> {
        for release in view
            .capital_releases()
            .iter()
            .filter(|r| r.at == seq || r.retracted_at == Some(seq))
        {
            let intents = release
                .clients
                .iter()
                .map(|key| {
                    self.intent(key, audit)
                        .ok_or("keeper discharge lacks original WAL")
                })
                .collect::<Result<Vec<_>, _>>()?;
            if release.at == seq {
                self.feedback.capital.record(
                    seq,
                    Change::Released {
                        intents: intents.clone(),
                        available: release.available,
                        inventory: release.inventory,
                    },
                );
            }
            if release.retracted_at == Some(seq) {
                for intent in &intents {
                    if let Some((id, _)) = intent.decision_leg {
                        self.feedback.corrections.entry(id).or_insert(seq);
                    }
                }
                self.feedback.capital.record(
                    seq,
                    Change::Retracted {
                        intents,
                        released_at: release.at,
                    },
                );
            }
        }
        Ok(())
    }
}

impl Feedback {
    /// Historical identity only. The current reserve, order and release
    /// status still determine whether a successor can act on this leg.
    pub(crate) fn predecessor(
        &self,
        key: &ReserveKey,
        cut: u64,
    ) -> Result<(DecisionKey, usize), String> {
        let &(wal, seq, leg) = self.capital.instructions.get(key)
            .ok_or("no economic instruction for this client")?;
        if seq >= wal || wal >= cut {
            return Err("predecessor outside the evidence prefix".into());
        }
        let decision = self.capital.decisions.get(&seq).ok_or("missing original decision")?;
        Ok((decision.clone(), leg))
    }

    /// Every cited receipt must already have been attributable to this
    /// exact decision and leg at the caller's exclusive evidence cut.
    pub(crate) fn reports(
        &self,
        decision: &DecisionKey,
        leg: usize,
        cut: u64,
    ) -> Result<Vec<u64>, String> {
        if decision.seq >= cut || self.capital.decisions.get(&decision.seq) != Some(decision) {
            return Err("foreign or future predecessor".into());
        }
        let reports: Vec<_> = self
            .capital
            .reports
            .get(&(decision.seq, leg))
            .into_iter()
            .flatten()
            .filter_map(|(&seq, &known)| (seq < cut && known < cut).then_some(seq))
            .collect();
        if reports.is_empty() {
            return Err("no observed predecessor instruction".into());
        }
        Ok(reports)
    }

    /// Verification may receive an older exclusive cut after later receipts.
    /// Start at the predecessor's *input*, not its possibly delayed append.
    /// Its payload already commits the chain before that prefix.
    pub(crate) fn continuation(&self, view: &View) -> Result<Option<Value>, String> {
        let cut = view.cut_u64();
        let c = &self.capital;
        let prior = c.decisions.range(..cut).next_back().map(|(_, key)| key);
        let from = match prior {
            Some(key) => key.cut,
            None => 0,
        };
        let changes: Vec<_> = c.changes.range(from..cut).collect();
        if prior.is_none() && changes.is_empty() {
            return Ok(None);
        }
        let mut reserved = BTreeSet::new();
        let mut legs = BTreeSet::new();
        for client in view.open_reserves().keys() {
            let wal = view.submission_cut(client).ok_or("open reserve without submission")?;
            reserved.insert(wal);
            if let Some(&(original, _, _)) = c.instructions.get(client) {
                if original != wal {
                    return Err("open reserve differs from predecessor WAL".into());
                }
                let (decision, leg) = self.predecessor(client, cut)?;
                legs.insert((decision.seq, leg));
            }
        }
        if let Some(key) = prior {
            for (&(_, leg), rows) in c.reports.range((key.seq, 0)..=(key.seq, usize::MAX)) {
                if rows.values().any(|&known| known < cut) {
                    legs.insert((key.seq, leg));
                }
            }
        }
        let mut instructions = Vec::with_capacity(legs.len());
        for (seq, leg) in legs {
            instructions.push(crate::economic::policy::Predecessor::at(
                self, &c.decisions[&seq], leg, cut,
            )?);
        }
        Ok(Some(
            json!({"predecessor":prior,"from":from,"cut":cut,"events":changes,
            "instructions":instructions,
            "open_intents":reserved,"last_release_change":view.last_capital_change(),
            "last_keeper_report":view.last_keeper_change()}),
        ))
    }
}

#[test]
fn earlier_fill_is_visible_only_after_its_client_binding() {
    let decision = DecisionKey {
        tape: [1; 32],
        seq: 10,
        cut: 9,
        sha256: [2; 32],
    };
    let mut feedback = Feedback::default();
    feedback.capital.committed(&decision);
    let leg = (decision.seq, 0);
    let client = ("venue".into(), "account".into(), "client".into());
    feedback.capital.instructions.insert(client.clone(), (11, leg.0, leg.1));
    assert!(feedback.predecessor(&client, 11).is_err());
    assert_eq!(feedback.predecessor(&client, 12).unwrap(), (decision.clone(), 0));
    let other = (client.0, "other".into(), client.2);
    assert!(feedback.predecessor(&other, 12).is_err());
    feedback.capital.report(leg, 11, 11);
    feedback.capital.report(leg, 13, 13);
    feedback.capital.report(leg, 12, 14);
    feedback.capital.report(leg, 14, 14);
    feedback.capital.report(leg, 12, 15);
    assert!(feedback.reports(&decision, 0, 11).is_err());
    assert!(feedback.reports(&decision, 1, 16).is_err());
    assert_eq!(feedback.reports(&decision, 0, 14).unwrap(), [11, 13]);
    assert_eq!(
        feedback.reports(&decision, 0, 15).unwrap(),
        [11, 12, 13, 14]
    );
    let mut foreign = decision;
    foreign.tape[0] ^= 1;
    assert!(feedback.reports(&foreign, 0, 16).is_err());
}
