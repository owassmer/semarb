//! Private continuation evidence. A receipt changes the next funding problem
//! at its own physical cut, irrespective of the intervention's grading date.
//! Never infer release from an order status, or carry money here: View owns
//! the reserve and keeper folds. A shared discharge is one edge to many WALs.
use super::*;
use intake::execution::DecisionKey;

#[derive(Default)]
pub(super) struct Capital {
    decisions: BTreeMap<u64, DecisionKey>,
    changes: BTreeMap<u64, Vec<Change>>,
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
    pub(super) fn committed(&mut self, key: &DecisionKey) {
        self.decisions.insert(key.seq, key.clone());
    }

    fn record(&mut self, seq: u64, event: Change) {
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
    /// Verification may receive an older exclusive cut after later receipts.
    /// Start at the predecessor's *input*, not its possibly delayed append.
    /// Its payload already commits the chain before that prefix.
    pub(crate) fn continuation(&self, view: &View) -> Option<Value> {
        let cut = view.cut_u64();
        let c = &self.capital;
        let prior = c.decisions.range(..cut).next_back().map(|(_, key)| key);
        let from = match prior {
            Some(key) => key.cut,
            None => 0,
        };
        let changes: Vec<_> = c.changes.range(from..cut).collect();
        if prior.is_none() && changes.is_empty() {
            return None;
        }
        let reserved = view
            .open_reserves()
            .keys()
            .map(|key| view.submission_cut(key))
            .collect::<BTreeSet<_>>();
        Some(
            json!({"predecessor":prior,"from":from,"cut":cut,"events":changes,
            "open_intents":reserved,"last_release_change":view.last_capital_change(),
            "last_keeper_report":view.last_keeper_change()}),
        )
    }
}
