//! An arithmetic tie-out, a keeper's transaction coverage and the availability
//! of collateral are distinct facts. Report each physical witness, including
//! when an already verified statement does not reach the current balance.
use exact::certificate::Verdict;
use serde_json::{json, Value};
use view::{state::KeeperCoverage, AccountLedger, View};

struct Evidence<'a> {
    ledger: &'a AccountLedger,
    coverage: KeeperCoverage,
    cut: u64,
}

impl<'a> Evidence<'a> {
    fn at(view: &View, ledger: &'a AccountLedger, cut: u64) -> Self {
        Self {
            ledger,
            coverage: view.keeper_coverage(&ledger.origin, &ledger.account, &ledger.asset),
            cut,
        }
    }
    fn required(&self) -> impl Iterator<Item = &'static str> {
        let ledger = self.ledger;
        let c = &self.coverage;
        let miss = |s: Option<u64>| s.is_none_or(|seq| seq >= self.cut);
        let last = ledger
            .active_inception_completion
            .and_then(|id| ledger.inception_completions.get(&id));
        let total = match (ledger.attested_cut, last) {
            (None, _) => "total cash attestation",
            (_, None) => "cash postings from inception through total cash",
            (Some(seq), Some(old)) if seq > old.attestation_cut => {
                "cash postings and revisions through newer total cash"
            }
            _ => "current retained and conserved total cash",
        };
        [
            (miss(c.total), total),
            (
                miss(c.available),
                if ledger.available_cut.is_none() {
                    "available funds attestation"
                } else {
                    "available funds bound to covered cash"
                },
            ),
            (miss(c.inventory), "covered position inventory"),
            (
                ledger.attested_hold.is_some() && miss(c.hold),
                "holds bound to covered cash",
            ),
        ]
        .into_iter()
        .filter_map(|(needed, why)| needed.then_some(why))
    }
}

pub(super) fn check(view: &View, ledger: &AccountLedger, cut: u64) -> Result<(), String> {
    let evidence = Evidence::at(view, ledger, cut);
    if let Some(why) = evidence.required().next() {
        return Err(format!("native keeper requires {why}"));
    }
    super::production(view, &ledger.origin, &ledger.account)?;
    if !matches!(
        view.check_pool_conservation(&ledger.origin, &ledger.account, &ledger.asset),
        Verdict::Established { .. }
    ) {
        return Err("unconserved native pool".into());
    }
    Ok(())
}

/// Diagnosis only. It names neither the account nor its balances and never
/// conveys authority. Liquidation value is not spendable buying power.
pub fn keeper_receipt(view: &View, ledger: &AccountLedger) -> Value {
    let evidence = Evidence::at(view, ledger, view.cut_u64());
    let c = &evidence.coverage;
    let positions = view.account_positions(&ledger.origin, &ledger.account);
    let history = ledger
        .active_inception_completion
        .and_then(|id| ledger.inception_completions.get(&id));
    let production = match super::production(view, &ledger.origin, &ledger.account) {
        Ok(()) => json!({"verified":true}),
        Err(why) => json!({"verified":false,"reason":why}),
    };
    let conserved = matches!(
        view.check_pool_conservation(&ledger.origin, &ledger.account, &ledger.asset),
        Verdict::Established { .. }
    );
    json!({"cut":evidence.cut,"production":production,"conserved":conserved,
        "history":{"required":ledger.required_streams,"completed":ledger.completed_streams,"bound_total":history.map(|h|h.attestation_cut),"completed_at":history.map(|h|h.first_received_cut)},
        "observed":{"total":ledger.attested_cut,"available":ledger.available_cut,"hold":ledger.hold_cut,"net_liquidation":ledger.net_liquidation_cut,"inventory":positions.and_then(|p|p.inventory_cut)},
        "covered":{"total":c.total,"available":c.available,"hold":c.hold,"net_liquidation":c.net_liquidation,"inventory":c.inventory},
        "required_for_funding":evidence.required().collect::<Vec<_>>()})
}
