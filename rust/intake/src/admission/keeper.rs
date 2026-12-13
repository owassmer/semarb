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

fn delivery(w: &view::state::keeper::Window) -> Value {
    json!({"began":w.began,"run":w.run_id,"stream":w.stream,"roster":w.roster.seq,"request":w.request.seq,"request_id":w.id,"end":w.end.seq,"wall_ns":[w.request.stamp.wall_ns,w.end.stamp.wall_ns],"monotonic_ns":[w.request.stamp.monotonic_ns,w.end.stamp.monotonic_ns]})
}

/// An estimate can check a fee model only for its specified execution.
/// It is neither a posted charge nor evidence that the order is allowed.
fn preview_fee(
    view: &View,
    l: &AccountLedger,
    p: &view::state::keeper::Preview,
) -> Result<bool, &'static str> {
    use exact::{
        name::{Agreement, Scoped},
        opt::Opt,
    };
    let fee = p.fee.as_ref().ok_or("missing commission")?;
    if p.fee_currency.as_ref() != Some(&p.asset) {
        return Err("missing or different commission unit");
    }
    let id = Agreement::of(Scoped::of(&p.listing.0, &p.listing.1));
    let listing = view.listing(&id).ok_or("missing preview listing")?;
    let code = std::str::from_utf8(id.id().code()).map_err(|_| "listing code")?;
    let at = view.current_utc().ok_or("no current time")?;
    let terms = view.resolve_venue_terms(
        &l.origin,
        &l.account,
        code,
        Some(&listing),
        &[("order_entry".into(), "api".into())],
        &at,
    )?;
    let Opt::Some { value } =
        exact::fees::fill_fee(&terms.taker_fee, &p.quantity, &p.limit, &terms.full_payout)
    else {
        return Err("no one-fill charge");
    };
    Ok(*fee == value)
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
    let summary=view.summary_delivery(ledger).map(|s|json!({"delivery":delivery(&s.window),"fields":s.fields.iter().map(|(name,rows)|(name,rows.iter().map(|r|r.seq).collect::<Vec<_>>())).collect::<std::collections::BTreeMap<_,_>>()}));
    let position = view
        .position_delivery(&ledger.origin, &ledger.account)
        .map(|p| json!({"delivery":delivery(&p.window),"rows":p.rows.len()}));
    let executions = view
        .execution_delivery(&ledger.origin, &ledger.account)
        .map(
            |e| json!({"delivery":delivery(&e.window),"requested_days":e.days,"rows":e.rows.len()}),
        );
    let previews=view.preview_deliveries(&ledger.origin,&ledger.account).filter(|p|p.asset==view::scoped_key(ledger.asset.id())).map(|p|json!({"delivery":delivery(&p.window),"contract":p.contract,"initial_reported":p.initial.is_some(),"maintenance_reported":p.maintenance.is_some(),"equity_change_reported":p.equity_with_loan.is_some(),"commission_matches_current_one_taker_fill":preview_fee(view,ledger,p)})).collect::<Vec<_>>();
    let declared = view
        .current_utc()
        .and_then(|at| view.cash_history_spec(&ledger.origin, &at))
        .map(|s| &s.required_streams);
    json!({"cut":evidence.cut,"production":production,"conserved":conserved,
        "reported_not_coverage":{"summary":summary,"positions":position,"executions":executions,"hypotheticals":previews},
        "history":{"declared":declared,"required":ledger.required_streams,"completed":ledger.completed_streams,"bound_total":history.map(|h|h.attestation_cut),"completed_at":history.map(|h|h.first_received_cut)},
        "observed":{"total":ledger.attested_cut,"available":ledger.available_cut,"hold":ledger.hold_cut,"net_liquidation":ledger.net_liquidation_cut,"inventory":positions.and_then(|p|p.inventory_cut)},
        "covered":{"total":c.total,"available":c.available,"hold":c.hold,"net_liquidation":c.net_liquidation,"inventory":c.inventory},
        "required_for_funding":evidence.required().collect::<Vec<_>>()})
}
