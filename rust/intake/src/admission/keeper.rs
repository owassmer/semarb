//! An arithmetic tie-out, a keeper's transaction coverage and the availability
//! of collateral are distinct facts. Report each physical witness, including
//! when an already verified statement does not reach the current balance.
use exact::certificate::Verdict;
use exact::name::Asset;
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

/// Unit-scoped status for the ordinary selector. Counts, never account
/// names, balances, stamps or document addresses. Admission repeats the
/// same check at each custody cut; this is not a cached permission.
#[derive(Default, serde::Serialize)]
pub struct KeeperCounts {
    pools: usize,
    eligible: usize,
    production: usize,
    total_covered: usize,
    available_covered: usize,
    inventory_covered: usize,
    holds_covered: usize,
    conserved: usize,
}
pub struct FundingEvidence(std::collections::BTreeMap<view::Key, KeeperCounts>);
impl FundingEvidence {
    pub fn at(view: &View) -> Self {
        let mut units = std::collections::BTreeMap::<_, KeeperCounts>::new();
        for ledger in view.accounts().values() {
            let e = Evidence::at(view, ledger, view.cut_u64());
            let production = super::production(view, ledger);
            let conserved = conserved(view, ledger);
            let totals = units
                .entry(view::scoped_key(ledger.asset.id()))
                .or_default();
            totals.pools += 1;
            totals.production += usize::from(production.is_ok());
            totals.conserved += usize::from(conserved);
            totals.eligible += usize::from(check(view, ledger, view.cut_u64()).is_ok());
            totals.total_covered += usize::from(e.coverage.total.is_some());
            totals.available_covered += usize::from(e.coverage.available.is_some());
            totals.inventory_covered += usize::from(e.coverage.inventory.is_some());
            totals.holds_covered +=
                usize::from(ledger.attested_hold.is_none() || e.coverage.hold.is_some());
        }
        Self(units)
    }
    pub fn counts(&self, domain: &crate::forecast::NativeDomain) -> KeeperCounts {
        let mut out = KeeperCounts::default();
        for (asset, k) in &self.0 {
            if domain.factors.iter().any(|f| &f.asset == asset) {
                out.pools += k.pools;
                out.eligible += k.eligible;
                out.production += k.production;
                out.conserved += k.conserved;
                out.total_covered += k.total_covered;
                out.available_covered += k.available_covered;
                out.inventory_covered += k.inventory_covered;
                out.holds_covered += k.holds_covered;
            }
        }
        out
    }
}
fn conserved(view: &View, ledger: &AccountLedger) -> bool {
    matches!(
        view.check_account_conservation(&ledger.origin, &ledger.account),
        Verdict::Established { .. }
    )
}
pub(super) struct Component<'a> {
    pub root: &'a AccountLedger,
    pub members: Vec<&'a AccountLedger>,
}

pub(super) fn check<'a>(
    view: &'a View,
    ledger: &'a AccountLedger,
    cut: u64,
) -> Result<Component<'a>, String> {
    if let Some(why) = Evidence::at(view, ledger, cut).required().next() {
        return Err(format!("native keeper requires {why}"));
    }
    let members = view.funding_component(&ledger.origin, &ledger.account, &ledger.asset)?;
    for member in &members {
        super::production(view, member)?;
    }
    Ok(Component {
        root: ledger,
        members,
    })
}

pub(super) fn components<'a>(view: &'a View, asset: &Asset) -> Result<Vec<Component<'a>>, String> {
    let mut basis = Vec::new();
    for ledger in view.accounts().values().filter(|l| l.asset == *asset) {
        if let Ok(component) = check(view, ledger, view.cut_u64()) {
            basis.push(component);
        }
    }
    if basis.is_empty() {
        return Err("no covered production pool for this unit".into());
    }
    Ok(basis)
}

/// The common cash basis for the action and its hold comparator. Account
/// conservation includes the keeper's other units and its complete inventory.
/// An incomplete account cannot contribute cash. Its existing commitments
/// still participate in the independent, desk-wide allocation check.
pub fn funding_basis<'a>(view: &'a View, asset: &Asset) -> Result<Vec<&'a AccountLedger>, String> {
    Ok(components(view, asset)?
        .into_iter()
        .map(|c| c.root)
        .collect())
}

/// Bind both sides of the comparison to the same physical keeper reports.
/// A member disappearing on a later cut is as material as a new member.
pub fn funding_basis_sha256(view: &View, asset: &Asset) -> Result<[u8; 32], String> {
    fingerprint(view, asset, &components(view, asset)?)
}

pub(super) fn fingerprint(
    view: &View,
    asset: &Asset,
    basis: &[Component<'_>],
) -> Result<[u8; 32], String> {
    let mut rows = Vec::with_capacity(basis.len());
    for component in basis {
        let mut members = Vec::new();
        for member in &component.members {
            let coverage = view.keeper_coverage(&member.origin, &member.account, &member.asset);
            let confirmation = view.statement_confirmation(member).map(|s| {
                (
                    s.window.roster.seq,
                    s.window.end.seq,
                    view.execution_span(&member.origin, &member.account)
                        .map(|e| (e.first_cut, e.last_cut, e.from_ns, e.through_ns)),
                )
            });
            members.push((
                &member.origin,
                &member.account,
                view::scoped_key(member.asset.id()),
                coverage.total,
                coverage.available,
                coverage.hold,
                coverage.net_liquidation,
                coverage.inventory,
                member.active_inception_completion,
                confirmation,
                &member.recourse,
            ));
        }
        rows.push((&component.root.origin, &component.root.account, members));
    }
    let bytes = serde_json::to_vec(&("funding-basis-v2", view::scoped_key(asset.id()), rows))
        .map_err(|e| e.to_string())?;
    Ok(tape::blob::sha256_bytes(&bytes))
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
        terms.fill_fee(&terms.taker_fee, &p.quantity, &p.limit)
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
    let production = match crate::clearing::domain(view, ledger) {
        Ok(d) => {
            json!({"verified":d.environment=="production", "domain":d.domain, "correspondence":d.correspondence})
        }
        Err(why) => json!({"verified":false,"reason":why}),
    };
    let conserved = conserved(view, ledger);
    let mut conditional = Vec::new();
    for (id, post) in &ledger.postings {
        if post.kind != "commission" || ledger.posting_terms.contains_key(id) {
            continue;
        }
        for (role, label) in [
            (view::TermRole::Maker, "maker"),
            (view::TermRole::Taker, "taker"),
        ] {
            if let Some(verdict) = view.fill_fee_comparison(ledger, id, role) {
                conditional.push(json!({
                    "receipt": post.cut,
                    "assumed_role": label,
                    "amount_agrees": matches!(verdict, Verdict::Established { .. })
                }));
            }
        }
    }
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
    let confirmation = view
        .statement_confirmation(ledger)
        .map(|s| s.window.end.seq);
    let activity = view
        .execution_span(&ledger.origin, &ledger.account)
        .map(|span| {
            json!({"first_end":span.first_cut, "last_end":span.last_cut,
            "from_ns":span.from_ns, "through_ns":span.through_ns})
        });
    json!({"cut":evidence.cut,"production":production,"conserved":conserved,
        "funding_check":check(view, ledger, evidence.cut).map(|c| c.members.len()),
        "reported_not_coverage":{"summary":summary,"positions":position,"executions":executions,"hypotheticals":previews,"conditional_fill_fees":conditional,
            "physical_quote_and_base_receipts":view.physical_delivery(ledger)},
        "history":{"declared":declared,"required":ledger.required_streams,"completed":ledger.completed_streams,"bound_total":history.map(|h|h.attestation_cut),"completed_at":history.map(|h|h.first_received_cut),"confirmed_summary":confirmation,"empty_execution_inquiries":activity},
        "observed":{"total":ledger.attested_cut,"available":ledger.available_cut,"hold":ledger.hold_cut,"net_liquidation":ledger.net_liquidation_cut,"inventory":positions.and_then(|p|p.inventory_cut)},
        "covered":{"total":c.total,"available":c.available,"hold":c.hold,"net_liquidation":c.net_liquidation,"inventory":c.inventory},
        "required_for_funding":evidence.required().collect::<Vec<_>>()})
}
