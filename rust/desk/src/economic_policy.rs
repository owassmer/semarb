//! The production selector consumes an authenticated issuance *inside* the
//! evidence prefix. The static book optimization and the conditional forecast
//! remain diagnostics. Only a separately verified, funded whole program is a
//! possible activation. Every replay re-runs this selection, including hold.
use super::{
    checked, compile_view, qs, release, scoped_decision, verify_used_liquidity, EconomicDecision,
    EconomicInput, NativeOrder, SelectedOrder,
};
use crate::execution::Feedback;
use crate::settlement::{
    arm::{Citation, PublicArm},
    journal::Journal,
    response::{self, Responses, Transition},
    support,
};
use crate::settlement::{journal::EconomicCursor, response::transport::Panel};
use exact::conservation::{remaining_commitment, sum_postings};
use exact::liquidity::RouteUse;
use exact::num::{Cmp, Q};
use exact::schema::Side;
use intake::{
    admission::{self, Certificate},
    execution::{Leg, Manifest},
};
use reading::corpus::Corpus;
use serde_json::{json, Value};
use std::sync::Arc;
use tape::blob::{digest_hex, sha256_bytes};
use view::{scoped_key, View};

#[derive(Clone, Copy)]
pub(crate) struct Epoch {
    pub run_seq: u64,
    pub run_id: u64,
    pub word_seq: u64,
    pub wall_ns: u64,
    pub monotonic_ns: u64,
}

pub(crate) struct Activation {
    pub arm: PublicArm,
    pub treatment: [u8; 32],
    pub manifest: Manifest,
    pub certificate: Certificate,
    pub program: usize,
    pub identified: support::Identified,
    pub prefix: Value,
}
impl Activation {
    pub fn receipt(&self) -> Value {
        json!({"scope":"whole basket, common native horizon","treatment":self.treatment,"arm":self.arm.id(),"program":self.program,"outer":self.identified.receipt(),"cash_prefix":self.prefix})
    }
}

/// The entire limit quantity can execute, but only displayed contra levels at
/// or inside the limit consume observed resources. In particular a resting
/// order is not a sweep at the opposite quote, or an entitlement to a fill.
fn selected(n: &NativeOrder, i: &release::Instruction) -> Result<SelectedOrder, String> {
    let mut left = i.quantity.clone();
    let mut route_uses = Vec::new();
    let mut fills = Vec::new();
    for l in &n.levels {
        let reaches = match n.side {
            Side::Buy => l.price.compare(&i.limit) != Cmp::Greater,
            Side::Sell => l.price.compare(&i.limit) != Cmp::Less,
        };
        if !reaches || left.is_zero() {
            break;
        }
        let q = left.min(&l.capacity);
        if q.is_zero() {
            continue;
        }
        left = checked(remaining_commitment(&left, &q))?;
        route_uses.push(RouteUse {
            route_id: l.route_id,
            quantity: q.clone(),
        });
        let price = super::opt(
            exact::funding::binary_unit_outlay(n.side, &l.price, &n.terms.full_payout),
            "out of range fill",
        )?;
        fills.push(exact::fees::FillTerm {
            qty: q,
            yes_price: l.price.clone(),
            outlay_price: price,
        });
    }
    let fee = if fills.is_empty() {
        Q::zero()
    } else {
        sum_postings(&super::evaluate_order_fees(&n.terms, &fills)?)
    };
    Ok(SelectedOrder {
        id: n.id.clone(),
        origin: n.origin.clone(),
        account: n.account.clone(),
        listing: n.listing.clone(),
        side: n.side,
        quantity: i.quantity.clone(),
        limit_price: i.limit.clone(),
        gross_fee: fee,
        rebate: Q::zero(),
        fee_and_slippage_bound: i.maximum_debit.clone(),
        worst_debit: i.maximum_debit.clone(),
        route_uses,
        provenance: n.provenance.clone(),
    })
}

fn activation(
    view: &View,
    input: &EconomicInput,
    epoch: Epoch,
    r: &Responses<'_>,
    p: &release::Valuation,
    identified: support::Identified,
    index: usize,
) -> Result<(Activation, Vec<SelectedOrder>), String> {
    let issue = r.assessment().issue();
    let m = &issue.manifest;
    let choice = p.program(index)?;
    if choice.instructions.is_empty()
        || issue.seq >= input.cut
        || m.cut > issue.seq
        || epoch.word_seq >= input.cut
    {
        return Err("invalid activation epoch".into());
    }
    if let Some(strategy) = &choice.strategy {
        let cursor = strategy.cursor();
        let Some(((0, _), commands)) = cursor.commands() else {
            return Err("no currently executable command".into());
        };
        if commands.len() != choice.instructions.len()
            || commands
                .iter()
                .enumerate()
                .any(|(i, (leg, cmd))| *leg != i || !matches!(cmd, Transition::Submit))
        {
            return Err("conditional successor needs its own fresh activation".into());
        }
    }
    let basket = &r.actions()[choice.action];
    let citation = Citation {
        issue_seq: issue.seq,
        issue_sha256: issue.manifest_sha256,
        tag: basket.tag.clone(),
    };
    let arm = PublicArm::bind_at(r, &citation, input.cut, input.cut, issue.tape)?;
    let grant_end = identified.transport.wall_end;
    let horizon = identified
        .transport
        .start
        .checked_add(identified.transport.horizon)
        .ok_or("horizon overflow")?;
    if epoch.monotonic_ns >= identified.transport.deadline || epoch.monotonic_ns >= horizon {
        return Err("transport lease elapsed".into());
    }
    let valid_before_wall_ns = grant_end.min(m.close_wall_ns).min(
        m.observation
            .as_ref()
            .ok_or("no protocol deadline")?
            .before_ns,
    );
    let latest = epoch
        .wall_ns
        .checked_add(
            view.clock_uncertainty_ns()
                .ok_or("missing clock uncertainty")?,
        )
        .ok_or("clock overflow")?;
    let remaining = valid_before_wall_ns
        .checked_sub(latest)
        .filter(|t| *t > 0)
        .ok_or("expired activation")?;
    let deadline = epoch
        .monotonic_ns
        .checked_add(remaining)
        .ok_or("lease overflow")?
        .min(identified.transport.deadline);
    let prefix = digest_hex(&sha256_bytes(
        &serde_json::to_vec(&(
            issue.tape,
            arm.realization(),
            epoch.run_seq,
            epoch.word_seq,
            input.cut,
            index,
        ))
        .map_err(|e| e.to_string())?,
    ));
    let raw = release::Valuation::encode(input, view, choice, &prefix, deadline)?;
    let mut legs = Vec::new();
    let mut books = Vec::new();
    let mut term_ids = Vec::new();
    let mut wires = Vec::new();
    let mut orders = Vec::new();
    for (i, w) in choice.instructions.iter().zip(raw) {
        let n = input
            .orders
            .iter()
            .find(|o| {
                o.id == i.native_id
                    && o.origin == i.origin
                    && o.pool_id == i.pool_id
                    && o.account == i.account
                    && scoped_key(o.listing.id()) == i.listing
            })
            .ok_or("unbound native leg")?;
        if i.book_seq.is_some_and(|b| b != n.provenance.cut) {
            return Err("retired book version".into());
        }
        let amount = selected(n, i)?;
        let pool = input
            .pools
            .iter()
            .find(|pool| pool.id == n.pool_id)
            .ok_or("foreign native pool")?;
        if pool.evidence["capital_environment"] != "production"
            || view.has_client_order_id(&n.origin, &n.account, &format!("{prefix}-{}", legs.len()))
        {
            return Err("non-production or repeated native identity".into());
        }
        legs.push(Leg {
            id: n.id.clone(),
            origin: n.origin.clone(),
            account: n.account.clone(),
            wire_sha256: sha256_bytes(&w),
        });
        books.push(n.provenance.cut);
        term_ids.push(n.terms.term_ids_used.clone());
        wires.push(serde_json::from_slice(&w).map_err(|e| e.to_string())?);
        orders.push(amount);
    }
    let resources = verify_used_liquidity(
        input,
        &orders
            .iter()
            .flat_map(|o| o.route_uses.clone())
            .collect::<Vec<_>>(),
    )?;
    if resources != choice.resources {
        return Err("program did not reserve the same routes".into());
    }
    let requirement = &identified.economics.prefix;
    let prefix_proof = json!({"peak_cash_draw":qs(&requirement.cash_draw),"unit":requirement.unit,"reserve":requirement.reserve.iter().map(qs).collect::<Vec<_>>(),"paths":requirement.paths.iter().map(|path|path.iter().map(|r|json!([r.pool_id,qs(&r.required),qs(&r.peak_draw),r.binding_prefix,r.draw_prefix])).collect::<Vec<_>>()).collect::<Vec<_>>()});
    if !identified.beats_hold() {
        return Err("nonpositive absolute or paired log growth".into());
    }
    let manifest = Manifest {
        schema: 1,
        prefix,
        deadline_monotonic_ns: deadline,
        legs,
    };
    let certificate = Certificate {
        schema: 1,
        run_seq: epoch.run_seq,
        run_id: epoch.run_id,
        word_seq: epoch.word_seq,
        issue_seq: issue.seq,
        evidence_cut: m.cut,
        issue_sha256: issue.manifest_sha256,
        arm_tag: basket.tag.clone(),
        lower: qs(&identified.bound.positive_lower),
        relative_lower: qs(&identified.bound.relative_lower),
        wires,
        books,
        term_ids,
        valid_before_wall_ns,
    };
    admission::check_choice(view, &manifest, &json!(certificate))?;
    // Private records never become public treatment keys. The public protocol
    // binds the pricing rule, not the ticker on which it happened to run.
    let rules = orders
        .iter()
        .map(|o| (&o.origin, &o.provenance.rule_sources))
        .collect::<Vec<_>>();
    let treatment = sha256_bytes(
        &serde_json::to_vec(&(
            "full basket spendable at horizon",
            identified.transport.treatment,
            rules,
            m.domain
                .factors
                .iter()
                .map(|f| &f.asset)
                .collect::<Vec<_>>(),
        ))
        .map_err(|e| e.to_string())?,
    );
    Ok((
        Activation {
            arm,
            treatment,
            manifest,
            certificate,
            program: index,
            identified,
            prefix: prefix_proof,
        },
        orders,
    ))
}

pub(crate) struct Evidence<'a> {
    pub run: Option<u64>,
    pub epoch: Option<Epoch>,
    pub pins: &'a [[u8; 32]],
    pub pinned_at: Option<u64>,
    pub panel: &'a Panel,
    pub feedback: &'a Feedback,
}

/// Retain every candidate, including losses and rejected allocations. A failed
/// native allocation never aborts consideration of another funded alternative.
pub(crate) fn select(
    view: &View,
    journal: &Journal,
    cursor: &mut EconomicCursor,
    e: Evidence<'_>,
) -> Result<(Option<EconomicDecision>, Vec<Value>), String> {
    let cut = view.cut_u64();
    if journal.desk().view().cut_u64() != cut {
        return Err("issued and native cuts differ".into());
    }
    let at = view.current_utc().ok_or("missing policy clock")?;
    let blobs = journal.desk().blob_store();
    let corpus = Corpus::from_view_with_loader(view, |id| blobs.get_verified(id))?;
    let input = compile_view(view, &corpus, &at);
    let mut report = Vec::new();
    let mut winner: Option<(Q, EconomicDecision)> = None;
    let mut indices: Vec<_> = journal
        .entries()
        .iter()
        .enumerate()
        .filter(|(_, x)| x.issue.manifest.observation.is_some())
        .collect();
    indices.sort_by_key(|(_, x)| (x.issue.manifest.cut, x.issue.seq));
    for (n, entry) in indices {
        let issue = &entry.issue;
        let obs = issue
            .manifest
            .observation
            .as_ref()
            .ok_or("unregistered issue")?;
        if issue.seq >= cut {
            return Err("issue outside decision".into());
        }
        let mut row = json!({"issue":issue.seq,"source":issue.manifest_sha256,"evidence_cut":issue.manifest.cut,"decision_cut":cut});
        if view
            .last_stamp()
            .is_none_or(|t| t.wall_ns >= obs.before_ns.min(issue.manifest.close_wall_ns))
        {
            row["refused"] = json!("activation window closed");
            report.push(row);
            continue;
        }
        let result=cursor.with_issue(journal,n,|checked|->Result<(),String>{
            let (assessment,_)=checked?;
            let r=response::issued(assessment)?;
            let measure=|x:Result<Value,String>|match x{Ok(v)=>v,Err(error)=>json!({"measurement_error":error})};
            row["execution_support"]=support::marginal_audit(&r)?;
            row["gross_perfect_information"]=measure(super::information::public_premium(&r));
            let domain=super::shadow::native_domain(view,&corpus,&issue.manifest.domain)?;
            if domain!=issue.manifest.domain {return Err("public payout support changed".into());}
            let intervention=Arc::new(release::intervention_at(view,&input,&r)?);
            let p=intervention.release.as_ref().map_err(Clone::clone)?;
            row["conditional"]=p.receipt();
            row["funded_information"]=measure(super::information::measure(view,&input,&r,p));
            let mut alternatives=Vec::new();
            for (index,program) in p.allocations().enumerate(){
                if index==p.hold {continue;}
                let tag=&r.actions()[program.action].tag;
                let mut assessed=json!({"program":index,"tag":tag});
                let candidate=(||->Result<(),String>{
                    let frontier=support::frontier(&input,&r,p,index)?;
                    assessed["frontier"]=frontier.receipt()?;
                    assessed["frontier"]["displacement_cost"]=json!(r.transfer.as_ref().map(|t|&t.opportunity_cost));
                    assessed["frontier"]["orders"]=program.receipt();
                    if let Some(terms)=&r.transfer {
                        // On this event the full permitted transfer discount is
                        // spent BEFORE the minimum completion mass is compared.
                        let discount=terms.discount()?;
                        assessed["frontier"]["required_public_floor_strictly_above"]=json!(frontier.boundary().map(|m|qs(&m.add(&discount))));
                        assessed["frontier"]["arrival_ns"]=json!(terms.arrival_ns);
                        assessed["frontier"]["write_ns"]=json!(terms.write_ns);
                    }
                    let t=e.panel.evidence(&r,program.action,e.run.ok_or("run stopped")?,e.pins)?;
                    assessed["transport"]=t.receipt.clone();
                    assessed["frontier"]["completion_mass_slack"]=json!(frontier.boundary().map(|m|qs(&t.mass.sub(&m))));
                    let identified=frontier.identify(t)?;
                    assessed["horizon"]=identified.receipt();
                    assessed["frontier"]["at_evidence"]=identified.economics.limits(&identified.bound)?;
                    if !identified.beats_hold(){return Err("no positive paired improvement".into());}
                    let rate=identified.bound.positive_lower.clone();
                    let epoch=e.epoch.ok_or("no armed verifier in this run")?;
                    if e.pinned_at.is_none_or(|s|s>=issue.manifest.cut) || e.pins.binary_search(&obs.plan_sha256).is_err(){return Err("model not registered before forecast".into());}
                    let (activation,orders)=activation(view,&input,epoch,&r,p,identified,index)?;
                    assessed["treatment_feedback"]=e.feedback.test(&activation,cut)?;
                    let mut d=scoped_decision(&input,false,Some(&domain.factors.first().ok_or("empty native problem")?.asset));
                    d.input_identity=json!({"economic_source":crate::persistence::input_identity_digest(&input.identity)?,"issue":issue.seq,"policy_model":super::policy_model_json(&p.policy),"physical_cut":cut,"scope":"native spendable horizon"});
                    d.selected=orders;
                    d.resource_used=program.resources.clone();
                    d.funding=input.pools.iter().filter(|pool|program.instructions.iter().any(|i|i.pool_id==pool.id)).map(|pool|(pool.id,sum_postings(&program.instructions.iter().filter(|i|i.pool_id==pool.id).map(|i|i.maximum_debit.clone()).collect::<Vec<_>>()))).collect();
                    d.partial_fill_floor=Some(sum_postings(&d.selected.iter().map(|o|o.worst_debit.clone()).collect::<Vec<_>>()).neg());
                    d.policy_evidence=p.policy.evidence.clone();
                    d.activation=Some(Arc::new(activation));d.intervention=Some(intervention.clone());
                    if !d.admission_reasons.is_empty(){return Err(d.admission_reasons.join("; "));}
                    d.admitted=true;
                    if winner.as_ref().is_none_or(|(best,_)|rate.compare(best)==Cmp::Greater){winner=Some((rate,d));}
                    Ok(())
                })();
                if let Err(why)=candidate{assessed["refused"]=json!(why);}
                alternatives.push(assessed);
            }
            row["alternatives"]=json!(alternatives);Ok(())
        })?;
        if let Err(why) = result {
            row["refused"] = json!(why);
        }
        report.push(row);
    }
    report.push(match &winner{Some((_,d))=>json!({"decision":"intervene","cut":cut,"selected":d.activation.as_ref().map(|a|&a.certificate)}),None=>json!({"decision":"hold","cut":cut})});
    Ok((winner.map(|(_, d)| d), report))
}
