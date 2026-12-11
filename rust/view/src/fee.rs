//! Applicable fee declarations for recorded executions. Order-entry lot and tick rules do
//! not govern a keeper's historical fee occurrence; the native cash coordinate and the dated
//! fee, assessment, precision and payout sources do.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use exact::amount::Rounding;
use exact::certificate::Verdict;
use exact::conservation::conservation_admits;
use exact::fees::FeeSchedule;
use exact::instant::UtcInstant;
use exact::name::{Agreement, Quantity, Scoped};
use exact::num::{Cmp, PosQ, Q};
use exact::schema::{Param, ParamValue, SourceVersion};

use crate::source::FeePostingInputs;
use crate::terms::{
    FeeFormulaSpec, OrderFeeFoldSpec, RateSource, TermParameterQuery, TermRole, VenueTermRule,
    build_parameter_context, instantiate_fee_schedule, select_venue_term,
};
use crate::{AccountLedger, View, scoped_key};

#[derive(Clone, PartialEq, Eq)]
pub struct ResolvedFeeTerms {
    pub full_payout: Q,
    pub balance_grid: PosQ,
    pub fee: FeeSchedule,
    pub order_fold: OrderFeeFoldSpec,
    pub trade_rounding: Option<(Rounding, PosQ)>,
    pub term_ids_used: Vec<String>,
    pub parameter_sources: Vec<SourceVersion>,
}

/// The proposition established by a fee assessment. An order total leaves the allocation
/// among its native members unspecified; it is not an individual execution-fee certificate.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FeeAssessmentScope {
    Execution,
    OrderedExecutions,
    OrderTotal,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FeeAssessmentBasis {
    PublishedSchedule,
    IssuerStatement { occurrence_id: u64 },
}

pub struct RecordedFeeAssessment {
    pub basis: FeeAssessmentBasis,
    pub scope: FeeAssessmentScope,
    pub posting_ids: Vec<String>,
    pub verdict: Verdict<Q>,
}

pub(crate) struct ParameterContext {
    pub(crate) parameters: Vec<Param>,
    at_query: Vec<Quantity>,
    pub(crate) sources: Vec<SourceVersion>,
    conflicts: Vec<Quantity>,
}

impl ParameterContext {
    pub(crate) fn has_conflict(&self, code: &[u8]) -> bool {
        self.conflicts
            .iter()
            .any(|quantity| quantity.id().code() == code)
    }

    pub(crate) fn scalar(
        &self,
        code: &[u8],
        require_temporal_source: bool,
    ) -> Result<Option<Q>, &'static str> {
        if self.has_conflict(code) {
            return Err("conflicting native fee parameter");
        }
        let mut value = None;
        for parameter in &self.parameters {
            if parameter.quantity.id().code() != code {
                continue;
            }
            if require_temporal_source && !self.at_query.contains(&parameter.quantity) {
                return Err("missing effective-dated fee parameter");
            }
            let ParamValue::Scalar { value: candidate } = &parameter.value else {
                return Err("non-scalar native fee parameter");
            };
            if value.as_ref().is_some_and(|previous| previous != candidate) {
                return Err("conflicting native fee parameter");
            }
            value = Some(candidate.clone());
        }
        Ok(value)
    }
}

pub(crate) fn parameter_context_at(
    view: &View,
    agreement: &Agreement,
    at: &UtcInstant,
) -> ParameterContext {
    parameter_context_query(view, agreement, TermParameterQuery::Effective(at))
}

pub(crate) fn parameter_context_query(
    view: &View,
    agreement: &Agreement,
    query: TermParameterQuery<'_>,
) -> ParameterContext {
    let at = query.at();
    let mut out = ParameterContext {
        parameters: Vec::new(),
        at_query: Vec::new(),
        sources: Vec::new(),
        conflicts: Vec::new(),
    };
    let mut queue = VecDeque::from([(agreement.clone(), 0usize)]);
    let mut visited = BTreeSet::new();
    let mut selected: BTreeMap<crate::Key, (usize, Option<Param>, bool)> = BTreeMap::new();
    while let Some((current, depth)) = queue.pop_front() {
        if !visited.insert(scoped_key(current.id())) {
            continue;
        }
        let names = view.agreement_term_parameter_names(&current);
        let revision = view.agreement_terms_at(&current, at);
        let observed = match query {
            TermParameterQuery::Effective(_) => None,
            TermParameterQuery::Observed { at, cut } => {
                let same_time = view
                    .agreement_term_observations(&current)
                    .iter()
                    .filter(|record| record.cut == cut)
                    .all(|record| {
                        crate::terms::utc_from_wall_ns(record.stamp.wall_ns).ticks_ns()
                            == at.ticks_ns()
                    });
                if same_time {
                    view.agreement_terms_observed_at(&current, cut)
                } else {
                    None
                }
            }
        };
        let native = view.agreement_parameters(&current);
        // Source-owned names stay claimed when the requested temporal scope is unknown. A
        // nearer unknown value cannot inherit a parent's default or another-time snapshot.
        for name in &names {
            let mut parameter: Option<&Param> = None;
            let mut conflicting = false;
            for row in [revision.as_ref(), observed.as_ref()].into_iter().flatten() {
                for candidate in row.params {
                    if candidate.quantity != *name {
                        continue;
                    }
                    if parameter.is_some_and(|previous| previous != candidate) {
                        conflicting = true;
                    }
                    parameter = Some(candidate);
                }
            }
            if conflicting {
                if !out.conflicts.contains(name) {
                    out.conflicts.push(name.clone());
                }
                parameter = None;
            }
            if let Some(parameter) = parameter {
                if let ParamValue::Agreement { agreement } = &parameter.value {
                    queue.push_back((agreement.clone(), depth + 1));
                }
            }
            merge_parameter(
                &mut selected,
                &mut out.conflicts,
                depth,
                name,
                parameter.cloned(),
                true,
            );
        }
        for row in [revision, observed].into_iter().flatten() {
            for source in row.sources {
                if !out.sources.contains(&source) {
                    out.sources.push(source);
                }
            }
        }
        for parameter in native {
            if names.contains(&parameter.quantity) {
                continue;
            }
            if let ParamValue::Agreement { agreement } = &parameter.value {
                queue.push_back((agreement.clone(), depth + 1));
            }
            merge_parameter(
                &mut selected,
                &mut out.conflicts,
                depth,
                &parameter.quantity,
                Some(parameter.clone()),
                false,
            );
        }
    }
    for (_, parameter, at_query) in selected.into_values() {
        if let Some(parameter) = parameter {
            if at_query {
                out.at_query.push(parameter.quantity.clone());
            }
            out.parameters.push(parameter);
        }
    }
    out
}

pub(crate) fn merged_parameter_context(
    listing_code: &str,
    parameters: &[&ParameterContext],
    tags: &[(String, String)],
) -> Result<(BTreeMap<String, String>, Vec<SourceVersion>), &'static str> {
    let mut context = BTreeMap::new();
    context.insert("listing_code".to_owned(), listing_code.to_owned());
    let mut sources = Vec::new();
    for parameters in parameters {
        let native = build_parameter_context(listing_code, &parameters.parameters, &[]);
        for parameter in &parameters.parameters {
            let value = match &parameter.value {
                ParamValue::Quantity { quantity } => Some(quantity.id().code()),
                ParamValue::Agreement { agreement } => Some(agreement.id().code()),
                ParamValue::Scalar { .. }
                | ParamValue::Instant { .. }
                | ParamValue::Asset { .. }
                | ParamValue::Flag { .. }
                | ParamValue::Legs { .. }
                | ParamValue::Source { .. }
                | ParamValue::Inline { .. } => None,
            };
            if let Some(value) = value {
                let name = String::from_utf8_lossy(parameter.quantity.id().code());
                if native
                    .get(name.as_ref())
                    .is_some_and(|selected| selected.as_bytes() != value)
                {
                    return Err("conflicting_native_term_context");
                }
            }
        }
        for (name, value) in native {
            if parameters.has_conflict(name.as_bytes())
                || context
                    .get(&name)
                    .is_some_and(|previous| previous != &value)
            {
                return Err("conflicting_native_term_context");
            }
            context.insert(name, value);
        }
        for source in &parameters.sources {
            if !sources.contains(source) {
                sources.push(source.clone());
            }
        }
    }
    for (name, value) in tags {
        if parameters
            .iter()
            .any(|parameters| parameters.has_conflict(name.as_bytes()))
            || context.get(name).is_some_and(|native| native != value)
        {
            return Err("conflicting_native_term_context");
        }
        context.insert(name.clone(), value.clone());
    }
    Ok((context, sources))
}

fn merge_parameter(
    selected: &mut BTreeMap<crate::Key, (usize, Option<Param>, bool)>,
    conflicts: &mut Vec<Quantity>,
    depth: usize,
    name: &Quantity,
    parameter: Option<Param>,
    at_query: bool,
) {
    match selected.entry(scoped_key(name.id())) {
        std::collections::btree_map::Entry::Vacant(entry) => {
            entry.insert((depth, parameter, at_query));
        }
        std::collections::btree_map::Entry::Occupied(mut entry) => {
            let (previous_depth, previous, previous_at_query) = entry.get_mut();
            if *previous_depth == depth && *previous != parameter {
                *previous = None;
                *previous_at_query = false;
                if !conflicts.contains(name) {
                    conflicts.push(name.clone());
                }
            }
        }
    }
}

fn fill_term(input: &FeePostingInputs) -> exact::fees::FillTerm {
    exact::fees::FillTerm {
        qty: input.quantity.clone(),
        yes_price: input.yes_price.clone(),
        outlay_price: input.outlay_price.clone(),
    }
}

fn check_independent_fee(
    terms: &ResolvedFeeTerms,
    input: &FeePostingInputs,
    charged: &Q,
) -> Verdict<Q> {
    exact::fee_posting::check_order_fee_postings(
        &terms.fee,
        Rounding::Down,
        false,
        &[fill_term(input)],
        &terms.full_payout,
        std::slice::from_ref(charged),
    )
}

struct RecordedFee<'a> {
    input: &'a FeePostingInputs,
    terms: ResolvedFeeTerms,
    charged: Q,
}

fn accumulator_terms(
    records: &[RecordedFee<'_>],
    balance: &PosQ,
) -> Result<Vec<exact::fees::AccumulatorFillTerm>, &'static str> {
    let mut fills = Vec::new();
    for record in records {
        let (rate, trade_quantum) = match &record.terms.fee {
            FeeSchedule::QuadraticAccumulator {
                rate,
                trade_quantum,
                balance_precision,
            } => {
                if balance_precision != balance {
                    return Err(
                        "fee accumulator precision disagrees with the declared account precision",
                    );
                }
                (rate.clone(), trade_quantum.clone())
            }
            FeeSchedule::Zero => (
                Q::zero(),
                record
                    .terms
                    .trade_rounding
                    .as_ref()
                    .ok_or("missing declared accumulator trade-fee unit")?
                    .1
                    .clone(),
            ),
            FeeSchedule::PerContract { .. }
            | FeeSchedule::Notional { .. }
            | FeeSchedule::Quadratic { .. }
            | FeeSchedule::QuadraticCumulative { .. }
            | FeeSchedule::FlatTicket { .. }
            | FeeSchedule::MinTicketPerContract { .. }
            | FeeSchedule::MinTicketNotional { .. }
            | FeeSchedule::TieredNotional { .. }
            | FeeSchedule::CarryFinancing { .. } => {
                return Err("execution fee formula does not declare this accumulator law");
            }
        };
        fills.push(exact::fees::AccumulatorFillTerm {
            fill: fill_term(record.input),
            rate,
            trade_rounding: record
                .terms
                .trade_rounding
                .as_ref()
                .ok_or("missing fee accumulator trade rounding")?
                .0,
            trade_quantum,
        });
    }
    Ok(fills)
}

fn native_fee_quantities(
    ledger: &AccountLedger,
    inputs: &[&FeePostingInputs],
) -> Result<Vec<Q>, &'static str> {
    let first = inputs.first().ok_or("empty native fee assessment")?;
    let mut native_ids = BTreeSet::new();
    let mut quantities = Vec::new();
    for input in inputs {
        if input.order_id != first.order_id || !native_ids.insert(input.record_id.as_str()) {
            return Err("duplicate or foreign native fee assessment member");
        }
        quantities.push(input.quantity.clone());
    }
    if ledger
        .fills
        .iter()
        .any(|(id, fill)| fill.order_id == first.order_id && !native_ids.contains(id.as_str()))
    {
        return Err("native execution has no fee assessment member");
    }
    Ok(quantities)
}

fn compare_quantity(left: &Q, right: &Q) -> std::cmp::Ordering {
    match left.compare(right) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    }
}

/// A stateful fee needs an ordering supplied by native cumulative execution or by strictly
/// separated execution instants. Posting IDs and charged amounts never supply an ordering.
fn order_fee_sequence(records: &mut [RecordedFee<'_>]) -> Result<(), &'static str> {
    let cumulative = records
        .iter()
        .all(|record| record.input.cumulative_quantity.is_some());
    if !cumulative
        && records
            .iter()
            .any(|record| record.input.cumulative_quantity.is_some())
    {
        return Err("incomparable native execution sequence");
    }
    if cumulative {
        records.sort_by(|left, right| {
            match (
                &left.input.cumulative_quantity,
                &right.input.cumulative_quantity,
            ) {
                (Some(left), Some(right)) => compare_quantity(left, right),
                (Some(_), None) | (None, Some(_)) | (None, None) => std::cmp::Ordering::Equal,
            }
        });
    } else {
        records.sort_by(|left, right| {
            match left
                .input
                .executed_at
                .ticks_ns()
                .compare(right.input.executed_at.ticks_ns())
            {
                Cmp::Less => std::cmp::Ordering::Less,
                Cmp::Equal => std::cmp::Ordering::Equal,
                Cmp::Greater => std::cmp::Ordering::Greater,
            }
        });
    }
    for pair in records.windows(2) {
        let prior = pair[0].input;
        let next = pair[1].input;
        match (&prior.cumulative_quantity, &next.cumulative_quantity) {
            (Some(left), Some(right)) => {
                if !matches!(left.compare(right), Cmp::Less)
                    || next.executed_at.strictly_before(&prior.executed_at)
                {
                    return Err("ambiguous native execution sequence");
                }
            }
            (None, None) => {
                if !prior.executed_at.strictly_before(&next.executed_at) {
                    return Err("ambiguous native execution sequence");
                }
            }
            (Some(_), None) | (None, Some(_)) => {
                return Err("incomparable native execution sequence");
            }
        }
    }
    Ok(())
}

impl View {
    /// Applicable source scope on one original listing and, when supplied, its owning account.
    /// Native revisions and complete-history continuity are resolved once with their original
    /// source versions; request tags cannot overwrite a conflicting native observation.
    pub fn venue_term_context_at(
        &self,
        origin: &str,
        account: Option<&str>,
        listing: &Agreement,
        at: &UtcInstant,
        tags: &[(String, String)],
    ) -> Result<(BTreeMap<String, String>, Vec<SourceVersion>), &'static str> {
        self.venue_term_context_query(
            origin,
            account,
            listing,
            TermParameterQuery::Effective(at),
            tags,
        )
    }

    pub fn venue_term_context_query(
        &self,
        origin: &str,
        account: Option<&str>,
        listing: &Agreement,
        query: TermParameterQuery<'_>,
        tags: &[(String, String)],
    ) -> Result<(BTreeMap<String, String>, Vec<SourceVersion>), &'static str> {
        let code = std::str::from_utf8(listing.id().code()).map_err(|_| "non-text listing code")?;
        let parameters = parameter_context_query(self, listing, query);
        match account {
            Some(account) => {
                let agreement = Agreement::of(Scoped::of(
                    format!("{origin} account").as_bytes(),
                    account.as_bytes(),
                ));
                let account_parameters = parameter_context_query(self, &agreement, query);
                merged_parameter_context(code, &[&parameters, &account_parameters], tags)
            }
            None => merged_parameter_context(code, &[&parameters], tags),
        }
    }

    fn recorded_fee_prefix(
        &self,
        ledger: &AccountLedger,
        records: &[RecordedFee<'_>],
    ) -> Result<Verdict<Q>, &'static str> {
        let first = records.first().ok_or("empty native fee assessment")?;
        let inputs: Vec<_> = records.iter().map(|record| record.input).collect();
        let quantities = native_fee_quantities(ledger, &inputs)?;
        let statements = ledger
            .order_statements
            .get(&first.input.order_id)
            .ok_or("missing native order execution prefix")?;
        let latest = statements
            .iter()
            .max_by_key(|statement| statement.first_received_cut)
            .ok_or("missing native order execution prefix")?;
        if statements.iter().any(|statement| {
            statement.first_received_cut == latest.first_received_cut
                && (statement.executed_quantity != latest.executed_quantity
                    || statement.terminal != latest.terminal)
        }) {
            return Err("conflicting native order execution prefix");
        }
        if !self.has_retained_source(&latest.source) {
            return Err("missing retained native order execution prefix");
        }
        let executed = latest
            .executed_quantity
            .as_ref()
            .ok_or("missing native cumulative execution quantity")?;
        Ok(exact::conservation::check_execution_quantity(
            executed,
            &quantities,
        ))
    }

    fn recorded_fee_charge(
        &self,
        ledger: &AccountLedger,
        input: &FeePostingInputs,
    ) -> Result<Q, &'static str> {
        let fill = ledger
            .fills
            .get(&input.record_id)
            .ok_or("missing native fill")?;
        if fill.order_id != input.order_id
            || fill.listing != input.listing
            || fill.qty != input.quantity
            || fill.price != input.native_price
        {
            return Err("fee occurrence disagrees with native execution");
        }
        if !ledger
            .occurrence_sources
            .get(&input.occurrence_id)
            .is_some_and(|sources| {
                sources.iter().any(|source| {
                    source.record_id == input.record_id && self.has_retained_source(&source.source)
                })
            })
        {
            return Err("missing retained native fee occurrence");
        }
        let posting = ledger
            .postings
            .get(&input.posting_id)
            .ok_or("missing keeper fee posting")?;
        Ok(posting.amount.neg())
    }

    /// Resolve only the terms used by this recorded fee, at its native effective time. A
    /// known cash asset comes from the keeper ledger; missing parent context can never select
    /// a broad fee rule in place of an unresolved exception.
    pub fn resolve_fee_terms(
        &self,
        ledger: &AccountLedger,
        input: &FeePostingInputs,
    ) -> Result<ResolvedFeeTerms, &'static str> {
        let listing_code =
            std::str::from_utf8(input.listing.id().code()).map_err(|_| "non-text listing code")?;
        let parameters = parameter_context_at(self, &input.listing, &input.terms_at);
        let account_agreement = Agreement::of(Scoped::of(
            format!("{} account", ledger.origin).as_bytes(),
            ledger.account.as_bytes(),
        ));
        let account_parameters = parameter_context_at(self, &account_agreement, &input.terms_at);
        let (context, parameter_sources) = merged_parameter_context(
            listing_code,
            &[&parameters, &account_parameters],
            &input.context,
        )?;
        let origin = ledger.origin.as_str();
        let at = &input.terms_at;
        let (fold_record, fold) = select_venue_term(
            self.venue_terms().values(),
            origin,
            None,
            &context,
            at,
            |rule| {
                if let VenueTermRule::OrderFeeFold(value) = rule {
                    Some(value)
                } else {
                    None
                }
            },
        )?
        .ok_or("missing fee assessment law")?;
        let (precision_record, balance_grid) = select_venue_term(
            self.venue_terms().values(),
            origin,
            None,
            &context,
            at,
            |rule| {
                if let VenueTermRule::BalancePrecision { asset, quantum } = rule {
                    (asset.as_bytes() == ledger.asset.id().code()).then_some(quantum)
                } else {
                    None
                }
            },
        )?
        .ok_or("missing fee cash precision")?;
        let (formula_record, formula) = select_venue_term(
            self.venue_terms().values(),
            origin,
            Some(input.role),
            &context,
            at,
            |rule| {
                if let VenueTermRule::FeeFormula(value) = rule {
                    Some(value)
                } else {
                    None
                }
            },
        )?
        .ok_or("missing applicable fee schedule")?;
        let rebate = if input.role == TermRole::Taker {
            select_venue_term(
                self.venue_terms().values(),
                origin,
                Some(input.role),
                &context,
                at,
                |rule| {
                    if let VenueTermRule::Rebate(value) = rule {
                        Some(value)
                    } else {
                        None
                    }
                },
            )?
        } else {
            None
        };
        let mut term_ids_used = vec![
            fold_record.id.clone(),
            precision_record.id.clone(),
            formula_record.id.clone(),
        ];
        if let Some((record, _)) = rebate {
            term_ids_used.push(record.id.clone());
        }
        let mut native_payout = None;
        for name in [
            b"full_payout".as_slice(),
            b"notional value",
            b"payout_scale",
        ] {
            if let Some(value) = parameters.scalar(name, false)? {
                if native_payout
                    .as_ref()
                    .is_some_and(|previous| previous != &value)
                {
                    return Err("conflicting native fee payout");
                }
                native_payout = Some(value);
            }
        }
        let full_payout = match native_payout {
            Some(value) if value.is_positive() => value,
            Some(_) => return Err("invalid_listing_full_payout"),
            None => {
                let (record, specification) = select_venue_term(
                    self.venue_terms().values(),
                    origin,
                    None,
                    &context,
                    at,
                    |rule| {
                        if let VenueTermRule::ContractSpec(value) = rule {
                            Some(value)
                        } else {
                            None
                        }
                    },
                )?
                .ok_or("missing fee payout law")?;
                term_ids_used.push(record.id.clone());
                match &specification.full_payout {
                    Some(value) if value.is_positive() => value.clone(),
                    Some(_) => return Err("invalid_venue_full_payout"),
                    None => return Err("missing native fee payout"),
                }
            }
        };
        let resolve_rate = |source: &RateSource| -> Result<Q, &'static str> {
            match source {
                RateSource::Const(value) => Ok(value.clone()),
                RateSource::ListingParam(name) => parameters
                    .scalar(name.as_bytes(), true)?
                    .ok_or("missing effective-dated fee parameter"),
                RateSource::ListingParamScaled { param, factor } => {
                    let native = parameters
                        .scalar(param.as_bytes(), true)?
                        .ok_or("missing effective-dated fee parameter")?;
                    Ok(native.mul(factor))
                }
                RateSource::AccountParam(name) => account_parameters
                    .scalar(name.as_bytes(), true)?
                    .ok_or("missing effective-dated account fee tier"),
            }
        };
        let instantiated = instantiate_fee_schedule(
            formula,
            fold,
            balance_grid,
            rebate.map(|(_, value)| value),
            &resolve_rate,
        )?;
        let mut trade_rounding = instantiated.trade_rounding;
        if matches!(fold, OrderFeeFoldSpec::FeeAccumulator)
            && matches!(instantiated.schedule, FeeSchedule::Zero)
            && trade_rounding.is_none()
        {
            // A zero maker trade still participates in the source's common balance carry.
            // Read the declared trade-fee unit; neither the charged fee nor the account
            // precision supplies that independently published coordinate.
            let (record, taker_formula) = select_venue_term(
                self.venue_terms().values(),
                origin,
                Some(TermRole::Taker),
                &context,
                at,
                |rule| {
                    if let VenueTermRule::FeeFormula(value) = rule {
                        Some(value)
                    } else {
                        None
                    }
                },
            )?
            .ok_or("missing declared accumulator trade-fee unit")?;
            let FeeFormulaSpec::Quadratic {
                trade_rounding: Some(rounding),
                ..
            } = taker_formula
            else {
                return Err("missing declared accumulator trade-fee unit");
            };
            trade_rounding = Some(rounding.clone());
            term_ids_used.push(record.id.clone());
        }
        for term_id in &term_ids_used {
            let declaration = self
                .venue_terms()
                .get(&(ledger.origin.clone(), term_id.clone()))
                .ok_or("missing fee declaration")?;
            if self.retained_governing_source(declaration).is_none() {
                return Err("missing retained governing fee source");
            }
        }
        Ok(ResolvedFeeTerms {
            full_payout,
            balance_grid: balance_grid.clone(),
            fee: instantiated.schedule,
            order_fold: fold.clone(),
            trade_rounding,
            term_ids_used,
            parameter_sources,
        })
    }

    fn recorded_order_fees<'a>(
        &self,
        ledger: &'a AccountLedger,
        input: &FeePostingInputs,
        terms: &ResolvedFeeTerms,
        replacement: (&str, &Q),
    ) -> Result<Vec<RecordedFee<'a>>, &'static str> {
        let mut records = Vec::new();
        for (id, posting) in ledger
            .fee_posting_inputs
            .iter()
            .filter(|(_, posting)| posting.order_id == input.order_id)
        {
            if posting.posting_id != *id
                || posting.listing != input.listing
                || posting.is_buy != input.is_buy
            {
                return Err("conflicting native order fee context");
            }
            let applicable = self.resolve_fee_terms(ledger, posting)?;
            if applicable.order_fold != terms.order_fold
                || applicable.balance_grid != terms.balance_grid
                || applicable.full_payout != terms.full_payout
            {
                return Err("native order crosses distinct fee assessment laws");
            }
            let recorded = self.recorded_fee_charge(ledger, posting)?;
            records.push(RecordedFee {
                input: posting,
                terms: applicable,
                charged: if id == replacement.0 {
                    replacement.1.neg()
                } else {
                    recorded
                },
            });
        }
        Ok(records)
    }

    /// Bind the applicable fee assessment to native executions and original source bytes.
    /// Stateful execution fees require native sequence evidence. A flat ticket retains its
    /// declared order scope; it does not claim a particular allocation among executions.
    pub fn check_recorded_fee(
        &self,
        ledger: &AccountLedger,
        id: &str,
    ) -> Result<Verdict<Q>, &'static str> {
        let posting = ledger
            .postings
            .get(id)
            .ok_or("missing keeper fee posting")?;
        Ok(self
            .assess_recorded_fee(ledger, id, &posting.amount, false)?
            .verdict)
    }

    /// Check a cash member in its source assessment, preserving the assessment's scope. A
    /// time-tied group is usable only when its complete native order prefix is established
    /// and the exact accumulator theorem proves its total for every execution permutation.
    /// `amount` replaces only this member, so a cash mutation cannot recheck the old receipt.
    pub fn check_recorded_fee_assessment(
        &self,
        ledger: &AccountLedger,
        id: &str,
        amount: &Q,
    ) -> Result<RecordedFeeAssessment, &'static str> {
        if let Some(assessments) = ledger.execution_fee_assessments.get(id) {
            let (assessment, _) = assessments
                .first()
                .ok_or("empty native execution fee assessment history")?;
            if assessments
                .iter()
                .any(|(candidate, cut)| candidate != assessment || *cut > ledger.evidence_cut)
            {
                return Err("conflicting native execution fee assessment");
            }
            return self.assess_issuer_execution_fee(ledger, id, amount, assessment);
        }
        let input = ledger
            .fee_posting_inputs
            .get(id)
            .ok_or("missing native execution fee inputs")?;
        if let Some(statements) = ledger.order_fee_statements.get(&input.order_id) {
            let latest = statements
                .iter()
                .max_by_key(|(_, cut)| *cut)
                .ok_or("empty native order fee statement history")?;
            if statements
                .iter()
                .any(|candidate| candidate.1 == latest.1 && candidate.0 != latest.0)
            {
                return Err("conflicting native order fee statement");
            }
            if latest.0.terminal {
                return self.assess_issuer_order_fees(ledger, id, amount, &latest.0);
            }
        }
        self.assess_recorded_fee(ledger, id, amount, true)
    }

    fn assess_issuer_execution_fee(
        &self,
        ledger: &AccountLedger,
        id: &str,
        amount: &Q,
        assessment: &crate::source::ExecutionFeeAssessment,
    ) -> Result<RecordedFeeAssessment, &'static str> {
        let posting = ledger
            .postings
            .get(id)
            .ok_or("missing keeper fee posting")?;
        let fill = ledger
            .fills
            .get(&assessment.record_id)
            .ok_or("missing native fill")?;
        if assessment.posting_id != id
            || assessment.record_id.is_empty()
            || assessment.order_id.is_empty()
            || fill.trade_id != assessment.record_id
            || fill.order_id != assessment.order_id
            || fill.listing != assessment.listing
            || fill.fee != assessment.assessed_fee
            || posting.posting_id != id
            || posting.effective_at.as_ref() != Some(&assessment.executed_at)
        {
            return Err("invalid native execution fee assessment identity");
        }
        if ledger
            .execution_fee_assessments
            .iter()
            .any(|(other_id, history)| {
                other_id != id
                    && history.iter().any(|(other, _)| {
                        other.occurrence_id == assessment.occurrence_id
                            || other.record_id == assessment.record_id
                    })
            })
            || ledger.fee_posting_inputs.iter().any(|(other_id, other)| {
                other_id != id
                    && (other.occurrence_id == assessment.occurrence_id
                        || other.record_id == assessment.record_id)
            })
        {
            return Err("duplicate native execution fee assessment member");
        }
        if let Some(input) = ledger.fee_posting_inputs.get(id) {
            if input.posting_id != id
                || input.occurrence_id != assessment.occurrence_id
                || input.record_id != assessment.record_id
                || input.order_id != assessment.order_id
                || input.listing != assessment.listing
                || input.executed_at != assessment.executed_at
            {
                return Err("execution fee assessment disagrees with native fee inputs");
            }
            self.recorded_fee_charge(ledger, input)?;
        }
        if !ledger
            .occurrence_sources
            .get(&assessment.occurrence_id)
            .is_some_and(|sources| {
                sources.iter().any(|source| {
                    source.record_id == assessment.record_id
                        && source.source.source.id().registry() == b"venue-frame"
                        && self.has_retained_source(&source.source)
                })
            })
        {
            return Err("missing retained native execution fee assessment");
        }
        let source_inputs = crate::source::PostingInputs {
            occurrence_id: assessment.occurrence_id,
            record_id: assessment.record_id.clone(),
            posting_id: assessment.posting_id.clone(),
            kind: "execution_fee_assessment".to_owned(),
            listing: assessment.listing.clone(),
            inputs: vec![("assessed_fee".to_owned(), assessment.assessed_fee.clone())],
            effective_at: Some(assessment.executed_at.clone()),
            order_id: Some(assessment.order_id.clone()),
        };
        let (occurrence, term, _) = self
            .bind_posting_inputs(&ledger.origin, &source_inputs)
            .ok_or("missing retained issuer execution fee authority")?;
        Ok(RecordedFeeAssessment {
            basis: FeeAssessmentBasis::IssuerStatement {
                occurrence_id: assessment.occurrence_id,
            },
            scope: FeeAssessmentScope::Execution,
            posting_ids: vec![id.to_owned()],
            verdict: exact::conservation::check_posting_term(
                &exact::conservation::TermPosting {
                    occurrence_id: occurrence.id,
                    term_id: term.id,
                    amount: amount.clone(),
                },
                &occurrence,
                &term,
            ),
        })
    }

    fn assess_issuer_order_fees(
        &self,
        ledger: &AccountLedger,
        id: &str,
        amount: &Q,
        statement: &crate::source::OrderFeeStatement,
    ) -> Result<RecordedFeeAssessment, &'static str> {
        let input = ledger
            .fee_posting_inputs
            .get(id)
            .ok_or("missing native execution fee inputs")?;
        if input.posting_id != id
            || !statement.terminal
            || statement.order_id != input.order_id
            || statement.record_id != statement.order_id
            || statement.fees.is_empty()
        {
            return Err("invalid native order fee statement identity");
        }
        if !ledger
            .occurrence_sources
            .get(&statement.occurrence_id)
            .is_some_and(|sources| {
                sources.iter().any(|source| {
                    source.record_id == statement.record_id
                        && source.source.source.id().registry() == b"venue-frame"
                        && self.has_retained_source(&source.source)
                })
            })
        {
            return Err("missing retained native order fee statement");
        }
        let mut inputs = Vec::new();
        let mut charges = Vec::new();
        let mut posting_ids = Vec::new();
        for (posting_id, member) in ledger
            .fee_posting_inputs
            .iter()
            .filter(|(_, member)| member.order_id == statement.order_id)
        {
            if member.posting_id != *posting_id
                || member.listing != input.listing
                || member.is_buy != input.is_buy
            {
                return Err("conflicting native order fee context");
            }
            if statement.updated_at.strictly_before(&member.executed_at) {
                return Err("native order fee statement predates an execution");
            }
            let native = self.recorded_fee_charge(ledger, member)?;
            inputs.push(member);
            charges.push((
                member.role,
                if posting_id == id {
                    amount.neg()
                } else {
                    native
                },
            ));
            posting_ids.push(posting_id.clone());
        }
        let quantities = native_fee_quantities(ledger, &inputs)?;
        let basis = FeeAssessmentBasis::IssuerStatement {
            occurrence_id: statement.occurrence_id,
        };
        let scope = FeeAssessmentScope::OrderTotal;
        let prefix = exact::conservation::check_execution_quantity(
            &statement.executed_quantity,
            &quantities,
        );
        if !conservation_admits(&prefix) {
            return Ok(RecordedFeeAssessment {
                basis,
                scope,
                posting_ids,
                verdict: prefix,
            });
        }
        let mut roles = Vec::new();
        for (role, assessed) in &statement.fees {
            if roles.contains(role) {
                return Err("duplicate native fee statement role");
            }
            roles.push(*role);
            let paid: Vec<_> = charges
                .iter()
                .filter(|(member_role, _)| member_role == role)
                .map(|(_, charge)| charge.neg())
                .collect();
            let paid = exact::conservation::sum_postings(&paid);
            let source_inputs = crate::source::PostingInputs {
                occurrence_id: statement.occurrence_id,
                record_id: statement.record_id.clone(),
                posting_id: statement.order_id.clone(),
                kind: "order_fee_assessment".to_owned(),
                listing: input.listing.clone(),
                inputs: vec![("assessed_fee".to_owned(), assessed.clone())],
                effective_at: Some(statement.updated_at.clone()),
                order_id: Some(statement.order_id.clone()),
            };
            let (occurrence, term, _) = self
                .bind_posting_inputs(&ledger.origin, &source_inputs)
                .ok_or("missing retained issuer order fee authority")?;
            let verdict = exact::conservation::check_posting_term(
                &exact::conservation::TermPosting {
                    occurrence_id: occurrence.id,
                    term_id: term.id,
                    amount: paid,
                },
                &occurrence,
                &term,
            );
            if !conservation_admits(&verdict) {
                return Ok(RecordedFeeAssessment {
                    basis,
                    scope,
                    posting_ids,
                    verdict,
                });
            }
        }
        if charges.iter().any(|(role, _)| !roles.contains(role)) {
            return Err("native fee member has no issuer assessment role");
        }
        let assessed: Vec<_> = statement.fees.iter().map(|(_, fee)| fee.clone()).collect();
        Ok(RecordedFeeAssessment {
            basis,
            scope,
            posting_ids,
            verdict: Verdict::Established {
                checked: exact::conservation::sum_postings(&assessed),
            },
        })
    }

    fn assess_recorded_fee(
        &self,
        ledger: &AccountLedger,
        id: &str,
        amount: &Q,
        allow_order_total: bool,
    ) -> Result<RecordedFeeAssessment, &'static str> {
        let input = ledger
            .fee_posting_inputs
            .get(id)
            .ok_or("missing native execution fee inputs")?;
        if input.posting_id != id {
            return Err("conflicting native fee posting identity");
        }
        let terms = self.resolve_fee_terms(ledger, input)?;
        self.recorded_fee_charge(ledger, input)?;
        let accumulator = matches!(terms.order_fold, OrderFeeFoldSpec::FeeAccumulator);
        let cumulative = matches!(terms.fee, FeeSchedule::QuadraticCumulative { .. });
        let flat_ticket = matches!(terms.fee, FeeSchedule::FlatTicket { .. });
        if !accumulator && !cumulative && !flat_ticket {
            return Ok(RecordedFeeAssessment {
                basis: FeeAssessmentBasis::PublishedSchedule,
                scope: FeeAssessmentScope::Execution,
                posting_ids: vec![id.to_owned()],
                verdict: check_independent_fee(&terms, input, &amount.neg()),
            });
        }

        let mut records = self.recorded_order_fees(ledger, input, &terms, (id, amount))?;
        let mut scope = if flat_ticket {
            FeeAssessmentScope::OrderTotal
        } else {
            FeeAssessmentScope::OrderedExecutions
        };
        let posting_ids: Vec<_> = records
            .iter()
            .map(|record| record.input.posting_id.clone())
            .collect();
        let native_cumulative = records
            .iter()
            .all(|record| record.input.cumulative_quantity.is_some());
        if native_cumulative {
            order_fee_sequence(&mut records)?;
            let mut quantities = Vec::new();
            for record in &records {
                quantities.push(record.input.quantity.clone());
                let cumulative_quantity = record
                    .input
                    .cumulative_quantity
                    .as_ref()
                    .ok_or("incomparable native execution sequence")?;
                let verdict =
                    exact::conservation::check_execution_quantity(cumulative_quantity, &quantities);
                if !conservation_admits(&verdict) {
                    return Ok(RecordedFeeAssessment {
                        basis: FeeAssessmentBasis::PublishedSchedule,
                        scope,
                        posting_ids,
                        verdict,
                    });
                }
            }
        } else if records
            .iter()
            .all(|record| record.input.cumulative_quantity.is_none())
        {
            let verdict = self.recorded_fee_prefix(ledger, &records)?;
            if !conservation_admits(&verdict) {
                return Ok(RecordedFeeAssessment {
                    basis: FeeAssessmentBasis::PublishedSchedule,
                    scope,
                    posting_ids,
                    verdict,
                });
            }
            if accumulator || cumulative {
                if let Err(reason) = order_fee_sequence(&mut records) {
                    if accumulator && allow_order_total {
                        scope = FeeAssessmentScope::OrderTotal;
                    } else {
                        return Err(reason);
                    }
                }
            }
        } else {
            return Err("incomparable native execution sequence");
        }
        if accumulator {
            let fills = accumulator_terms(&records, &terms.balance_grid)?;
            let charged: Vec<_> = records
                .iter()
                .map(|record| record.charged.clone())
                .collect();
            let verdict = if scope == FeeAssessmentScope::OrderTotal {
                if matches!(
                    exact::fee_group::accumulator_group_total(
                        &fills,
                        &terms.balance_grid,
                        &terms.full_payout
                    ),
                    exact::opt::Opt::None
                ) {
                    return Err("fee accumulator requires native execution order");
                }
                exact::fee_group::check_accumulator_group_fee_postings(
                    &fills,
                    &terms.balance_grid,
                    &terms.full_payout,
                    &charged,
                )
            } else {
                exact::fee_posting::check_accumulator_fee_postings(
                    &fills,
                    &terms.balance_grid,
                    &terms.full_payout,
                    &charged,
                )
            };
            return Ok(RecordedFeeAssessment {
                basis: FeeAssessmentBasis::PublishedSchedule,
                scope,
                posting_ids,
                verdict,
            });
        }
        let mut fills = Vec::new();
        let mut charged = Vec::new();
        for record in records {
            if record.terms.fee == terms.fee {
                fills.push(fill_term(record.input));
                charged.push(record.charged);
            } else if matches!(record.terms.fee, FeeSchedule::Zero) {
                let verdict = check_independent_fee(&record.terms, record.input, &record.charged);
                if !conservation_admits(&verdict) {
                    return Ok(RecordedFeeAssessment {
                        basis: FeeAssessmentBasis::PublishedSchedule,
                        scope,
                        posting_ids,
                        verdict,
                    });
                }
            } else {
                return Err("native order requires distinct fee programs in one assessment");
            }
        }
        let per_price_level = matches!(
            terms.order_fold,
            OrderFeeFoldSpec::CumulativeCap {
                empirical_buy_per_price_level: true,
                ..
            }
        ) && input.is_buy;
        let verdict = exact::fee_posting::check_order_fee_postings(
            &terms.fee,
            Rounding::Down,
            per_price_level,
            &fills,
            &terms.full_payout,
            &charged,
        );
        Ok(RecordedFeeAssessment {
            basis: FeeAssessmentBasis::PublishedSchedule,
            scope,
            posting_ids,
            verdict,
        })
    }
}
