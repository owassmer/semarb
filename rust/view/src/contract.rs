//! Native contract coordinates do not depend on whether a new order's fee can be resolved.
//! Holdings, settlement claims and order entry use this same source selection.

use exact::name::{Agreement, Asset, Scoped};
use exact::num::Q;
use exact::schema::{ParamValue, SourceVersion};

use crate::View;
use crate::fee::{ParameterContext, merged_parameter_context, parameter_context_query};
use crate::terms::{ContractSpecRule, TermParameterQuery, VenueTermRule, select_venue_term};

#[derive(Clone, PartialEq, Eq)]
pub struct ResolvedContractTerms {
    pub specification: ContractSpecRule,
    pub quote_asset: Asset,
    pub full_payout: Q,
    pub contract_size: Q,
    pub term_id: String,
    pub parameter_sources: Vec<SourceVersion>,
}

pub(crate) fn denomination(parameters: &ParameterContext) -> Result<Asset, &'static str> {
    if parameters.has_conflict(b"quote_currency") {
        return Err("ambiguous_native_denomination");
    }
    let mut quote_asset = None;
    for parameter in &parameters.parameters {
        if parameter.quantity.id().code() != b"quote_currency" {
            continue;
        }
        let ParamValue::Asset { asset } = &parameter.value else {
            return Err("invalid_native_denomination");
        };
        if quote_asset.is_some_and(|previous| previous != asset) {
            return Err("ambiguous_native_denomination");
        }
        quote_asset = Some(asset);
    }
    quote_asset.cloned().ok_or("missing_native_denomination")
}

pub(crate) fn contract_coordinates(
    parameters: &ParameterContext,
    specification: &ContractSpecRule,
) -> Result<(Q, Q), &'static str> {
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
                return Err("conflicting_native_full_payout");
            }
            native_payout = Some(value);
        }
    }
    let full_payout = match native_payout {
        Some(value) if value.is_positive() => value,
        Some(_) => return Err("invalid_listing_full_payout"),
        None => match &specification.full_payout {
            Some(value) if value.is_positive() => value.clone(),
            Some(_) => return Err("invalid_venue_full_payout"),
            None => return Err("missing_listing_terms"),
        },
    };
    let contract_size = match parameters.scalar(b"contract_size", false)? {
        Some(value) if value.is_positive() => value,
        Some(_) => return Err("invalid_listing_contract_size"),
        None if specification.is_binary => Q::one(),
        None => match &specification.contract_size {
            Some(value) if value.is_positive() => value.clone(),
            Some(_) => return Err("invalid_venue_contract_size"),
            None => return Err("missing_listing_terms"),
        },
    };
    Ok((full_payout, contract_size))
}

impl View {
    /// Resolve a contract's native coordinates at the original effective or observed point.
    /// The source and account context are the same as order-entry term selection; no fee,
    /// order size or book is needed to retain an already-owned claim.
    pub fn resolve_contract_terms_query(
        &self,
        origin: &str,
        account: Option<&str>,
        listing: &Agreement,
        tags: &[(String, String)],
        query: TermParameterQuery<'_>,
    ) -> Result<ResolvedContractTerms, &'static str> {
        let code = std::str::from_utf8(listing.id().code()).map_err(|_| "non-text listing code")?;
        let parameters = parameter_context_query(self, listing, query);
        let account_parameters = account.map(|account| {
            parameter_context_query(
                self,
                &Agreement::of(Scoped::of(
                    format!("{origin} account").as_bytes(),
                    account.as_bytes(),
                )),
                query,
            )
        });
        let parameter_sets = match &account_parameters {
            Some(account) => vec![&parameters, account],
            None => vec![&parameters],
        };
        let (context, parameter_sources) = merged_parameter_context(code, &parameter_sets, tags)?;
        let (record, specification) = select_venue_term(
            self.venue_terms().values(),
            origin,
            None,
            &context,
            query.at(),
            |rule| {
                if let VenueTermRule::ContractSpec(value) = rule {
                    Some(value)
                } else {
                    None
                }
            },
        )?
        .ok_or("missing_venue_terms")?;
        let (full_payout, contract_size) = contract_coordinates(&parameters, specification)?;
        Ok(ResolvedContractTerms {
            specification: specification.clone(),
            quote_asset: denomination(&parameters)?,
            full_payout,
            contract_size,
            term_id: record.id.clone(),
            parameter_sources,
        })
    }
}
