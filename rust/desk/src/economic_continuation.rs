//! Source state and native control coordinates for the continuing decision.
//!
//! The reader owns claims, posting expressions, signed positions and reconciled payments.
//! This module binds the optimizer's coordinates to that one object. It does not discretize
//! payout values, infer a payment time from determination, or infer a transition law from a
//! list of observations. Continuous fill quantities and unsettled ownership remain explicit.

use super::{NativeOrder, NativePool, book_observation_json, mag_string, name, qs};
use exact::certificate::Verdict;
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset};
use exact::num::Q;
use reading::continuation::{Claim, Continuation, SourceFault};
use reading::corpus::Corpus;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::sync::Arc;
use view::liquidity::{LiquidityInventory, RouteBinding};
use view::{Key, View, scoped_key};

type ClaimKey = (String, Key);

fn source_fault(fault: &SourceFault) -> Value {
    match fault {
        SourceFault::Uncited { term } => json!({"kind":"uncited","term":term}),
        SourceFault::Missing { term, version } => json!({
            "kind":"missing","term":term,"source":name(version.source.id()),"digest":version.digest.bytes()
        }),
        SourceFault::Superseded { term, version } => json!({
            "kind":"superseded","term":term,"source":name(version.source.id()),"digest":version.digest.bytes()
        }),
        SourceFault::Passage { term, version } => json!({
            "kind":"passage","term":term,"source":name(version.source.id()),"digest":version.digest.bytes()
        }),
        SourceFault::Competing { term, source } => {
            json!({"kind":"competing","term":term,"source":name(source.id())})
        }
        SourceFault::Text {
            term,
            version,
            reason,
        } => json!({"kind":"text","term":term,"source":name(version.source.id()),
            "digest":version.digest.bytes(),"reason":reason}),
    }
}

/// Indices address the retained account and its original signed position. A position is not
/// replaced by its net value across other accounts, even when those quantities cancel.
pub(super) struct OwnedPosition {
    pub account: usize,
    pub position: usize,
    pub claim: ClaimKey,
    pub cash_pools: Vec<u64>,
    pub basis: Option<view::PositionBasis>,
}

/// Zero is licensed by a complete, tied-out native inventory at its recorded cut. Absence
/// from a single page or from the set of previously touched instruments is insufficient.
pub(super) struct AbsentPosition {
    pub account: usize,
    pub listing: Agreement,
    pub claim: ClaimKey,
    pub cash_pools: Vec<u64>,
    pub inventory_cut: u64,
    pub sources: Vec<exact::schema::SourceVersion>,
    pub basis: Option<view::PositionBasis>,
}

/// A control names its actual native route. Shared capacities are still in the one liquidity
/// inventory; this binding adds no second capacity and no independently fillable copy.
pub(super) struct NativeControl<'a> {
    pub route: &'a RouteBinding,
    pub claim: ClaimKey,
    pub cash_pools: &'a [u64],
}

#[derive(Default)]
pub(super) struct NativeControls {
    routes: Arc<Vec<RouteBinding>>,
    pools: BTreeMap<String, Vec<u64>>,
}

impl NativeControls {
    pub fn len(&self) -> usize {
        self.routes.len()
    }

    #[cfg(test)]
    pub fn is_empty(&self) -> bool {
        self.routes.is_empty()
    }

    fn bind<'a>(&'a self, route: &'a RouteBinding) -> NativeControl<'a> {
        NativeControl {
            route,
            claim: (route.key.origin.clone(), scoped_key(route.key.listing.id())),
            cash_pools: match self.pools.get(&route.key.origin) {
                Some(pools) => pools.as_slice(),
                // The complete retained pool index contains no account for this origin.
                None => &[],
            },
        }
    }

    pub fn values(&self) -> impl Iterator<Item = NativeControl<'_>> {
        self.routes.iter().map(|route| self.bind(route))
    }

    pub fn get(&self, id: &u64) -> Option<NativeControl<'_>> {
        let index = match usize::try_from(id.checked_sub(1)?) {
            Ok(index) => index,
            Err(_) => return None,
        };
        self.routes
            .get(index)
            .filter(|route| route.id == *id)
            .map(|route| self.bind(route))
    }
}

pub(super) struct PoolCoordinate {
    pub account: Option<usize>,
    pub asset: Asset,
    pub account_context: Option<Vec<exact::schema::Param>>,
    pub scoped_components: Option<Vec<view::BalanceComponentScope>>,
    pub components_required: bool,
    pub reserves: Vec<NativeReserve>,
}

pub(super) struct NativeReserve {
    pub client_order_id: String,
    pub amount: Q,
    pub claims: Vec<ClaimKey>,
    pub source_conflict: bool,
}

/// Constructed only from the canonical source fold. The public model-study input cannot mint
/// this ownership by attaching evidence JSON or cloning an independently supplied PolicyModel.
pub(super) struct NativeContinuation {
    pub cut: u64,
    pub term_query: super::NativeTermQuery,
    pub source: Continuation,
    /// Original prospective predictions are retained separately from certified law bounds.
    pub forecasts: Vec<view::ForecastRecord>,
    /// Immutable native capital inputs used by the source program. The public study/input
    /// fields can be edited by a caller, but cannot rewrite this original funding state.
    pub funding_pools: Vec<NativePool>,
    pub pools: BTreeMap<u64, PoolCoordinate>,
    pub positions: Vec<OwnedPosition>,
    pub absent_positions: Vec<AbsentPosition>,
    pub controls: NativeControls,
    pub operator: Option<super::operator::NativeOperator>,
    pub policy:
        std::sync::OnceLock<Result<std::sync::Arc<super::source_policy::NativePolicy>, String>>,
}

impl NativeContinuation {
    pub fn binds_pools(&self, pools: &[NativePool]) -> bool {
        pools.len() == self.funding_pools.len()
            && pools
                .iter()
                .zip(&self.funding_pools)
                .all(|(actual, original)| {
                    let identity = match (&actual.capital_identity, &original.capital_identity) {
                        (None, None) => true,
                        (Some(actual), Some(original)) => {
                            actual.clearing_account == original.clearing_account
                                && actual.capital_environment == original.capital_environment
                                && actual.attestation_cut == original.attestation_cut
                                && actual.source_stamp == original.source_stamp
                                && actual.sources == original.sources
                        }
                        (None, Some(_)) | (Some(_), None) => false,
                    };
                    identity
                        && actual.id == original.id
                        && actual.origin == original.origin
                        && actual.account == original.account
                        && actual.asset == original.asset
                        && actual.cash == original.cash
                        && actual.settlement_cash == original.settlement_cash
                        && actual.encumbrance == original.encumbrance
                        && actual.reference_cash == original.reference_cash
                        && actual.conservation_established == original.conservation_established
                        && actual.evidence == original.evidence
                })
    }

    pub fn at(
        view: &View,
        corpus: &Corpus,
        at: &UtcInstant,
        inventory: &LiquidityInventory,
        pools: &[NativePool],
    ) -> Self {
        let profile = super::EconomicProfile::new();
        profile.mark("continuation_reader_begin");
        let funding_pools = pools.to_vec();
        let source = Continuation::at(
            view,
            corpus,
            at,
            inventory
                .eligible_listings()
                .map(|(origin, listing)| (origin.to_owned(), listing.clone())),
        );
        profile.mark(&format!(
            "continuation_reader_claims_{}_accounts_{}",
            source.claims.len(),
            source.accounts.len()
        ));
        let mut positions = Vec::new();
        for (account, owner) in source.accounts.iter().enumerate() {
            for (position, held) in owner.positions.iter().enumerate() {
                positions.push(OwnedPosition {
                    account,
                    position,
                    claim: (held.origin.clone(), scoped_key(held.listing.id())),
                    cash_pools: pools
                        .iter()
                        .filter(|pool| {
                            pool.origin == held.origin
                                && pool.account == held.account
                                && held.asset.as_ref().is_none_or(|asset| *asset == pool.asset)
                        })
                        .map(|pool| pool.id)
                        .collect(),
                    basis: source
                        .laws
                        .iter()
                        .any(|law| {
                            law.declaration.origin == held.origin
                                && law.formula.posting_kind == "position_basis"
                        })
                        .then(|| {
                            view.position_basis(
                                &held.origin,
                                &held.account,
                                &held.listing,
                                "position_basis",
                            )
                        })
                        .flatten(),
                });
            }
        }
        let mut absent_positions = Vec::new();
        let executable_claims: BTreeMap<_, _> = inventory
            .route_bindings
            .iter()
            .map(|route| {
                (
                    (route.key.origin.clone(), scoped_key(route.key.listing.id())),
                    route.key.listing.clone(),
                )
            })
            .collect();
        for (account_index, account) in source.accounts.iter().enumerate() {
            if !matches!(
                view.check_account_positions(&account.origin, &account.account),
                Verdict::Established { .. }
            ) {
                continue;
            }
            let ledger = view
                .account_positions(&account.origin, &account.account)
                .expect("an established native inventory has its source ledger");
            let Some(inventory_cut) = ledger.inventory_cut else {
                continue;
            };
            let Some(inventory) = &ledger.inventory else {
                continue;
            };
            if ledger.covered_inventory_cut != Some(inventory_cut) {
                continue;
            }
            for (key, listing) in &executable_claims {
                if key.0 != account.origin
                    || inventory.contains_key(&key.1)
                    || positions
                        .iter()
                        .any(|position| position.account == account_index && position.claim == *key)
                {
                    continue;
                }
                absent_positions.push(AbsentPosition {
                    account: account_index,
                    listing: listing.clone(),
                    claim: key.clone(),
                    cash_pools: pools
                        .iter()
                        .filter(|pool| {
                            pool.origin == account.origin && pool.account == account.account
                        })
                        .map(|pool| pool.id)
                        .collect(),
                    inventory_cut,
                    sources: ledger.coverage_sources.clone(),
                    basis: source
                        .laws
                        .iter()
                        .any(|law| {
                            law.declaration.origin == account.origin
                                && law.formula.posting_kind == "position_basis"
                        })
                        .then(|| {
                            view.position_basis(
                                &account.origin,
                                &account.account,
                                listing,
                                "position_basis",
                            )
                        })
                        .flatten(),
                });
            }
        }
        let mut pools_by_origin = BTreeMap::<String, Vec<u64>>::new();
        for pool in pools {
            pools_by_origin
                .entry(pool.origin.clone())
                .or_default()
                .push(pool.id);
        }
        let controls = NativeControls {
            routes: inventory.route_bindings.clone(),
            pools: pools_by_origin,
        };
        profile.mark(&format!("continuation_controls_{}", controls.len()));
        let pools = pools
            .iter()
            .map(|pool| {
                let ledger = view.account(&pool.origin, &pool.account, &pool.asset);
                let account_context = ledger.and_then(|ledger| {
                    ledger.native_account_scopes.values().next().map(|first| {
                        first
                            .context
                            .iter()
                            .filter(|parameter| {
                                ledger.native_account_scopes.values().all(|scope| {
                                    scope.context.iter().any(|other| other == *parameter)
                                })
                            })
                            .cloned()
                            .collect()
                    })
                });
                let reserves = view
                    .open_reserves()
                    .iter()
                    .filter(|(_, reserve)| {
                        reserve.origin == pool.origin
                            && reserve.account == pool.account
                            && reserve.asset == pool.asset
                    })
                    .map(|(key, reserve)| {
                        let mut claims = BTreeMap::new();
                        if let Some(recorded) = view.liquidity_reservations().get(key) {
                            for route in &recorded.uses {
                                claims.insert(
                                    (
                                        route.native.origin.clone(),
                                        scoped_key(route.native.listing.id()),
                                    ),
                                    (),
                                );
                            }
                        }
                        if let Some(ledger) = ledger {
                            for order in ledger
                                .orders
                                .values()
                                .filter(|order| order.client_order_id == reserve.client_order_id)
                            {
                                claims.insert(
                                    (pool.origin.clone(), scoped_key(order.listing.id())),
                                    (),
                                );
                            }
                        }
                        NativeReserve {
                            client_order_id: reserve.client_order_id.clone(),
                            amount: reserve.worst_debit.clone(),
                            claims: claims.into_keys().collect(),
                            source_conflict: view.liquidity_reservation_conflicts().contains(key),
                        }
                    })
                    .collect();
                (
                    pool.id,
                    PoolCoordinate {
                        account: source.accounts.iter().position(|account| {
                            account.origin == pool.origin && account.account == pool.account
                        }),
                        asset: pool.asset.clone(),
                        account_context,
                        scoped_components: view.account_scoped_balance_components(
                            &pool.origin,
                            &pool.account,
                            &pool.asset,
                        ),
                        components_required: ledger
                            .is_some_and(|ledger| !ledger.balance_components.is_empty()),
                        reserves,
                    },
                )
            })
            .collect();
        Self {
            cut: view.cut_u64(),
            term_query: super::NativeTermQuery::Effective(at.clone()),
            source,
            forecasts: view.forecasts().to_vec(),
            funding_pools,
            pools,
            positions,
            absent_positions,
            controls,
            operator: None,
            policy: std::sync::OnceLock::new(),
        }
    }

    /// A clearing component is selected by its original native account and listing context.
    /// Equal amounts, desk aliases and a different exchange's liquidity cannot select it.
    pub fn funding_component(&self, pool: u64, claim: &ClaimKey) -> Result<Option<Key>, String> {
        let pool = self
            .pools
            .get(&pool)
            .ok_or("native funding pool is absent")?;
        let Some(components) = &pool.scoped_components else {
            return if pool.components_required {
                Err("original balance components lack their same-state clearing-scope correspondence".to_owned())
            } else {
                Ok(None)
            };
        };
        let parameters = self
            .source
            .claims
            .get(claim)
            .and_then(Claim::parameters)
            .ok_or("source listing parameters do not identify the funding clearing scope")?;
        let mut matched = None;
        for scoped in components {
            let mut mismatch = false;
            let mut missing = false;
            for parameter in &scoped.original.component.context {
                let values = parameters
                    .iter()
                    .chain(pool.account_context.iter().flatten())
                    .filter(|candidate| candidate.quantity == parameter.quantity)
                    .collect::<Vec<_>>();
                missing |= values.is_empty();
                mismatch |= values
                    .iter()
                    .any(|candidate| candidate.value != parameter.value);
            }
            if mismatch {
                continue;
            }
            if missing {
                return Err(
                    "native account/listing context leaves a clearing component unresolved"
                        .to_owned(),
                );
            }
            if matched.is_some() {
                return Err(
                    "more than one native cash component matches the same clearing scope"
                        .to_owned(),
                );
            }
            matched = Some(scoped_key(scoped.original.component.component.id()));
        }
        matched.map(Some).ok_or_else(|| {
            "the native listing has no source-attested cash component in its clearing scope"
                .to_owned()
        })
    }

    pub fn claim(&self, origin: &str, listing: &Agreement) -> Option<&Claim> {
        self.source
            .claims
            .get(&(origin.to_owned(), scoped_key(listing.id())))
    }

    pub fn fixed_cash(
        &self,
        origin: &str,
        listing: &Agreement,
        asset: &Asset,
    ) -> Option<(Q, Value)> {
        let claim = self.claim(origin, listing)?;
        let fixed = claim.fixed_cash(asset)?;
        let determination = claim.determination.as_ref()?;
        let basis = fixed.basis.map(|basis| match basis {
            exact::schema::FixBasis::Nominal => "nominal",
            exact::schema::FixBasis::Fallback => "fallback",
            exact::schema::FixBasis::Review => "review",
        });
        Some((
            fixed.amount_per_contract.clone(),
            json!({
                "support":"final native cash determination",
                "record":mag_string(&determination.record),
                "records":fixed.records.iter().map(mag_string).collect::<Vec<_>>(),
                "listing":name(listing.id()),"asset":name(asset.id()),
                "wire_value":qs(&determination.value),
                "unit_scale":qs(&determination.unit.scale().to_q()),
                "cash_per_contract":qs(&fixed.amount_per_contract),
                "basis":basis,"label":determination.label,
                "wall_ns":fixed.observed_at.wall_ns,
                "monotonic_ns":fixed.observed_at.monotonic_ns
            }),
        ))
    }

    /// Check source identity before the pure current-plan funding/capacity checks. A later
    /// cut is not made current by copying a previous solver's admission flag.
    pub fn binds_order(&self, cut: u64, order: &NativeOrder) -> Result<(), String> {
        if self.cut != cut {
            return Err("native continuation and order belong to different source cuts".to_owned());
        }
        let key = (order.origin.clone(), scoped_key(order.listing.id()));
        if !self.source.claims.contains_key(&key) {
            return Err("native order has no claim in its source continuation".to_owned());
        }
        let pool = self
            .pools
            .get(&order.pool_id)
            .ok_or("native order cash pool is absent from its source continuation")?;
        let account = pool
            .account
            .and_then(|index| self.source.accounts.get(index))
            .ok_or("native order cash pool has no canonical keeper account")?;
        if account.origin != order.origin || account.account != order.account {
            return Err("native order cash pool belongs to a different keeper account".to_owned());
        }
        for level in &order.levels {
            let Some(control) = self.controls.get(&level.route_id) else {
                return Err("native order route is absent from its source continuation".to_owned());
            };
            if control.claim != key
                || control.route.key.side != order.side
                || control.route.key.price != level.price
                || !control.cash_pools.contains(&order.pool_id)
                || control.route.authoritative.cut != order.provenance.cut
                || control.route.authoritative.stream_id != order.provenance.stream_id
                || control.route.authoritative.epoch != order.provenance.epoch
                || control.route.authoritative.sequence != order.provenance.sequence
            {
                return Err("native order differs from its source control coordinate".to_owned());
            }
        }
        Ok(())
    }

    pub fn identity(&self) -> Value {
        let claims = Value::Array((self.source.claims.values().map(|claim| json!({
                "origin":claim.origin,"listing":name(claim.listing.id()),
                "declaration_records":claim.declaration.as_ref().map(|listing|listing.records.iter().map(mag_string).collect::<Vec<_>>()),
                "posting_laws":claim.laws,
                "governing_sources":claim.governing.as_ref().map(|scope|scope.documents.iter().map(|doc|json!({
                    "source":name(doc.version().source.id()),"digest":doc.version().digest.bytes()
                })).collect::<Vec<_>>())
            }))).collect());
        let controls = Value::Array(
            (self.controls.values().map(|control| {
                json!({
                    "route_id":control.route.id,"origin":control.route.key.origin,
                    "listing":name(control.route.key.listing.id()),
                    "side":super::side_string(control.route.key.side),
                    "price":qs(&control.route.key.price),"cash_pools":control.cash_pools,
                    "observation":book_observation_json(&control.route.authoritative),
                    "records":control.route.records.iter().map(mag_string).collect::<Vec<_>>()
                })
            }))
            .collect(),
        );
        let mut identity = json!({
            "cut":self.cut,"term_query":self.term_query.identity(),
            "forecasts":self.forecasts.iter().map(super::law::forecast_identity).collect::<Vec<_>>(),
            "operator":self.operator.as_ref().map(super::operator::NativeOperator::identity),
            "pools":self.pools.iter().map(|(id,coordinate)|json!({
                "pool_id":id,"asset":name(coordinate.asset.id()),
                "scoped_components":coordinate.scoped_components.as_ref().map(|components|components.iter().map(|scope|json!({
                    "component":name(scope.original.component.component.id()),"subaccount":scope.original.component.subaccount.as_ref().map(|account|name(account.id())),
                    "exchange":name(scope.original.component.exchange.id()),"clearing_account":name(scope.clearing_account.id()),
                    "amount":qs(&scope.original.component.amount),"original_cut":scope.original.cut,
                    "attestation_cut":scope.attestation_cut,"occurrence":scope.original.component.occurrence_id,
                    "sources":scope.sources.iter().map(|source|json!({"source":name(source.source.id()),"digest":source.digest.bytes()})).collect::<Vec<_>>()
                })).collect::<Vec<_>>()),
                "account":coordinate.account.map(|index|{
                    let account=&self.source.accounts[index];
                    json!({"origin":account.origin,"account":account.account})
                })
            })).collect::<Vec<_>>(),
            "owned_positions":self.positions.iter().map(|coordinate|{
                let account=&self.source.accounts[coordinate.account];
                let position=&account.positions[coordinate.position];
                json!({"origin":account.origin,"account":account.account,
                    "listing":name(position.listing.id()),"quantity":qs(&position.qty),
                    "asset":position.asset.as_ref().map(|asset|name(asset.id())),
                    "attestation_cut":position.cut,"cash_pools":coordinate.cash_pools,
                    "claim_present":self.source.claims.contains_key(&coordinate.claim)})
            }).collect::<Vec<_>>(),
            "absent_positions":self.absent_positions.iter().map(|position|json!({
                "account":position.account,"listing":name(position.listing.id()),
                "inventory_cut":position.inventory_cut,"quantity":"0","cash_pools":position.cash_pools,
                "sources":position.sources.iter().map(|source|json!({
                    "source":name(source.source.id()),"digest":source.digest.bytes()
                })).collect::<Vec<_>>()
            })).collect::<Vec<_>>(),
            "settlement_applications":self.source.accounts.iter().map(|account|json!({
                "origin":account.origin,"account":account.account,
                "occurrences":account.settlements().iter().map(|application|json!({
                    "record_id":application.native.record_id,"listing":name(application.native.listing.id()),
                    "position_components":application.native.positions.iter().map(|position|json!({
                        "occurrence_id":position.inputs.occurrence_id,"posting_id":position.inputs.posting_id,
                        "inputs":position.inputs.inputs.iter().map(|(key,value)|json!([key,qs(value)])).collect::<Vec<_>>(),
                        "quantity":position.quantity.as_ref().map(qs),
                        "source_check":super::verdict_json(&position.check),
                    })).collect::<Vec<_>>(),
                    "cash_components":application.native.cash.iter().enumerate().map(|(index,cash)|json!({
                        "asset":name(cash.asset.id()),"occurrence_id":cash.inputs.occurrence_id,
                        "posting_id":cash.inputs.posting_id,"cash_receipt":application.cash_receipts()[index],
                        "inputs":cash.inputs.inputs.iter().map(|(key,value)|json!([key,qs(value)])).collect::<Vec<_>>(),
                        "source_check":super::verdict_json(&cash.check),
                        "term":application.cash_terms()[index].as_ref().map(|bound|json!({
                            "id":bound.term.id,"source":bound.source.digest.bytes(),
                            "expression":super::scalar_expression_json(&bound.term.expression),
                            "inputs":bound.occurrence.inputs.iter().map(qs).collect::<Vec<_>>(),
                        })),
                    })).collect::<Vec<_>>(),
                    "cash_applied":application.cash_applied(),
                })).collect::<Vec<_>>(),
            })).collect::<Vec<_>>(),
            "custody_transitions":self.source.accounts.iter().map(|account|json!({
                "origin":account.origin,"account":account.account,
                "occurrences":account.custody.iter().map(|custody|json!({
                    "asset":name(custody.asset.id()),"occurrence":custody.movement.occurrence_id,
                    "record_id":custody.movement.record_id,"posting_id":custody.movement.posting_id,
                    "wallet":name(custody.movement.wallet.id()),"from":name(custody.movement.from.id()),
                    "to":name(custody.movement.to.id()),"native_type":custody.movement.native_type,
                    "kind":match custody.movement.kind {
                        view::CustodyMovementKind::Transfer=>"transfer",
                        view::CustodyMovementKind::Conversion=>"conversion"
                    },
                    "assessed_quantity":qs(&custody.movement.assessed_quantity),
                    "effective_at":super::integer(custody.movement.effective_at.ticks_ns()),
                    "inputs":custody.inputs.as_ref().map(|inputs|json!({
                        "occurrence":inputs.occurrence_id,"record_id":inputs.record_id,
                        "posting_id":inputs.posting_id,"kind":inputs.kind,
                        "inputs":inputs.inputs.iter().map(|(name,value)|json!([name,qs(value)])).collect::<Vec<_>>()
                    })),
                    "receipt":custody.receipt.as_ref().map(|receipt|json!({
                        "occurrence":receipt.occurrence_id,"record_id":receipt.record_id,
                        "wallet":name(receipt.wallet.id()),"native_type":receipt.native_type,
                        "input_asset":name(receipt.input_asset.id()),"displayed_input":receipt.displayed_input,
                        "displayed_output":receipt.displayed_output,
                        "alternate_displayed_output":receipt.alternate_displayed_output,
                        "issued_at":super::integer(receipt.issued_at.ticks_ns())
                    })),
                    "sources":custody.sources.iter().map(|source|json!({
                        "source":name(source.source.id()),"digest":source.digest.bytes()
                    })).collect::<Vec<_>>(),"check":super::verdict_json(&custody.check)
                })).collect::<Vec<_>>()
            })).collect::<Vec<_>>(),
            "posting_laws":self.source.laws.iter().map(|law|json!({
                "origin":law.declaration.origin,"id":law.declaration.id,
                "posting_kind":law.formula.posting_kind,"inputs":law.formula.inputs,
                "expression":super::scalar_expression_json(&law.formula.expression),
                "source_binding":match &law.sources {
                    Ok(sources)=>json!({"versions":sources.iter().map(|source|json!({
                        "source":name(source.document.version().source.id()),
                        "digest":source.document.version().digest.bytes(),
                        "records":source.records.iter().map(mag_string).collect::<Vec<_>>()
                    })).collect::<Vec<_>>()}),
                    Err(fault)=>json!({"fault":source_fault(fault)}),
                }
            })).collect::<Vec<_>>()
        });
        let object = identity
            .as_object_mut()
            .expect("native identity is an object");
        object.insert("claims".to_owned(), claims);
        object.insert("native_controls".to_owned(), controls);
        identity
    }
}
