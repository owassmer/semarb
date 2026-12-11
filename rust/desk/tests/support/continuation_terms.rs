//! Native cash/position coordinates exercise the same source selector and named-input
//! expression compiler used by the continuing map operator. No account balance or order is
//! inserted by this control. A zero position is not substituted for an original instrument
//! termination trigger.

use std::collections::{BTreeMap, BTreeSet};

use exact::amount::Inputs;
use exact::certificate::Verdict;
use exact::instant::UtcInstant;
use exact::name::Agreement;
use exact::num::Q;
use exact::policy_operator::constant_expression;
use exact::schema::Side;
use reading::continuation::{Continuation, PostingLawQuery};
use reading::corpus::Corpus;
use view::{View, scoped_key};

use super::{drop_term, mutate_term, native_postings::NativeFacts};

#[derive(Clone)]
struct Case {
    origin: String,
    account: String,
    listing: Agreement,
    at: UtcInstant,
    context: Vec<(String, String)>,
    kind: &'static str,
    inputs: BTreeMap<&'static str, Q>,
    amount: Q,
}

struct ClosedInputs;
impl Inputs<usize> for ClosedInputs {
    fn value(&self, _: &usize) -> Q {
        panic!("the source compiler left an original input unbound")
    }
}

fn evaluate(view: &View, source: &Continuation, case: &Case) -> Result<(String, Q), String> {
    let selected = source.resolve_posting_law(
        view,
        &PostingLawQuery {
            origin: &case.origin,
            account: Some(&case.account),
            listing: &case.listing,
            kind: case.kind,
            tags: &case.context,
            parameters: view::terms::TermParameterQuery::Effective(&case.at),
        },
    )?;
    let inputs = case
        .inputs
        .iter()
        .map(|(name, value)| (*name, constant_expression(value)))
        .collect();
    let expression = selected.law.bound_expression(selected.index, &inputs)?;
    Ok((
        selected.law.declaration.id.clone(),
        expression.eval(&ClosedInputs),
    ))
}

fn source(view: &View) -> Continuation {
    Continuation::at(
        view,
        &Corpus::from_view(view),
        &view.current_utc().expect("original source clock"),
        std::iter::empty(),
    )
}

fn parameter(input: &view::PostingInputs, name: &str) -> Option<Q> {
    input
        .inputs
        .iter()
        .find(|(field, _)| field == name)
        .map(|(_, value)| value.clone())
}

fn full_payout(
    view: &View,
    origin: &str,
    account: &str,
    listing: &Agreement,
    at: &UtcInstant,
    tags: &[(String, String)],
) -> Q {
    view.resolve_contract_terms_query(
        origin,
        Some(account),
        listing,
        tags,
        view::terms::TermParameterQuery::Effective(at),
    )
    .expect("original contract coordinates at their native time")
    .full_payout
}

fn examples(view: &View) -> Vec<Case> {
    let mut cases = Vec::new();
    for ledger in view
        .accounts()
        .values()
        .filter(|ledger| ledger.origin == "polymarket-us" || ledger.origin == "kalshi")
    {
        let Some(positions) = view.account_positions(&ledger.origin, &ledger.account) else {
            continue;
        };
        for fee in ledger.fee_posting_inputs.values() {
            let Some(principal) = ledger.posting_inputs.values().find(|input| {
                input.kind == "execution_principal"
                    && input.record_id == fee.record_id
                    && input.listing == fee.listing
            }) else {
                continue;
            };
            let Some(cash) = ledger.postings.get(&principal.posting_id) else {
                continue;
            };
            let Some(position) = positions.posting_inputs.values().find(|input| {
                input.kind == "execution_position"
                    && input.record_id == fee.record_id
                    && input.listing == fee.listing
            }) else {
                continue;
            };
            let quantity =
                &positions.positions[&scoped_key(fee.listing.id())].postings[&position.posting_id];
            let mut context = fee.context.clone();
            if ledger.origin == "kalshi" {
                let Some(fill) = ledger
                    .fills
                    .values()
                    .find(|fill| fill.trade_id == fee.record_id)
                else {
                    continue;
                };
                context.push((
                    "native_side".to_owned(),
                    match fill.side {
                        Side::Buy => "bid",
                        Side::Sell => "ask",
                    }
                    .to_owned(),
                ));
            }
            let payout = full_payout(
                view,
                &ledger.origin,
                &ledger.account,
                &fee.listing,
                &fee.terms_at,
                &fee.context,
            );
            let mut inputs = BTreeMap::from([
                ("quantity", fee.quantity.clone()),
                ("yes_price", fee.yes_price.clone()),
                ("full_payout", payout),
            ]);
            let base = Case {
                origin: ledger.origin.clone(),
                account: ledger.account.clone(),
                listing: fee.listing.clone(),
                at: fee.executed_at.clone(),
                context,
                kind: "order_principal",
                inputs: inputs.clone(),
                amount: cash.amount.clone(),
            };
            cases.push(base.clone());
            cases.push(Case {
                kind: "order_position",
                amount: quantity.clone(),
                ..base.clone()
            });
            let basis = if ledger.origin == "polymarket-us" {
                let Some(direction) = parameter(principal, "cash_direction") else {
                    continue;
                };
                let Some(no_contract) = parameter(principal, "no_contract") else {
                    continue;
                };
                let value = direction.neg().mul(&no_contract).mul(&fee.quantity);
                cases.push(Case {
                    kind: "order_position_basis",
                    amount: value.clone(),
                    ..base.clone()
                });
                value
            } else {
                Q::zero()
            };
            inputs.extend([
                ("position_quantity", quantity.clone()),
                ("mark_price", fee.yes_price.clone()),
                ("prepaid_no_basis", basis),
            ]);
            cases.push(Case {
                kind: "position_market_value",
                inputs,
                amount: cash.amount.neg(),
                ..base
            });
        }
        for settlement in ledger
            .posting_inputs
            .values()
            .filter(|input| input.kind == "settlement_cash")
        {
            let Some(at) = &settlement.effective_at else {
                continue;
            };
            let Some(price) = parameter(settlement, "settlement_price") else {
                continue;
            };
            let Some(cash) = ledger.postings.get(&settlement.posting_id) else {
                continue;
            };
            let quantity = if ledger.origin == "polymarket-us" {
                let Some(quantity) = parameter(settlement, "quantity") else {
                    continue;
                };
                quantity
            } else {
                let (Some(yes), Some(no)) = (
                    parameter(settlement, "yes_count"),
                    parameter(settlement, "no_count"),
                ) else {
                    continue;
                };
                // Already-netted YES/NO pairs have separate collateral cash. Choose an
                // original one-sided holding, whose remaining value equals this payment.
                if !yes.is_zero() && !no.is_zero() {
                    continue;
                }
                yes.sub(&no)
            };
            let payout = full_payout(
                view,
                &ledger.origin,
                &ledger.account,
                &settlement.listing,
                at,
                &[],
            );
            cases.push(Case {
                origin: ledger.origin.clone(),
                account: ledger.account.clone(),
                listing: settlement.listing.clone(),
                at: at.clone(),
                context: Vec::new(),
                kind: "position_value",
                inputs: BTreeMap::from([
                    ("position_quantity", quantity),
                    ("settlement_price", price),
                    ("full_payout", payout),
                ]),
                amount: cash.amount.clone(),
            });
        }
    }
    cases
}

pub fn verify(pmus_raw: &[u8], kalshi_raw: &[u8]) -> BTreeSet<String> {
    let facts = NativeFacts::load();
    let baseline = facts.view("polymarket-us", pmus_raw);
    let original = source(&baseline);
    let mut selected = BTreeMap::new();
    let mut unavailable = BTreeMap::new();
    for case in examples(&baseline) {
        match evaluate(&baseline, &original, &case) {
            Ok((id, amount)) => {
                assert!(
                    amount == case.amount,
                    "original source expression {id} differs from native cash/position"
                );
                selected.entry(id).or_insert(case);
            }
            Err(reason) => {
                unavailable
                    .entry(format!("{}:{}", case.origin, case.kind))
                    .or_insert(reason);
            }
        }
    }
    let resolved_position = selected
        .get("pmus.position_value")
        .expect("original settlement");
    let mut no_trigger = resolved_position.clone();
    no_trigger.kind = "closed_position_quantity";
    no_trigger.inputs.clear();
    assert!(
        evaluate(&baseline, &original, &no_trigger).is_err(),
        "a recorded payment and zero after-quantity do not establish instrument termination"
    );
    let without_order_fees = facts.view(
        "polymarket-us",
        &drop_term(pmus_raw, "pmus.taker_fee_api_straight"),
    );
    assert!(
        full_payout(
            &without_order_fees,
            &resolved_position.origin,
            &resolved_position.account,
            &resolved_position.listing,
            &resolved_position.at,
            &resolved_position.context
        ) == full_payout(
            &baseline,
            &resolved_position.origin,
            &resolved_position.account,
            &resolved_position.listing,
            &resolved_position.at,
            &resolved_position.context
        ),
        "an owned contract coordinate does not depend on new-order fees"
    );
    let expected = [
        "pmus.position_value",
        "pmus.order_principal.buy_long",
        "pmus.order_principal.sell_long",
        "pmus.order_principal.buy_short",
        "pmus.order_principal.sell_short",
        "pmus.order_position.increase",
        "pmus.order_position.decrease",
        "pmus.position_market_value",
        "pmus.order_position_basis.yes",
        "pmus.order_position_basis.buy_no",
        "pmus.order_position_basis.sell_no",
        "kalshi.position_value",
        "kalshi.order_principal.bid",
        "kalshi.order_principal.ask",
        "kalshi.order_position.bid",
        "kalshi.order_position.ask",
        "kalshi.position_market_value",
    ];
    let mut verified = BTreeSet::new();
    for id in expected {
        let Some(case) = selected.get(id) else {
            panic!("no original consuming example for {id}: {unavailable:?}");
        };
        let raw = match case.origin.as_str() {
            "polymarket-us" => pmus_raw,
            "kalshi" => kalshi_raw,
            other => panic!("unexpected source origin {other}"),
        };
        let changed = mutate_term(raw, id, |term| {
            let expression = term["rule"]["expression"].clone();
            term["rule"]["expression"] = serde_json::json!({"add":[expression,{"const":"1"}]});
        });
        let changed = facts.view(&case.origin, &changed);
        let (changed_id, amount) = evaluate(&changed, &source(&changed), case)
            .expect("changed source expression compiles");
        assert_eq!(changed_id, id);
        assert!(
            amount != case.amount,
            "changed source must change the native transition: {id}"
        );
        let removed = facts.view(&case.origin, &drop_term(raw, id));
        assert!(
            evaluate(&removed, &source(&removed), case).is_err(),
            "missing source law {id}"
        );
        let restored = facts.view(&case.origin, raw);
        let (restored_id, amount) = evaluate(&restored, &source(&restored), case)
            .expect("restored original source expression");
        assert_eq!(restored_id, id);
        assert!(amount == case.amount);
        // The independent native amount cannot become a self-certifying expression input.
        assert!(amount != case.amount.add(&Q::one()));
        verified.insert(id.to_owned());
    }
    verified
}

/// Applicability is tested on the original resolution context, which does not carry an
/// instrument-termination status. Removing the condition must change that actual refusal.
pub fn verify_termination(pmus_raw: &[u8]) -> String {
    let facts = NativeFacts::load();
    let baseline = facts.view("polymarket-us", pmus_raw);
    let (origin, account, original) = baseline
        .all_account_positions()
        .iter()
        .filter(|((origin, _), _)| origin == "polymarket-us")
        .find_map(|((origin, account), positions)| {
            positions
                .posting_inputs
                .values()
                .find(|input| input.kind == "settlement_position")
                .map(|input| (origin, account, input))
        })
        .expect("original native resolution quantity");
    let case = Case {
        origin: origin.clone(),
        account: account.clone(),
        listing: original.listing.clone(),
        at: original
            .effective_at
            .clone()
            .expect("original resolution clock"),
        context: Vec::new(),
        kind: "closed_position_quantity",
        inputs: BTreeMap::new(),
        amount: parameter(original, "after_quantity").expect("original remaining position"),
    };
    let id = "pmus.terminated_position_quantity";
    assert!(evaluate(&baseline, &source(&baseline), &case).is_err());
    let missing = facts.view("polymarket-us", &drop_term(pmus_raw, id));
    assert!(evaluate(&missing, &source(&missing), &case).is_err());
    let widened = mutate_term(pmus_raw, id, |term| {
        term["scope"]["when"] = serde_json::json!([]);
    });
    let widened = facts.view("polymarket-us", &widened);
    let (selected, amount) = evaluate(&widened, &source(&widened), &case)
        .expect("removing the native trigger changes source applicability");
    assert_eq!(selected, id);
    assert!(amount == case.amount);
    let restored = facts.view("polymarket-us", pmus_raw);
    assert!(evaluate(&restored, &source(&restored), &case).is_err());
    id.to_owned()
}

pub fn verify_order_closure(kalshi_raw: &[u8]) {
    let facts = NativeFacts::load();
    let baseline = facts.view("kalshi", kalshi_raw);
    let ledger = baseline
        .accounts()
        .values()
        .find(|ledger| {
            ledger.origin == "kalshi"
                && matches!(
                    baseline.check_account_conservation(&ledger.origin, &ledger.account),
                    Verdict::Established { .. }
                )
        })
        .expect("original complete native cash history");
    let attested_cut = ledger.attested_cut.expect("original cash attestation cut");
    let (order, statement) = ledger
        .orders
        .values()
        .filter(|order| {
            !order.client_order_id.is_empty()
                && order
                    .filled
                    .as_ref()
                    .is_some_and(|filled| filled.amount.is_positive())
        })
        .find_map(|order| {
            ledger
                .order_statements
                .get(&order.order_id)?
                .iter()
                .find(|statement| {
                    statement.first_received_cut >= attested_cut
                        && baseline.order_statement_at_attestation(
                            ledger,
                            &order.order_id,
                            statement,
                        )
                })
                .map(|statement| (order, statement))
        })
        .expect("original later-received, earlier-effective terminal statement");
    let members = baseline
        .reconciled_order_postings(
            &ledger.origin,
            &ledger.account,
            &ledger.asset,
            &order.client_order_id,
        )
        .expect("independently reconciled original order");
    let unique: BTreeSet<_> = members.iter().collect();
    assert_eq!(
        unique.len(),
        members.len(),
        "one cash posting is consumed once"
    );
    let fees: Vec<_> = ledger
        .fee_posting_inputs
        .values()
        .filter(|input| input.order_id == order.order_id)
        .collect();
    assert!(
        !fees.is_empty(),
        "the original executed order has native fee members"
    );
    assert!(fees.iter().all(|input| unique.contains(&input.posting_id)));
    for assessment in ledger
        .execution_fee_assessments
        .values()
        .flatten()
        .map(|(assessment, _)| assessment)
        .filter(|assessment| assessment.order_id == order.order_id)
    {
        assert!(
            unique.contains(&assessment.posting_id),
            "native fee assessment remains in closure"
        );
    }
    assert!(members.iter().all(|id| ledger.postings.contains_key(id)));

    let after_cash = view::terms::utc_from_wall_ns(
        ledger
            .attested_stamp
            .expect("original cash clock")
            .wall_ns
            .checked_add(1)
            .expect("one-nanosecond adverse clock"),
    );
    let mut changed = ledger.clone();
    for (assessment, _) in changed
        .order_fee_statements
        .get_mut(&order.order_id)
        .expect("native terminal fee statement")
    {
        assessment.updated_at = after_cash.clone();
    }
    assert!(
        !baseline.order_statement_at_attestation(&changed, &order.order_id, statement),
        "later effective terminal state cannot close the earlier cash snapshot"
    );

    let mut changed = ledger.clone();
    for (assessment, _) in &ledger.order_fee_statements[&order.order_id] {
        changed.occurrence_sources.remove(&assessment.occurrence_id);
    }
    assert!(
        !baseline.order_statement_at_attestation(&changed, &order.order_id, statement),
        "an unbound native statement cannot establish the effective-time bridge"
    );

    let mut changed = ledger.clone();
    for (assessment, _) in changed
        .order_fee_statements
        .get_mut(&order.order_id)
        .expect("native terminal fee statement")
    {
        assessment.record_id.push_str("-different-native-record");
    }
    assert!(!baseline.order_statement_at_attestation(&changed, &order.order_id, statement));

    let mut changed = ledger.clone();
    let filled = changed
        .orders
        .get_mut(&order.order_id)
        .expect("original order")
        .filled
        .as_mut()
        .expect("original cumulative executions");
    filled.amount = filled.amount.add(&Q::one());
    assert!(!baseline.order_statement_at_attestation(&changed, &order.order_id, statement));
    assert_eq!(ledger.attested_cut, Some(attested_cut));
    assert!(
        statement.first_received_cut >= attested_cut,
        "original receipt remains later than the cash observation"
    );
    assert!(baseline.order_statement_at_attestation(ledger, &order.order_id, statement));
}
