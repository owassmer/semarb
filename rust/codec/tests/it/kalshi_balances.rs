//! Kalshi states an account's cash in two replies. GetBalance states the total and its breakdown
//! by exchange instance; GetSubaccountBalances states one row per subaccount and exchange
//! instance. Both read as the same cash: a subaccount's balance is the sum of its rows, and each
//! row is its balance on that instance. Read from the two replies recorded at one moment, with
//! the desk's cash on two instances.
use exact::num::Q;
use exact::schema::ParamValue;
use serde_json::Value;
use view::Event;

fn read(channel: &str, name: &str) -> Vec<Event> {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/kalshi/account")
        .join(format!("{name}.json"));
    let mut fixture: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    let payload = serde_json::to_vec(&fixture["payload"].take()).expect("payload");
    codec::declared_frame("kalshi", channel, "acct", 1, &payload).expect("the reply reads")
}

fn q(text: &str) -> Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::UpTo { greatest: 64 }).expect("decimal")
}

/// The cash each statement attests, by account.
fn attested(events: &[Event]) -> Vec<(String, Q)> {
    events
        .iter()
        .filter_map(|event| {
            if let Event::BalanceAttested { account, total_cash: Some(total), .. } = event {
                return Some((account.clone(), total.clone()));
            }
            None
        })
        .collect()
}

/// Each instance's balance a statement states, by account and exchange index, zeros left out.
fn instances(events: &[Event]) -> Vec<(String, Vec<u8>, Q)> {
    let mut out: Vec<(String, Vec<u8>, Q)> = events
        .iter()
        .filter_map(|event| {
            let Event::AccountTerms { account, scope, params, .. } = event else {
                return None;
            };
            if scope.id().registry() != b"shard" {
                return None;
            }
            params.iter().find_map(|param| {
                if let ParamValue::Scalar { value } = &param.value {
                    if param.quantity.id().code() == b"shard_balance" && !value.is_zero() {
                        return Some((account.clone(), scope.id().code().to_vec(), value.clone()));
                    }
                }
                None
            })
        })
        .collect();
    out.sort_by(|a, b| a.1.cmp(&b.1));
    out
}

#[test]
fn a_subaccounts_balance_is_the_sum_of_its_instance_rows_and_agrees_with_the_accounts_total() {
    let balance = read("rest/balance", "rest_portfolio_balance_two_instances");
    let subaccounts = read("rest/subaccount_balances", "rest_subaccount_balances_two_instances");
    // Both statements attest the same cash, once: $20.0000 on instance 0 and $2.4799 on instance 2.
    let total = vec![("acct".to_owned(), q("22.4799"))];
    assert!(attested(&balance) == total);
    assert!(attested(&subaccounts) == total);
    // And the same balance on each instance.
    let each = vec![
        ("acct".to_owned(), b"0".to_vec(), q("20.0000")),
        ("acct".to_owned(), b"2".to_vec(), q("2.4799")),
    ];
    assert!(instances(&balance) == each);
    assert!(instances(&subaccounts) == each);
}
