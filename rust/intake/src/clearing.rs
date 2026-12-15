//! Production clearing correspondence is a predicate on the retained
//! private evidence at this cut. An order, local port, margin preview,
//! balance or account-name pattern can never establish it.
use std::collections::BTreeSet;
use exact::name::{Agreement, Scoped};
use exact::schema::{Param, ParamValue};
use view::terms::{build_term_context, scope_specificity, AccountRole};
use view::{AccountLedger, View};

fn field<'a>(params: &'a [Param], name: &[u8]) -> Option<&'a [u8]> {
    let param = params.iter().find(|p| p.quantity.id().code() == name)?;
    let ParamValue::Quantity { quantity } = &param.value else {
        return None;
    };
    Some(quantity.id().code())
}
fn scope(name: &[u8], account: &str) -> Agreement {
    Agreement::of(Scoped::of(name, account.as_bytes()))
}

fn holds_role(view: &View, origin: &str, account: &str, role: &AccountRole) -> bool {
    let key = Agreement::of(Scoped::of(role.registry.as_bytes(), role.code.as_bytes()));
    view.account_term_params(origin, account, &key)
        .and_then(|params| field(params, role.field.as_bytes()))
        == Some(role.value.as_bytes())
}

/// The holder of the credentials whose statement binds a dependent account.
/// Recourse supplies the relationship, never the product selector.
fn backer<'a>(view: &'a View, origin: &str, account: &str) -> Result<Option<&'a str>, &'static str> {
    let mut found = None;
    for ledger in view.accounts().values() {
        if ledger.origin == origin && ledger.recourse.iter().any(|(o, a, _)| o == origin && a == account) {
            if found.is_some_and(|prior| prior != ledger.account.as_str()) {
                return Err("ambiguous clearing parent");
            }
            found = Some(ledger.account.as_str());
        }
    }
    Ok(found)
}

/// Resolve listing terms against private keeper statements. A primary
/// route has no incoming recourse edge. A dependent route requires both
/// its declared account statement and its link to the authenticating account.
pub fn clearing_accounts<'a>(
    view: &View,
    origin: &str,
    listing: &view::state::Listing,
    at: &exact::instant::UtcInstant,
    accounts: impl IntoIterator<Item = &'a str>,
) -> Result<BTreeSet<&'a str>, &'static str> {
    let (_, law) = view.capital_environment_term(origin, at).ok_or("missing clearing law")?;
    if !listing.belongs_to(origin) {
        return Err("foreign listing");
    }
    let role = if law.account_routes.is_empty() {
        None
    } else {
        let code = std::str::from_utf8(listing.agreement.id().code()).map_err(|_| "invalid listing code")?;
        let context = build_term_context(code, Some(listing), &[]);
        let mut matches = law.account_routes.iter()
            .filter(|route| scope_specificity(&route.listings, None, &context).is_some());
        let route = matches.next().ok_or("no account route for listing")?;
        if matches.next().is_some() {
            return Err("ambiguous account route for listing");
        }
        route.subaccount.as_ref()
    };
    let mut selected = BTreeSet::new();
    for account in accounts {
        let linked = backer(view, origin, account)?.is_some();
        let clears = match role {
            Some(required) => linked && holds_role(view, origin, account, required),
            None => !linked,
        };
        if clears {
            selected.insert(account);
        }
    }
    if selected.is_empty() {
        return Err("no eligible clearing account");
    }
    Ok(selected)
}

/// A request which needs one account cannot break a tie by iteration order.
pub fn clearing_account<'a>(
    view: &View,
    origin: &str,
    listing: &view::state::Listing,
    at: &exact::instant::UtcInstant,
    accounts: impl IntoIterator<Item = &'a str>,
) -> Result<&'a str, &'static str> {
    let mut selected = clearing_accounts(view, origin, listing, at, accounts)?;
    let first = selected.pop_first().ok_or("no eligible clearing account")?;
    if !selected.is_empty() {
        return Err("ambiguous clearing account");
    }
    Ok(first)
}

pub const DESIGNATION: &str = "keeper/designation";
pub struct Domain {
    pub environment: String,
    pub domain: String,
    pub host: Option<String>,
    pub governing: String,
    pub correspondence: Option<Correspondence>,
}
#[derive(serde::Serialize)]
pub struct Correspondence {
    pub designation: u64,
    pub roster: u64,
    pub run: u64,
    pub stream: u64,
    pub statement: u64,
    pub through: String,
    pub opened: String,
}

/// Both selector and independent custody use the same domain law. A
/// correspondence identifies an account; it does not grant cash coverage.
pub fn domain(view: &View, l: &AccountLedger) -> Result<Domain, String> {
    let (origin, account) = (l.origin.as_str(), l.account.as_str());
    let at = view.current_utc().ok_or("no clock")?;
    let (term, spec) = view
        .capital_environment_term(origin, &at)
        .ok_or("no unique capital environment law")?;
    let law = view
        .retained_governing_source(term)
        .ok_or("no capital environment source")?;
    let governing =
        String::from_utf8(law.digest.lower_hex()).map_err(|_| "invalid capital source")?;
    let domain = spec.domain.clone();
    let Some(entity) = &spec.statement_entity else {
        let owner = match backer(view, origin, account)? {
            Some(parent) => {
                if !spec.account_routes.iter().any(|route| {
                    route.subaccount.as_ref().is_some_and(|role| holds_role(view, origin, account, role))
                }) {
                    return Err("unbound clearing subaccount".into());
                }
                parent
            }
            None => account,
        };
        let fields = view.account_term_params(origin, owner, &scope(b"capital_environment", owner))
            .ok_or("no authenticated account")?;
        let host = std::str::from_utf8(
            field(fields, b"authenticated_host").ok_or("missing authenticated host")?,
        )
        .map_err(|_| "invalid host")?;
        let environment = spec.hosts.get(host).ok_or("host outside capital domain")?;
        if field(fields, b"capital_environment") != Some(environment.as_bytes())
            || field(fields, b"clearing_identity") != Some(domain.as_bytes())
            || field(fields, b"term_source") != Some(governing.as_bytes())
        {
            return Err("unbound clearing domain".into());
        }
        return Ok(Domain {
            environment: environment.clone(),
            domain,
            host: Some(host.to_owned()),
            governing,
            correspondence: None,
        });
    };
    let managed = view
        .managed_account(origin, account)
        .ok_or("no current managed account roster")?;
    let designation = view
        .designated_account(origin, account)
        .filter(|s| managed.began < *s && *s < managed.source.seq)
        .ok_or("managed account outside production selection for this run")?;
    let statement = view
        .statement(l)
        .ok_or("statement identity does not bind this account history")?;
    if statement.entity != entity {
        return Err("statement outside declared clearing domain".into());
    }
    Ok(Domain {
        environment: "production".into(),
        domain,
        host: None,
        governing,
        correspondence: Some(Correspondence {
            designation,
            roster: managed.source.seq,
            run: managed.run_id,
            stream: managed.stream,
            statement: statement.cut,
            through: statement.through.to_owned(),
            opened: statement.opened.to_owned(),
        }),
    })
}
