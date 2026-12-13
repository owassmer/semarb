//! Production clearing correspondence is a predicate on the retained
//! private evidence at this cut. An order, local port, margin preview,
//! balance or account-name pattern can never establish it.
use exact::name::{Agreement, Scoped};
use exact::schema::{Param, ParamValue};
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
    let terms = |key: &[u8]| view.account_term_params(origin, account, &scope(key, account));
    let Some(entity) = &spec.statement_entity else {
        let fields = terms(b"capital_environment").ok_or("no authenticated account")?;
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
    let statement = terms(b"statement_identity").ok_or("missing carrying entity on statement")?;
    let opened = std::str::from_utf8(field(statement, b"opened").ok_or("missing opening date")?)
        .map_err(|_| "invalid opening date")?;
    let through =
        std::str::from_utf8(field(statement, b"through").ok_or("missing statement date")?)
            .map_err(|_| "invalid statement date")?;
    if field(statement, b"entity") != Some(entity.as_bytes()) || opened > through {
        return Err("statement outside declared clearing domain".into());
    }
    let end = l
        .active_inception_completion
        .and_then(|k| l.inception_completions.get(&k))
        .ok_or("missing statement history")?;
    let total = l
        .attestation_sources
        .get(&end.attestation_cut)
        .ok_or("missing statement balance source")?;
    if field(statement, b"statement") != Some(total.digest.lower_hex().as_slice())
        || !end.sources.contains(total)
        || view.retained_account_evidence(total).is_none()
    {
        return Err("statement identity does not bind this account history".into());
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
            statement: end.attestation_cut,
            through: through.to_owned(),
            opened: opened.to_owned(),
        }),
    })
}
