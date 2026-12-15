//! On the venues the desk trades (Kalshi, Polymarket US, Coinbase), every book of the recorded
//! excerpt of 14 Dec whose listing the recording declares resolves its venue terms, as the desk
//! resolves an order's: an API order, for an account that holds terms on the origin. Taken as the
//! run stood before it stopped (the stop retires every session's books). A book whose listing the
//! recording never declared (a walk the excerpt cuts short) is refused as such and counted; any
//! other refusal names the term the resolution found none of, which is what a declaration lacks.
use std::collections::BTreeMap;

use exact::instant::UtcInstant;
use intake::Fold;
use tape::record::Record;
use view::View;

use crate::common;

/// The outcome of resolving `code`'s terms on `origin` as the desk does.
fn resolved(view: &View, origin: &str, code: &str, at: &UtcInstant) -> Result<(), String> {
    let tags = [("order_entry".to_owned(), "api".to_owned())];
    let mut holders: Vec<String> = view.account_term_keys().filter(|key| key.0 == origin).map(|key| key.1.clone()).collect();
    holders.sort();
    holders.dedup();
    if holders.is_empty() {
        holders.push(String::new());
    }
    let mut refusal = String::new();
    for account in &holders {
        match view.resolve_venue_terms(origin, account, code, None, &tags, at) {
            Ok(_) => return Ok(()),
            Err(why) => refusal = why.to_owned(),
        }
    }
    Err(refusal)
}

#[test]
fn every_book_of_the_excerpt_resolves_its_venue_terms() {
    let mut fold = Fold::declared().expect("checked-in declarations");
    for env in common::excerpt() {
        if matches!(env.record, Record::Stopped { .. }) {
            break;
        }
        fold.take(&env);
    }
    let view = &fold.folded().view;
    let at = view.current_utc().expect("the run's clock");
    let mut resolved_by: BTreeMap<String, usize> = BTreeMap::new();
    let mut refused: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    for cell in fold.market().cells() {
        if cell.book.is_none() && cell.top.is_none() {
            continue;
        }
        let code = String::from_utf8_lossy(cell.listing.id().code()).into_owned();
        match resolved(view, &cell.origin, &code, &at) {
            Ok(()) => *resolved_by.entry(cell.origin.clone()).or_default() += 1,
            Err(why) => refused.entry((cell.origin.clone(), why)).or_default().push(code),
        }
    }
    let traded = ["kalshi", "polymarket-us", "coinbase"];
    let named: Vec<String> = refused
        .iter()
        .map(|((origin, why), codes)| format!("{origin}: {} {why}, e.g. {:?}", codes.len(), codes.iter().take(3).collect::<Vec<_>>()))
        .collect();
    let unexplained: Vec<&(String, String)> = refused
        .keys()
        .filter(|(origin, why)| traded.contains(&origin.as_str()) && why != "missing_listing_terms")
        .collect();
    assert!(unexplained.is_empty(), "{resolved_by:?} resolve; refused: {named:#?}");
    assert!(resolved_by.get("polymarket-us").is_some_and(|books| *books > 0), "{resolved_by:?}; refused: {named:#?}");
}
