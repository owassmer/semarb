//! Completed issuer receipts retained through the original authenticated mailbox response.
//! MIME decoding produces source facts; wallet quantities remain separate keeper postings.

use std::collections::BTreeSet;

use exact::name::{Scoped, Source};
use exact::schema::Side;
use mailparse::{MailHeaderMap, ParsedMail};
use serde_json::Value;
use view::{AccountFact, Event, IssuerTradeQuote, QuotedCashTerms, RetainedSourceDocument};

use crate::DecodeError;

fn error(detail: &str) -> DecodeError {
    DecodeError::new("issuer", "gmail/receipt", detail)
}

fn unique_header(mail: &ParsedMail<'_>, name: &str) -> Result<String, DecodeError> {
    let headers = mail.headers.get_all_values(name);
    if headers.len() != 1 || headers[0].is_empty() { return Err(error("issuer receipt header is absent or ambiguous")); }
    Ok(headers[0].clone())
}

fn text_parts(mail: &ParsedMail<'_>, plain: &mut Vec<String>, html: &mut Vec<String>) -> Result<(), DecodeError> {
    if matches!(mail.ctype.mimetype.as_str(), "text/plain" | "text/html") {
        let bytes = mail.get_body_raw().map_err(|_| error("invalid original MIME transfer encoding"))?;
        let text = String::from_utf8(bytes).map_err(|_| error("issuer receipt text is not lossless UTF-8"))?;
        if mail.ctype.mimetype == "text/plain" { plain.push(text); } else { html.push(text); }
    }
    for part in &mail.subparts { text_parts(part, plain, html)?; }
    Ok(())
}

fn percent_decode(text: &str) -> Result<String, DecodeError> {
    let bytes = text.as_bytes();
    let mut decoded = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] == b'%' {
            let pair = bytes.get(at + 1..at + 3).ok_or_else(|| error("truncated issuer transaction URL escape"))?;
            let hex = std::str::from_utf8(pair).map_err(|_| error("invalid issuer URL escape"))?;
            decoded.push(u8::from_str_radix(hex, 16).map_err(|_| error("invalid issuer URL escape"))?);
            at += 3;
        } else { decoded.push(bytes[at]); at += 1; }
    }
    String::from_utf8(decoded).map_err(|_| error("issuer transaction URL is not UTF-8"))
}

fn transaction_reference(html: &str) -> Result<(String, String), DecodeError> {
    let mut identifiers = BTreeSet::new();
    for attribute in html.split("href=\"").skip(1) {
        let value = attribute.split_once('"').ok_or_else(|| error("unterminated issuer transaction link"))?.0;
        let decoded = percent_decode(value)?;
        let Some((_, target)) = decoded.split_once("https://www.coinbase.com/accounts/") else { continue; };
        let mut path = target.split('/');
        let wallet = path.next().ok_or_else(|| error("issuer transaction URL lacks wallet identity"))?;
        if wallet.is_empty() || path.next() != Some("transactions") { continue; }
        let id = path.next().ok_or_else(|| error("issuer transaction URL lacks transaction identity"))?;
        if id.len() != 36 || !id.bytes().enumerate().all(|(index, byte)|
            if matches!(index, 8 | 13 | 18 | 23) { byte == b'-' } else { byte.is_ascii_hexdigit() }) {
            return Err(error("invalid original native transaction identity"));
        }
        identifiers.insert((wallet.to_owned(), id.to_owned()));
    }
    if identifiers.len() != 1 { return Err(error("issuer receipt does not identify one native transaction")); }
    identifiers.into_iter().next().ok_or_else(|| error("issuer receipt missing native transaction"))
}

fn amount_line<'a>(lines: &[&'a str], label: &str) -> Result<&'a str, DecodeError> {
    let mut matches = lines.windows(2).filter(|pair| pair[0] == label);
    let pair = matches.next().ok_or_else(|| error("issuer receipt missing an exact amount label"))?;
    if matches.next().is_some() { return Err(error("issuer receipt repeats an amount label")); }
    Ok(pair[1])
}

fn stated_amount(text: &str) -> Result<(exact::num::Q, String), DecodeError> {
    let mut fields = text.split_whitespace();
    let amount = fields.next().ok_or_else(|| error("issuer amount is empty"))?;
    let currency = fields.next().ok_or_else(|| error("issuer amount lacks denomination"))?;
    if fields.next().is_some() || currency.is_empty()
        || !currency.bytes().all(|byte| byte.is_ascii_alphanumeric()) {
        return Err(error("issuer amount has ambiguous denomination"));
    }
    let amount = crate::num::parse_q_str("issuer", "gmail/receipt", "quoted amount", amount)?;
    Ok((amount, currency.to_owned()))
}

fn html_table_amount(html: &str, label: &str) -> Result<String, DecodeError> {
    let cells = html.split("<td>").skip(1).map(|cell| cell.split_once("</td>").map(|(body, _)| body))
        .collect::<Option<Vec<_>>>().ok_or_else(|| error("unterminated original issuer amount table"))?;
    let mut fields = cells.windows(2).filter(|pair| pair[0] == label);
    let field = fields.next().ok_or_else(|| error("issuer table omitted its amount label"))?;
    if fields.next().is_some() { return Err(error("issuer table repeats its amount label")); }
    let text = field[1].split('<').next().ok_or_else(|| error("issuer table omitted its amount"))?
        .replace("&nbsp;", " ");
    stated_amount(text.trim())?;
    Ok(text.trim().to_owned())
}

fn wallet_reference(html: &str) -> Result<String, DecodeError> {
    let mut wallets = BTreeSet::new();
    for attribute in html.split("href=\"").skip(1) {
        let value = attribute.split_once('"').ok_or_else(|| error("unterminated issuer wallet link"))?.0;
        let decoded = percent_decode(value)?;
        for address in decoded.split("https://").skip(1) {
            let mut fields = address.split('/');
            if !matches!(fields.next(), Some("coinbase.com" | "www.coinbase.com")) || fields.next() != Some("accounts") { continue; }
            let wallet = fields.next().ok_or_else(|| error("issuer wallet link omitted its identity"))?;
            if wallet.len() != 36 || !wallet.bytes().enumerate().all(|(index, byte)|
                if matches!(index, 8 | 13 | 18 | 23) { byte == b'-' } else { byte.is_ascii_hexdigit() }) {
                return Err(error("invalid original native wallet identity"));
            }
            wallets.insert(wallet.to_owned());
        }
    }
    if wallets.len() != 1 { return Err(error("issuer conversion does not identify one native wallet")); }
    wallets.into_iter().next().ok_or_else(|| error("issuer conversion omitted its wallet"))
}

struct OriginalIssuerMessage {
    record_id: String,
    subject: String,
    issued_at: exact::instant::UtcInstant,
    plain: String,
    html: String,
    documents: Vec<RetainedSourceDocument>,
}

fn issuer_domain(identity: &str, domain: &str) -> bool {
    let Some((local, issuer)) = identity.split_once('@') else { return false; };
    if !local.is_empty() { return false; }
    let labels: Vec<_> = issuer.split('.').collect();
    let domain: Vec<_> = domain.split('.').collect();
    let Some(start) = labels.len().checked_sub(domain.len()) else { return false; };
    labels.iter().all(|label| !label.is_empty()) && labels[start..] == domain
}

fn authenticated_message(value: &Value, payload: &[u8], mailbox: &str, domain: &str)
    -> Result<OriginalIssuerMessage, DecodeError>
{
    if value.get("provider").and_then(Value::as_str) != Some("gmail") {
        return Err(error("issuer receipt is not an original Gmail API acquisition"));
    }
    let id = value.get("message_id").and_then(Value::as_str).filter(|id| !id.is_empty())
        .ok_or_else(|| error("mailbox receipt missing message identity"))?;
    let message = value.get("message").ok_or_else(|| error("mailbox receipt missing original API message"))?;
    if message.get("id").and_then(Value::as_str) != Some(id) { return Err(error("mailbox message identities disagree")); }
    let encoded = message.get("raw").and_then(Value::as_str).ok_or_else(|| error("mailbox response lacks original RFC822"))?;
    let raw = if encoded.as_bytes().contains(&b'=') { data_encoding::BASE64URL.decode(encoded.as_bytes()) }
        else { data_encoding::BASE64URL_NOPAD.decode(encoded.as_bytes()) }
        .map_err(|_| error("invalid original Gmail RFC822 encoding"))?;
    let mail = mailparse::parse_mail(&raw).map_err(|_| error("invalid original issuer MIME"))?;
    if mail.headers.get_all_headers("From").len() != 1 { return Err(error("ambiguous issuer address")); }
    let from = mail.headers.get_first_header("From").ok_or_else(|| error("missing issuer address"))?;
    let sender = mailparse::addrparse_header(from).map_err(|_| error("invalid issuer mailbox"))?
        .extract_single_info().ok_or_else(|| error("issuer receipt has several sender mailboxes"))?;
    if sender.addr != mailbox { return Err(error("receipt is not from the original issuer mailbox")); }
    let authentication = unique_header(&mail, "Authentication-Results")?;
    let methods: Vec<_> = authentication.split(';').map(|part| part.split_whitespace().collect::<Vec<_>>()).collect();
    if methods.first().is_none_or(|tokens| tokens.as_slice() != ["mx.google.com"])
        || !methods.iter().any(|tokens| tokens.first() == Some(&"dkim=pass") && tokens.iter().any(|token|
            token.split_once('=').is_some_and(|(field, issuer)| field == "header.i" && issuer_domain(issuer, domain))))
        || !methods.iter().any(|tokens| tokens.first() == Some(&"dmarc=pass")
            && tokens.contains(&format!("header.from={domain}").as_str())) {
        return Err(error("Gmail did not attest the retained issuer-domain authentication"));
    }
    let record_id = unique_header(&mail, "Message-ID")?;
    let subject = unique_header(&mail, "Subject")?;
    let date = unique_header(&mail, "Date")?;
    let issued_at = crate::num::unix_secs_instant("issuer-email", mailparse::dateparse(&date)
        .map_err(|_| error("invalid issuer receipt issue time"))?);
    let mut plain = Vec::new();
    let mut html = Vec::new();
    text_parts(&mail, &mut plain, &mut html)?;
    if plain.len() != 1 || html.len() != 1 { return Err(error("receipt does not have one original plain and HTML body")); }
    let response = RetainedSourceDocument::from_bytes(Source::of(Scoped::of(b"mailbox-response",
        format!("gmail/{id}").as_bytes())), payload.to_vec());
    let original = RetainedSourceDocument::from_bytes(Source::of(Scoped::of(b"issuer-email",
        format!("{domain}/{record_id}").as_bytes())), raw);
    Ok(OriginalIssuerMessage { record_id, subject, issued_at,
        plain: plain.remove(0), html: html.remove(0), documents: vec![response, original] })
}

/// A Gmail API response supplies the original RFC822, including Gmail's delivery authentication
/// results. The native transaction identifier still has to join an independently retained wallet
/// record on this account before any receipt can provide a posting cause.
pub(crate) fn coinbase_receipt(account: &str, value: &Value, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let message = authenticated_message(value, payload, "no-reply@info.coinbase.com", "info.coinbase.com")?;
    if message.subject.split_whitespace().nth(1) == Some("wrapped") {
        return coinbase_conversion(account, message);
    }
    let OriginalIssuerMessage { record_id, subject, issued_at, plain, html, documents } = message;
    let (wallet_id, transaction_id) = transaction_reference(&html)?;
    let lines: Vec<_> = plain.lines().map(str::trim).filter(|line| !line.is_empty()).collect();
    let (quantity, base) = stated_amount(amount_line(&lines, "Amount")?)?;
    let (total, quote) = stated_amount(amount_line(&lines, "Total")?)?;
    if !subject.as_bytes().windows(b"You bought".len()).any(|window| window == b"You bought")
        || base == quote { return Err(error("issuer receipt does not state this completed purchase")); }
    let occurrence_id = crate::accounting::identity(&["issuer-trade", "coinbase", account, &record_id]);
    let cash = QuotedCashTerms { asset: crate::num::asset(&quote), total, breakdown: None };
    let quote = IssuerTradeQuote { transaction_id,
        wallet: exact::name::Agreement::of(Scoped::of(b"coinbase wallet", wallet_id.as_bytes())),
        capital_environment: exact::name::Agreement::of(Scoped::of(b"capital environment", b"issuer-held customer assets")), occurrence_id, record_id: record_id.clone(),
        side: Side::Buy, base_asset: crate::num::asset(&base), quantity, cash, issued_at };
    let asset = quote.base_asset.clone();
    let mut events = vec![Event::AccountEvidence { origin: "coinbase".to_owned(), account: account.to_owned(),
        asset: asset.clone(), fact: AccountFact::IssuerTradeQuote { quote: Box::new(quote) } }];
    for document in documents {
        events.push(Event::AccountEvidence { origin: "coinbase".to_owned(), account: account.to_owned(), asset: asset.clone(),
            fact: AccountFact::OccurrenceSource { occurrence_id, record_id: record_id.clone(), source: document.version().clone() } });
        events.push(document.into_event());
    }
    Ok(events)
}

fn coinbase_conversion(account: &str, message: OriginalIssuerMessage) -> Result<Vec<Event>, DecodeError> {
    let OriginalIssuerMessage { record_id, subject, issued_at, plain, html, documents } = message;
    let displayed_input = html_table_amount(&html, "Wrapped")?;
    let displayed_output = html_table_amount(&html, "You received")?;
    let (_, input_symbol) = stated_amount(&displayed_input)?;
    let (_, output_symbol) = stated_amount(&displayed_output)?;
    let words: Vec<_> = subject.split_whitespace().collect();
    if words.as_slice() != ["You", "wrapped", input_symbol.as_str(), "for", output_symbol.as_str()] {
        return Err(error("issuer conversion subject and original amount units disagree"));
    }
    let mut alternatives = plain.lines().filter_map(|line| line.trim().split_once(": "))
        .filter(|(label, _)| *label == "You received").map(|(_, amount)| amount.to_owned());
    let alternate_displayed_output = alternatives.next();
    if alternatives.next().is_some() { return Err(error("issuer conversion repeats its plain amount")); }
    let wallet_id = wallet_reference(&html)?;
    let occurrence_id = crate::accounting::identity(&["issuer-custody", "coinbase", account, &record_id]);
    let input_asset = crate::num::asset(&input_symbol);
    let receipt = view::IssuerCustodyConversion { occurrence_id, record_id: record_id.clone(),
        wallet: exact::name::Agreement::of(Scoped::of(b"coinbase wallet", wallet_id.as_bytes())),
        native_type: "wrap_asset".to_owned(), input_asset: input_asset.clone(), displayed_input, displayed_output,
        alternate_displayed_output, issued_at };
    let mut events = vec![Event::AccountEvidence { origin: "coinbase".to_owned(), account: account.to_owned(), asset: input_asset.clone(),
        fact: AccountFact::IssuerCustodyConversion { receipt: Box::new(receipt) } }];
    for document in documents {
        events.push(Event::AccountEvidence { origin: "coinbase".to_owned(), account: account.to_owned(), asset: input_asset.clone(),
            fact: AccountFact::OccurrenceSource { occurrence_id, record_id: record_id.clone(), source: document.version().clone() } });
        events.push(document.into_event());
    }
    Ok(events)
}

/// The issuer's completed transfer receipt is joined by its original deposit identity to the
/// independently authenticated keeper record. It does not assert any account-history scope.
pub(crate) fn kalshi_receipt(account: &str, value: &Value, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let OriginalIssuerMessage { record_id, subject: _, issued_at, plain, html: _, documents } =
        authenticated_message(value, payload, "no-reply@kalshi.com", "kalshi.com")?;
    let lines: Vec<_> = plain.lines().map(str::trim).filter(|line| !line.is_empty()).collect();
    if !lines.contains(&"Your deposit is complete") { return Err(error("issuer receipt does not confirm a completed deposit")); }
    let mut ids = lines.iter().filter_map(|line| line.split_once(" • "))
        .filter(|(label, _)| *label == "Deposit ID").map(|(_, id)| id);
    let transfer_id = ids.next().filter(|id| id.len() == 36 && id.bytes().enumerate().all(|(index, byte)|
        if matches!(index, 8 | 13 | 18 | 23) { byte == b'-' } else { byte.is_ascii_hexdigit() }))
        .ok_or_else(|| error("issuer deposit omitted its native identity"))?;
    if ids.next().is_some() { return Err(error("issuer deposit has ambiguous native identities")); }
    let mut amounts = lines.iter().filter(|line| line.as_bytes().first() == Some(&b'$')).map(|line| &line[1..]);
    let amount = crate::num::parse_q_str("issuer", "gmail/receipt", "completed deposit", amounts.next()
        .ok_or_else(|| error("issuer deposit omitted its amount"))?)?;
    if amounts.next().is_some() || !amount.is_positive() { return Err(error("issuer deposit amount is ambiguous or nonpositive")); }
    let occurrence_id = crate::accounting::identity(&["issuer-transfer", "kalshi", account, &record_id]);
    let receipt = view::IssuerTransferReceipt { occurrence_id, record_id: record_id.clone(),
        transfer_id: transfer_id.to_owned(), amount, issued_at,
        capital_environment: exact::name::Agreement::of(Scoped::of(b"capital environment", b"issuer-held customer assets")) };
    let mut events = vec![Event::AccountEvidence { origin: "kalshi".to_owned(), account: account.to_owned(),
        asset: crate::num::usd_asset(), fact: AccountFact::IssuerTransferReceipt { receipt: Box::new(receipt) } }];
    for document in documents {
        events.push(Event::AccountEvidence { origin: "kalshi".to_owned(), account: account.to_owned(), asset: crate::num::usd_asset(),
            fact: AccountFact::OccurrenceSource { occurrence_id, record_id: record_id.clone(), source: document.version().clone() } });
        events.push(document.into_event());
    }
    Ok(events)
}
