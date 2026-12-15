//! Original order-entry proof, not a fill. The private HTTP executor owns
//! the association between the WAL and its reply; event proximity, spelling
//! of a client id or a manual/automated indicator cannot create this edge.
use exact::name::{Scoped, Source};
use exact::schema::SourceVersion;
use serde::{Deserialize, Serialize};
use tape::record::{Direction, Record};
use view::{DispatchOutcome, EndpointDecision, Event, RetainedSourceDocument};

pub const CHANNEL: &str = "order/entry-receipt";
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Reply {
    pub origin: String,
    pub run_id: u64,
    pub intent_seq: u64,
    pub client: String,
    pub body: Vec<u8>,
}
fn name(role: &[u8], seq: u64) -> Source {
    Source::of(Scoped::of(role, &seq.to_be_bytes()))
}
pub(crate) fn request(seq: u64, payload: &[u8]) -> RetainedSourceDocument {
    RetainedSourceDocument::from_bytes(name(b"order-entry-request", seq), payload.to_vec())
}
impl Reply {
    pub fn frame(self, account: &str, status: u16) -> Result<Record, serde_json::Error> {
        Ok(Record::Frame {
            origin: "capture".into(),
            channel: CHANNEL.into(),
            account: account.to_owned(),
            direction: Direction::In,
            kind: status,
            stream_id: 0,
            payload: serde_json::to_vec(&self)?,
        })
    }
}
/// The native identity in an entry acknowledgement. The order boundary checks the
/// same bytes before admitting another order; the fold additionally binds the WAL.
pub fn submitted_id(body: &[u8]) -> Result<String, &'static str> {
    let reply: serde_json::Value =
        serde_json::from_slice(body).map_err(|_| "invalid submit response")?;
    let id = reply["id"]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or("missing native submission id")?;
    if let Some(executions) = reply.get("executions") {
        let rows = executions.as_array().ok_or("invalid execution array")?;
        if rows.iter().any(|e| e["order"]["id"].as_str() != Some(id)) {
            return Err("submission response changes native order");
        }
    }
    Ok(id.to_owned())
}

pub(crate) fn accept(
    folded: &mut view::Folded,
    ops: &mut Vec<view::Op>,
    env: &tape::record::Envelope,
    run: Option<(u64, u64)>,
) -> Result<Event, &'static str> {
    let Record::Frame {
        stream_id: 0,
        kind,
        account,
        payload,
        direction: Direction::In,
        ..
    } = &env.record
    else {
        return Err("invalid order entry envelope");
    };
    let (began, run_id) = run.ok_or("reply outside run")?;
    let x: Reply =
        serde_json::from_slice(payload).map_err(|_| "invalid order entry association")?;
    if x.run_id != run_id
        || x.intent_seq <= began
        || x.intent_seq >= env.seq.0
        || !(200..300).contains(kind)
        || account.is_empty()
        || x.client.is_empty()
    {
        return Err("foreign order entry response");
    }
    let key = (x.origin.clone(), account.clone(), x.client.clone());
    let (cut, reserve) = folded.view
        .entry_intent(&key)
        .ok_or("missing original entry intent")?;
    if cut != x.intent_seq || reserve.dispatch_status != Some(DispatchOutcome::Accepted) {
        return Err("unaccepted order entry intent");
    }
    let version = SourceVersion {
        source: name(b"order-entry-request", cut),
        digest: reserve
            .body_sha256
            .clone()
            .ok_or("missing order request digest")?,
    };
    // An order request is account evidence made from the frame's own bytes: the view holds it whole.
    let bytes = folded.view
        .retained_account_evidence(&version)
        .ok_or("missing order request bytes")?
        .bytes(None)
        .map_err(|_| "the order request's bytes are not held in the state")?;
    let sent: serde_json::Value =
        serde_json::from_slice(&bytes).map_err(|_| "invalid order request")?;
    let method = sent["method"].as_str().ok_or("missing order method")?;
    let target = sent["target"].as_str().ok_or("missing order endpoint")?;
    let at = view::terms::utc_from_wall_ns(env.stamp.wall_ns);
    let endpoint = folded.view
        .order_endpoint_config(&x.origin, &at)
        .ok_or("missing order endpoint")?;
    let quote = codec::order_wire::quote_form(endpoint, method, target);
    if quote.is_none() && endpoint.ack_channel.as_deref() != Some(CHANNEL) {
        return Err("unbound response channel");
    }
    let doc = RetainedSourceDocument::from_bytes(
        name(b"order-entry-response", env.seq.0),
        payload.clone(),
    );
    // Cancellations share a transport, never the creation proof.
    if folded.view.check_order_endpoint(&x.origin, method, target, &at) == EndpointDecision::AllowedSubmit
    {
        let solicitation = folded.view.liquidity_reservations().get(&key)
            .and_then(|held| held.solicitation.as_deref());
        let id = if let Some(receipt) = quote {
            // The invitation can close before the reply. Check the actual
            // request held under the WAL, independent of the open set now.
            if solicitation.is_none() || sent["body"][&receipt.solicitation].as_str() != solicitation
                || reserve.order_intent.is_some()
            {
                return Err("unbound quotation acknowledgement");
            }
            codec::order_wire::quote_id(&receipt.receipt, &x.body)?
        } else {
            if solicitation.is_some() {
                return Err("quotation acknowledged as an order");
            }
            let mut clients = endpoint
                .idempotency_body_keys
                .iter()
                .filter_map(|k| sent["body"].get(k.as_str()))
                .peekable();
            if clients.peek().is_none() || clients.any(|value| value != &x.client) {
                return Err("order body changes client identity");
            }
            let wire = codec::order_wire::decode_order_wire(&x.origin, &sent["body"], folded)?;
            if reserve.order_intent != Some(wire.intent)
                || reserve
                    .listing
                    .as_ref()
                    .is_none_or(|l| l.id().code() != wire.listing_code.as_bytes())
                || !wire
                    .tags
                    .iter()
                    .any(|(k, v)| k == "order_entry" && v == "api")
            {
                return Err("unbound order entry wire");
            }
            submitted_id(&x.body)?
        };
        let bound = folded.view.bind_entry(
            key.clone(),
            &id,
            version.clone(),
            doc.version().clone(),
            env.seq.0,
        );
        ops.push(view::Op::BindEntry {
            key,
            id,
            request: version,
            reply: doc.version().clone(),
        });
        bound?;
    } else if quote.is_some() {
        return Err("quotation endpoint was withdrawn");
    }
    Ok(doc.into_account_event(x.origin, account))
}
