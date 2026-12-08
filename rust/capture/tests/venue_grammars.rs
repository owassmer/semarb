//! Integration verification wiring `rust/codec` session grammars into the recorder
//! (`grammars::projector_in`, through the compiled catalog) across all registered grammars, real archived
//! fixtures, Rule 5.3(n)(vii) release gating, documented request bounds, and live TLS 1.3 loopback
//! capture with pre-filter continuity, evidenced graph deltas, and replay verification.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{Read as _, Write as _};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::Duration;

use aws_lc_rs::digest::{self as aws_digest};
use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::signature::Ed25519KeyPair;
use base64::engine::general_purpose::{STANDARD, URL_SAFE_NO_PAD};
use base64::Engine as _;
use capture::grammars::{parse_ibkr_contract_spec, pmus_released_observation};
use capture::graph::{hash_key_u64, GraphDelta, ReleasedObservation};
use capture::plan::{
    AllowanceSpec, AuthSpec, CapturePlan, DiskGuard, EntryAuthority, PlanEntry, PlanTapeSettings,
    RootRule, StreamForm, SubscriptionMode, TransportConfig, TransportKind,
};
use capture::statements::{
    ActIntent, HostDiskDecision, HostReadingStatement, PassedOverStatement, CHANNEL_PASSED_OVER,
};
use capture::stream_runner::{FrameProjector, OutboundPayload, SeqField};
use capture::supervisor::{replay_verify, Supervisor};
use capture::{run_record_session, PlanPolicy, RecordRuntime};
use codec::rows_description::LoadedCatalog;
use codec::{coinbase_ws_advanced, ibkr_tws, kalshi_ws_sbe_v1, kalshi_ws_v2, pmus_ws_retail};
use rustls::ServerConnection;
use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use serde_json::Value;
use tape::directory::{self, Next};
use tape::record::{Stamp, What};
use tape::this_run;
use wire::tls::TrustStore;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::SeqCst);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("semarb-desk-grammars-{tag}-{pid}-{n}"));
    if dir.exists() {
        fs::remove_dir_all(&dir).expect("clean prior test dir");
    }
    fs::create_dir_all(&dir).expect("create test dir");
    dir
}

fn fixtures_root() -> PathBuf {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures");
    assert!(
        root.is_dir(),
        "expected archived venue fixtures at {}",
        root.display()
    );
    root
}

fn load_fixture_json(rel: &str) -> Value {
    let path = fixtures_root().join(rel);
    let raw = fs::read_to_string(&path).expect("fixture file readable");
    serde_json::from_str(&raw).expect("fixture wrapper valid JSON")
}

fn payload_bytes(wrapper: &Value) -> Vec<u8> {
    let payload = wrapper.get("payload").expect("wrapper has payload");
    serde_json::to_vec(payload).expect("re-serialize payload")
}

fn payload_b64_bytes(wrapper: &Value) -> Vec<u8> {
    let b64 = wrapper
        .get("payload_b64")
        .and_then(Value::as_str)
        .expect("wrapper has payload_b64");
    STANDARD.decode(b64).expect("valid base64 payload")
}

/// The compiled catalog the recorder is built from.
fn catalog() -> &'static LoadedCatalog {
    static CATALOG: OnceLock<LoadedCatalog> = OnceLock::new();
    CATALOG.get_or_init(|| {
        capture::load_catalog(
            &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/compiled/pure.json"),
        )
        .expect("the compiled catalog")
    })
}

/// An entry's projector, found as the live runtime finds it: by the grammar the catalog states
/// for the entry's origin and channel.
fn projector_for_entry(entry: &PlanEntry) -> Result<Box<dyn FrameProjector>, String> {
    capture::grammars::projector_in(catalog(), entry)
}

fn validate_plan_grammars(plan: &CapturePlan) -> Result<(), String> {
    capture::grammars::validate_plan_in(catalog(), plan)
}

/// The plan the recorder is run on: the file `plans/default.json`, the one copy of it.
fn default_plan() -> CapturePlan {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("plans/default.json");
    let bytes = fs::read(&path).expect("plans/default.json is in the tree");
    CapturePlan::parse_json(&bytes).expect("the plan").0
}

/// The bytes of a publisher's document as archived, found by its key in the sources manifest.
fn source_document(doc_key: &str) -> Vec<u8> {
    let sources = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/sources");
    let manifest: Value =
        serde_json::from_slice(&fs::read(sources.join("manifest.json")).expect("manifest"))
            .expect("manifest is JSON");
    let documents = manifest["documents"].as_array().expect("documents");
    let Some(document) = documents.iter().find(|d| d["doc_key"] == doc_key) else {
        panic!("the manifest has no document {doc_key}");
    };
    fs::read(sources.join(document["file"].as_str().expect("file"))).expect("document bytes")
}

/// A CSV document's header line and its first `rows` data lines, as written.
fn first_rows(doc_key: &str, rows: usize) -> Vec<u8> {
    let bytes = source_document(doc_key);
    let mut out = Vec::new();
    for line in bytes.split_inclusive(|b| *b == b'\n').take(rows + 1) {
        out.extend_from_slice(line);
    }
    out
}

fn entry_for(
    channel: &str,
    transport: TransportKind,
    form: StreamForm,
    root_rule: RootRule,
) -> PlanEntry {
    // The entry is of the origin the catalog's channel of that name is of. A channel the catalog
    // does not hold makes an entry of the origin `unheld`, which has no projector.
    let origins: Vec<&str> = catalog()
        .channels
        .iter()
        .filter(|c| c.channel == channel)
        .filter_map(|c| c.origin.as_deref())
        .collect();
    let origin = match origins.as_slice() {
        [one] => (*one).to_owned(),
        [] => "unheld".to_owned(),
        _ => panic!("the catalog has {} channels named {channel}", origins.len()),
    };
    PlanEntry {
        id: format!("entry_{}", channel.replace('/', "_")),
        origin,
        channel: channel.to_owned(),
        form,
        transport,
        endpoint: "wss://localhost/test".to_owned(),
        connect_addr: "127.0.0.1:443".to_owned(),
        server_name: "localhost".to_owned(),
        allowance_key: "test".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "public".to_owned(),
        },
        root_rule,
        silence_timeout_ms: 15_000,
        refresh_every_secs: None,
        max_subjects_per_connection: None,
        auth: None,
        feed: None,
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        request_headers: BTreeMap::new(),
        grammar_params: BTreeMap::new(),
    }
}

fn read_masked_client_ws_text(io: &mut impl std::io::Read) -> String {
    let mut hdr = [0u8; 2];
    io.read_exact(&mut hdr).expect("read client ws hdr");
    assert_eq!(hdr[0] & 0x0F, 0x1, "expected client text frame");
    assert_ne!(hdr[1] & 0x80, 0, "RFC 6455 client frames must be masked");
    let len_code = hdr[1] & 0x7F;
    let payload_len = match len_code {
        126 => {
            let mut b = [0u8; 2];
            io.read_exact(&mut b).expect("read len16");
            usize::from(u16::from_be_bytes(b))
        }
        127 => {
            let mut b = [0u8; 8];
            io.read_exact(&mut b).expect("read len64");
            usize::try_from(u64::from_be_bytes(b)).expect("fits usize")
        }
        n => usize::from(n),
    };
    let mut mask = [0u8; 4];
    io.read_exact(&mut mask).expect("read ws mask");
    let mut payload = vec![0u8; payload_len];
    io.read_exact(&mut payload).expect("read ws payload");
    for (i, byte) in payload.iter_mut().enumerate() {
        *byte ^= mask[i % 4];
    }
    String::from_utf8(payload).expect("valid utf8 client frame")
}

fn generate_self_signed_tls() -> (Arc<rustls::ServerConfig>, TrustStore) {
    let cert = rcgen::generate_simple_self_signed(vec!["localhost".to_owned()])
        .expect("generate self-signed cert");
    let cert_der_bytes = cert.cert.der().to_vec();
    let cert_der = CertificateDer::from(cert_der_bytes.clone());
    let key_der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(cert.signing_key.serialize_der()));
    let provider = Arc::new(rustls::crypto::aws_lc_rs::default_provider());
    let server_cfg = rustls::ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .expect("tls versions")
        .with_no_client_auth()
        .with_single_cert(vec![cert_der], key_der)
        .expect("server cert");
    let trust = TrustStore::from_der_roots("test-ca", &[cert_der_bytes]).expect("trust store");
    (Arc::new(server_cfg), trust)
}

fn ws_accept_key(client_key: &str) -> String {
    let mut ctx = aws_digest::Context::new(&aws_digest::SHA1_FOR_LEGACY_USE_ONLY);
    ctx.update(client_key.as_bytes());
    ctx.update(b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11");
    STANDARD.encode(ctx.finish().as_ref())
}

fn send_ws_frame(io: &mut impl std::io::Write, opcode: u8, payload: &[u8]) {
    let mut hdr = vec![0x80 | (opcode & 0x0F)];
    if payload.len() < 126 {
        hdr.push(u8::try_from(payload.len()).expect("fits u8"));
    } else if payload.len() <= usize::from(u16::MAX) {
        hdr.push(126);
        hdr.extend_from_slice(
            &u16::try_from(payload.len())
                .expect("fits u16")
                .to_be_bytes(),
        );
    } else {
        hdr.push(127);
        hdr.extend_from_slice(
            &u64::try_from(payload.len())
                .expect("fits u64")
                .to_be_bytes(),
        );
    }
    io.write_all(&hdr).expect("write ws header");
    io.write_all(payload).expect("write ws payload");
    io.flush().expect("flush ws frame");
}

// =================================================================================================
// 1. Default plan resolves every registered grammar & preflight refuses unknown channels
// =================================================================================================

#[test]
fn default_plan_resolves_every_grammar_and_rejects_unknown_channel() {
    let plan = default_plan();
    plan.validate().expect("default_plan must validate");
    validate_plan_grammars(&plan).expect("default_plan grammars must validate");
    for entry in &plan.entries {
        if let Err(err) = projector_for_entry(entry) {
            panic!("entry {:?} ({:?}) failed: {err}", entry.id, entry.channel);
        }
    }

    // Unknown channel is rejected both directly AND during run_record_session preflight with ZERO
    // tape files written!
    let mut bad_plan = CapturePlan {
        plan_version: 1,
        rows_version: "test".to_owned(),
        divisibility_chain: vec![1, 20],
        tape: PlanTapeSettings {
            level: 3,
            segment_bytes: 1024 * 1024,
            mark_every_ms: 2_000,
            hold_bytes: 1024 * 1024,
        },
        disk_guard: DiskGuard {
            free_floor_bytes: 100_000,
            margin_bytes: 100_000,
            check_every_ms: 1_000,
        },
        transport_config: TransportConfig::default(),
        allowances: vec![AllowanceSpec {
            key: "test".to_owned(),
            max_concurrent: 1,
            max_per_window: 10,
            window_ms: 1_000,
        }],
        entries: vec![entry_for(
            "unregistered/fake-venue",
            TransportKind::WebSocketTls,
            StreamForm::Unnumbered,
            RootRule::Whole,
        )],
    };
    assert!(projector_for_entry(&bad_plan.entries[0]).is_err());

    let dir = fresh_temp_dir("unknown-channel-preflight");
    let (plan_bytes, plan_digest) = bad_plan.canonical_bytes_and_digest().expect("plan");
    let runtime = RecordRuntime::live(
        capture::load_catalog(
            &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/compiled/pure.json"),
        )
        .expect("the compiled catalog"),
    )
    .expect("live runtime");
    let res = run_record_session(bad_plan.clone(), plan_bytes, plan_digest, &dir, runtime);
    assert!(res.is_err(), "unregistered channel MUST fail preflight");
    let written = fs::read_dir(&dir).expect("read dir").count();
    assert_eq!(written, 0, "preflight refusal must write ZERO tape files");

    // A channel the catalog holds, under an origin it does not hold it of, has no reader: the
    // NTP stream the recorder once opened under the server's host name is refused, and under
    // the catalog's origin it is read.
    bad_plan.entries[0].channel = "ntp/v4".to_owned();
    bad_plan.entries[0].origin = "time.cloudflare.com".to_owned();
    assert!(projector_for_entry(&bad_plan.entries[0]).is_err());
    bad_plan.entries[0].origin = "cloudflare_ntp".to_owned();
    assert!(projector_for_entry(&bad_plan.entries[0]).is_ok());

    let _ = fs::remove_dir_all(&dir);
}

/// The plan the recorder is run on is the file `plans/default.json`, and every entry of it is
/// held by the compiled catalog. It reads the Polymarket US account as its keeper states it:
/// every account entry is read-only and signed, the balance read is ahead of the history, the
/// history is a paged read, and the private stream's three subscriptions are the publisher's
/// own subscription types. It reads the settled and closed markets of both prediction venues.
#[test]
fn the_plan_is_held_by_the_catalog_and_reads_the_polymarket_us_account() {
    let plan = default_plan();
    validate_plan_grammars(&plan).expect("every entry is held by the catalog");

    let at = |id: &str| -> usize {
        match plan.entries.iter().position(|e| e.id == id) {
            Some(found) => found,
            None => panic!("the default plan has no entry {id}"),
        }
    };
    assert!(at("pmus_rest_account_balances") < at("pmus_rest_portfolio_activities"));
    assert!(at("kalshi_rest_portfolio_balance") < at("kalshi_rest_portfolio_fills"));
    for (id, channel, form) in [
        (
            "kalshi_rest_portfolio_balance",
            "kalshi/trade-api/v2/portfolio/balance",
            StreamForm::Document,
        ),
        (
            "kalshi_rest_portfolio_orders",
            "kalshi/trade-api/v2/portfolio/orders",
            StreamForm::PagedRead,
        ),
        (
            "kalshi_rest_portfolio_fills",
            "kalshi/trade-api/v2/portfolio/fills",
            StreamForm::PagedRead,
        ),
        (
            "kalshi_rest_portfolio_positions",
            "kalshi/trade-api/v2/portfolio/positions",
            StreamForm::PagedRead,
        ),
        (
            "kalshi_rest_portfolio_settlements",
            "kalshi/trade-api/v2/portfolio/settlements",
            StreamForm::PagedRead,
        ),
        (
            "kalshi_ws_fill",
            kalshi_ws_v2::GRAMMAR,
            StreamForm::NumberedPerSubscription,
        ),
        (
            "kalshi_ws_user_orders",
            kalshi_ws_v2::GRAMMAR,
            StreamForm::NumberedPerSubscription,
        ),
        (
            "kalshi_ws_market_positions",
            kalshi_ws_v2::GRAMMAR,
            StreamForm::NumberedPerSubscription,
        ),
    ] {
        let entry = &plan.entries[at(id)];
        assert_eq!(entry.channel, channel, "{id}");
        assert_eq!(entry.form, form, "{id}");
        assert!(
            matches!(entry.authority, EntryAuthority::ReadOnly { .. }),
            "{id} is read-only"
        );
        assert!(entry.auth.is_some(), "{id} is signed");
    }
    for channel in capture::grammars::KALSHI_CURSOR_PAGED_CHANNELS {
        assert!(
            plan.entries
                .iter()
                .any(|e| e.channel == channel && e.form == StreamForm::PagedRead),
            "{channel} is read as a paged read"
        );
    }
    for (id, channel) in [
        ("pmus_rest_account_balances", "pmus/v1/account/balances"),
        (
            "pmus_rest_portfolio_activities",
            "pmus/v1/portfolio/activities",
        ),
        (
            "pmus_rest_portfolio_positions",
            "pmus/v1/portfolio/positions",
        ),
        ("pmus_rest_orders_open", "pmus/v1/orders/open"),
        (
            "pmus_ws_private_account_balance",
            pmus_ws_retail::GRAMMAR_PRIVATE,
        ),
        ("pmus_ws_private_order", pmus_ws_retail::GRAMMAR_PRIVATE),
        ("pmus_ws_private_position", pmus_ws_retail::GRAMMAR_PRIVATE),
    ] {
        let entry = &plan.entries[at(id)];
        assert_eq!(entry.channel, channel, "{id}");
        assert!(
            matches!(entry.authority, EntryAuthority::ReadOnly { .. }),
            "{id} is read-only"
        );
        assert!(entry.auth.is_some(), "{id} is signed");
    }
    // Every entry of the plan is read-only, the accounts' among them.
    for entry in &plan.entries {
        assert!(
            matches!(entry.authority, EntryAuthority::ReadOnly { .. }),
            "{} is read-only",
            entry.id
        );
    }
    for id in [
        "coinbase_rest_accounts",
        "coinbase_rest_cfm_balance_summary",
        "coinbase_rest_cfm_positions",
        "coinbase_rest_transaction_summary",
    ] {
        assert!(plan.entries[at(id)].auth.is_some(), "{id} is signed");
    }
    assert_eq!(
        plan.entries[at("sec_edgar_aapl_assets")]
            .request_headers
            .get("User-Agent")
            .map(String::as_str),
        Some("semarb owassmer1@gmail.com")
    );
    for (id, endpoint) in [
        (
            "kalshi_rest_settled_markets",
            "https://api.elections.kalshi.com/trade-api/v2/markets?status=settled&limit=1000",
        ),
        (
            "pmus_rest_closed_markets",
            "https://api.polymarket.us/v1/markets?closed=true&limit=100",
        ),
    ] {
        let entry = &plan.entries[at(id)];
        assert_eq!(entry.endpoint, endpoint);
        assert_eq!(entry.form, StreamForm::PagedRead);
    }
    // An IBKR entry with the market data feed opens with the session's start alone.
    let mut l1_proj = projector_for_entry(&plan.entries[at("ibkr_tws_l1")]).expect("ibkr l1");
    let l1_opening = l1_proj
        .encode_intent_batch(&ActIntent::Subscribe {
            entry_id: "ibkr_tws_l1".to_owned(),
            subjects: Vec::new(),
        })
        .expect("encode the opening");
    assert_eq!(l1_opening.len(), 1);

    let history = &plan.entries[at("pmus_rest_portfolio_activities")];
    assert_eq!(history.form, StreamForm::PagedRead);
    assert_eq!(
        history.endpoint,
        "https://api.polymarket.us/v1/portfolio/activities?limit=100"
    );

    for (id, subscription_type) in [
        (
            "pmus_ws_private_account_balance",
            "SUBSCRIPTION_TYPE_ACCOUNT_BALANCE",
        ),
        ("pmus_ws_private_order", "SUBSCRIPTION_TYPE_ORDER"),
        ("pmus_ws_private_position", "SUBSCRIPTION_TYPE_POSITION"),
    ] {
        let entry = &plan.entries[at(id)];
        let mut proj = projector_for_entry(entry).expect("pmus private ws");
        let sent = proj
            .encode_intent(&ActIntent::Subscribe {
                entry_id: entry.id.clone(),
                subjects: Vec::new(),
            })
            .expect("encode the subscription");
        let Some(OutboundPayload::WsText(text)) = sent else {
            panic!("{id} sends a text frame");
        };
        let frame: Value = serde_json::from_str(&text).expect("the frame is JSON");
        let types: Vec<&str> = frame
            .get("subscribe")
            .and_then(|s| s.get("subscriptionType"))
            .and_then(Value::as_str)
            .into_iter()
            .collect();
        assert_eq!(types, vec![subscription_type], "{id}: {text}");
    }
}

// =================================================================================================
// 2. Every registered grammar adapter projects real archived venue fixtures cleanly
// =================================================================================================

#[test]
fn all_registered_grammars_project_real_archived_venue_fixtures() {
    // --- 1. Kalshi WS v2 JSON ---
    {
        let entry = entry_for(
            kalshi_ws_v2::GRAMMAR,
            TransportKind::WebSocketTls,
            StreamForm::NumberedPerSubscription,
            RootRule::HashMod {
                key_domain: "kalshi.market_ticker".to_owned(),
                modulus: 20,
                remainder: 0,
            },
        );
        let mut proj = projector_for_entry(&entry).expect("kalshi ws v2");

        // Subscribed ack sets active sid so subsequent Subscribe uses update_subscription.
        let sub_ack = load_fixture_json("kalshi/ws_subscribed_ack.json");
        let p_ack = proj.project_bytes(&payload_bytes(&sub_ack));
        assert!(p_ack.subscription_id.is_some());

        let ob = load_fixture_json("kalshi/orderbook_delta.json");
        let p_ob = proj.project_bytes(&payload_bytes(&ob));
        assert!(matches!(p_ob.seq, SeqField::Number(_)));
        assert!(p_ob.subscription_id.is_some());
        assert!(p_ob.subject_key.is_some());

        // MVE lifecycle emits deduplicated DBSP graph deltas (2nd identical frame emits 0).
        let mve = load_fixture_json("kalshi/mve_lifecycle_determined.json");
        let mve_bytes = payload_bytes(&mve);
        let p_mve1 = proj.project_bytes(&mve_bytes);
        assert!(
            !p_mve1.graph_deltas.is_empty(),
            "expected MVE lifecycle graph deltas"
        );
        let p_mve2 = proj.project_bytes(&mve_bytes);
        assert!(
            p_mve2.graph_deltas.is_empty(),
            "DeltaDeduper must suppress duplicate node/edge re-insertion"
        );

        // Encode UpdateSubscription add/delete once sid is established.
        let out = proj
            .encode_intent(&ActIntent::Subscribe {
                entry_id: entry.id.clone(),
                subjects: vec!["KXBTC15M-26DEC07".to_owned()],
            })
            .expect("encode add_markets");
        assert!(
            matches!(out, Some(OutboundPayload::WsText(s)) if s.contains("update_subscription"))
        );
    }

    // --- 2. Kalshi WS SBE v1 ---
    {
        let entry = entry_for(
            kalshi_ws_sbe_v1::GRAMMAR,
            TransportKind::WebSocketTls,
            StreamForm::NumberedPerSubscription,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("kalshi sbe v1");
        let sbe_ob = load_fixture_json("kalshi/sbe_orderbook_delta.json");
        let p_ob = proj.project_bytes(&payload_b64_bytes(&sbe_ob));
        assert!(p_ob.subscription_id.is_some());
        assert!(matches!(p_ob.seq, SeqField::Number(_)));

        let sbe_trade = load_fixture_json("kalshi/sbe_trade.json");
        let p_trade = proj.project_bytes(&payload_b64_bytes(&sbe_trade));
        assert!(p_trade.subscription_id.is_some());
    }

    // --- 3. Kalshi REST v2 ---
    {
        let entry = entry_for(
            "kalshi/trade-api/v2/markets",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("kalshi rest v2");
        let mkt = load_fixture_json("kalshi/rest_market_catalog.json");
        // The fixture is the page as Kalshi sent it, with its own cursor.
        let page_bytes = payload_bytes(&mkt);
        let cursor = mkt
            .get("payload")
            .and_then(|p| p.get("cursor"))
            .and_then(Value::as_str)
            .expect("the page states its cursor");
        let p_empty = proj.project_bytes(&page_bytes);
        assert_eq!(p_empty.seq, SeqField::Unreadable);
        assert_eq!(p_empty.next_cursor, None);
        let p = proj.project_response("/trade-api/v2/markets?limit=1000", &page_bytes);
        assert_eq!(p.seq, SeqField::Unsequenced);
        assert_eq!(
            p.next_cursor,
            Some(format!("/trade-api/v2/markets?limit=1000&cursor={cursor}"))
        );

        // Kalshi's account pages, as Kalshi sent them. Its reference: "Pass the cursor exactly
        // as it was returned, and stop when the returned `cursor` is empty." The fills page
        // states a cursor and is read on from; the positions page states an empty one and is
        // the last; a reply that states no cursor is not a page of the endpoint.
        let fills = load_fixture_json("kalshi/account/rest_portfolio_fills.json");
        let fills_cursor = fills
            .get("payload")
            .and_then(|p| p.get("cursor"))
            .and_then(Value::as_str)
            .expect("the fills page states its cursor");
        assert!(!fills_cursor.is_empty());
        let fills_entry = entry_for(
            "kalshi/trade-api/v2/portfolio/fills",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut fills_proj = projector_for_entry(&fills_entry).expect("kalshi fills");
        let target = "/trade-api/v2/portfolio/fills?limit=2";
        let on = fills_proj.project_response(target, &payload_bytes(&fills));
        assert_eq!(on.seq, SeqField::Unsequenced);
        assert_eq!(
            on.next_cursor,
            Some(format!("{target}&cursor={fills_cursor}"))
        );
        let none = fills_proj.project_response(target, br#"{"fills":[]}"#);
        assert_eq!(none.seq, SeqField::Unreadable);
        assert_eq!(none.next_cursor, None);

        let positions = load_fixture_json("kalshi/account/rest_portfolio_positions.json");
        let positions_entry = entry_for(
            "kalshi/trade-api/v2/portfolio/positions",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut positions_proj = projector_for_entry(&positions_entry).expect("kalshi positions");
        let last = positions_proj.project_response(
            "/trade-api/v2/portfolio/positions?limit=2",
            &payload_bytes(&positions),
        );
        assert_eq!(last.seq, SeqField::Unsequenced);
        assert_eq!(last.next_cursor, None);
    }

    // --- 4. Polymarket US Retail WS (Rule 5.3(n)(vii) + combo_leg edges + 100-slug bound) ---
    {
        let entry = entry_for(
            pmus_ws_retail::GRAMMAR_PRIVATE,
            TransportKind::WebSocketTls,
            StreamForm::Unnumbered,
            RootRule::HashMod {
                key_domain: "pmus.combo_symbol".to_owned(),
                modulus: 2_000,
                remainder: 0,
            },
        );
        let mut proj = projector_for_entry(&entry).expect("pmus private ws");

        let rfq_closed = load_fixture_json("polymarket-us/rfq_closed.json");
        let rfq_closed_bytes = payload_bytes(&rfq_closed);
        let p_closed = proj.project_bytes(&rfq_closed_bytes);
        assert!(p_closed.subject_key.is_some());
        assert!(
            p_closed.graph_deltas.iter().any(|d| matches!(
                d,
                GraphDelta::PullEdge { relation, .. } if relation == "combo_leg"
            )),
            "expected combo_leg pull edges from rfqClosed"
        );
        let codec_closed = pmus_ws_retail::decode(&rfq_closed_bytes).expect("decode rfqClosed");
        let released = pmus_released_observation(&codec_closed, 1_700_000_000);
        assert!(
            matches!(released, Some(ReleasedObservation::ClosedRequest { ref legs, .. }) if !legs.is_empty()),
            "rfqClosed MUST produce Rule 5.3(n)(vii)-clean ReleasedObservation"
        );

        let rfq_created = load_fixture_json("polymarket-us/rfq_created.json");
        let codec_created =
            pmus_ws_retail::decode(&payload_bytes(&rfq_created)).expect("decode rfqCreated");
        assert!(
            pmus_released_observation(&codec_created, 1_700_000_000).is_none(),
            "live rfqCreated MUST NEVER produce a ChosenLegSet ReleasedObservation (Rule 5.3(n)(vii))"
        );

        // Markets WS enforces plan-configured `max_subjects_per_connection` (zero compile-time cliff).
        let mut mkt_entry = entry_for(
            pmus_ws_retail::GRAMMAR_MARKETS,
            TransportKind::WebSocketTls,
            StreamForm::Unnumbered,
            RootRule::Whole,
        );
        mkt_entry.max_subjects_per_connection = Some(pmus_ws_retail::MAX_SLUGS_PER_SUB);
        let mut mkt_proj = projector_for_entry(&mkt_entry).expect("pmus markets ws");
        let too_many: Vec<String> = (0..101).map(|i| format!("slug-{i}")).collect();
        assert!(
            mkt_proj
                .encode_intent(&ActIntent::Subscribe {
                    entry_id: mkt_entry.id.clone(),
                    subjects: too_many,
                })
                .is_err(),
            "PMUS WS >100 explicit slugs MUST be refused when plan sets max_subjects_per_connection=100"
        );
    }

    // --- 5. Polymarket US Retail REST ---
    {
        let entry = entry_for(
            "pmus/v1/markets",
            TransportKind::Http1Tls,
            StreamForm::Document,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("pmus rest");
        let slug_doc = load_fixture_json("polymarket-us/rest_market_slug_resolved.json");
        let p = proj.project_bytes(&payload_bytes(&slug_doc));
        assert!(!p.graph_deltas.is_empty());

        // A page of activities, as Polymarket US sent it: `eof` false and a `nextCursor`. The
        // next read is the same target with that cursor as `cursor`, as the publisher's OpenAPI
        // says. The page that says `eof` is followed by nothing. A reply that is not the page
        // the schema describes (no `eof`, not the last and no cursor, no `activities`, not
        // JSON) is not read on from. Which reply a stream carries is its entry's channel, the
        // endpoint: the same page on the markets endpoint's stream is no activities page.
        let acts = load_fixture_json("polymarket-us/account/rest_portfolio_activities.json");
        let stated = acts
            .get("payload")
            .and_then(|p| p.get("nextCursor"))
            .and_then(Value::as_str)
            .expect("the page states its next cursor");
        let acts_entry = entry_for(
            capture::grammars::PMUS_ACTIVITIES_CHANNEL,
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut acts_proj = projector_for_entry(&acts_entry).expect("pmus activities");
        let first =
            acts_proj.project_response("/v1/portfolio/activities?limit=2", &payload_bytes(&acts));
        assert_eq!(first.seq, SeqField::Unsequenced);
        assert_eq!(
            first.next_cursor,
            Some(format!("/v1/portfolio/activities?limit=2&cursor={stated}"))
        );
        let last = acts_proj.project_response(
            "/v1/portfolio/activities?limit=2",
            br#"{"activities":[],"eof":true,"nextCursor":""}"#,
        );
        assert_eq!(last.seq, SeqField::Unsequenced);
        assert_eq!(last.next_cursor, None);
        let lost = acts_proj.project_response(
            "/v1/portfolio/activities?limit=2",
            br#"{"activities":[],"eof":false,"nextCursor":""}"#,
        );
        assert_eq!(lost.seq, SeqField::Unreadable);
        assert_eq!(lost.next_cursor, None);
        for not_the_page in [
            br#"{"activities":[],"nextCursor":"c"}"#.as_slice(),
            br#"{"eof":false,"nextCursor":"c"}"#.as_slice(),
            br#"{"activities":[],"eof":"no","nextCursor":"c"}"#.as_slice(),
            b"not json".as_slice(),
        ] {
            let refused =
                acts_proj.project_response("/v1/portfolio/activities?limit=2", not_the_page);
            assert_eq!(refused.seq, SeqField::Unreadable);
            assert_eq!(refused.next_cursor, None);
        }
        let markets_entry = entry_for(
            "pmus/v1/markets",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut markets_proj = projector_for_entry(&markets_entry).expect("pmus markets");
        let elsewhere = markets_proj
            .project_response("/v1/markets?closed=false&limit=2", &payload_bytes(&acts));
        assert_eq!(elsewhere.next_cursor, None);
    }

    // --- 6. IBKR TWS API (v228 protobuf + v187 text + ReqMktDepth encoding) ---
    {
        let entry = entry_for(
            ibkr_tws::GRAMMAR,
            TransportKind::TwsTcp,
            StreamForm::RequestScopedCallbacks,
            RootRule::RotatingSlots {
                max_slots: 3,
                dwell_secs: 60,
            },
        );
        let mut proj_v228 = projector_for_entry(&entry).expect("ibkr tws v228");
        let hs228 = load_fixture_json("ibkr/tws_v228_handshake.json");
        let p_hs = proj_v228.project_bytes(&payload_b64_bytes(&hs228));
        assert_eq!(p_hs.subscription_id.as_deref(), Some("handshake"));

        let depth = load_fixture_json("ibkr/tws_v228_mkt_depth.json");
        let p_depth = proj_v228.project_bytes(&payload_b64_bytes(&depth));
        assert!(p_depth.subscription_id.is_some());

        let encoded = proj_v228
            .encode_intent(&ActIntent::RotateDepthSlot {
                entry_id: entry.id.clone(),
                slot: 0,
                cancel_subject: None,
                request_subject: "conid:751234567@FORECASTX".to_owned(),
            })
            .expect("encode ReqMktDepth");
        assert!(matches!(encoded, Some(OutboundPayload::TwsUnit(ref b)) if b.len() > 4));

        // Orthogonal multi-asset IBKR contract parsing (zero hardcoded ForecastEx narrowing and
        // zero silent SMART/USD fallback on malformed descriptors!).
        let opt = parse_ibkr_contract_spec("XSP:OPT:SMART:USD").expect("XSP opt");
        assert_eq!(opt.symbol.as_deref(), Some("XSP"));
        assert_eq!(opt.sec_type.as_deref(), Some("OPT"));
        assert_eq!(opt.exchange.as_deref(), Some("SMART"));
        let fut = parse_ibkr_contract_spec("ZQ:FUT:CBOT:USD").expect("ZQ fut");
        assert_eq!(fut.symbol.as_deref(), Some("ZQ"));
        assert_eq!(fut.exchange.as_deref(), Some("CBOT"));
        let fx = parse_ibkr_contract_spec("conid:751234567@FORECASTX").expect("FORECASTX conid");
        assert_eq!(fx.con_id, Some(751_234_567));
        assert_eq!(fx.exchange.as_deref(), Some("FORECASTX"));
        assert!(
            parse_ibkr_contract_spec("conid:bad_id@FORECASTX").is_err(),
            "malformed conid must refuse"
        );
        assert!(
            parse_ibkr_contract_spec("XSP:OPT").is_err(),
            "incomplete IBKR tuple must refuse"
        );
        assert!(
            parse_ibkr_contract_spec("conid:123@").is_err(),
            "empty exchange must refuse"
        );
        // Corrupt binary TWS frame must report SeqField::Unreadable (never silent Unsequenced).
        let corrupt_tws = proj_v228.project_bytes(&[0x00, 0x00, 0x03, 0xE7]);
        assert_eq!(corrupt_tws.seq, SeqField::Unreadable);

        // Legacy v187 text handshake + frame also project cleanly.
        let mut proj_v187 = projector_for_entry(&entry).expect("ibkr tws v187");
        let hs187 = load_fixture_json("ibkr/tws_v187_handshake.json");
        let _ = proj_v187.project_bytes(&payload_b64_bytes(&hs187));
        let f0 = load_fixture_json("ibkr/tws_v187_frame_0.json");
        let p_f0 = proj_v187.project_bytes(&payload_b64_bytes(&f0));
        assert_eq!(p_f0.seq, SeqField::Unsequenced);
    }

    // --- 7. Coinbase Advanced Trade WS (public + user + plan-driven L2 subject bound) ---
    {
        let mut entry = entry_for(
            coinbase_ws_advanced::GRAMMAR_PUBLIC,
            TransportKind::WebSocketTls,
            StreamForm::NumberedPerConnection,
            RootRule::HashMod {
                key_domain: "coinbase.product_id".to_owned(),
                modulus: 20,
                remainder: 0,
            },
        );
        entry.max_subjects_per_connection =
            Some(coinbase_ws_advanced::MAX_LEVEL2_PRODUCTS_PER_SESSION);
        let mut proj = projector_for_entry(&entry).expect("coinbase ws public");
        let hb = load_fixture_json("coinbase/ws_heartbeat.json");
        let p_hb = proj.project_bytes(&payload_bytes(&hb));
        assert_eq!(p_hb.subscription_id.as_deref(), Some("connection"));
        assert_eq!(p_hb.seq, SeqField::Number(31));

        let l2 = load_fixture_json("coinbase/ws_l2_snapshot_cde.json");
        let p_l2 = proj.project_bytes(&payload_bytes(&l2));
        assert!(matches!(p_l2.seq, SeqField::Number(_)));
        assert!(p_l2.subject_key.is_some());

        let too_many: Vec<String> = (0..26).map(|i| format!("PROD-{i}-USD")).collect();
        assert!(
            proj.encode_intent(&ActIntent::Subscribe {
                entry_id: entry.id.clone(),
                subjects: too_many,
            })
            .is_err(),
            "Coinbase L2 >25 products MUST be refused when plan sets max_subjects_per_connection=25"
        );

        let user_entry = entry_for(
            coinbase_ws_advanced::GRAMMAR_USER,
            TransportKind::WebSocketTls,
            StreamForm::NumberedPerConnection,
            RootRule::Whole,
        );
        let mut user_proj = projector_for_entry(&user_entry).expect("coinbase ws user");
        assert!(user_proj
            .encode_intent(&ActIntent::Subscribe {
                entry_id: user_entry.id.clone(),
                subjects: Vec::new(),
            })
            .is_err());
    }

    // --- 8. Coinbase REST v3 ---
    {
        let entry = entry_for(
            "coinbase/api/v3/brokerage/market/products",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("coinbase rest v3");
        // Coinbase's accounts page, as Coinbase sent it: `has_next` and a `cursor`. The page
        // that says there is no next one is the last; a reply without `has_next` is not the
        // page.
        let accounts = load_fixture_json("coinbase/account/rest_accounts.json");
        let accounts_cursor = accounts
            .get("payload")
            .and_then(|p| p.get("cursor"))
            .and_then(Value::as_str)
            .expect("the accounts page states its cursor");
        let accounts_entry = entry_for(
            capture::grammars::COINBASE_ACCOUNTS_CHANNEL,
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut accounts_proj = projector_for_entry(&accounts_entry).expect("coinbase accounts");
        let accounts_target = "/api/v3/brokerage/accounts?limit=3";
        let more = accounts_proj.project_response(accounts_target, &payload_bytes(&accounts));
        assert_eq!(more.seq, SeqField::Unsequenced);
        assert_eq!(
            more.next_cursor,
            Some(format!("{accounts_target}&cursor={accounts_cursor}"))
        );
        let done = accounts_proj.project_response(
            accounts_target,
            br#"{"accounts":[],"has_next":false,"cursor":"","size":0}"#,
        );
        assert_eq!(done.seq, SeqField::Unsequenced);
        assert_eq!(done.next_cursor, None);
        let not_it = accounts_proj.project_response(accounts_target, br#"{"accounts":[]}"#);
        assert_eq!(not_it.seq, SeqField::Unreadable);

        let cde = load_fixture_json("coinbase/rest_product_cde_future.json");
        let p = proj.project_bytes(&payload_bytes(&cde));
        assert!(p.graph_deltas.iter().any(|d| matches!(
            d,
            GraphDelta::Node { id, weight: 1 } if id == "coinbase.product_id:BIP-20DEC30-CDE"
        )));
    }

    // --- 9. CME Group Anonymous FTP CSV: the event contracts file as archived ---
    {
        let entry = entry_for(
            "cmegroup/fprf-ftp",
            TransportKind::FtpPassive,
            StreamForm::Document,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("cme ftp");
        let cme_csv = first_rows("cme_ftp_event_contracts_20261204", 1);
        let p = proj.project_bytes(&cme_csv);
        assert!(p.graph_deltas.iter().any(|d| matches!(
            d,
            GraphDelta::Node { id, weight: 1 } if id == "cme.gbx_id:42281364"
        )));
    }
}

// =================================================================================================
// 3. End-to-end TLS loopback `desk record` with real `KalshiWsV2Projector` + HashMod + replay
// =================================================================================================

#[test]
fn end_to_end_live_loopback_desk_record_with_kalshi_ws_v2_grammar() {
    let dir = fresh_temp_dir("e2e-kalshi-ws-v2");
    let (server_cfg, trust) = generate_self_signed_tls();
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ws loopback");
    let addr = listener.local_addr().expect("addr");

    // Choose two real-format tickers falling into opposite mod-2 hash classes!
    let mut ticker_in = String::new();
    let mut ticker_out = String::new();
    for i in 0..100 {
        let candidate = format!("KXMVE-TEST-{i}");
        if hash_key_u64(&candidate) % 2 == 0 && ticker_in.is_empty() {
            ticker_in = candidate;
        } else if hash_key_u64(&candidate) % 2 == 1 && ticker_out.is_empty() {
            ticker_out = candidate;
        }
        if !ticker_in.is_empty() && !ticker_out.is_empty() {
            break;
        }
    }
    assert!(!ticker_in.is_empty() && !ticker_out.is_empty());

    let ticker_in_s = ticker_in.clone();
    let ticker_out_s = ticker_out.clone();
    let server_handle = thread::spawn(move || {
        let (tcp, _) = listener.accept().expect("accept ws");
        let conn = ServerConnection::new(server_cfg).expect("tls");
        let mut tls = rustls::StreamOwned::new(conn, tcp);

        // RFC 6455 HTTP/1.1 Upgrade handshake.
        let mut req_buf = Vec::new();
        let mut tmp = [0u8; 2048];
        while !req_buf.windows(4).any(|w| w == b"\r\n\r\n") {
            let n = tls.read(&mut tmp).expect("read upgrade");
            assert!(n > 0);
            req_buf.extend_from_slice(&tmp[..n]);
        }
        let req_str = String::from_utf8(req_buf).expect("utf8");
        let key = req_str
            .lines()
            .find_map(|l| {
                let (name, val) = l.split_once(':')?;
                if name.eq_ignore_ascii_case("sec-websocket-key") {
                    Some(val.trim().to_owned())
                } else {
                    None
                }
            })
            .expect("Sec-WebSocket-Key");
        let accept = ws_accept_key(&key);
        let resp = format!(
            "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n\r\n"
        );
        tls.write_all(resp.as_bytes()).expect("write 101");
        tls.flush().expect("flush 101");

        // 0. Wait for the recorder's real authorized `subscribe` frame before releasing any data!
        let sub_text = read_masked_client_ws_text(&mut tls);
        let sub_json: Value = serde_json::from_str(&sub_text).expect("valid subscribe JSON");
        assert_eq!(
            sub_json.get("cmd").and_then(Value::as_str),
            Some("subscribe")
        );
        assert_eq!(sub_json.get("id").and_then(Value::as_u64), Some(1));
        assert_eq!(
            sub_json
                .get("params")
                .and_then(|p| p.get("channels"))
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(Value::as_str),
            Some("market_lifecycle_v2")
        );

        // 1. Correlated `subscribed` ack (`id: 1, sid: 7`).
        let f0 = r#"{"id":1,"type":"subscribed","msg":{"channel":"market_lifecycle_v2","sid":7}}"#;
        send_ws_frame(&mut tls, 0x1, f0.as_bytes());

        // 2. seq 1: in-class market_lifecycle_v2 created frame (KEPT + emits DBSP graph_delta!).
        let f1 = serde_json::json!({
            "type": "market_lifecycle_v2",
            "sid": 7,
            "seq": 1,
            "msg": {
                "event_type": "created",
                "market_ticker": ticker_in_s,
                "open_ts": 1796609008,
                "additional_metadata": {
                    "event_ticker": "KXEVT-LIVE-1"
                }
            }
        })
        .to_string();
        send_ws_frame(&mut tls, 0x1, f1.as_bytes());

        // 3. seq 2: out-of-class orderbook_delta (PASSED OVER, continuity preserved!).
        let f2 = serde_json::json!({
            "type": "orderbook_delta",
            "sid": 7,
            "seq": 2,
            "msg": {
                "market_ticker": ticker_out_s,
                "price": 50,
                "delta": 10,
                "side": "yes"
            }
        })
        .to_string();
        send_ws_frame(&mut tls, 0x1, f2.as_bytes());

        // 4. seq 3: in-class orderbook_delta (KEPT, proves unit-step continuity across passed-over seq 2!).
        let f3 = serde_json::json!({
            "type": "orderbook_delta",
            "sid": 7,
            "seq": 3,
            "msg": {
                "market_ticker": ticker_in_s,
                "price": 51,
                "delta": 5,
                "side": "yes"
            }
        })
        .to_string();
        send_ws_frame(&mut tls, 0x1, f3.as_bytes());

        // Wait cleanly for client Close on orderly stop.
        let _ = tls.sock.set_read_timeout(Some(Duration::from_secs(3)));
        let mut drain = [0u8; 256];
        let _ = tls.read(&mut drain);
    });

    let plan = CapturePlan {
        plan_version: 1,
        rows_version: "2026-12-07-test".to_owned(),
        divisibility_chain: vec![1, 2],
        tape: PlanTapeSettings {
            level: 3,
            segment_bytes: 16 * 1024 * 1024,
            mark_every_ms: 2_000,
            hold_bytes: 16 * 1024 * 1024,
        },
        disk_guard: DiskGuard {
            free_floor_bytes: 600 * 1024 * 1024,
            margin_bytes: 200 * 1024 * 1024,
            check_every_ms: 100,
        },
        transport_config: TransportConfig::default(),
        allowances: vec![AllowanceSpec {
            key: "kalshi_ws".to_owned(),
            max_concurrent: 4,
            max_per_window: 100,
            window_ms: 60_000,
        }],
        entries: vec![PlanEntry {
            id: "kalshi_ws_mve_test".to_owned(),
            origin: "kalshi".to_owned(),
            channel: kalshi_ws_v2::GRAMMAR.to_owned(),
            form: StreamForm::NumberedPerSubscription,
            transport: TransportKind::WebSocketTls,
            endpoint: format!("wss://localhost:{}/trade-api/ws/v2", addr.port()),
            connect_addr: addr.to_string(),
            server_name: "localhost".to_owned(),
            allowance_key: "kalshi_ws".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "kalshi-read".to_owned(),
            },
            root_rule: RootRule::HashMod {
                key_domain: "kalshi.market_ticker".to_owned(),
                modulus: 2,
                remainder: 0,
            },
            silence_timeout_ms: 5_000,
            refresh_every_secs: None,
            max_subjects_per_connection: None,
            auth: None,
            feed: Some("market_lifecycle_v2".to_owned()),
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        }],
    };
    let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");

    let runtime = RecordRuntime {
        trust,
        clock: Arc::new(this_run::now),
        max_duration: Some(Duration::from_millis(350)),
        disk_probe: Box::new(|path, guard| {
            Ok(HostReadingStatement {
                volume_path: path.display().to_string(),
                free_bytes: 10_000_000_000,
                floor_bytes: guard.free_floor_bytes,
                margin_bytes: guard.margin_bytes,
                decision: HostDiskDecision::Continue,
            })
        }),
        projector_factory: Box::new(projector_for_entry),
    };

    let summary =
        run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
    server_handle.join().expect("ws server joined");
    assert!(!summary.tape_shut_seen);

    // Verify pre-filter continuity recorded 1 passed-over frame with 0 non-unit steps & 0 unreadable seqs!
    let mut reader = directory::Reader::open(&dir);
    let mut passed_over_stmts = Vec::new();
    loop {
        match reader.next_item().expect("read tape") {
            Next::Record(rec) => {
                if let What::Stated { channel, bytes, .. } = &rec.what {
                    if channel == CHANNEL_PASSED_OVER {
                        passed_over_stmts
                            .push(PassedOverStatement::decode(bytes).expect("decode passed_over"));
                    }
                }
            }
            Next::Marked { .. } => {}
            Next::End(_) => break,
        }
    }
    assert!(
        !passed_over_stmts.is_empty(),
        "expected capture/passed_over for filtered Kalshi frame"
    );
    let total_passed: u64 = passed_over_stmts.iter().map(|s| s.frames_passed_over).sum();
    let total_non_unit: u64 = passed_over_stmts
        .iter()
        .flat_map(|s| s.spans.iter())
        .map(|sp| sp.non_unit_steps)
        .sum();
    let total_unreadable: u64 = passed_over_stmts
        .iter()
        .flat_map(|s| s.spans.iter())
        .map(|sp| sp.unreadable_seq_count)
        .sum();
    assert_eq!(total_passed, 1, "expected exactly 1 passed-over frame");
    assert_eq!(
        total_non_unit, 0,
        "unit-step continuity across passed-over seq 2"
    );
    assert_eq!(total_unreadable, 0);

    // Recovered graph from tape contains the real Kalshi market node & pull edge (`market_event`)!
    let recovered = Supervisor::recover_from_tape(&dir).expect("recover kalshi ws tape");
    let expected_node = format!("kalshi.market_ticker:{ticker_in}");
    assert!(
        recovered.graph().has_node(&expected_node),
        "expected Kalshi market node {expected_node:?} in recovered graph"
    );
    let roots: BTreeSet<String> = [expected_node].into_iter().collect();
    let cl = recovered.graph().closure_of(&roots);
    assert!(
        cl.reached.contains("kalshi.event_ticker:KXEVT-LIVE-1"),
        "expected bidirectional closure to reach parent event_ticker, got {:?}",
        cl.reached
    );

    // Verify BOTH OpenStream and Subscribe acts were issued and Subscribe settled cleanly via
    // correlated `id: 1` ack after real What::Sent bytes left!
    let subscribe_attempt = recovered
        .attempts()
        .values()
        .find(|a| matches!(a.act.intent, ActIntent::Subscribe { .. }))
        .expect("expected durable Subscribe act after Connected");
    assert!(
        !subscribe_attempt.unresolved_external_effect,
        "correlated subscribed ack (id=1) MUST settle the Subscribe attempt"
    );

    // Full read-trace & completeness replay passes with ZERO mismatches!
    let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay kalshi ws");
    assert!(
        replay.mismatches.is_empty(),
        "kalshi ws replay mismatches: {:?}",
        replay.mismatches
    );

    let _ = fs::remove_dir_all(&dir);
}

// =================================================================================================
// 4. Wave 2 grammar fixes: Rule 5.3(n)(vii) isolation, plan-driven params, IBKR multi-subject &
//    distinct client_id, PMUS/Coinbase/ForecastEx S3 pagination, primary sources, & CME FTP NLST
// =================================================================================================

#[test]
fn wave2_grammar_fixes_primary_sources_and_ftp_nlst_loopback() {
    // 1. Rule 5.3(n)(vii) isolation: `rfqCreated` MUST emit 0 DBSP graph deltas (only `rfqClosed`
    //    may emit `combo_leg`), and corrupt JSON emits `SeqField::Unreadable`.
    {
        let entry = entry_for(
            pmus_ws_retail::GRAMMAR_PRIVATE,
            TransportKind::WebSocketTls,
            StreamForm::Unnumbered,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("pmus private ws");
        let rfq_created = load_fixture_json("polymarket-us/rfq_created.json");
        let p_created = proj.project_bytes(&payload_bytes(&rfq_created));
        assert!(
            p_created.graph_deltas.is_empty(),
            "Rule 5.3(n)(vii): rfqCreated MUST NOT emit DBSP graph deltas, got {:?}",
            p_created.graph_deltas
        );
        let p_bad = proj.project_bytes(b"{not valid json");
        assert_eq!(p_bad.seq, SeqField::Unreadable);
    }

    // 2. Plan-driven `grammar_params`: `responses_debounced` + `"books"` alias on PMUS WS,
    //    plan-driven `max_subjects_per_connection` enforcement, and Kalshi `update_interval_ms`
    //    (`0`, `100`, `1000` accepted; `50` rejected by grammar validation, NOT generic `plan.rs`!).
    {
        let mut pmus_entry = entry_for(
            pmus_ws_retail::GRAMMAR_MARKETS,
            TransportKind::WebSocketTls,
            StreamForm::Unnumbered,
            RootRule::Whole,
        );
        pmus_entry.feed = Some("books".to_owned());
        pmus_entry
            .grammar_params
            .insert("responses_debounced".to_owned(), serde_json::json!(false));
        let mut pmus_proj = projector_for_entry(&pmus_entry).expect("pmus books");
        let encoded = pmus_proj
            .encode_intent(&ActIntent::Subscribe {
                entry_id: pmus_entry.id.clone(),
                subjects: vec!["btc-up-or-down".to_owned()],
            })
            .expect("encode pmus books");
        let OutboundPayload::WsText(pmus_text) = encoded.expect("ws text") else {
            panic!("expected WsText");
        };
        let pmus_json: Value = serde_json::from_str(&pmus_text).expect("valid pmus json");
        assert_eq!(
            pmus_json
                .get("subscribe")
                .and_then(|s| s.get("responsesDebounced")),
            None,
            "responses_debounced=false must omit responsesDebounced"
        );
        pmus_entry
            .grammar_params
            .insert("responses_debounced".to_owned(), serde_json::json!(true));
        pmus_entry.max_subjects_per_connection = Some(2);
        let mut pmus_proj_deb = projector_for_entry(&pmus_entry).expect("pmus books debounced");
        let encoded_deb = pmus_proj_deb
            .encode_intent(&ActIntent::Subscribe {
                entry_id: pmus_entry.id.clone(),
                subjects: vec!["btc-up-or-down".to_owned(), "eth-up-or-down".to_owned()],
            })
            .expect("encode 2 subjects within plan bound");
        let OutboundPayload::WsText(pmus_text_deb) = encoded_deb.expect("ws text") else {
            panic!("expected WsText");
        };
        let pmus_json_deb: Value = serde_json::from_str(&pmus_text_deb).expect("valid pmus json");
        assert_eq!(
            pmus_json_deb
                .get("subscribe")
                .and_then(|s| s.get("responsesDebounced"))
                .and_then(Value::as_bool),
            Some(true)
        );
        // 3 subjects fails plan-driven `max_subjects_per_connection = Some(2)`:
        assert!(
            pmus_proj_deb
                .encode_intent(&ActIntent::Subscribe {
                    entry_id: pmus_entry.id.clone(),
                    subjects: vec!["a".to_owned(), "b".to_owned(), "c".to_owned()],
                })
                .is_err(),
            "3 subjects must exceed plan max_subjects_per_connection=2"
        );
        // Unbounded plan (`max_subjects_per_connection = None`) encodes 150 subjects cleanly:
        pmus_entry.max_subjects_per_connection = None;
        let mut pmus_unbounded = projector_for_entry(&pmus_entry).expect("pmus unbounded");
        let many: Vec<String> = (0..150).map(|i| format!("slug-{i}")).collect();
        assert!(
            pmus_unbounded
                .encode_intent(&ActIntent::Subscribe {
                    entry_id: pmus_entry.id.clone(),
                    subjects: many,
                })
                .is_ok(),
            "unbounded plan must not hit hardcoded codec subject cliff"
        );

        let mut kalshi_entry = entry_for(
            "kalshi/trade-api/ws/v2;use_yes_price=true",
            TransportKind::WebSocketTls,
            StreamForm::NumberedPerSubscription,
            RootRule::Whole,
        );
        kalshi_entry.feed = Some("orderbook_delta".to_owned());
        kalshi_entry
            .grammar_params
            .insert("update_interval_ms".to_owned(), serde_json::json!(0));
        kalshi_entry
            .grammar_params
            .insert("use_yes_price".to_owned(), serde_json::json!(true));
        let mut kalshi_proj = projector_for_entry(&kalshi_entry).expect("kalshi ms0");
        let k_out = kalshi_proj
            .encode_intent(&ActIntent::Subscribe {
                entry_id: kalshi_entry.id.clone(),
                subjects: vec!["KXBTC-TEST".to_owned()],
            })
            .expect("encode kalshi ms0");
        let OutboundPayload::WsText(k_text) = k_out.expect("ws text") else {
            panic!("expected WsText");
        };
        let k_json: Value = serde_json::from_str(&k_text).expect("valid kalshi json");
        assert_eq!(
            k_json
                .get("params")
                .and_then(|p| p.get("update_interval_ms"))
                .and_then(Value::as_u64),
            Some(0)
        );
        assert_eq!(
            k_json
                .get("params")
                .and_then(|p| p.get("use_yes_price"))
                .and_then(Value::as_bool),
            Some(true)
        );
        // Missing `;use_yes_price=...` on an orderbook_delta entry MUST be refused at preflight.
        let mut unannotated_ob = kalshi_entry.clone();
        unannotated_ob.channel = kalshi_ws_v2::GRAMMAR.to_owned();
        assert!(projector_for_entry(&unannotated_ob).is_err());
        // Kalshi 1000ms is also valid:
        kalshi_entry
            .grammar_params
            .insert("update_interval_ms".to_owned(), serde_json::json!(1_000));
        assert!(projector_for_entry(&kalshi_entry).is_ok());

        // Kalshi invalid interval `50` fails in `validate_plan_grammars` (grammar layer), while
        // generic `CapturePlan::validate()` stays 100% origin-free!
        let mut bad_plan = default_plan();
        bad_plan.entries[0]
            .grammar_params
            .insert("update_interval_ms".to_owned(), serde_json::json!(50));
        assert!(
            bad_plan.validate().is_ok(),
            "generic CapturePlan::validate must remain origin-free"
        );
        assert!(
            validate_plan_grammars(&bad_plan).is_err(),
            "Kalshi update_interval_ms outside {{0, 100, 1000}} must fail grammar validation"
        );
    }

    // 3. IBKR TWS: distinct client_id per entry rejected by `validate_plan_grammars`,
    //    multi-subject Subscribe + Unsubscribe + 2-frame RotateDepthSlot (`[Cancel, Req]`).
    {
        let mut e1 = entry_for(
            ibkr_tws::GRAMMAR,
            TransportKind::TwsTcp,
            StreamForm::RequestScopedCallbacks,
            RootRule::Whole,
        );
        e1.id = "ibkr_a".to_owned();
        e1.connect_addr = "127.0.0.1:4001".to_owned();
        e1.grammar_params
            .insert("client_id".to_owned(), serde_json::json!(41));
        e1.grammar_params.insert(
            "version_range".to_owned(),
            serde_json::json!("v226..228 +PACEAPI"),
        );
        let mut e2 = e1.clone();
        e2.id = "ibkr_b".to_owned();
        e2.grammar_params
            .insert("client_id".to_owned(), serde_json::json!(41));

        let dup_plan = CapturePlan {
            plan_version: 1,
            rows_version: "test".to_owned(),
            divisibility_chain: vec![1],
            tape: PlanTapeSettings {
                level: 3,
                segment_bytes: 1024 * 1024,
                mark_every_ms: 2_000,
                hold_bytes: 1024 * 1024,
            },
            disk_guard: DiskGuard {
                free_floor_bytes: 100_000,
                margin_bytes: 100_000,
                check_every_ms: 1_000,
            },
            transport_config: TransportConfig::default(),
            allowances: vec![AllowanceSpec {
                key: "test".to_owned(),
                max_concurrent: 4,
                max_per_window: 100,
                window_ms: 1_000,
            }],
            entries: vec![e1.clone(), e2],
        };
        assert!(
            validate_plan_grammars(&dup_plan).is_err(),
            "duplicate (connect_addr, client_id) on IBKR TWS must fail grammar validation"
        );

        let mut proj = projector_for_entry(&e1).expect("ibkr proj");
        let sub_batch = proj
            .encode_intent_batch(&ActIntent::Subscribe {
                entry_id: e1.id.clone(),
                subjects: vec![
                    "conid:751234567@FORECASTX".to_owned(),
                    "XSP:OPT:SMART:USD".to_owned(),
                ],
            })
            .expect("multi-subject subscribe");
        assert_eq!(
            sub_batch.len(),
            2,
            "multi-subject IBKR Subscribe must emit one ReqMktData unit per subject"
        );
        let unsub_batch = proj
            .encode_intent_batch(&ActIntent::Unsubscribe {
                entry_id: e1.id.clone(),
                subjects: vec![
                    "conid:751234567@FORECASTX".to_owned(),
                    "XSP:OPT:SMART:USD".to_owned(),
                ],
            })
            .expect("multi-subject unsubscribe");
        assert_eq!(unsub_batch.len(), 2);

        let rot_batch = proj
            .encode_intent_batch(&ActIntent::RotateDepthSlot {
                entry_id: e1.id.clone(),
                slot: 0,
                cancel_subject: Some("conid:751234567@FORECASTX".to_owned()),
                request_subject: "conid:751234568@FORECASTX".to_owned(),
            })
            .expect("rotate depth slot");
        assert_eq!(
            rot_batch.len(),
            2,
            "RotateDepthSlot with cancel_subject must emit [CancelMktDepth, ReqMktDepth]"
        );
    }

    // 4. PMUS REST markets pagination, Coinbase REST FUTURE pagination, ForecastEx S3 XML `<Key>`,
    //    and all registered primary-source channels.
    {
        let pmus_rest = entry_for(
            "pmus/v1/markets",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut pmus_proj = projector_for_entry(&pmus_rest).expect("pmus rest");
        let pmus_page = serde_json::json!({
            "markets": [{
                "slug": "test-pmus-slug",
                "marketSides": [{"id": "s1", "long": true}],
                "active": true,
                "closed": false
            }],
            "nextPageToken": "NEXT_PMUS_TOK"
        });
        let pmus_bytes = serde_json::to_vec(&pmus_page).expect("json");
        let p_empty = pmus_proj.project_bytes(&pmus_bytes);
        assert_eq!(p_empty.seq, SeqField::Unreadable);
        assert_eq!(p_empty.next_cursor, None);
        let p = pmus_proj.project_response("/v1/markets?closed=false&limit=100", &pmus_bytes);
        assert!(
            p.next_cursor
                .as_deref()
                .is_some_and(|c| c.contains("pageToken=NEXT_PMUS_TOK")),
            "expected PMUS nextPageToken cursor, got {:?}",
            p.next_cursor
        );

        // Bug #1 Regression Proof: Coinbase REST multi-page pagination MUST advance equivariantly
        // across FRESH projectors per page (matching `ProtocolWorkerPool::spawn_http_or_ftp`),
        // preserving all query parameters (`product_type=FUTURE&limit=2`) with zero hidden state!
        let mut cb_rest = entry_for(
            "coinbase/api/v3/brokerage/market/products",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        cb_rest.endpoint =
            "https://api.coinbase.com/api/v3/brokerage/market/products?product_type=FUTURE&limit=2"
                .to_owned();
        let cde_obj = load_fixture_json("coinbase/rest_product_cde_future.json");
        let cde_item = cde_obj.get("payload").expect("payload");
        let page1_body = serde_json::to_vec(&serde_json::json!({
            "products": [cde_item, cde_item],
            "has_next": true
        }))
        .expect("json");
        let page2_body = serde_json::to_vec(&serde_json::json!({
            "products": [cde_item, cde_item],
            "has_next": true
        }))
        .expect("json");
        let page3_body = serde_json::to_vec(&serde_json::json!({
            "products": [cde_item],
            "has_next": false
        }))
        .expect("json");

        let target1 = "/api/v3/brokerage/market/products?product_type=FUTURE&limit=2";
        let mut cb_proj_1 = projector_for_entry(&cb_rest).expect("fresh proj 1");
        let p1 = cb_proj_1.project_response(target1, &page1_body);
        let target2 = p1.next_cursor.expect("page 1 emits offset=2");
        assert_eq!(
            target2,
            "/api/v3/brokerage/market/products?product_type=FUTURE&limit=2&offset=2"
        );

        let mut cb_proj_2 = projector_for_entry(&cb_rest).expect("fresh proj 2");
        let p2 = cb_proj_2.project_response(&target2, &page2_body);
        let target3 = p2.next_cursor.expect("page 2 emits offset=4");
        assert_eq!(
            target3,
            "/api/v3/brokerage/market/products?product_type=FUTURE&limit=2&offset=4"
        );

        let mut cb_proj_3 = projector_for_entry(&cb_rest).expect("fresh proj 3");
        let p3 = cb_proj_3.project_response(&target3, &page3_body);
        assert_eq!(p3.next_cursor, None, "page 3 has_next=false ends cleanly");

        // Clock Equivariance Proof: Coinbase User WS signs JWT strictly from `gate_at: Stamp`
        // (zero `SystemTime::now()`), refuses unsigned/unclocked `encode_intent_correlated`, and
        // redacts the JWT cleanly in `tape_text`.
        let rng = SystemRandom::new();
        let pkcs8 = Ed25519KeyPair::generate_pkcs8(&rng).expect("ed25519 pkcs8");
        let pem = format!(
            "-----BEGIN PRIVATE KEY-----\n{}\n-----END PRIVATE KEY-----\n",
            STANDARD.encode(pkcs8.as_ref())
        );
        std::env::set_var(
            "SEMARB_TEST_CB_JWT_KEY_NAME",
            "organizations/test/apiKeys/1",
        );
        std::env::set_var("SEMARB_TEST_CB_JWT_PRIVATE_KEY", &pem);
        let mut cb_user = entry_for(
            coinbase_ws_advanced::GRAMMAR_USER,
            TransportKind::WebSocketTls,
            StreamForm::NumberedPerConnection,
            RootRule::Whole,
        );
        cb_user.feed = Some("user".to_owned());
        cb_user.auth = Some(AuthSpec::JwtBearer {
            key_name_env: "SEMARB_TEST_CB_JWT_KEY_NAME".to_owned(),
            private_key_env: "SEMARB_TEST_CB_JWT_PRIVATE_KEY".to_owned(),
        });
        cb_user
            .grammar_params
            .insert("jwt_ttl_secs".to_owned(), serde_json::json!(90));
        let mut cb_user_proj = projector_for_entry(&cb_user).expect("cb user ws proj");
        let sub_intent = ActIntent::Subscribe {
            entry_id: cb_user.id.clone(),
            subjects: vec!["BTC-USD".to_owned()],
        };
        assert!(
            cb_user_proj.encode_intent_correlated(&sub_intent).is_err(),
            "user WS MUST refuse unclocked encode_intent_correlated (zero SystemTime::now fallback)"
        );
        let fixed_gate = Stamp {
            wall_ns: 1_800_000_000_000_000_000,
            monotonic_ns: 42,
        };
        let (ws_payload, corr) = cb_user_proj
            .encode_intent_correlated_at(&sub_intent, fixed_gate)
            .expect("clocked jwt encode")
            .expect("some payload");
        assert_eq!(corr.as_deref(), Some("subscriptions"));
        let OutboundPayload::WsRedactedText {
            wire_text,
            tape_text,
        } = ws_payload
        else {
            panic!("expected WsRedactedText for Coinbase user WS");
        };
        let wire_v: Value = serde_json::from_str(&wire_text).expect("valid wire json");
        let jwt = wire_v
            .get("jwt")
            .and_then(Value::as_str)
            .expect("wire_text has jwt");
        assert!(
            !tape_text.contains(jwt),
            "tape_text MUST redact raw JWT secret"
        );
        let jwt_parts: Vec<&str> = jwt.split('.').collect();
        assert_eq!(jwt_parts.len(), 3, "valid 3-part JWT");
        let claims_bytes = URL_SAFE_NO_PAD
            .decode(jwt_parts[1])
            .expect("decode jwt claims");
        let claims: Value = serde_json::from_slice(&claims_bytes).expect("claims json");
        assert_eq!(
            claims.get("nbf").and_then(Value::as_u64),
            Some(1_800_000_000)
        );
        assert_eq!(
            claims.get("exp").and_then(Value::as_u64),
            Some(1_800_000_090)
        );
        std::env::remove_var("SEMARB_TEST_CB_JWT_KEY_NAME");
        std::env::remove_var("SEMARB_TEST_CB_JWT_PRIVATE_KEY");

        let mut s3_entry = entry_for(
            "forecastex/public-s3",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        s3_entry.endpoint =
            "https://forecastex-public-data.s3.amazonaws.com/?list-type=2&prefix=prices/"
                .to_owned();
        let mut s3_proj = projector_for_entry(&s3_entry).expect("forecastex s3");
        let s3_xml = br#"<?xml version="1.0" encoding="UTF-8"?>
<ListBucketResult>
  <IsTruncated>true</IsTruncated>
  <NextContinuationToken>TOK/2</NextContinuationToken>
  <Contents><Key>prices/daily_prices_20261207.csv</Key></Contents>
</ListBucketResult>"#;
        let p_s3_empty = s3_proj.project_bytes(s3_xml);
        assert_eq!(p_s3_empty.seq, SeqField::Unreadable);
        assert_eq!(p_s3_empty.next_cursor, None);
        let p_s3 = s3_proj.project_response("/?list-type=2&prefix=prices/", s3_xml);
        assert_eq!(p_s3.seq, SeqField::Unsequenced);
        assert!(p_s3_empty.graph_deltas.iter().any(|d| matches!(
            d,
            GraphDelta::Node { id, weight: 1 } if id == "forecastex.s3_key:prices/daily_prices_20261207.csv"
        )));
        assert!(
            p_s3.next_cursor
                .as_deref()
                .is_some_and(|c| c.contains("continuation-token=TOK%2F2")),
            "expected S3 continuation cursor, got {:?}",
            p_s3.next_cursor
        );

        for primary_ch in [
            "bison/reply",
            "nws/api/stations/{station_id}/observations/latest",
            "sec/edgar/xbrl/companyconcept/{cik}/{taxonomy}/{tag}",
            "bls/api_v2/timeseries/data/{series_id}",
            "pyth/hermes/v2/price_feeds",
            "chainlink/streams/v3/reports",
        ] {
            let pe = entry_for(
                primary_ch,
                TransportKind::Http1Tls,
                StreamForm::Document,
                RootRule::Whole,
            );
            assert!(
                projector_for_entry(&pe).is_ok(),
                "primary source channel {primary_ch:?} must resolve cleanly"
            );
        }
    }

    // 5. CME FTP directory listing (`remote_path` ending with `/`): PASV + NLST -> latest CSV ->
    //    PASV + RETR -> DBSP graph delta + replay_verify 0 mismatches!
    {
        let dir = fresh_temp_dir("cme-ftp-nlst-e2e");
        let cme_csv = first_rows("cme_ftp_event_contracts_20261204", 1);
        let ctrl_listener = TcpListener::bind("127.0.0.1:0").expect("bind ftp ctrl");
        let ctrl_addr = ctrl_listener.local_addr().expect("ctrl addr");

        let csv_for_server = cme_csv.clone();
        let ftp_server = thread::spawn(move || {
            let (mut ctrl, _) = ctrl_listener.accept().expect("accept ftp ctrl");
            let _ = ctrl.set_read_timeout(Some(Duration::from_secs(5)));
            ctrl.write_all(b"220 CME Loopback FTP ready\r\n")
                .expect("write 220");
            ctrl.flush().expect("flush");

            let mut reader = std::io::BufReader::new(ctrl.try_clone().expect("clone ctrl"));
            let mut pending_data: Option<TcpListener> = None;
            loop {
                let mut line = String::new();
                let n = std::io::BufRead::read_line(&mut reader, &mut line).expect("read cmd");
                if n == 0 {
                    break;
                }
                let trimmed = line.trim();
                if trimmed.starts_with("USER ") {
                    ctrl.write_all(b"331 Password required\r\n").expect("331");
                } else if trimmed.starts_with("PASS ") {
                    ctrl.write_all(b"230 Logged in\r\n").expect("230");
                } else if trimmed == "TYPE I" {
                    ctrl.write_all(b"200 Binary mode\r\n").expect("200");
                } else if trimmed == "PASV" {
                    let dl = TcpListener::bind("127.0.0.1:0").expect("bind pasv");
                    let p = dl.local_addr().expect("pasv addr").port();
                    let p1 = p / 256;
                    let p2 = p % 256;
                    let msg = format!("227 Entering Passive Mode (127,0,0,1,{p1},{p2}).\r\n");
                    pending_data = Some(dl);
                    ctrl.write_all(msg.as_bytes()).expect("227");
                } else if trimmed.starts_with("NLST ") {
                    let dl = pending_data.take().expect("pasv before nlst");
                    ctrl.write_all(b"150 Listing\r\n").expect("150");
                    ctrl.flush().expect("flush 150");
                    let (mut ds, _) = dl.accept().expect("accept nlst data");
                    ds.write_all(
                        b"CME.EventContracts.20261206.csv\r\nCME.EventContracts.20261207.csv\r\n",
                    )
                    .expect("write nlst");
                    drop(ds);
                    ctrl.write_all(b"226 Transfer complete\r\n").expect("226");
                } else if trimmed == "RETR /fprf/csv/CME.EventContracts.20261207.csv" {
                    let dl = pending_data.take().expect("pasv before retr");
                    ctrl.write_all(b"150 Opening binary mode\r\n").expect("150");
                    ctrl.flush().expect("flush 150");
                    let (mut ds, _) = dl.accept().expect("accept retr data");
                    ds.write_all(&csv_for_server).expect("write csv");
                    drop(ds);
                    ctrl.write_all(b"226 Transfer complete\r\n").expect("226");
                } else if trimmed == "QUIT" {
                    ctrl.write_all(b"221 Goodbye\r\n").expect("221");
                    ctrl.flush().expect("flush 221");
                    break;
                } else {
                    panic!("unexpected FTP command: {trimmed:?}");
                }
                ctrl.flush().expect("flush reply");
            }
        });

        let mut ftp_entry = entry_for(
            "cmegroup/fprf-ftp",
            TransportKind::FtpPassive,
            StreamForm::Document,
            RootRule::Whole,
        );
        ftp_entry.id = "cme_ftp_dir".to_owned();
        ftp_entry.origin = "cme".to_owned();
        ftp_entry.endpoint = format!("ftp://127.0.0.1:{}/fprf/csv/", ctrl_addr.port());
        ftp_entry.connect_addr = ctrl_addr.to_string();
        ftp_entry.server_name = "127.0.0.1".to_owned();
        ftp_entry.authority = EntryAuthority::ReadOnly {
            account: "anonymous".to_owned(),
        };

        let plan = CapturePlan {
            plan_version: 1,
            rows_version: "2026-12-07-canonical-v4".to_owned(),
            divisibility_chain: vec![1],
            tape: PlanTapeSettings {
                level: 3,
                segment_bytes: 16 * 1024 * 1024,
                mark_every_ms: 2_000,
                hold_bytes: 16 * 1024 * 1024,
            },
            disk_guard: DiskGuard {
                free_floor_bytes: 100_000,
                margin_bytes: 100_000,
                check_every_ms: 500,
            },
            transport_config: TransportConfig::default(),
            allowances: vec![AllowanceSpec {
                key: "test".to_owned(),
                max_concurrent: 4,
                max_per_window: 100,
                window_ms: 60_000,
            }],
            entries: vec![ftp_entry],
        };
        let (plan_bytes, plan_digest) = plan.canonical_bytes_and_digest().expect("plan");
        let runtime = RecordRuntime {
            trust: TrustStore::webpki_mozilla(),
            clock: Arc::new(this_run::now),
            max_duration: Some(Duration::from_millis(350)),
            disk_probe: Box::new(|path, guard| {
                Ok(HostReadingStatement {
                    volume_path: path.display().to_string(),
                    free_bytes: 10_000_000_000,
                    floor_bytes: guard.free_floor_bytes,
                    margin_bytes: guard.margin_bytes,
                    decision: HostDiskDecision::Continue,
                })
            }),
            projector_factory: Box::new(projector_for_entry),
        };
        let summary =
            run_record_session(plan.clone(), plan_bytes, plan_digest, &dir, runtime).expect("run");
        ftp_server.join().expect("ftp server joined");
        assert!(!summary.tape_shut_seen);

        let recovered = Supervisor::recover_from_tape(&dir).expect("recover ftp dir tape");
        assert!(
            recovered.graph().has_node("cme.gbx_id:42281364"),
            "expected NLST-selected latest CME CSV to project gbx_id:42281364"
        );
        let replay = replay_verify(&dir, &PlanPolicy::new(plan)).expect("replay ftp dir");
        assert!(
            replay.mismatches.is_empty(),
            "ftp dir replay mismatches: {:?}",
            replay.mismatches
        );
        let _ = fs::remove_dir_all(&dir);
    }

    // --- Live-wire Fix #2 & #3 regressions: Coinbase nested `pagination` + PMUS offset pagination ---
    {
        // Coinbase live production nests `has_next` + `next_cursor` under `"pagination"`.
        let cb_entry = entry_for(
            "coinbase/api/v3/brokerage/market/products",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let p1_body = serde_json::json!({
            "products": [
                {"product_id": "BIP-20DEC30-CDE", "product_type": "FUTURE"},
                {"product_id": "ETP-20DEC30-CDE", "product_type": "FUTURE"}
            ],
            "num_products": 2,
            "pagination": {"prev_cursor": "", "next_cursor": "c2", "has_next": true, "has_prev": false}
        });
        let p2_body = serde_json::json!({
            "products": [
                {"product_id": "GOL-27JAN27-CDE", "product_type": "FUTURE"}
            ],
            "num_products": 1,
            "pagination": {"prev_cursor": "c1", "next_cursor": "", "has_next": false, "has_prev": true}
        });
        let mut fresh_1 = projector_for_entry(&cb_entry).expect("cb fresh 1");
        let r1 = fresh_1.project_response(
            "/api/v3/brokerage/market/products?product_type=FUTURE&limit=2",
            &serde_json::to_vec(&p1_body).expect("json"),
        );
        assert_eq!(
            r1.next_cursor.as_deref(),
            Some("/api/v3/brokerage/market/products?product_type=FUTURE&limit=2&offset=2")
        );
        let mut fresh_2 = projector_for_entry(&cb_entry).expect("cb fresh 2");
        let r2 = fresh_2.project_response(
            r1.next_cursor.as_deref().expect("cursor"),
            &serde_json::to_vec(&p2_body).expect("json"),
        );
        assert_eq!(r2.next_cursor, None);

        // PMUS live `/v1/markets` paginates via `offset` (no `nextPageToken`) and requires auth in default_plan().
        let pmus_entry = entry_for(
            "pmus/v1/markets",
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let pmus_p1 = serde_json::json!({
            "markets": [
                {"slug": "m-1", "closed": false},
                {"slug": "m-2", "closed": false}
            ]
        });
        let pmus_p2 = serde_json::json!({
            "markets": [
                {"slug": "m-3", "closed": false}
            ]
        });
        let mut pf1 = projector_for_entry(&pmus_entry).expect("pmus fresh 1");
        let pr1 = pf1.project_response(
            "/v1/markets?closed=false&limit=2",
            &serde_json::to_vec(&pmus_p1).expect("json"),
        );
        assert_eq!(
            pr1.next_cursor.as_deref(),
            Some("/v1/markets?closed=false&limit=2&offset=2")
        );
        let mut pf2 = projector_for_entry(&pmus_entry).expect("pmus fresh 2");
        let pr2 = pf2.project_response(
            pr1.next_cursor.as_deref().expect("pmus cursor"),
            &serde_json::to_vec(&pmus_p2).expect("json"),
        );
        assert_eq!(pr2.next_cursor, None);

        let def_plan = default_plan();
        let pmus_rest = def_plan
            .entries
            .iter()
            .find(|e| e.id == "pmus_rest_markets")
            .expect("pmus_rest_markets in default_plan");
        assert!(
            pmus_rest.auth.is_some(),
            "pmus_rest_markets must carry pmus_auth so GET /v1/markets does not 401"
        );

        // Non-2xx HTTP error responses MUST never emit catalog deltas or advance pagination cursors.
        let mut cb_err = projector_for_entry(&cb_entry).expect("cb err");
        let err_403 = cb_err.project_http_response(
            403,
            "/api/v3/brokerage/market/products?product_type=FUTURE&limit=2",
            &serde_json::to_vec(&p1_body).expect("json"),
        );
        assert_eq!(err_403.seq, SeqField::Unreadable);
        assert!(err_403.graph_deltas.is_empty());
        assert_eq!(err_403.next_cursor, None);

        // Pagination without request_target must report Unreadable (zero hardcoded URL fallback!).
        let mut cb_no_target = projector_for_entry(&cb_entry).expect("cb no target");
        let no_tgt =
            cb_no_target.project_response("", &serde_json::to_vec(&p1_body).expect("json"));
        assert_eq!(no_tgt.seq, SeqField::Unreadable);
        assert_eq!(no_tgt.next_cursor, None);
    }
}
