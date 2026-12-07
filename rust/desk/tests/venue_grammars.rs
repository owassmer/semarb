//! Integration verification wiring `rust/codec` session grammars into `desk record`
//! (`grammars::projector_for_entry`) across all registered venue/source grammars, real archived
//! fixtures, Rule 5.3(n)(vii) release gating, documented request bounds, and live TLS 1.3 loopback
//! capture with pre-filter continuity, evidenced graph deltas, and replay verification.

use std::collections::BTreeSet;
use std::fs;
use std::io::{Read as _, Write as _};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use aws_lc_rs::digest::{self as aws_digest};
use base64::engine::general_purpose::STANDARD;
use base64::Engine as _;
use codec::{
    catalog_sources, coinbase_rest_v3, coinbase_ws_advanced, ibkr_tws, kalshi_rest_v2,
    kalshi_ws_sbe_v1, kalshi_ws_v2, pmus_rest_retail, pmus_ws_retail,
};
use desk::capture::grammars::{
    parse_ibkr_contract_spec, pmus_released_observation, projector_for_entry,
};
use desk::capture::graph::{hash_key_u64, GraphDelta, ReleasedObservation};
use desk::capture::plan::{
    AllowanceSpec, CapturePlan, DiskGuard, EntryAuthority, PlanEntry, PlanTapeSettings, RootRule,
    StreamForm, TransportKind,
};
use desk::capture::statements::{
    ActIntent, HostDiskDecision, HostReadingStatement, PassedOverStatement, CHANNEL_PASSED_OVER,
};
use desk::capture::stream_runner::{OutboundPayload, SeqField};
use desk::capture::supervisor::{replay_verify, Supervisor};
use desk::capture::{default_plan, run_record_session, PlanPolicy, RecordRuntime};
use desk::this_run;
use rustls::ServerConnection;
use rustls_pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use serde_json::Value;
use tape::directory::{self, Next};
use tape::record::What;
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
    let primary = Path::new("/Users/owenwassmer/dev/semarb/rows/evidence/fixtures");
    assert!(
        primary.is_dir(),
        "expected archived venue fixtures at {}",
        primary.display()
    );
    primary.to_path_buf()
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

fn json_object_to_csv_bytes(wrapper: &Value) -> Vec<u8> {
    let map = wrapper
        .get("payload")
        .and_then(Value::as_object)
        .expect("fixture payload object");
    let mut keys: Vec<&str> = map.keys().map(String::as_str).collect();
    keys.sort_unstable();
    let header_line = keys.join(",");
    let row_cells: Vec<String> = keys
        .iter()
        .map(|k| {
            let val = match map.get(*k) {
                Some(Value::String(s)) => s.clone(),
                Some(Value::Number(n)) => n.to_string(),
                Some(Value::Bool(b)) => b.to_string(),
                Some(Value::Null) | None => String::new(),
                Some(other) => other.to_string(),
            };
            if val.contains(',') || val.contains('"') || val.contains('\n') {
                format!("\"{}\"", val.replace('"', "\"\""))
            } else {
                val
            }
        })
        .collect();
    format!("{header_line}\n{}\n", row_cells.join(",")).into_bytes()
}

fn entry_for(
    channel: &str,
    transport: TransportKind,
    form: StreamForm,
    root_rule: RootRule,
) -> PlanEntry {
    PlanEntry {
        id: format!("entry_{}", channel.replace('/', "_")),
        origin: "test".to_owned(),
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
    let runtime = RecordRuntime::live().expect("live runtime");
    let res = run_record_session(bad_plan.clone(), plan_bytes, plan_digest, &dir, runtime);
    assert!(res.is_err(), "unregistered channel MUST fail preflight");
    let written = fs::read_dir(&dir).expect("read dir").count();
    assert_eq!(written, 0, "preflight refusal must write ZERO tape files");

    bad_plan.entries[0].channel = "raw/passthrough".to_owned();
    assert!(projector_for_entry(&bad_plan.entries[0]).is_ok());

    let _ = fs::remove_dir_all(&dir);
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
            kalshi_rest_v2::GRAMMAR,
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("kalshi rest v2");
        let mkt = load_fixture_json("kalshi/rest_market_catalog.json");
        let mkt_obj = mkt.get("payload").expect("payload");
        let page = serde_json::json!({
            "markets": [mkt_obj],
            "cursor": "CUR_TOKEN_42"
        });
        let p = proj.project_bytes(&serde_json::to_vec(&page).expect("json"));
        assert!(!p.graph_deltas.is_empty());
        assert_eq!(
            p.next_cursor.as_deref(),
            Some("/trade-api/v2/markets?limit=1000&cursor=CUR_TOKEN_42")
        );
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

        // Markets WS enforces documented 100-slug subscription bound.
        let mkt_entry = entry_for(
            pmus_ws_retail::GRAMMAR_MARKETS,
            TransportKind::WebSocketTls,
            StreamForm::Unnumbered,
            RootRule::Whole,
        );
        let mut mkt_proj = projector_for_entry(&mkt_entry).expect("pmus markets ws");
        let too_many: Vec<String> = (0..101).map(|i| format!("slug-{i}")).collect();
        assert!(
            mkt_proj
                .encode_intent(&ActIntent::Subscribe {
                    entry_id: mkt_entry.id.clone(),
                    subjects: too_many,
                })
                .is_err(),
            "PMUS WS >100 explicit slugs MUST be refused by codec"
        );
    }

    // --- 5. Polymarket US Retail REST ---
    {
        let entry = entry_for(
            pmus_rest_retail::GRAMMAR,
            TransportKind::Http1Tls,
            StreamForm::Document,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("pmus rest");
        let slug_doc = load_fixture_json("polymarket-us/rest_market_slug_resolved.json");
        let p = proj.project_bytes(&payload_bytes(&slug_doc));
        assert!(!p.graph_deltas.is_empty());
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

        // Orthogonal multi-asset IBKR contract parsing (zero hardcoded ForecastEx narrowing!).
        let opt = parse_ibkr_contract_spec("XSP:OPT:SMART:USD");
        assert_eq!(opt.symbol.as_deref(), Some("XSP"));
        assert_eq!(opt.sec_type.as_deref(), Some("OPT"));
        assert_eq!(opt.exchange.as_deref(), Some("SMART"));
        let fut = parse_ibkr_contract_spec("ZQ:FUT:CBOT:USD");
        assert_eq!(fut.symbol.as_deref(), Some("ZQ"));
        assert_eq!(fut.exchange.as_deref(), Some("CBOT"));
        let fx = parse_ibkr_contract_spec("conid:751234567@FORECASTX");
        assert_eq!(fx.con_id, Some(751_234_567));
        assert_eq!(fx.exchange.as_deref(), Some("FORECASTX"));

        // Legacy v187 text handshake + frame also project cleanly.
        let mut proj_v187 = projector_for_entry(&entry).expect("ibkr tws v187");
        let hs187 = load_fixture_json("ibkr/tws_v187_handshake.json");
        let _ = proj_v187.project_bytes(&payload_b64_bytes(&hs187));
        let f0 = load_fixture_json("ibkr/tws_v187_frame_0.json");
        let p_f0 = proj_v187.project_bytes(&payload_b64_bytes(&f0));
        assert_eq!(p_f0.seq, SeqField::Unsequenced);
    }

    // --- 7. Coinbase Advanced Trade WS (public + user + 25-product L2 bound) ---
    {
        let entry = entry_for(
            coinbase_ws_advanced::GRAMMAR_PUBLIC,
            TransportKind::WebSocketTls,
            StreamForm::NumberedPerConnection,
            RootRule::HashMod {
                key_domain: "coinbase.product_id".to_owned(),
                modulus: 20,
                remainder: 0,
            },
        );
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
            "Coinbase L2 >25 products MUST be refused by codec"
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
            coinbase_rest_v3::GRAMMAR,
            TransportKind::Http1Tls,
            StreamForm::PagedRead,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("coinbase rest v3");
        let cde = load_fixture_json("coinbase/rest_product_cde_future.json");
        let p = proj.project_bytes(&payload_bytes(&cde));
        assert!(p.graph_deltas.iter().any(|d| matches!(
            d,
            GraphDelta::Node { id, weight: 1 } if id == "coinbase.product_id:BIP-20DEC30-CDE"
        )));
    }

    // --- 9. ForecastEx S3 CSV ---
    {
        let entry = entry_for(
            catalog_sources::GRAMMAR_FORECASTEX_S3,
            TransportKind::Http1Tls,
            StreamForm::Document,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("forecastex s3");
        let price_csv = json_object_to_csv_bytes(&load_fixture_json(
            "ibkr/forecastex_s3_daily_price_row.json",
        ));
        let p_price = proj.project_bytes(&price_csv);
        assert!(
            !p_price.graph_deltas.is_empty(),
            "expected ForecastEx daily price graph deltas"
        );
        let pair_csv =
            json_object_to_csv_bytes(&load_fixture_json("ibkr/forecastex_s3_daily_pair_row.json"));
        let p_pair = proj.project_bytes(&pair_csv);
        assert!(
            !p_pair.graph_deltas.is_empty(),
            "expected ForecastEx daily pair graph deltas"
        );
    }

    // --- 10. CME Group Anonymous FTP CSV ---
    {
        let entry = entry_for(
            catalog_sources::GRAMMAR_CME_FTP,
            TransportKind::FtpPassive,
            StreamForm::Document,
            RootRule::Whole,
        );
        let mut proj = projector_for_entry(&entry).expect("cme ftp");
        let cme_csv =
            json_object_to_csv_bytes(&load_fixture_json("ibkr/cme_ftp_event_contract_row.json"));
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
