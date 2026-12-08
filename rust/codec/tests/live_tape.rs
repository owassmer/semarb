//! Real-tape codec verification via the canonical `tape::jsonl` reader against `data/records/`.
//!
//! Uses `tape::jsonl::open` + `tape::jsonl::begun` (canonical zstd frame & checksum verification —
//! zero mtime heuristics!) and accounts positively for **every** segment and **every** record by
//! origin, channel, frame kind (`Text` vs `Binary`), desk own statements, availability markers,
//! and segment termination (`End::Closed` vs `End::Open` vs `Opened::Empty`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use tape::directory::{Next as DirNext, Reader as DirReader};
use tape::jsonl::{self, End, Frame, Next, Opened};
use tape::record::{Carried, StreamId, What};

use codec::tree::{node_has_duplicate_keys, Node};
use codec::{
    catalog_sources, coinbase_rest_v3, coinbase_ws_advanced, ibkr_tws, kalshi_rest_v2,
    kalshi_ws_sbe_v1, kalshi_ws_v2, pmus_rest_retail, pmus_ws_retail, primary_sources,
};

#[derive(Default)]
struct ArchiveTally {
    segments_closed: u64,
    segments_open: u64,
    segments_empty: u64,
    segments_capped: u64,
    open_segment_names: Vec<String>,
    availability_markers: u64,
    desk_own_records: u64,
    text_decoded_by_channel: BTreeMap<(String, String), u64>,
    binary_seen_by_channel: BTreeMap<(String, String), u64>,
    kalshi_text_decoded: u64,
    pmus_text_decoded: u64,
    total_records_examined: u64,
}

impl ArchiveTally {
    fn total_binary_seen(&self) -> u64 {
        self.binary_seen_by_channel.values().copied().sum()
    }

    fn total_text_decoded(&self) -> u64 {
        self.text_decoded_by_channel.values().copied().sum()
    }
}

fn discover_record_segments() -> Vec<PathBuf> {
    let dir = Path::new("/Users/owenwassmer/dev/semarb/data/records");
    if !dir.is_dir() {
        return Vec::new();
    }
    let mut segs: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(dir).expect("read data/records") {
        let item = entry.expect("dir entry in data/records");
        let path = item.path();
        if path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|name| jsonl::begun(name).is_some())
        {
            segs.push(path);
        }
    }
    segs.sort();
    segs
}

fn scan_segment(
    seg_path: &Path,
    frame_cap: Option<u64>,
    tally: &mut ArchiveTally,
    refusals: &mut Vec<String>,
) {
    let file_name = seg_path
        .file_name()
        .and_then(|n| n.to_str())
        .expect("segment path has UTF-8 filename")
        .to_owned();
    let mut seg = match jsonl::open(seg_path) {
        Ok(Opened::Empty) => {
            tally.segments_empty += 1;
            tally.open_segment_names.push(file_name);
            return;
        }
        Ok(Opened::Segment(seg)) => seg,
        Err(err) => {
            refusals.push(format!("jsonl::open fault in {file_name}: {err}"));
            return;
        }
    };

    let mut venue_seen = 0u64;
    loop {
        match seg.next_line() {
            Ok(Next::Available(_)) => {
                tally.availability_markers += 1;
            }
            Ok(Next::End(End::Closed)) => {
                tally.segments_closed += 1;
                break;
            }
            Ok(Next::End(End::Open)) => {
                tally.segments_open += 1;
                tally.open_segment_names.push(file_name);
                break;
            }
            Ok(Next::Record(rec)) => {
                tally.total_records_examined += 1;
                if rec.origin == jsonl::OWN {
                    tally.desk_own_records += 1;
                    continue;
                }
                match rec.frame {
                    Frame::Binary(_bytes) => {
                        *tally
                            .binary_seen_by_channel
                            .entry((rec.origin, rec.channel))
                            .or_insert(0) += 1;
                    }
                    Frame::Text(frame_text) => {
                        match rec.origin.as_str() {
                            "kalshi" => match kalshi_ws_v2::decode(frame_text.as_bytes()) {
                                Ok(_) => {
                                    tally.kalshi_text_decoded += 1;
                                    *tally
                                        .text_decoded_by_channel
                                        .entry((rec.origin, rec.channel))
                                        .or_insert(0) += 1;
                                }
                                Err(err) => {
                                    if refusals.len() < 30 {
                                        let preview: String =
                                            frame_text.chars().take(240).collect();
                                        refusals.push(format!(
                                            "kalshi/{} in {file_name}: {err} | {preview}",
                                            rec.channel
                                        ));
                                    }
                                }
                            },
                            "polymarket-us" => {
                                match pmus_ws_retail::decode(frame_text.as_bytes()) {
                                    Ok(_) => {
                                        tally.pmus_text_decoded += 1;
                                        *tally
                                            .text_decoded_by_channel
                                            .entry((rec.origin, rec.channel))
                                            .or_insert(0) += 1;
                                    }
                                    Err(err) => {
                                        if refusals.len() < 30 {
                                            let preview: String =
                                                frame_text.chars().take(240).collect();
                                            refusals.push(format!(
                                            "polymarket-us/{} in {file_name}: {err} | {preview}",
                                            rec.channel
                                        ));
                                        }
                                    }
                                }
                            }
                            other => {
                                if refusals.len() < 30 {
                                    refusals.push(format!(
                                        "unexpected origin `{other}` in {file_name}"
                                    ));
                                }
                            }
                        }
                        venue_seen += 1;
                        if let Some(cap) = frame_cap {
                            if venue_seen >= cap {
                                tally.segments_capped += 1;
                                break;
                            }
                        }
                    }
                }
            }
            Err(err) => {
                refusals.push(format!(
                    "tape::jsonl read fault in {file_name} after {venue_seen} venue frames: {err}"
                ));
                break;
            }
        }
    }
}

#[test]
fn real_live_tape_frames_decode_with_zero_refusals() {
    let segs = discover_record_segments();
    assert!(
        segs.len() >= 9,
        "expected >=9 real segments in /Users/owenwassmer/dev/semarb/data/records, found {}",
        segs.len()
    );
    // Sample 6 recent segments (taking older-than-tail-3 to hit closed segments deterministically
    // while still accounting for any open segment via canonical `tape::jsonl::End`).
    let start = segs.len() - 9;
    let end = segs.len() - 3;
    let sample = &segs[start..end];
    let mut tally = ArchiveTally::default();
    let mut refusals: Vec<String> = Vec::new();

    for seg in sample {
        scan_segment(seg, Some(25_000), &mut tally, &mut refusals);
    }

    assert!(
        refusals.is_empty(),
        "real live tape refusals ({} shown):\n{}",
        refusals.len(),
        refusals.join("\n")
    );
    assert_eq!(
        tally.total_records_examined,
        tally.desk_own_records + tally.total_text_decoded() + tally.total_binary_seen(),
        "every examined record must be positively accounted for by kind"
    );
    assert!(
        tally.kalshi_text_decoded > 10_000,
        "expected >10k real Kalshi frames decoded, got {}",
        tally.kalshi_text_decoded
    );
    assert!(
        tally.pmus_text_decoded > 10_000,
        "expected >10k real PMUS frames decoded, got {}",
        tally.pmus_text_decoded
    );
    eprintln!(
        "canonical tape::jsonl sample ok: examined={}, desk_own={}, kalshi_text={}, pmus_text={}, binary={}, avail_marks={}, closed={}, open={}, capped={}, channels={:?}",
        tally.total_records_examined,
        tally.desk_own_records,
        tally.kalshi_text_decoded,
        tally.pmus_text_decoded,
        tally.total_binary_seen(),
        tally.availability_markers,
        tally.segments_closed,
        tally.segments_open,
        tally.segments_capped,
        tally.text_decoded_by_channel
    );
}

#[test]
#[ignore = "full multi-GiB archive sweep; run explicitly with --release -- --ignored --nocapture"]
fn exhaustive_all_records_archive_decode_zero_refusals() {
    let segs = discover_record_segments();
    assert!(
        !segs.is_empty(),
        "expected real segments in /Users/owenwassmer/dev/semarb/data/records"
    );
    let mut tally = ArchiveTally::default();
    let mut refusals: Vec<String> = Vec::new();

    for seg in &segs {
        scan_segment(seg, None, &mut tally, &mut refusals);
    }

    eprintln!(
        "EXHAUSTIVE canonical tape::jsonl archive sweep across {} segments (closed={}, open={}, empty={}):",
        segs.len(),
        tally.segments_closed,
        tally.segments_open,
        tally.segments_empty
    );
    eprintln!(
        "  total_records_examined={}, desk_own={}, kalshi_text={}, pmus_text={}, binary_frames={}, availability_markers={}",
        tally.total_records_examined,
        tally.desk_own_records,
        tally.kalshi_text_decoded,
        tally.pmus_text_decoded,
        tally.total_binary_seen(),
        tally.availability_markers
    );
    if !tally.open_segment_names.is_empty() {
        eprintln!("  open/empty segments: {:?}", tally.open_segment_names);
    }
    for ((origin, ch), n) in &tally.text_decoded_by_channel {
        eprintln!("  TEXT   {origin:14} {ch:45} {n}");
    }
    for ((origin, ch), n) in &tally.binary_seen_by_channel {
        eprintln!("  BINARY {origin:14} {ch:45} {n}");
    }
    assert!(
        refusals.is_empty(),
        "archive sweep refusals ({} shown):\n{}",
        refusals.len(),
        refusals.join("\n")
    );
    assert_eq!(
        tally.total_records_examined,
        tally.desk_own_records + tally.total_text_decoded() + tally.total_binary_seen(),
        "100% of examined archive records must reconcile by grammar & kind"
    );
}

#[test]
#[ignore = "live native tape verifier; run with SEMARB_LIVE_TAPE_DIR=<dir> cargo test --release -p codec --test live_tape verify_native_tape_dir_from_env -- --ignored --nocapture"]
fn verify_native_tape_dir_from_env_decodes_every_frame_to_exact_node() {
    #[derive(Default)]
    struct LiveAuditState {
        nodes_verified_by_channel: BTreeMap<(String, String), u64>,
        typed_verified_by_channel: BTreeMap<(String, String), u64>,
        refusals: Vec<String>,
    }

    impl LiveAuditState {
        fn push_refusal(&mut self, msg: String) {
            if self.refusals.len() < 40 {
                self.refusals.push(msg);
            }
        }

        fn record_ok(
            &mut self,
            origin: &str,
            ch: &str,
            node_res: Result<Node, codec::Refusal>,
            typed_ok: bool,
            ctx: &str,
        ) {
            let node = match node_res {
                Ok(n) => n,
                Err(refusal) => {
                    self.push_refusal(format!("{ctx}: codec whole-frame refusal: {refusal}"));
                    return;
                }
            };
            if node_has_duplicate_keys(&node) {
                self.push_refusal(format!(
                    "{ctx}: exact::tree::Node had duplicate object keys"
                ));
                return;
            }
            if !typed_ok {
                self.push_refusal(format!("{ctx}: typed codec decode failed"));
                return;
            }
            *self
                .nodes_verified_by_channel
                .entry((origin.to_owned(), ch.to_owned()))
                .or_insert(0) += 1;
            *self
                .typed_verified_by_channel
                .entry((origin.to_owned(), ch.to_owned()))
                .or_insert(0) += 1;
        }
    }

    let dir_str = std::env::var("SEMARB_LIVE_TAPE_DIR")
        .expect("SEMARB_LIVE_TAPE_DIR env var must point to a native desk record tape directory");
    let dir = Path::new(&dir_str);
    let mut reader = DirReader::open(dir);

    let mut streams: BTreeMap<StreamId, (String, String, String, String)> = BTreeMap::new();
    let mut http_bufs: BTreeMap<StreamId, Vec<u8>> = BTreeMap::new();
    let mut http_last_head: BTreeMap<StreamId, String> = BTreeMap::new();
    let mut ftp_bufs: BTreeMap<StreamId, Vec<u8>> = BTreeMap::new();
    let mut tws_seen_handshake: BTreeMap<StreamId, bool> = BTreeMap::new();

    let mut total_records = 0u64;
    let mut marks_seen = 0u64;
    let mut stated_by_channel: BTreeMap<String, u64> = BTreeMap::new();
    let mut http_requests: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    let mut http_statuses: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    let mut raw_jwt_leaks = 0u64;
    let mut state = LiveAuditState::default();

    loop {
        match reader
            .next_item()
            .expect("read verified native tape record")
        {
            DirNext::End(_) => break,
            DirNext::Marked { .. } => {
                marks_seen += 1;
            }
            DirNext::Record(rec) => {
                total_records += 1;
                match rec.what {
                    What::Opened(o) => {
                        let sid = StreamId(rec.seq);
                        let (transport, endpoint) = match o.carried {
                            Carried::Connection {
                                transport,
                                endpoint,
                            } => (transport, endpoint),
                            Carried::Unstated => (String::new(), String::new()),
                        };
                        streams.insert(sid, (o.origin, o.channel, transport, endpoint));
                    }
                    What::Sent { stream, frame } => {
                        if frame.bytes.windows(10).any(|w| w == b"eyJhbGciOi") {
                            raw_jwt_leaks += 1;
                        }
                        if let Some((origin, channel, transport, _)) = streams.get(&stream) {
                            if transport == "HTTP/1.1 (RFC 9112), over TLS" && frame.kind == 2 {
                                let req_txt = String::from_utf8_lossy(&frame.bytes);
                                let line = match req_txt.lines().next() {
                                    Some(l) => l.trim().to_owned(),
                                    None => String::new(),
                                };
                                http_requests
                                    .entry((origin.clone(), channel.clone()))
                                    .or_default()
                                    .push(line);
                            }
                        }
                    }
                    What::Stated { channel, bytes, .. } => {
                        if bytes.windows(10).any(|w| w == b"eyJhbGciOi") {
                            raw_jwt_leaks += 1;
                        }
                        *stated_by_channel.entry(channel).or_insert(0) += 1;
                    }
                    What::Received { stream, frame } => {
                        if frame.bytes.windows(10).any(|w| w == b"eyJhbGciOi") {
                            raw_jwt_leaks += 1;
                        }
                        let Some((origin, channel, transport, endpoint)) =
                            streams.get(&stream).cloned()
                        else {
                            state.push_refusal(format!(
                                "seq {}: received on unknown stream",
                                rec.seq.0
                            ));
                            continue;
                        };
                        match transport.as_str() {
                            "The WebSocket Protocol (RFC 6455), over TLS" => match frame.kind {
                                4 => {
                                    let node = codec::project_channel_node(&channel, &frame.bytes);
                                    let typed_res: Result<(), codec::Refusal> = match channel
                                        .as_str()
                                    {
                                        kalshi_ws_v2::GRAMMAR => {
                                            kalshi_ws_v2::decode(&frame.bytes).map(|_| ())
                                        }
                                        pmus_ws_retail::GRAMMAR_MARKETS
                                        | pmus_ws_retail::GRAMMAR_PRIVATE => {
                                            pmus_ws_retail::decode(&frame.bytes).map(|_| ())
                                        }
                                        coinbase_ws_advanced::GRAMMAR_PUBLIC
                                        | coinbase_ws_advanced::GRAMMAR_USER => {
                                            coinbase_ws_advanced::decode(&frame.bytes).map(|_| ())
                                        }
                                        _ => Ok(()),
                                    };
                                    match typed_res {
                                        Ok(()) => state.record_ok(
                                            &origin,
                                            &channel,
                                            node,
                                            true,
                                            &format!("seq {} ws/{origin}/{channel}", rec.seq.0),
                                        ),
                                        Err(e) => {
                                            let preview = String::from_utf8_lossy(
                                                &frame.bytes[..frame.bytes.len().min(200)],
                                            );
                                            state.push_refusal(format!(
                                                "seq {} ws/{origin}/{channel} typed refusal: {e} | {preview}",
                                                rec.seq.0
                                            ));
                                        }
                                    }
                                }
                                5 if channel == kalshi_ws_sbe_v1::GRAMMAR => {
                                    let node = kalshi_ws_sbe_v1::project_node(&frame.bytes);
                                    let ok = kalshi_ws_sbe_v1::decode(&frame.bytes).is_ok();
                                    state.record_ok(
                                        &origin,
                                        &channel,
                                        node,
                                        ok,
                                        &format!("seq {} sbe", rec.seq.0),
                                    );
                                }
                                9 => {
                                    state.push_refusal(format!(
                                        "seq {} ws/{origin}/{channel}: PARTIAL_OR_MALFORMED frame",
                                        rec.seq.0
                                    ));
                                }
                                _ => {}
                            },
                            "HTTP/1.1 (RFC 9112), over TLS" => match frame.kind {
                                3 => {
                                    let head = String::from_utf8_lossy(&frame.bytes);
                                    let status = match head.lines().next() {
                                        Some(l) => l.trim().to_owned(),
                                        None => String::new(),
                                    };
                                    http_statuses
                                        .entry((origin.clone(), channel.clone()))
                                        .or_default()
                                        .push(status.clone());
                                    if !status.starts_with("HTTP/1.1 200")
                                        && !status.starts_with("HTTP/1.0 200")
                                    {
                                        state.push_refusal(format!(
                                            "seq {} http/{origin}/{channel} non-200 status `{status}` ({endpoint})",
                                            rec.seq.0
                                        ));
                                    }
                                    http_last_head.insert(stream, head.into_owned());
                                    http_bufs.insert(stream, Vec::new());
                                }
                                4 => {
                                    http_bufs
                                        .entry(stream)
                                        .or_default()
                                        .extend_from_slice(&frame.bytes);
                                }
                                5 => {
                                    let head = http_last_head.remove(&stream);
                                    let is_gzip = head.as_deref().is_some_and(|h| {
                                        h.to_ascii_lowercase().contains("content-encoding: gzip")
                                    });
                                    if let Some(body) = http_bufs.remove(&stream) {
                                        if !body.is_empty() && !is_gzip {
                                            match channel.as_str() {
                                                kalshi_rest_v2::GRAMMAR => {
                                                    let node = kalshi_rest_v2::project_node(&body);
                                                    let typed_ok =
                                                        kalshi_rest_v2::decode_markets_page(&body)
                                                            .is_ok()
                                                            || kalshi_rest_v2::decode_events_page(
                                                                &body,
                                                            )
                                                            .is_ok()
                                                            || kalshi_rest_v2::decode_market(&body)
                                                                .is_ok();
                                                    state.record_ok(
                                                        &origin,
                                                        &channel,
                                                        node,
                                                        typed_ok,
                                                        &format!("seq {} kalshi_rest", rec.seq.0),
                                                    );
                                                }
                                                pmus_rest_retail::GRAMMAR => {
                                                    let node =
                                                        pmus_rest_retail::project_node(&body);
                                                    let typed_ok =
                                                    pmus_rest_retail::decode_markets_catalog_page(
                                                        &body,
                                                    )
                                                    .is_ok()
                                                        || pmus_rest_retail::decode_market_slug(
                                                            &body,
                                                        )
                                                        .is_ok();
                                                    state.record_ok(
                                                        &origin,
                                                        &channel,
                                                        node,
                                                        typed_ok,
                                                        &format!("seq {} pmus_rest", rec.seq.0),
                                                    );
                                                }
                                                coinbase_rest_v3::GRAMMAR => {
                                                    let node =
                                                        coinbase_rest_v3::project_node(&body);
                                                    let typed_ok = if endpoint.contains("/products")
                                                    {
                                                        coinbase_rest_v3::decode_products_page(
                                                            &body,
                                                        )
                                                        .is_ok()
                                                    } else {
                                                        true
                                                    };
                                                    state.record_ok(
                                                        &origin,
                                                        &channel,
                                                        node,
                                                        typed_ok,
                                                        &format!("seq {} coinbase_rest", rec.seq.0),
                                                    );
                                                }
                                                catalog_sources::GRAMMAR_FORECASTEX_S3 => {
                                                    let node = codec::project_channel_node(
                                                        &channel, &body,
                                                    );
                                                    let typed_ok =
                                                        catalog_sources::parse_s3_list_bucket_xml(
                                                            &body,
                                                        )
                                                        .is_ok();
                                                    state.record_ok(
                                                        &origin,
                                                        &channel,
                                                        node,
                                                        typed_ok,
                                                        &format!("seq {} forecastex_s3", rec.seq.0),
                                                    );
                                                }
                                                primary_sources::GRAMMAR_NWS_API => {
                                                    let node =
                                                        primary_sources::project_nws_node(&body);
                                                    state.record_ok(
                                                        &origin,
                                                        &channel,
                                                        node,
                                                        true,
                                                        &format!("seq {} primary/nws", rec.seq.0),
                                                    );
                                                }
                                                primary_sources::GRAMMAR_PYTH_HERMES
                                                | primary_sources::GRAMMAR_SEC_EDGAR
                                                | primary_sources::GRAMMAR_BLS_API_V2
                                                | primary_sources::GRAMMAR_CHAINLINK_STREAMS => {
                                                    let node =
                                                        primary_sources::project_json_source_node(
                                                            &body,
                                                        );
                                                    state.record_ok(
                                                        &origin,
                                                        &channel,
                                                        node,
                                                        true,
                                                        &format!(
                                                            "seq {} primary/{channel}",
                                                            rec.seq.0
                                                        ),
                                                    );
                                                }
                                                _ => {
                                                    let node = Ok(
                                                        primary_sources::project_opaque_bytes_node(
                                                            &body,
                                                        ),
                                                    );
                                                    state.record_ok(
                                                        &origin,
                                                        &channel,
                                                        node,
                                                        true,
                                                        &format!(
                                                            "seq {} opaque/{channel}",
                                                            rec.seq.0
                                                        ),
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                                6 => {
                                    state.push_refusal(format!(
                                        "seq {} http/{origin}/{channel}: PARTIAL_OR_MALFORMED",
                                        rec.seq.0
                                    ));
                                }
                                _ => {}
                            },
                            "TWS API socket" => match frame.kind {
                                2 => {
                                    let node = ibkr_tws::project_node(&frame.bytes);
                                    let saw_hs = tws_seen_handshake.entry(stream).or_insert(false);
                                    let typed_res = if !*saw_hs {
                                        *saw_hs = true;
                                        ibkr_tws::decode_handshake(&frame.bytes).map(|_| ())
                                    } else {
                                        ibkr_tws::decode_v228(&frame.bytes).map(|_| ())
                                    };
                                    match typed_res {
                                        Ok(()) => state.record_ok(
                                            &origin,
                                            &channel,
                                            node,
                                            true,
                                            &format!("seq {} tws", rec.seq.0),
                                        ),
                                        Err(e) => state.push_refusal(format!(
                                            "seq {} tws typed refusal: {e}",
                                            rec.seq.0
                                        )),
                                    }
                                }
                                3 => {
                                    state.push_refusal(format!(
                                        "seq {} tws: PARTIAL_OR_MALFORMED",
                                        rec.seq.0
                                    ));
                                }
                                _ => {}
                            },
                            "FTP (RFC 959)" => match frame.kind {
                                2 => {
                                    ftp_bufs
                                        .entry(stream)
                                        .or_default()
                                        .extend_from_slice(&frame.bytes);
                                }
                                3 => {
                                    if let Some(data) = ftp_bufs.remove(&stream) {
                                        if !data.is_empty() {
                                            let node = codec::project_channel_node(&channel, &data);
                                            let typed_ok = if data.starts_with(b"Exch,") {
                                                std::str::from_utf8(&data).is_ok()
                                            } else {
                                                catalog_sources::parse_ftp_nlst_entries(&data)
                                                    .is_ok()
                                            };
                                            state.record_ok(
                                                &origin,
                                                &channel,
                                                node,
                                                typed_ok,
                                                &format!("seq {} ftp/{origin}", rec.seq.0),
                                            );
                                        }
                                    }
                                }
                                4 => {
                                    state.push_refusal(format!(
                                        "seq {} ftp: PARTIAL_OR_MALFORMED",
                                        rec.seq.0
                                    ));
                                }
                                _ => {}
                            },
                            "NTPv4 datagram (RFC 5905), over UDP" => match frame.kind {
                                2 => {
                                    let node = primary_sources::project_ntp_v4_node(&frame.bytes);
                                    state.record_ok(
                                        &origin,
                                        &channel,
                                        node,
                                        frame.bytes.len() == primary_sources::NTP_V4_HEADER_LEN,
                                        &format!("seq {} ntp", rec.seq.0),
                                    );
                                }
                                3 => {
                                    state.push_refusal(format!(
                                        "seq {} ntp: PARTIAL_OR_MALFORMED",
                                        rec.seq.0
                                    ));
                                }
                                _ => {}
                            },
                            _ => {}
                        }
                    }
                    What::Began(_) | What::Stopped { .. } | What::Ended { .. } => {}
                }
            }
        }
    }

    let total_nodes: u64 = state.nodes_verified_by_channel.values().copied().sum();
    let total_typed: u64 = state.typed_verified_by_channel.values().copied().sum();
    eprintln!(
        "NATIVE TAPE RUST CODEC + exact::tree::Node AUDIT: total_records={total_records}, marks={marks_seen}, exact_nodes_verified={total_nodes}, typed_decodes_verified={total_typed}, raw_jwt_leaks={raw_jwt_leaks}, refusals={}",
        state.refusals.len()
    );
    for ((origin, ch), n) in &state.nodes_verified_by_channel {
        let t = match state
            .typed_verified_by_channel
            .get(&(origin.clone(), ch.clone()))
        {
            Some(v) => *v,
            None => 0,
        };
        eprintln!("  {origin:20} {ch:35} exact_nodes={n:6} typed={t:6}");
    }
    eprintln!("STATED CHANNELS:");
    for (ch, cnt) in &stated_by_channel {
        eprintln!("  {ch:35} count={cnt}");
    }
    eprintln!("HTTP REQUESTS & STATUSES:");
    for ((origin, ch), reqs) in &http_requests {
        let sts = match http_statuses.get(&(origin.clone(), ch.clone())) {
            Some(v) => v.clone(),
            None => Vec::new(),
        };
        eprintln!("  [{origin} | {ch}]");
        for r in reqs {
            eprintln!("    -> {r}");
        }
        for s in sts {
            eprintln!("    <- {s}");
        }
    }
    assert_eq!(raw_jwt_leaks, 0, "RAW JWT LEAK DETECTED ON TAPE");
    assert!(
        state.refusals.is_empty(),
        "live native tape audit refusals ({}):\n{}",
        state.refusals.len(),
        state.refusals.join("\n")
    );
    assert!(
        total_nodes > 0,
        "expected >0 live exact::tree::Node frames verified"
    );
}

fn fmt_place(place: &[exact::tree::Segment]) -> String {
    if place.is_empty() {
        return "$".to_owned();
    }
    let mut out = String::from("$");
    for seg in place {
        match seg {
            exact::tree::Segment::Key { name } => {
                out.push('.');
                out.push_str(&String::from_utf8_lossy(name.bytes()));
            }
            exact::tree::Segment::Position { position } => {
                out.push('[');
                out.push_str(&position.to_string());
                out.push(']');
            }
        }
    }
    out
}

fn preview_node(node: &Node, max_chars: usize) -> String {
    let raw = match node {
        Node::Null => "null".to_owned(),
        Node::Flag { value } => format!("flag({value})"),
        Node::Number { bytes } => format!("num({})", String::from_utf8_lossy(bytes.bytes())),
        Node::Text { bytes } => format!("text({:?})", String::from_utf8_lossy(bytes.bytes())),
        Node::Array { items } => format!("array(len={})", items.len()),
        Node::Object { members } => {
            let keys: Vec<String> = members
                .iter()
                .take(12)
                .map(|m| String::from_utf8_lossy(m.key.bytes()).into_owned())
                .collect();
            format!("object(len={}, keys={keys:?})", members.len())
        }
    };
    if raw.chars().count() > max_chars {
        let mut s: String = raw.chars().take(max_chars).collect();
        s.push_str("...");
        s
    } else {
        raw
    }
}

fn describe_failure_at(root: &Node, place: &[exact::tree::Segment]) -> String {
    let at_node = match root.follow(place) {
        Some(n) => preview_node(n, 160),
        None => "<absent>".to_owned(),
    };
    let parent_info = if place.is_empty() {
        String::new()
    } else {
        match root.follow(&place[..place.len() - 1]) {
            Some(p) => format!(" | parent={}", preview_node(p, 160)),
            None => " | parent=<absent>".to_owned(),
        }
    };
    format!("at={at_node}{parent_info}")
}

fn collect_fixture_files(dir: &Path, root: &Path, out: &mut Vec<String>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .expect("read fixtures dir")
        .map(|e| e.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_fixture_files(&path, root, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("json") {
            let rel = path
                .strip_prefix(root)
                .expect("strip prefix")
                .to_str()
                .expect("utf8 fixture path")
                .to_owned();
            out.push(rel);
        }
    }
}

fn canonical_http_channel(origin: &str, raw_channel: &str, target: &str) -> Option<String> {
    let path_only = match target.split_once('?') {
        Some((p, _)) => p,
        None => target,
    };
    match origin {
        "kalshi" => {
            if path_only == "/trade-api/v2/markets" {
                Some("kalshi/trade-api/v2/markets".to_owned())
            } else if path_only == "/trade-api/v2/events" {
                Some("kalshi/trade-api/v2/events".to_owned())
            } else if path_only == "/trade-api/v2/series" {
                Some("kalshi/trade-api/v2/series".to_owned())
            } else if path_only == "/trade-api/v2/portfolio/balance" {
                Some("kalshi/trade-api/v2/portfolio/balance".to_owned())
            } else if path_only == "/trade-api/v2/portfolio/positions" {
                Some("kalshi/trade-api/v2/portfolio/positions".to_owned())
            } else if path_only == "/trade-api/v2/portfolio/orders" {
                Some("kalshi/trade-api/v2/portfolio/orders".to_owned())
            } else if path_only == "/trade-api/v2/portfolio/fills" {
                Some("kalshi/trade-api/v2/portfolio/fills".to_owned())
            } else if path_only == "/trade-api/v2/portfolio/settlements" {
                Some("kalshi/trade-api/v2/portfolio/settlements".to_owned())
            } else if path_only == "/trade-api/v2/portfolio/events/orders" {
                Some("kalshi/trade-api/v2/portfolio/events/orders".to_owned())
            } else if path_only.starts_with("/trade-api/v2/portfolio/events/orders/") {
                Some("kalshi/trade-api/v2/portfolio/events/orders/{order_id}".to_owned())
            } else {
                None
            }
        }
        "polymarket-us" => {
            if path_only == "/v1/markets" {
                Some("pmus/v1/markets".to_owned())
            } else if path_only.starts_with("/v1/market/slug/") {
                Some("pmus/v1/market/slug/{slug}".to_owned())
            } else if path_only.starts_with("/v1/markets/") && path_only.ends_with("/settlement") {
                Some("pmus/v1/markets/{slug}/settlement".to_owned())
            } else if path_only == "/v1/account/balances" {
                Some("pmus/v1/account/balances".to_owned())
            } else if path_only == "/v1/portfolio/positions" {
                Some("pmus/v1/portfolio/positions".to_owned())
            } else if path_only == "/v1/orders/open" {
                Some("pmus/v1/orders/open".to_owned())
            } else if path_only == "/v1/orders" {
                Some("pmus/v1/orders".to_owned())
            } else if path_only == "/v1/portfolio/activities" {
                Some("pmus/v1/portfolio/activities".to_owned())
            } else if path_only == "/v1/rfqs/quotes" {
                Some("pmus/v1/rfqs/quotes".to_owned())
            } else {
                None
            }
        }
        "coinbase" => {
            if path_only == "/api/v3/brokerage/accounts" {
                Some("coinbase/api/v3/brokerage/accounts".to_owned())
            } else if path_only == "/api/v3/brokerage/cfm/balance_summary" {
                Some("coinbase/api/v3/brokerage/cfm/balance_summary".to_owned())
            } else if path_only == "/api/v3/brokerage/cfm/positions" {
                Some("coinbase/api/v3/brokerage/cfm/positions".to_owned())
            } else if path_only == "/api/v3/brokerage/transaction_summary" {
                Some("coinbase/api/v3/brokerage/transaction_summary".to_owned())
            } else if path_only.starts_with("/api/v3/brokerage/market/products/") {
                Some("coinbase/api/v3/brokerage/market/products/{product_id}".to_owned())
            } else {
                None
            }
        }
        _ => {
            let _ = raw_channel;
            None
        }
    }
}

#[derive(Default)]
struct ChannelFidelity {
    total: u64,
    fit_total: u64,
    assertions_total: u64,
    channel_nad: u64,
    channel_nad_places: BTreeMap<String, (u64, String)>,
    row_nad: u64,
    nad_by_row_place: BTreeMap<(String, String), (u64, String)>,
    codec_refused: u64,
    codec_refusal_samples: Vec<String>,
}

impl ChannelFidelity {
    fn record_establishes(
        &mut self,
        catalog: &codec::rows_description::LoadedCatalog,
        frame: &Node,
        res: exact::evidence::Establishes,
    ) {
        self.total += 1;
        match res {
            exact::evidence::Establishes::What { assertions } => {
                self.fit_total += 1;
                self.assertions_total += assertions.len() as u64;
            }
            exact::evidence::Establishes::NotAsDescribed { of, place } => {
                let p = fmt_place(&place);
                match of {
                    exact::evidence::Reading::Codec => {
                        self.codec_refused += 1;
                    }
                    exact::evidence::Reading::Channel => {
                        self.channel_nad += 1;
                        let entry = self
                            .channel_nad_places
                            .entry(p)
                            .or_insert_with(|| (0, describe_failure_at(frame, &place)));
                        entry.0 += 1;
                    }
                    exact::evidence::Reading::Row { index } => {
                        self.row_nad += 1;
                        let rid = match catalog.row_id(index) {
                            Some(s) => s.to_owned(),
                            None => format!("#{index}"),
                        };
                        let entry = self
                            .nad_by_row_place
                            .entry((rid, p))
                            .or_insert_with(|| (0, describe_failure_at(frame, &place)));
                        entry.0 += 1;
                    }
                }
            }
        }
    }
}

fn eval_received(
    catalog: &codec::rows_description::LoadedCatalog,
    pos: u64,
    origin: &str,
    channel: &str,
    frame: Node,
) -> exact::evidence::Establishes {
    let arrived = exact::evidence::Arrived::from_delivered(
        exact::num::Mag::from_u64(pos),
        exact::evidence::Flow::Received {
            origin: exact::text::Text::from_bytes(origin.as_bytes()),
            channel: exact::text::Text::from_bytes(channel.as_bytes()),
        },
        exact::evidence::Projected::Tree { root: frame },
    );
    catalog.establishes(&arrived)
}

#[test]
#[ignore = "Experiment 1 & catalog fidelity measurement over 122 fixtures + data/live_tape + data/records"]
fn measure_catalog_fidelity_on_fixtures_and_tapes() {
    use base64::engine::general_purpose::STANDARD;
    use base64::Engine as _;
    use codec::rows_description::LoadedCatalog;
    use codec::tree::{http_exchange_node, parse_json_node};
    use exact::evidence::{Establishes, Reading};
    use serde_json::Value;

    let catalog_path = match std::env::var("SEMARB_CATALOG_PATH") {
        Ok(p) => PathBuf::from(p),
        Err(_) => Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/establishes.json"),
    };
    let catalog_bytes = fs::read(&catalog_path).expect("read catalog JSON");
    let catalog = match LoadedCatalog::from_json_bytes(&catalog_bytes) {
        Ok(c) => c,
        Err(err) => panic!(
            "LoadedCatalog::from_json_bytes failed on {}: {err}",
            catalog_path.display()
        ),
    };
    eprintln!(
        "=== CATALOG LOADED + exact::evidence::in_force OK: path={}, channels={}, rows={} ===",
        catalog_path.display(),
        catalog.channels.len(),
        catalog.rows.len()
    );

    let mut expected_by_fixture: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for r in &catalog.rows {
        for fx in &r.fixtures {
            let norm = match fx.strip_prefix("rows/evidence/fixtures/") {
                Some(s) => s.to_owned(),
                None => fx.clone(),
            };
            expected_by_fixture
                .entry(norm)
                .or_default()
                .push(r.row_id.clone());
        }
    }

    // --- PART A: ALL 122 ARCHIVED FIXTURES ---
    let fixtures_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures");
    let mut fixture_files = Vec::new();
    collect_fixture_files(&fixtures_dir, &fixtures_dir, &mut fixture_files);
    fixture_files.sort();

    let mut fx_fit = 0u64;
    let mut fx_assertions = 0u64;
    let mut fx_ch_nad = 0u64;
    let mut fx_row_nad = 0u64;
    let mut fx_proj_err = 0u64;
    let mut fx_failures_json: Vec<Value> = Vec::new();

    eprintln!(
        "\n=== PART A: ALL {} ARCHIVED FIXTURES ===",
        fixture_files.len()
    );
    for (fx_idx, rel) in fixture_files.iter().enumerate() {
        let raw = fs::read(fixtures_dir.join(rel)).expect("read fixture");
        let w: Value = serde_json::from_slice(&raw).expect("parse fixture json");
        let origin = w
            .get("origin")
            .and_then(Value::as_str)
            .expect("fixture origin");
        let channel = w
            .get("channel")
            .and_then(Value::as_str)
            .expect("fixture channel");
        let enc = w
            .get("encoding")
            .and_then(Value::as_str)
            .expect("fixture encoding");

        let payload_bytes: Vec<u8> = match enc {
            "json" => serde_json::to_vec(w.get("payload").expect("json payload")).expect("to_vec"),
            "sbe" | "tws_proto" | "tws_text" | "binary" => STANDARD
                .decode(
                    w.get("payload_b64")
                        .and_then(Value::as_str)
                        .expect("payload_b64"),
                )
                .expect("decode b64"),
            other => panic!("unexpected encoding {other} in {rel}"),
        };

        let body_res = codec::project_channel_node(channel, &payload_bytes);
        let body_node = match body_res {
            Ok(n) => n,
            Err(err) => {
                fx_proj_err += 1;
                eprintln!("  [PROJ_ERR] {rel} ({origin} | {channel}): {err}");
                fx_failures_json.push(serde_json::json!({
                    "fixture": rel, "origin": origin, "channel": channel,
                    "outcome": "proj_err", "detail": err.to_string(),
                }));
                continue;
            }
        };

        let frame_node = match w.get("http_exchange") {
            Some(ex) => {
                let method = ex.get("method").and_then(Value::as_str).expect("method");
                let target = ex.get("target").and_then(Value::as_str).expect("target");
                let status = ex.get("status").and_then(Value::as_u64).expect("status") as u16;
                let mut headers: Vec<(String, String)> = Vec::new();
                if let Some(h_arr) = ex.get("headers").and_then(Value::as_array) {
                    for pair in h_arr {
                        if let Some(pa) = pair.as_array() {
                            if pa.len() == 2 {
                                if let (Some(k), Some(v)) = (pa[0].as_str(), pa[1].as_str()) {
                                    headers.push((k.to_owned(), v.to_owned()));
                                }
                            }
                        }
                    }
                }
                let req_body = match ex.get("request_body") {
                    Some(rb) => {
                        let rb_bytes = serde_json::to_vec(rb).expect("req_body bytes");
                        Some(parse_json_node(&rb_bytes).expect("parse req_body"))
                    }
                    None => None,
                };
                http_exchange_node(method, target, req_body, status, &headers, body_node)
                    .expect("http_exchange_node")
            }
            None => body_node,
        };

        let expected = match expected_by_fixture.get(rel) {
            Some(v) => v.clone(),
            None => Vec::new(),
        };

        // Re-project a clone for failure diagnostics only if needed by running on a fresh clone
        let frame_clone = match w.get("http_exchange") {
            Some(ex) => {
                let b2 = codec::project_channel_node(channel, &payload_bytes).expect("re-proj");
                let method = ex.get("method").and_then(Value::as_str).expect("method");
                let target = ex.get("target").and_then(Value::as_str).expect("target");
                let status = ex.get("status").and_then(Value::as_u64).expect("status") as u16;
                let mut headers: Vec<(String, String)> = Vec::new();
                if let Some(h_arr) = ex.get("headers").and_then(Value::as_array) {
                    for pair in h_arr {
                        if let Some(pa) = pair.as_array() {
                            if pa.len() == 2 {
                                if let (Some(k), Some(v)) = (pa[0].as_str(), pa[1].as_str()) {
                                    headers.push((k.to_owned(), v.to_owned()));
                                }
                            }
                        }
                    }
                }
                let req_body = match ex.get("request_body") {
                    Some(rb) => {
                        let rb_bytes = serde_json::to_vec(rb).expect("req_body bytes");
                        Some(parse_json_node(&rb_bytes).expect("parse req_body"))
                    }
                    None => None,
                };
                http_exchange_node(method, target, req_body, status, &headers, b2)
                    .expect("http_exchange_node")
            }
            None => codec::project_channel_node(channel, &payload_bytes).expect("re-proj"),
        };

        match eval_received(&catalog, (fx_idx as u64) + 1, origin, channel, frame_node) {
            Establishes::What { assertions } => {
                fx_fit += 1;
                fx_assertions += assertions.len() as u64;
            }
            Establishes::NotAsDescribed { of, place } => {
                let p = fmt_place(&place);
                let detail = describe_failure_at(&frame_clone, &place);
                match of {
                    Reading::Channel => {
                        fx_ch_nad += 1;
                        eprintln!(
                            "  [CH_NAD]    {rel} ({origin} | {channel}) expected={expected:?} place={p} | {detail}"
                        );
                        fx_failures_json.push(serde_json::json!({
                            "fixture": rel, "origin": origin, "channel": channel,
                            "expected": expected, "outcome": "channel_nad", "place": p, "detail": detail,
                        }));
                    }
                    Reading::Row { index } => {
                        fx_row_nad += 1;
                        let rid = match catalog.row_id(index) {
                            Some(s) => s.to_owned(),
                            None => format!("#{index}"),
                        };
                        eprintln!(
                            "  [ROW_NAD]   {rel} ({origin} | {channel}) row={rid} place={p} | {detail}"
                        );
                        fx_failures_json.push(serde_json::json!({
                            "fixture": rel, "origin": origin, "channel": channel,
                            "expected": expected, "outcome": "row_nad",
                            "row_id": rid, "place": p, "detail": detail,
                        }));
                    }
                    Reading::Codec => {
                        fx_proj_err += 1;
                        eprintln!("  [CODEC_NAD] {rel} ({origin} | {channel})");
                    }
                }
            }
        }
    }
    eprintln!(
        "FIXTURES SUMMARY: total={}, fit={}, assertions={}, channel_nad={}, row_nad={}, proj_err={}",
        fixture_files.len(),
        fx_fit,
        fx_assertions,
        fx_ch_nad,
        fx_row_nad,
        fx_proj_err
    );

    // --- PART B: ALL 1,166,815 RECORDS IN /Users/owenwassmer/dev/semarb/data/live_tape ---
    let live_tape_dir = Path::new("/Users/owenwassmer/dev/semarb/data/live_tape");
    let mut live_by_ch: BTreeMap<(String, String), ChannelFidelity> = BTreeMap::new();
    let mut live_unmapped: BTreeMap<(String, String, String), u64> = BTreeMap::new();
    let mut live_opened: BTreeMap<(String, String, String, String), u64> = BTreeMap::new();
    let mut live_total_records = 0u64;
    let mut kalshi_unknown_kind_samples: Vec<String> = Vec::new();

    if live_tape_dir.is_dir() {
        eprintln!("\n=== PART B: /Users/owenwassmer/dev/semarb/data/live_tape ===");
        let mut reader = DirReader::open(live_tape_dir);
        let mut streams: BTreeMap<StreamId, (String, String, String, String)> = BTreeMap::new();
        let mut http_last_req: BTreeMap<StreamId, (String, String)> = BTreeMap::new();
        let mut http_last_status: BTreeMap<StreamId, u16> = BTreeMap::new();
        let mut http_last_headers: BTreeMap<StreamId, Vec<(String, String)>> = BTreeMap::new();
        let mut http_bufs: BTreeMap<StreamId, Vec<u8>> = BTreeMap::new();

        loop {
            match reader.next_item().expect("read live_tape") {
                DirNext::End(_) => break,
                DirNext::Marked { .. } => {}
                DirNext::Record(rec) => {
                    live_total_records += 1;
                    let pos = rec.seq.0;
                    match rec.what {
                        What::Opened(o) => {
                            let sid = StreamId(rec.seq);
                            let (transport, endpoint) = match o.carried {
                                Carried::Connection {
                                    transport,
                                    endpoint,
                                } => (transport, endpoint),
                                Carried::Unstated => (String::new(), String::new()),
                            };
                            *live_opened
                                .entry((
                                    o.origin.clone(),
                                    o.channel.clone(),
                                    transport.clone(),
                                    endpoint.clone(),
                                ))
                                .or_insert(0) += 1;
                            streams.insert(sid, (o.origin, o.channel, transport, endpoint));
                        }
                        What::Sent { stream, frame } => {
                            if let Some((_, _, transport, _)) = streams.get(&stream) {
                                if transport == "HTTP/1.1 (RFC 9112), over TLS" && frame.kind == 2 {
                                    let req_txt = String::from_utf8_lossy(&frame.bytes);
                                    if let Some(first_line) = req_txt.lines().next() {
                                        let mut parts = first_line.split_whitespace();
                                        if let (Some(m), Some(t)) = (parts.next(), parts.next()) {
                                            http_last_req
                                                .insert(stream, (m.to_owned(), t.to_owned()));
                                        }
                                    }
                                }
                            }
                        }
                        What::Received { stream, frame } => {
                            let Some((raw_origin, channel, transport, _endpoint)) =
                                streams.get(&stream).cloned()
                            else {
                                continue;
                            };
                            let origin = if raw_origin == "time.cloudflare.com" {
                                "cloudflare_ntp".to_owned()
                            } else {
                                raw_origin
                            };
                            match transport.as_str() {
                                "The WebSocket Protocol (RFC 6455), over TLS" => match frame.kind {
                                    4 | 5 => {
                                        let canon_ch = if channel == "kalshi/trade-api/ws/v2" {
                                            "kalshi/trade-api/ws/v2;use_yes_price=true".to_owned()
                                        } else if channel == "kalshi/trade-api/ws/v2/sbe" {
                                            "kalshi/trade-api/ws/v2/sbe;use_yes_price=true"
                                                .to_owned()
                                        } else {
                                            channel.clone()
                                        };
                                        if catalog.received_channel(&origin, &canon_ch).is_none() {
                                            *live_unmapped
                                                .entry((origin, channel, transport))
                                                .or_insert(0) += 1;
                                            continue;
                                        }
                                        let entry = live_by_ch
                                            .entry((origin.clone(), canon_ch.clone()))
                                            .or_default();
                                        match codec::project_channel_node(&canon_ch, &frame.bytes) {
                                            Ok(node) => {
                                                let res = eval_received(
                                                    &catalog, pos, &origin, &canon_ch, node,
                                                );
                                                if matches!(
                                                    res,
                                                    Establishes::NotAsDescribed {
                                                        of: Reading::Channel,
                                                        ..
                                                    }
                                                ) && origin == "kalshi"
                                                    && kalshi_unknown_kind_samples.len() < 20
                                                {
                                                    let txt = String::from_utf8_lossy(
                                                        &frame.bytes[..frame.bytes.len().min(400)],
                                                    );
                                                    kalshi_unknown_kind_samples
                                                        .push(format!("seq={pos} {txt}"));
                                                }
                                                if matches!(res, Establishes::NotAsDescribed { .. })
                                                {
                                                    let n2 = codec::project_channel_node(
                                                        &canon_ch,
                                                        &frame.bytes,
                                                    )
                                                    .expect("reproj");
                                                    entry.record_establishes(&catalog, &n2, res);
                                                } else {
                                                    entry.record_establishes(
                                                        &catalog,
                                                        &Node::Null,
                                                        res,
                                                    );
                                                }
                                            }
                                            Err(err) => {
                                                entry.total += 1;
                                                entry.codec_refused += 1;
                                                if entry.codec_refusal_samples.len() < 3 {
                                                    entry
                                                        .codec_refusal_samples
                                                        .push(err.to_string());
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                },
                                "HTTP/1.1 (RFC 9112), over TLS" => match frame.kind {
                                    3 => {
                                        let head = String::from_utf8_lossy(&frame.bytes);
                                        let mut lines = head.lines();
                                        let status = match lines.next() {
                                            Some(first) => match first.split_whitespace().nth(1) {
                                                Some(code_s) => match code_s.parse::<u16>() {
                                                    Ok(c) => c,
                                                    Err(_) => 0,
                                                },
                                                None => 0,
                                            },
                                            None => 0,
                                        };
                                        let mut hdrs = Vec::new();
                                        for l in lines {
                                            if let Some((k, v)) = l.split_once(':') {
                                                hdrs.push((
                                                    k.trim().to_ascii_lowercase(),
                                                    v.trim().to_owned(),
                                                ));
                                            }
                                        }
                                        http_last_status.insert(stream, status);
                                        http_last_headers.insert(stream, hdrs);
                                        http_bufs.insert(stream, Vec::new());
                                    }
                                    4 => {
                                        http_bufs
                                            .entry(stream)
                                            .or_default()
                                            .extend_from_slice(&frame.bytes);
                                    }
                                    5 => {
                                        let status = match http_last_status.remove(&stream) {
                                            Some(s) => s,
                                            None => 0,
                                        };
                                        let hdrs = match http_last_headers.remove(&stream) {
                                            Some(h) => h,
                                            None => Vec::new(),
                                        };
                                        let is_gzip = hdrs.iter().any(|(k, v)| {
                                            k == "content-encoding"
                                                && v.to_ascii_lowercase().contains("gzip")
                                        });
                                        let req_opt = http_last_req.get(&stream).cloned();
                                        if let Some(body) = http_bufs.remove(&stream) {
                                            if body.is_empty() || is_gzip {
                                                continue;
                                            }
                                            let Some((method, target)) = req_opt else {
                                                continue;
                                            };
                                            let Some(canon_ch) =
                                                canonical_http_channel(&origin, &channel, &target)
                                            else {
                                                *live_unmapped
                                                    .entry((origin, target, transport))
                                                    .or_insert(0) += 1;
                                                continue;
                                            };
                                            if catalog.received_channel(&origin, &canon_ch).is_none()
                                            {
                                                *live_unmapped
                                                    .entry((origin, canon_ch, transport))
                                                    .or_insert(0) += 1;
                                                continue;
                                            }
                                            let entry = live_by_ch
                                                .entry((origin.clone(), canon_ch.clone()))
                                                .or_default();
                                            match codec::project_channel_node(&canon_ch, &body) {
                                                Ok(body_node) => {
                                                    match http_exchange_node(
                                                        &method, &target, None, status, &hdrs,
                                                        body_node,
                                                    ) {
                                                        Ok(node) => {
                                                            let res = eval_received(
                                                                &catalog, pos, &origin, &canon_ch,
                                                                node,
                                                            );
                                                            if matches!(
                                                                res,
                                                                Establishes::NotAsDescribed { .. }
                                                            ) {
                                                                let b2 =
                                                                    codec::project_channel_node(
                                                                        &canon_ch, &body,
                                                                    )
                                                                    .expect("reproj");
                                                                let n2 = http_exchange_node(
                                                                    &method, &target, None, status,
                                                                    &hdrs, b2,
                                                                )
                                                                .expect("reproj ex");
                                                                entry.record_establishes(
                                                                    &catalog, &n2, res,
                                                                );
                                                            } else {
                                                                entry.record_establishes(
                                                                    &catalog,
                                                                    &Node::Null,
                                                                    res,
                                                                );
                                                            }
                                                        }
                                                        Err(err) => {
                                                            entry.total += 1;
                                                            entry.codec_refused += 1;
                                                            if entry.codec_refusal_samples.len() < 3
                                                            {
                                                                entry
                                                                    .codec_refusal_samples
                                                                    .push(err.to_string());
                                                            }
                                                        }
                                                    }
                                                }
                                                Err(err) => {
                                                    entry.total += 1;
                                                    entry.codec_refused += 1;
                                                    if entry.codec_refusal_samples.len() < 3 {
                                                        entry
                                                            .codec_refusal_samples
                                                            .push(err.to_string());
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                },
                                "TWS API socket" | "NTPv4 datagram (RFC 5905), over UDP" => {
                                    if frame.kind == 2 {
                                        let canon_ch = channel.clone();
                                        if catalog.received_channel(&origin, &canon_ch).is_none() {
                                            *live_unmapped
                                                .entry((origin, channel, transport))
                                                .or_insert(0) += 1;
                                            continue;
                                        }
                                        let entry = live_by_ch
                                            .entry((origin.clone(), canon_ch.clone()))
                                            .or_default();
                                        match codec::project_channel_node(&canon_ch, &frame.bytes) {
                                            Ok(node) => {
                                                let res = eval_received(
                                                    &catalog, pos, &origin, &canon_ch, node,
                                                );
                                                if matches!(res, Establishes::NotAsDescribed { .. })
                                                {
                                                    let n2 = codec::project_channel_node(
                                                        &canon_ch,
                                                        &frame.bytes,
                                                    )
                                                    .expect("reproj");
                                                    entry.record_establishes(&catalog, &n2, res);
                                                } else {
                                                    entry.record_establishes(
                                                        &catalog,
                                                        &Node::Null,
                                                        res,
                                                    );
                                                }
                                            }
                                            Err(err) => {
                                                entry.total += 1;
                                                entry.codec_refused += 1;
                                                if entry.codec_refusal_samples.len() < 3 {
                                                    entry
                                                        .codec_refusal_samples
                                                        .push(err.to_string());
                                                }
                                            }
                                        }
                                    }
                                }
                                _ => {
                                    *live_unmapped
                                        .entry((origin, channel, transport))
                                        .or_insert(0) += 1;
                                }
                            }
                        }
                        What::Stated { .. }
                        | What::Began(_)
                        | What::Stopped { .. }
                        | What::Ended { .. } => {}
                    }
                }
            }
        }

        eprintln!(
            "LIVE_TAPE OPENED STREAMS (total_records={}):",
            live_total_records
        );
        for ((o, ch, tr, ep), cnt) in &live_opened {
            eprintln!("  OPENED [{o} | {ch}] ({tr}) ep={ep} count={cnt}");
        }
        if !kalshi_unknown_kind_samples.is_empty() {
            eprintln!(
                "KALSHI UNKNOWN-KIND FRAMES ({} samples):",
                kalshi_unknown_kind_samples.len()
            );
            for s in &kalshi_unknown_kind_samples {
                eprintln!("  {s}");
            }
        }
        if !live_unmapped.is_empty() {
            eprintln!("LIVE_TAPE UNMAPPED:");
            for ((o, ch, tr), cnt) in &live_unmapped {
                eprintln!("  UNMAPPED [{o} | {ch}] ({tr}) count={cnt}");
            }
        }
        for ((o, ch), f) in &live_by_ch {
            let pct = if f.total > 0 {
                (f.fit_total as f64) * 100.0 / (f.total as f64)
            } else {
                0.0
            };
            eprintln!(
                "  CHANNEL [{o} | {ch}]: total={} fit={} ({:.2}%) assertions={} ch_nad={} row_nad={} codec_refused={}",
                f.total, f.fit_total, pct, f.assertions_total, f.channel_nad, f.row_nad, f.codec_refused
            );
            for (pl, (cnt, sample)) in &f.channel_nad_places {
                eprintln!("    CH_NAD {pl}: {cnt} | {sample}");
            }
            let mut nads: Vec<(&(String, String), &(u64, String))> =
                f.nad_by_row_place.iter().collect();
            nads.sort_by(|a, b| b.1 .0.cmp(&a.1 .0));
            for ((rid, pl), (cnt, sample)) in nads.iter().take(20) {
                eprintln!("    ROW_NAD {rid} @ {pl}: {cnt} | {sample}");
            }
            for s in &f.codec_refusal_samples {
                eprintln!("    REFUSE {s}");
            }
        }
    }

    // --- PART C: MULTI-CHANNEL SAMPLE OF /Users/owenwassmer/dev/semarb/data/records ---
    let segs = discover_record_segments();
    let mut rec_by_ch: BTreeMap<(String, String), ChannelFidelity> = BTreeMap::new();
    let mut rec_pos = 1u64;
    if !segs.is_empty() {
        eprintln!("\n=== PART C: /Users/owenwassmer/dev/semarb/data/records (multi-channel sample) ===");
        let mut seen_per_legacy_ch: BTreeMap<(String, String), u64> = BTreeMap::new();
        let cap_per_legacy = 3_000u64;
        let start = if segs.len() > 12 { segs.len() - 12 } else { 0 };
        for seg_path in &segs[start..] {
            let Ok(Opened::Segment(mut seg)) = jsonl::open(seg_path) else {
                continue;
            };
            let mut seg_examined = 0u64;
            loop {
                match seg.next_line() {
                    Ok(Next::Available(_)) => {}
                    Ok(Next::End(_)) => break,
                    Ok(Next::Record(rec)) => {
                        if rec.origin == jsonl::OWN {
                            continue;
                        }
                        let Frame::Text(txt) = rec.frame else {
                            continue;
                        };
                        let key = (rec.origin.clone(), rec.channel.clone());
                        let seen = seen_per_legacy_ch.entry(key).or_insert(0);
                        if *seen >= cap_per_legacy {
                            seg_examined += 1;
                            if seg_examined > 120_000 {
                                break;
                            }
                            continue;
                        }
                        *seen += 1;
                        let canon_ch = match rec.origin.as_str() {
                            "kalshi" => "kalshi/trade-api/ws/v2;use_yes_price=true",
                            "polymarket-us" => {
                                if rec.channel.starts_with("ws/private") {
                                    "polymarket-us/v1/ws/private"
                                } else {
                                    "polymarket-us/v1/ws/markets"
                                }
                            }
                            _ => continue,
                        };
                        let entry = rec_by_ch
                            .entry((rec.origin.clone(), rec.channel.clone()))
                            .or_default();
                        match codec::project_channel_node(canon_ch, txt.as_bytes()) {
                            Ok(node) => {
                                rec_pos += 1;
                                let res = eval_received(
                                    &catalog,
                                    rec_pos,
                                    &rec.origin,
                                    canon_ch,
                                    node,
                                );
                                if matches!(res, Establishes::NotAsDescribed { .. }) {
                                    let n2 = codec::project_channel_node(canon_ch, txt.as_bytes())
                                        .expect("reproj");
                                    entry.record_establishes(&catalog, &n2, res);
                                } else {
                                    entry.record_establishes(&catalog, &Node::Null, res);
                                }
                            }
                            Err(err) => {
                                entry.total += 1;
                                entry.codec_refused += 1;
                                if entry.codec_refusal_samples.len() < 3 {
                                    entry.codec_refusal_samples.push(err.to_string());
                                }
                            }
                        }
                    }
                    Err(_) => break,
                }
            }
        }
        for ((o, ch), f) in &rec_by_ch {
            let pct = if f.total > 0 {
                (f.fit_total as f64) * 100.0 / (f.total as f64)
            } else {
                0.0
            };
            eprintln!(
                "  RECORDS [{o} | {ch}]: total={} fit={} ({:.2}%) assertions={} ch_nad={} row_nad={} codec_refused={}",
                f.total, f.fit_total, pct, f.assertions_total, f.channel_nad, f.row_nad, f.codec_refused
            );
            for (pl, (cnt, sample)) in &f.channel_nad_places {
                eprintln!("    CH_NAD {pl}: {cnt} | {sample}");
            }
            let mut nads: Vec<(&(String, String), &(u64, String))> =
                f.nad_by_row_place.iter().collect();
            nads.sort_by(|a, b| b.1 .0.cmp(&a.1 .0));
            for ((rid, pl), (cnt, sample)) in nads.iter().take(15) {
                eprintln!("    ROW_NAD {rid} @ {pl}: {cnt} | {sample}");
            }
            for s in &f.codec_refusal_samples {
                eprintln!("    REFUSE {s}");
            }
        }
    }

    if let Ok(report_path) = std::env::var("SEMARB_REPORT_OUT") {
        let mut live_json = serde_json::Map::new();
        for ((o, ch), f) in &live_by_ch {
            let nads: Vec<Value> = f
                .nad_by_row_place
                .iter()
                .map(|((rid, pl), (cnt, s))| {
                    serde_json::json!({"row_id": rid, "place": pl, "count": cnt, "sample": s})
                })
                .collect();
            let ch_nads: Vec<Value> = f
                .channel_nad_places
                .iter()
                .map(|(pl, (cnt, s))| serde_json::json!({"place": pl, "count": cnt, "sample": s}))
                .collect();
            live_json.insert(
                format!("{o}::{ch}"),
                serde_json::json!({
                    "total": f.total,
                    "fit": f.fit_total,
                    "assertions": f.assertions_total,
                    "channel_nad": f.channel_nad,
                    "channel_nad_details": ch_nads,
                    "row_nad": f.row_nad,
                    "codec_refused": f.codec_refused,
                    "nad_details": nads,
                }),
            );
        }
        let mut rec_json = serde_json::Map::new();
        for ((o, ch), f) in &rec_by_ch {
            let nads: Vec<Value> = f
                .nad_by_row_place
                .iter()
                .map(|((rid, pl), (cnt, s))| {
                    serde_json::json!({"row_id": rid, "place": pl, "count": cnt, "sample": s})
                })
                .collect();
            let ch_nads: Vec<Value> = f
                .channel_nad_places
                .iter()
                .map(|(pl, (cnt, s))| serde_json::json!({"place": pl, "count": cnt, "sample": s}))
                .collect();
            rec_json.insert(
                format!("{o}::{ch}"),
                serde_json::json!({
                    "total": f.total,
                    "fit": f.fit_total,
                    "assertions": f.assertions_total,
                    "channel_nad": f.channel_nad,
                    "channel_nad_details": ch_nads,
                    "row_nad": f.row_nad,
                    "codec_refused": f.codec_refused,
                    "nad_details": nads,
                }),
            );
        }
        let doc = serde_json::json!({
            "catalog_path": catalog_path.display().to_string(),
            "channels": catalog.channels.len(),
            "rows": catalog.rows.len(),
            "fixtures": {
                "total": fixture_files.len(),
                "fit": fx_fit,
                "assertions": fx_assertions,
                "channel_nad": fx_ch_nad,
                "row_nad": fx_row_nad,
                "proj_err": fx_proj_err,
                "failures": fx_failures_json,
            },
            "live_tape_total_records": live_total_records,
            "kalshi_unknown_kind_samples": kalshi_unknown_kind_samples,
            "live_tape": live_json,
            "records_sample": rec_json,
        });
        fs::write(
            &report_path,
            serde_json::to_string_pretty(&doc).expect("serialize report"),
        )
        .expect("write report");
        eprintln!("Wrote fidelity report to {report_path}");
    }
}
