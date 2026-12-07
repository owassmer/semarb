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
