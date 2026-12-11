//! Self-describing, 100% bit-exact wire-lossless columnar segment codec (`SACOL001`).
//!
//! Preserves every [`Envelope`] (`Seq`, `Stamp`, `Record`, and every raw payload byte) with
//! cryptographic round-trip SHA-256 verification while eliminating row-wise header repetition,
//! duplicated SBE `(market_id, ticker)` / `creator_hash` / `T=16 -> T=17` RFQ bytes, and
//! interleaved multi-symbol JSON window fragmentation.
//!
//! Layout inside a standard RFC 8878 `xxHash64`-checksummed zstd stream:
//! `[u32: 0xFFFF_FFFF][8B: b"SACOL001"]` followed by versioned typed column sections. Any frame
//! whose payload does not match an exact structured wire template (including new venues, future
//! SBE versions, or unknown JSON shapes) flows through the general zero-overhead symbol-bucketed
//! raw byte column with 100% bit-exact preservation.

use std::collections::HashMap;
use std::io::{self, Read, Write};

use crate::clock::Stamp;
use crate::record::{decode_body, encode_envelope, Direction, Envelope, Record, Seq};

/// Sentinel 4-byte length prefix distinguishing a `SACOL001` columnar block from a standard raw
/// length-prefixed envelope body (`MAX_ENVELOPE_BYTES = 64 MiB < u32::MAX`).
pub const COLUMNAR_MAGIC_LEN: u32 = u32::MAX;

/// Versioned magic identifier immediately following [`COLUMNAR_MAGIC_LEN`].
pub const COLUMNAR_MAGIC_TAG: [u8; 8] = *b"SACOL001";

/// Maximum records permitted in a single columnar block (guards against corrupt headers).
const MAX_COLUMNAR_RECORDS: usize = 32 * 1024 * 1024;
/// Maximum byte length of any single columnar section buffer (`512 MiB`).
const MAX_SECTION_BYTES: usize = 512 * 1024 * 1024;

const REC_NON_FRAME: u8 = 0;
const REC_RAW_GROUPED: u8 = 1;
const REC_KALSHI_T2: u8 = 2;
const REC_KALSHI_T5: u8 = 3;
const REC_KALSHI_T4: u8 = 4;
const REC_KALSHI_T16: u8 = 5;
const REC_KALSHI_T17_MATCHED: u8 = 6;
const REC_KALSHI_T17_FULL: u8 = 7;

const SBE_SCHEMA_ID: u16 = 1;
const SBE_VERSION: u16 = 1;
const SBE_T_OB_DELTA: u16 = 2;
const SBE_T_TRADE: u16 = 4;
const SBE_T_TICKER: u16 = 5;
const SBE_T_RFQ_CREATED: u16 = 16;
const SBE_T_RFQ_DELETED: u16 = 17;

/// Per-category statistics emitted when encoding one columnar block.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ColumnarStats {
    pub total_records: usize,
    pub non_frame_records: usize,
    pub raw_grouped_frames: usize,
    pub kalshi_t2_frames: usize,
    pub kalshi_t5_frames: usize,
    pub kalshi_t4_frames: usize,
    pub kalshi_t16_frames: usize,
    pub kalshi_t17_matched_frames: usize,
    pub kalshi_t17_full_frames: usize,
    pub unique_headers: usize,
    pub unique_markets: usize,
    pub unique_creators: usize,
    pub unique_strings: usize,
    pub raw_groups: usize,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct StreamHeaderKey {
    origin: String,
    channel: String,
    account: String,
    direction: u8,
    kind: u16,
    stream_id: u64,
}

fn dir_to_u8(dir: Direction) -> u8 {
    match dir {
        Direction::In => 0,
        Direction::Out => 1,
    }
}

fn u8_to_dir(b: u8) -> io::Result<Direction> {
    match b {
        0 => Ok(Direction::In),
        1 => Ok(Direction::Out),
        other => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("columnar invalid direction {other}"),
        )),
    }
}

fn diff_u64_as_i64(cur: u64, prev: u64) -> i64 {
    i64::from_le_bytes(cur.wrapping_sub(prev).to_le_bytes())
}

fn add_u64_from_i64(prev: u64, delta: i64) -> u64 {
    prev.wrapping_add(u64::from_le_bytes(delta.to_le_bytes()))
}

fn write_uvarint(out: &mut Vec<u8>, mut u: u64) {
    while u >= 0x80 {
        out.push((u.to_le_bytes()[0] & 0x7f) | 0x80);
        u >>= 7;
    }
    out.push(u.to_le_bytes()[0]);
}

fn write_svarint(out: &mut Vec<u8>, v: i64) {
    let encoded = (v << 1) ^ (v >> 63);
    write_uvarint(out, u64::from_le_bytes(encoded.to_le_bytes()));
}

fn read_uvarint(cur: &mut BufCur<'_>) -> io::Result<u64> {
    let mut result: u64 = 0;
    let mut shift: u32 = 0;
    loop {
        let byte = cur.u8()?;
        let low = u64::from(byte & 0x7f);
        if shift >= 64 || (shift == 63 && low > 1) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "columnar uvarint overflow",
            ));
        }
        result |= low << shift;
        if (byte & 0x80) == 0 {
            return Ok(result);
        }
        shift += 7;
    }
}

fn read_svarint(cur: &mut BufCur<'_>) -> io::Result<i64> {
    let u = read_uvarint(cur)?;
    let raw = (u >> 1) ^ (0u64.wrapping_sub(u & 1));
    Ok(i64::from_le_bytes(raw.to_le_bytes()))
}

fn write_u32_transposed(out: &mut Vec<u8>, vals: &[u32]) {
    for lane in 0..4usize {
        for v in vals {
            out.push(v.to_le_bytes()[lane]);
        }
    }
}

fn read_u32_transposed(cur: &mut BufCur<'_>, n: usize) -> io::Result<Vec<u32>> {
    let total = n
        .checked_mul(4)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "u32 lane overflow"))?;
    let raw = cur.take(total)?;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(u32::from_le_bytes([
            raw[i],
            raw[n + i],
            raw[2 * n + i],
            raw[3 * n + i],
        ]));
    }
    Ok(out)
}

fn write_u16_transposed(out: &mut Vec<u8>, vals: &[u16]) {
    for lane in 0..2usize {
        for v in vals {
            out.push(v.to_le_bytes()[lane]);
        }
    }
}

fn read_u16_transposed(cur: &mut BufCur<'_>, n: usize) -> io::Result<Vec<u16>> {
    let total = n
        .checked_mul(2)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "u16 lane overflow"))?;
    let raw = cur.take(total)?;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(u16::from_le_bytes([raw[i], raw[n + i]]));
    }
    Ok(out)
}

fn write_section<W: Write>(w: &mut W, bytes: &[u8]) -> io::Result<()> {
    if bytes.len() > MAX_SECTION_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "columnar section exceeds MAX_SECTION_BYTES ({})",
                bytes.len()
            ),
        ));
    }
    let len = u32::try_from(bytes.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "section len exceeds u32"))?;
    w.write_all(&len.to_le_bytes())?;
    w.write_all(bytes)?;
    Ok(())
}

fn read_section<R: Read>(r: &mut R) -> io::Result<Vec<u8>> {
    let mut len_buf = [0u8; 4];
    r.read_exact(&mut len_buf)?;
    let len = usize::try_from(u32::from_le_bytes(len_buf))
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "section len overflow"))?;
    if len > MAX_SECTION_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("columnar section length {len} exceeds MAX_SECTION_BYTES"),
        ));
    }
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    Ok(buf)
}

struct BufCur<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> BufCur<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "cursor overflow"))?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "truncated columnar section"))?;
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> io::Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> io::Result<u16> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    fn u32(&mut self) -> io::Result<u32> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn u64(&mut self) -> io::Result<u64> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    fn bytes_u32(&mut self) -> io::Result<&'a [u8]> {
        let len = usize::try_from(self.u32()?)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "slice len overflow"))?;
        self.take(len)
    }

    fn string_u32(&mut self) -> io::Result<String> {
        let raw = self.bytes_u32()?;
        String::from_utf8(raw.to_vec())
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, format!("utf8: {err}")))
    }

    fn expect_eof(&self) -> io::Result<()> {
        if self.pos != self.bytes.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "columnar section trailing bytes: consumed {} of {}",
                    self.pos,
                    self.bytes.len()
                ),
            ));
        }
        Ok(())
    }
}

fn lower_hex_nibble(b: u8) -> Option<u8> {
    if b.is_ascii_digit() {
        Some(b - b'0')
    } else if matches!(b, b'a'..=b'f') {
        Some(b - b'a' + 10)
    } else {
        None
    }
}

/// Strictly parse a canonical 36-byte lowercase hyphenated UUID into 16 raw bytes. Rejects
/// uppercase hex so formatting back is guaranteed 100% byte-for-byte identical.
fn parse_canonical_lower_uuid(raw: &[u8]) -> Option<[u8; 16]> {
    if raw.len() != 36 {
        return None;
    }
    if raw[8] != b'-' || raw[13] != b'-' || raw[18] != b'-' || raw[23] != b'-' {
        return None;
    }
    let offsets: [usize; 16] = [0, 2, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 30, 32, 34];
    let mut out = [0u8; 16];
    for (idx, &off) in offsets.iter().enumerate() {
        let hi = lower_hex_nibble(raw[off])?;
        let lo = lower_hex_nibble(raw[off + 1])?;
        out[idx] = (hi << 4) | lo;
    }
    Some(out)
}

fn format_canonical_lower_uuid(raw: &[u8; 16]) -> [u8; 36] {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = [b'-'; 36];
    let offsets: [usize; 16] = [0, 2, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 30, 32, 34];
    for (idx, &off) in offsets.iter().enumerate() {
        let b = raw[idx];
        out[off] = HEX[usize::from(b >> 4)];
        out[off + 1] = HEX[usize::from(b & 0x0f)];
    }
    out
}

fn bytes_match_at(hay: &[u8], pos: usize, needle: &[u8]) -> bool {
    let end = match pos.checked_add(needle.len()) {
        Some(e) => e,
        None => return false,
    };
    match hay.get(pos..end) {
        Some(slice) => slice == needle,
        None => false,
    }
}

/// Extract a lossless grouping hint (symbol / slug / product / channel) from an arbitrary JSON
/// payload purely to place consecutive updates for the same instrument adjacent for compression.
/// Never alters a single payload byte.
fn extract_json_group_key(payload: &[u8]) -> Vec<u8> {
    if payload.is_empty() || payload[0] != b'{' {
        return Vec::new();
    }
    const KEYS: [&[u8]; 6] = [
        b"\"marketSlug\":\"",
        b"\"product_id\":\"",
        b"\"market_ticker\":\"",
        b"\"event_ticker\":\"",
        b"\"symbol\":\"",
        b"\"channel\":\"",
    ];
    let scan_limit = payload.len().min(512);
    for needle in KEYS {
        if scan_limit < needle.len() {
            continue;
        }
        let max_i = scan_limit - needle.len();
        let mut i = 0usize;
        while i <= max_i {
            if payload[i] == b'"' && bytes_match_at(payload, i, needle) {
                let start = i + needle.len();
                let end_limit = payload.len().min(start + 128);
                let mut j = start;
                while j < end_limit {
                    if payload[j] == b'"' {
                        return payload[start..j].to_vec();
                    }
                    j += 1;
                }
                break;
            }
            i += 1;
        }
    }
    Vec::new()
}

fn le_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

fn le_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn le_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
    ])
}

fn le_i64(b: &[u8], off: usize) -> i64 {
    i64::from_le_bytes([
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
    ])
}

fn copy_16(b: &[u8], off: usize) -> [u8; 16] {
    let mut out = [0u8; 16];
    out.copy_from_slice(&b[off..off + 16]);
    out
}

fn copy_32(b: &[u8], off: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&b[off..off + 32]);
    out
}

fn read_sbe_utf8<'a>(b: &'a [u8], pos: &mut usize) -> Option<&'a [u8]> {
    let len_end = pos.checked_add(4)?;
    if len_end > b.len() {
        return None;
    }
    let len = match usize::try_from(le_u32(b, *pos)) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let end = len_end.checked_add(len)?;
    if end > b.len() {
        return None;
    }
    *pos = end;
    Some(&b[len_end..end])
}

struct T2BucketRow {
    px: u16,
    qty: i64,
    side: u8,
    clk: u64,
    upd_d: i64,
}

struct T5BucketRow {
    vol: i64,
    oi: i64,
    dvol: i64,
    doi: i64,
    bsz: i64,
    asz: i64,
    lsz: i64,
    ets_d: i64,
    lpx: u16,
    bpx: u16,
    apx: u16,
}

struct T16LegRow<'a> {
    side: u8,
    ysv_p: u8,
    ysv_v: i64,
    ev: &'a [u8],
    mk: &'a [u8],
}

struct T16LookupEntry {
    t16_idx: usize,
    creator_id: u32,
    mt_id: u32,
    et_id: u32,
    q_p: u8,
    q_v: i64,
    p_p: u8,
    p_v: i64,
}

/// Encode `envelopes` as one self-describing `SACOL001` columnar block (prefixed with
/// [`COLUMNAR_MAGIC_LEN`] and [`COLUMNAR_MAGIC_TAG`]) into `writer`.
pub fn encode_columnar_block<W: Write>(
    writer: &mut W,
    envelopes: &[Envelope],
) -> io::Result<ColumnarStats> {
    if envelopes.len() > MAX_COLUMNAR_RECORDS {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "columnar block exceeds MAX_COLUMNAR_RECORDS",
        ));
    }

    let mut stats = ColumnarStats {
        total_records: envelopes.len(),
        ..ColumnarStats::default()
    };

    let mut hdr_map: HashMap<StreamHeaderKey, u16> = HashMap::new();
    let mut hdr_list: Vec<StreamHeaderKey> = Vec::new();

    let mut mkt_map: HashMap<([u8; 16], Vec<u8>), u32> = HashMap::new();
    let mut mkt_list: Vec<([u8; 16], Vec<u8>)> = Vec::new();

    let mut creator_map: HashMap<[u8; 32], u32> = HashMap::new();
    let mut creator_list: Vec<[u8; 32]> = Vec::new();

    let mut str_map: HashMap<Vec<u8>, u32> = HashMap::new();
    let mut str_list: Vec<Vec<u8>> = Vec::new();

    let mut raw_group_map: HashMap<(u16, Vec<u8>), u32> = HashMap::new();
    let mut raw_buckets: Vec<Vec<&[u8]>> = Vec::new();

    let mut rec_kinds: Vec<u8> = Vec::with_capacity(envelopes.len());
    let mut frame_hdr_ids: Vec<u16> = Vec::with_capacity(envelopes.len());

    let base_seq = match envelopes.first() {
        Some(e) => e.seq.0,
        None => 0,
    };
    let base_mono = match envelopes.first() {
        Some(e) => e.stamp.monotonic_ns,
        None => 0,
    };
    let base_wm = match envelopes.first() {
        Some(e) => e.stamp.wall_ns.wrapping_sub(e.stamp.monotonic_ns),
        None => 0,
    };
    let mut seq_deltas: Vec<u8> = Vec::with_capacity(envelopes.len());
    let mut mono_deltas: Vec<u8> = Vec::with_capacity(envelopes.len() * 2);
    let mut wm_deltas: Vec<u8> = Vec::with_capacity(envelopes.len());
    let mut prev_seq = base_seq;
    let mut prev_mono = base_mono;
    let mut prev_wm = base_wm;

    let mut non_frame_sec: Vec<u8> = Vec::new();
    let mut raw_group_ids: Vec<u8> = Vec::new();

    // Shared per-(header_id, sid) sequence tracker per template family.
    let mut prev_sseq_t2: HashMap<(u16, u64), u64> = HashMap::new();
    let mut prev_sseq_t5: HashMap<(u16, u64), u64> = HashMap::new();
    let mut prev_sseq_t4: HashMap<(u16, u64), u64> = HashMap::new();
    let mut prev_sseq_t16: HashMap<(u16, u64), u64> = HashMap::new();
    let mut prev_sseq_t17m: HashMap<(u16, u64), u64> = HashMap::new();
    let mut prev_sseq_t17f: HashMap<(u16, u64), u64> = HashMap::new();

    // T=2 arrival columns + zero-overhead market buckets
    let mut t2_mids: Vec<u32> = Vec::new();
    let mut t2_sids: Vec<u8> = Vec::new();
    let mut t2_sseq_d: Vec<u8> = Vec::new();
    let mut t2_send_d: Vec<u8> = Vec::new();
    let mut t2_reqids: Vec<u8> = Vec::new();
    let mut t2_buckets: Vec<Vec<T2BucketRow>> = Vec::new();

    // T=5 arrival columns + zero-overhead market buckets
    let mut t5_mids: Vec<u32> = Vec::new();
    let mut t5_sids: Vec<u8> = Vec::new();
    let mut t5_sseq_d: Vec<u8> = Vec::new();
    let mut t5_send_d: Vec<u8> = Vec::new();
    let mut t5_reqids: Vec<u8> = Vec::new();
    let mut t5_buckets: Vec<Vec<T5BucketRow>> = Vec::new();

    // T=4 trade columns
    let mut t4_sids: Vec<u8> = Vec::new();
    let mut t4_sseq_d: Vec<u8> = Vec::new();
    let mut t4_send_d: Vec<u8> = Vec::new();
    let mut t4_reqids: Vec<u8> = Vec::new();
    let mut t4_qty: Vec<u8> = Vec::new();
    let mut t4_ets_d: Vec<u8> = Vec::new();
    let mut t4_px: Vec<u16> = Vec::new();
    let mut t4_side: Vec<u8> = Vec::new();
    let mut t4_block: Vec<u8> = Vec::new();
    let mut t4_uuids: Vec<u8> = Vec::new();
    let mut t4_tickers: Vec<u8> = Vec::new();

    // T=16 RFQ created columns
    let mut t16_lookup: HashMap<[u8; 16], T16LookupEntry> = HashMap::new();
    let mut t16_sids: Vec<u8> = Vec::new();
    let mut t16_sseq_d: Vec<u8> = Vec::new();
    let mut t16_send_d: Vec<u8> = Vec::new();
    let mut t16_reqids: Vec<u8> = Vec::new();
    let mut t16_creator_ids: Vec<u8> = Vec::new();
    let mut t16_ts_sd: Vec<u8> = Vec::new();
    let mut t16_ts_ns: Vec<u32> = Vec::new();
    let mut t16_qp: Vec<u8> = Vec::new();
    let mut t16_qv: Vec<u8> = Vec::new();
    let mut t16_pp: Vec<u8> = Vec::new();
    let mut t16_pv: Vec<u8> = Vec::new();
    let mut t16_alm: Vec<u8> = Vec::new();
    let mut t16_leg_counts: Vec<u8> = Vec::new();
    let mut t16_leg_sides: Vec<u8> = Vec::new();
    let mut t16_leg_ysv_p: Vec<u8> = Vec::new();
    let mut t16_leg_ysv_v: Vec<u8> = Vec::new();
    let mut t16_leg_ev_ids: Vec<u8> = Vec::new();
    let mut t16_leg_mk_ids: Vec<u8> = Vec::new();
    let mut t16_uuids: Vec<u8> = Vec::new();
    let mut t16_mt_ids: Vec<u8> = Vec::new();
    let mut t16_et_ids: Vec<u8> = Vec::new();
    let mut t16_mc_ids: Vec<u8> = Vec::new();
    let mut t16_rb_ids: Vec<u8> = Vec::new();

    // T=17 matched columns
    let mut t17m_back: Vec<u8> = Vec::new();
    let mut t17m_sids: Vec<u8> = Vec::new();
    let mut t17m_sseq_d: Vec<u8> = Vec::new();
    let mut t17m_send_d: Vec<u8> = Vec::new();
    let mut t17m_reqids: Vec<u8> = Vec::new();
    let mut t17m_ts_sd: Vec<u8> = Vec::new();
    let mut t17m_ts_ns: Vec<u32> = Vec::new();
    let mut t17m_rb_ids: Vec<u8> = Vec::new();

    // T=17 full (unmatched / mismatched) columns
    let mut t17f_sids: Vec<u8> = Vec::new();
    let mut t17f_sseq_d: Vec<u8> = Vec::new();
    let mut t17f_send_d: Vec<u8> = Vec::new();
    let mut t17f_reqids: Vec<u8> = Vec::new();
    let mut t17f_creator_ids: Vec<u8> = Vec::new();
    let mut t17f_ts_sd: Vec<u8> = Vec::new();
    let mut t17f_ts_ns: Vec<u32> = Vec::new();
    let mut t17f_qp: Vec<u8> = Vec::new();
    let mut t17f_qv: Vec<u8> = Vec::new();
    let mut t17f_pp: Vec<u8> = Vec::new();
    let mut t17f_pv: Vec<u8> = Vec::new();
    let mut t17f_uuids: Vec<u8> = Vec::new();
    let mut t17f_mt_ids: Vec<u8> = Vec::new();
    let mut t17f_et_ids: Vec<u8> = Vec::new();
    let mut t17f_rb_ids: Vec<u8> = Vec::new();

    let intern_str = |s: &[u8],
                      map: &mut HashMap<Vec<u8>, u32>,
                      list: &mut Vec<Vec<u8>>|
     -> io::Result<u32> {
        if let Some(&id) = map.get(s) {
            return Ok(id);
        }
        let id = u32::try_from(list.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "str dict overflow"))?;
        let owned = s.to_vec();
        map.insert(owned.clone(), id);
        list.push(owned);
        Ok(id)
    };

    let intern_creator = |h: [u8; 32],
                          map: &mut HashMap<[u8; 32], u32>,
                          list: &mut Vec<[u8; 32]>|
     -> io::Result<u32> {
        if let Some(&id) = map.get(&h) {
            return Ok(id);
        }
        let id = u32::try_from(list.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "creator dict overflow"))?;
        map.insert(h, id);
        list.push(h);
        Ok(id)
    };

    let intern_mkt = |uuid: [u8; 16],
                      ticker: &[u8],
                      map: &mut HashMap<([u8; 16], Vec<u8>), u32>,
                      list: &mut Vec<([u8; 16], Vec<u8>)>,
                      t2_b: &mut Vec<Vec<T2BucketRow>>,
                      t5_b: &mut Vec<Vec<T5BucketRow>>|
     -> io::Result<u32> {
        let key = (uuid, ticker.to_vec());
        if let Some(&id) = map.get(&key) {
            return Ok(id);
        }
        let id = u32::try_from(list.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "mkt dict overflow"))?;
        map.insert(key.clone(), id);
        list.push(key);
        t2_b.push(Vec::new());
        t5_b.push(Vec::new());
        Ok(id)
    };

    for env in envelopes {
        let seq_d = diff_u64_as_i64(env.seq.0, prev_seq);
        prev_seq = env.seq.0;
        write_svarint(&mut seq_deltas, seq_d);

        let mono_d = diff_u64_as_i64(env.stamp.monotonic_ns, prev_mono);
        prev_mono = env.stamp.monotonic_ns;
        write_svarint(&mut mono_deltas, mono_d);

        let wm = env.stamp.wall_ns.wrapping_sub(env.stamp.monotonic_ns);
        let wm_d = diff_u64_as_i64(wm, prev_wm);
        prev_wm = wm;
        write_svarint(&mut wm_deltas, wm_d);

        let wall_ms = i64::try_from(env.stamp.wall_ns / 1_000_000)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "wall_ms overflow"))?;
        let wall_s = i64::try_from(env.stamp.wall_ns / 1_000_000_000)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "wall_s overflow"))?;

        match &env.record {
            Record::Frame {
                stream_id,
                origin,
                channel,
                account,
                direction,
                kind,
                payload,
            } => {
                let hkey = StreamHeaderKey {
                    origin: origin.clone(),
                    channel: channel.clone(),
                    account: account.clone(),
                    direction: dir_to_u8(*direction),
                    kind: *kind,
                    stream_id: *stream_id,
                };
                let hid = match hdr_map.get(&hkey) {
                    Some(&id) => id,
                    None => {
                        let id = u16::try_from(hdr_list.len()).map_err(|_| {
                            io::Error::new(io::ErrorKind::InvalidInput, "header dict exceeds u16")
                        })?;
                        hdr_map.insert(hkey.clone(), id);
                        hdr_list.push(hkey);
                        id
                    }
                };
                frame_hdr_ids.push(hid);

                // Attempt exact structured SBE v1 templates when payload is binary (`kind == 2`).
                if *kind == 2 && payload.len() >= 8 {
                    let bl = le_u16(payload, 0);
                    let tid = le_u16(payload, 2);
                    let sc = le_u16(payload, 4);
                    let ver = le_u16(payload, 6);
                    if sc == SBE_SCHEMA_ID && ver == SBE_VERSION {
                        if tid == SBE_T_OB_DELTA && bl == 75 && payload.len() >= 87 {
                            let tlen = usize::try_from(le_u32(payload, 83)).map_err(|_| {
                                io::Error::new(io::ErrorKind::InvalidData, "tlen overflow")
                            })?;
                            if 87usize.checked_add(tlen) == Some(payload.len()) {
                                let sid = le_u64(payload, 8);
                                let sseq = le_u64(payload, 16);
                                let send_ms = le_i64(payload, 24);
                                let reqid = le_u64(payload, 32);
                                let clk = le_u64(payload, 40);
                                let muuid = copy_16(payload, 48);
                                let px = le_u16(payload, 64);
                                let qty = le_i64(payload, 66);
                                let side = payload[74];
                                let upd_ms = le_i64(payload, 75);
                                let ticker = &payload[87..];
                                let mid = intern_mkt(
                                    muuid,
                                    ticker,
                                    &mut mkt_map,
                                    &mut mkt_list,
                                    &mut t2_buckets,
                                    &mut t5_buckets,
                                )?;
                                let ps = match prev_sseq_t2.get(&(hid, sid)) {
                                    Some(&p) => p,
                                    None => 0,
                                };
                                prev_sseq_t2.insert((hid, sid), sseq);
                                t2_mids.push(mid);
                                write_uvarint(&mut t2_sids, sid);
                                write_svarint(&mut t2_sseq_d, diff_u64_as_i64(sseq, ps));
                                write_svarint(&mut t2_send_d, send_ms.wrapping_sub(wall_ms));
                                write_uvarint(&mut t2_reqids, reqid);
                                let m_idx = usize::try_from(mid).map_err(|_| {
                                    io::Error::new(io::ErrorKind::InvalidData, "mid overflow")
                                })?;
                                t2_buckets[m_idx].push(T2BucketRow {
                                    px,
                                    qty,
                                    side,
                                    clk,
                                    upd_d: upd_ms.wrapping_sub(send_ms),
                                });
                                rec_kinds.push(REC_KALSHI_T2);
                                stats.kalshi_t2_frames += 1;
                                continue;
                            }
                        } else if tid == SBE_T_TICKER && bl == 118 && payload.len() >= 130 {
                            let tlen = usize::try_from(le_u32(payload, 126)).map_err(|_| {
                                io::Error::new(io::ErrorKind::InvalidData, "tlen overflow")
                            })?;
                            if 130usize.checked_add(tlen) == Some(payload.len()) {
                                let sid = le_u64(payload, 8);
                                let sseq = le_u64(payload, 16);
                                let send_ms = le_i64(payload, 24);
                                let reqid = le_u64(payload, 32);
                                let muuid = copy_16(payload, 40);
                                let vol = le_i64(payload, 56);
                                let oi = le_i64(payload, 64);
                                let dvol = le_i64(payload, 72);
                                let doi = le_i64(payload, 80);
                                let bsz = le_i64(payload, 88);
                                let asz = le_i64(payload, 96);
                                let lsz = le_i64(payload, 104);
                                let ets = le_i64(payload, 112);
                                let lpx = le_u16(payload, 120);
                                let bpx = le_u16(payload, 122);
                                let apx = le_u16(payload, 124);
                                let ticker = &payload[130..];
                                let mid = intern_mkt(
                                    muuid,
                                    ticker,
                                    &mut mkt_map,
                                    &mut mkt_list,
                                    &mut t2_buckets,
                                    &mut t5_buckets,
                                )?;
                                let ps = match prev_sseq_t5.get(&(hid, sid)) {
                                    Some(&p) => p,
                                    None => 0,
                                };
                                prev_sseq_t5.insert((hid, sid), sseq);
                                t5_mids.push(mid);
                                write_uvarint(&mut t5_sids, sid);
                                write_svarint(&mut t5_sseq_d, diff_u64_as_i64(sseq, ps));
                                write_svarint(&mut t5_send_d, send_ms.wrapping_sub(wall_ms));
                                write_uvarint(&mut t5_reqids, reqid);
                                let m_idx = usize::try_from(mid).map_err(|_| {
                                    io::Error::new(io::ErrorKind::InvalidData, "mid overflow")
                                })?;
                                t5_buckets[m_idx].push(T5BucketRow {
                                    vol,
                                    oi,
                                    dvol,
                                    doi,
                                    bsz,
                                    asz,
                                    lsz,
                                    ets_d: ets.wrapping_sub(send_ms),
                                    lpx,
                                    bpx,
                                    apx,
                                });
                                rec_kinds.push(REC_KALSHI_T5);
                                stats.kalshi_t5_frames += 1;
                                continue;
                            }
                        } else if tid == SBE_T_TRADE && bl == 68 && payload.len() >= 80 {
                            let tlen = usize::try_from(le_u32(payload, 76)).map_err(|_| {
                                io::Error::new(io::ErrorKind::InvalidData, "tlen overflow")
                            })?;
                            if 80usize.checked_add(tlen) == Some(payload.len()) {
                                let sid = le_u64(payload, 8);
                                let sseq = le_u64(payload, 16);
                                let send_ms = le_i64(payload, 24);
                                let reqid = le_u64(payload, 32);
                                let qty = le_i64(payload, 40);
                                let ets = le_i64(payload, 48);
                                let px = le_u16(payload, 56);
                                let side = payload[58];
                                let is_block = payload[59];
                                let tuuid = copy_16(payload, 60);
                                let ticker_id =
                                    intern_str(&payload[80..], &mut str_map, &mut str_list)?;
                                let ps = match prev_sseq_t4.get(&(hid, sid)) {
                                    Some(&p) => p,
                                    None => 0,
                                };
                                prev_sseq_t4.insert((hid, sid), sseq);
                                write_uvarint(&mut t4_sids, sid);
                                write_svarint(&mut t4_sseq_d, diff_u64_as_i64(sseq, ps));
                                write_svarint(&mut t4_send_d, send_ms.wrapping_sub(wall_ms));
                                write_uvarint(&mut t4_reqids, reqid);
                                write_svarint(&mut t4_qty, qty);
                                write_svarint(&mut t4_ets_d, ets.wrapping_sub(send_ms));
                                t4_px.push(px);
                                t4_side.push(side);
                                t4_block.push(is_block);
                                t4_uuids.extend_from_slice(&tuuid);
                                write_uvarint(&mut t4_tickers, u64::from(ticker_id));
                                rec_kinds.push(REC_KALSHI_T4);
                                stats.kalshi_t4_frames += 1;
                                continue;
                            }
                        } else if tid == SBE_T_RFQ_CREATED && bl == 95 && payload.len() >= 109 {
                            let leg_bl = le_u16(payload, 103);
                            let leg_n = usize::try_from(le_u32(payload, 105)).map_err(|_| {
                                io::Error::new(io::ErrorKind::InvalidData, "leg_n overflow")
                            })?;
                            if leg_bl == 10 {
                                let mut pos = 109usize;
                                let mut legs_ok = true;
                                let mut leg_rows: Vec<T16LegRow<'_>> = Vec::with_capacity(leg_n);
                                for _ in 0..leg_n {
                                    let fixed_end = match pos.checked_add(10) {
                                        Some(e) if e <= payload.len() => e,
                                        Some(_) | None => {
                                            legs_ok = false;
                                            break;
                                        }
                                    };
                                    let l_side = payload[pos];
                                    let l_ysv_p = payload[pos + 1];
                                    let l_ysv_v = le_i64(payload, pos + 2);
                                    pos = fixed_end;
                                    match (
                                        read_sbe_utf8(payload, &mut pos),
                                        read_sbe_utf8(payload, &mut pos),
                                    ) {
                                        (Some(ev), Some(mk)) => {
                                            leg_rows.push(T16LegRow {
                                                side: l_side,
                                                ysv_p: l_ysv_p,
                                                ysv_v: l_ysv_v,
                                                ev,
                                                mk,
                                            });
                                        }
                                        (Some(_), None) | (None, Some(_)) | (None, None) => {
                                            legs_ok = false;
                                            break;
                                        }
                                    }
                                }
                                if legs_ok {
                                    if let (
                                        Some(rfq_id),
                                        Some(mt),
                                        Some(et),
                                        Some(mc),
                                        Some(rb),
                                    ) = (
                                        read_sbe_utf8(payload, &mut pos),
                                        read_sbe_utf8(payload, &mut pos),
                                        read_sbe_utf8(payload, &mut pos),
                                        read_sbe_utf8(payload, &mut pos),
                                        read_sbe_utf8(payload, &mut pos),
                                    ) {
                                        if pos == payload.len() {
                                            if let Some(uuid16) = parse_canonical_lower_uuid(rfq_id)
                                            {
                                                let sid = le_u64(payload, 8);
                                                let sseq = le_u64(payload, 16);
                                                let send_ms = le_i64(payload, 24);
                                                let reqid = le_u64(payload, 32);
                                                let chash = copy_32(payload, 40);
                                                let ts_s = le_i64(payload, 72);
                                                let ts_ns = le_u32(payload, 80);
                                                let q_p = payload[84];
                                                let q_v = le_i64(payload, 85);
                                                let p_p = payload[93];
                                                let p_v = le_i64(payload, 94);
                                                let alm = payload[102];

                                                let creator_id = intern_creator(
                                                    chash,
                                                    &mut creator_map,
                                                    &mut creator_list,
                                                )?;
                                                let mt_id =
                                                    intern_str(mt, &mut str_map, &mut str_list)?;
                                                let et_id =
                                                    intern_str(et, &mut str_map, &mut str_list)?;
                                                let mc_id =
                                                    intern_str(mc, &mut str_map, &mut str_list)?;
                                                let rb_id =
                                                    intern_str(rb, &mut str_map, &mut str_list)?;
                                                let ps = match prev_sseq_t16.get(&(hid, sid)) {
                                                    Some(&p) => p,
                                                    None => 0,
                                                };
                                                prev_sseq_t16.insert((hid, sid), sseq);

                                                write_uvarint(&mut t16_sids, sid);
                                                write_svarint(
                                                    &mut t16_sseq_d,
                                                    diff_u64_as_i64(sseq, ps),
                                                );
                                                write_svarint(
                                                    &mut t16_send_d,
                                                    send_ms.wrapping_sub(wall_ms),
                                                );
                                                write_uvarint(&mut t16_reqids, reqid);
                                                write_uvarint(
                                                    &mut t16_creator_ids,
                                                    u64::from(creator_id),
                                                );
                                                write_svarint(
                                                    &mut t16_ts_sd,
                                                    ts_s.wrapping_sub(wall_s),
                                                );
                                                t16_ts_ns.push(ts_ns);
                                                t16_qp.push(q_p);
                                                write_svarint(&mut t16_qv, q_v);
                                                t16_pp.push(p_p);
                                                write_svarint(&mut t16_pv, p_v);
                                                t16_alm.push(alm);
                                                let ln_u64 = u64::try_from(leg_rows.len())
                                                    .map_err(|_| {
                                                        io::Error::new(
                                                            io::ErrorKind::InvalidInput,
                                                            "leg_n overflow",
                                                        )
                                                    })?;
                                                write_uvarint(&mut t16_leg_counts, ln_u64);
                                                for leg in leg_rows {
                                                    t16_leg_sides.push(leg.side);
                                                    t16_leg_ysv_p.push(leg.ysv_p);
                                                    write_svarint(&mut t16_leg_ysv_v, leg.ysv_v);
                                                    let ev_id = intern_str(
                                                        leg.ev,
                                                        &mut str_map,
                                                        &mut str_list,
                                                    )?;
                                                    let mk_id = intern_str(
                                                        leg.mk,
                                                        &mut str_map,
                                                        &mut str_list,
                                                    )?;
                                                    write_uvarint(
                                                        &mut t16_leg_ev_ids,
                                                        u64::from(ev_id),
                                                    );
                                                    write_uvarint(
                                                        &mut t16_leg_mk_ids,
                                                        u64::from(mk_id),
                                                    );
                                                }
                                                t16_uuids.extend_from_slice(&uuid16);
                                                write_uvarint(&mut t16_mt_ids, u64::from(mt_id));
                                                write_uvarint(&mut t16_et_ids, u64::from(et_id));
                                                write_uvarint(&mut t16_mc_ids, u64::from(mc_id));
                                                write_uvarint(&mut t16_rb_ids, u64::from(rb_id));

                                                let t16_idx = stats.kalshi_t16_frames;
                                                t16_lookup.insert(
                                                    uuid16,
                                                    T16LookupEntry {
                                                        t16_idx,
                                                        creator_id,
                                                        mt_id,
                                                        et_id,
                                                        q_p,
                                                        q_v,
                                                        p_p,
                                                        p_v,
                                                    },
                                                );
                                                rec_kinds.push(REC_KALSHI_T16);
                                                stats.kalshi_t16_frames += 1;
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                        } else if tid == SBE_T_RFQ_DELETED && bl == 94 && payload.len() >= 102 {
                            let mut pos = 102usize;
                            if let (Some(rfq_id), Some(mt), Some(et), Some(rb)) = (
                                read_sbe_utf8(payload, &mut pos),
                                read_sbe_utf8(payload, &mut pos),
                                read_sbe_utf8(payload, &mut pos),
                                read_sbe_utf8(payload, &mut pos),
                            ) {
                                if pos == payload.len() {
                                    if let Some(uuid16) = parse_canonical_lower_uuid(rfq_id) {
                                        let sid = le_u64(payload, 8);
                                        let sseq = le_u64(payload, 16);
                                        let send_ms = le_i64(payload, 24);
                                        let reqid = le_u64(payload, 32);
                                        let chash = copy_32(payload, 40);
                                        let ts_s = le_i64(payload, 72);
                                        let ts_ns = le_u32(payload, 80);
                                        let q_p = payload[84];
                                        let q_v = le_i64(payload, 85);
                                        let p_p = payload[93];
                                        let p_v = le_i64(payload, 94);

                                        let creator_id = intern_creator(
                                            chash,
                                            &mut creator_map,
                                            &mut creator_list,
                                        )?;
                                        let mt_id = intern_str(mt, &mut str_map, &mut str_list)?;
                                        let et_id = intern_str(et, &mut str_map, &mut str_list)?;
                                        let rb_id = intern_str(rb, &mut str_map, &mut str_list)?;

                                        let matched_back = match t16_lookup.get(&uuid16) {
                                            Some(hit)
                                                if hit.creator_id == creator_id
                                                    && hit.mt_id == mt_id
                                                    && hit.et_id == et_id
                                                    && hit.q_p == q_p
                                                    && hit.q_v == q_v
                                                    && hit.p_p == p_p
                                                    && hit.p_v == p_v =>
                                            {
                                                Some(stats.kalshi_t16_frames - hit.t16_idx)
                                            }
                                            Some(_) | None => None,
                                        };
                                        if let Some(back) = matched_back {
                                            let ps = match prev_sseq_t17m.get(&(hid, sid)) {
                                                Some(&p) => p,
                                                None => 0,
                                            };
                                            prev_sseq_t17m.insert((hid, sid), sseq);
                                            let back_u64 = u64::try_from(back).map_err(|_| {
                                                io::Error::new(
                                                    io::ErrorKind::InvalidInput,
                                                    "back delta overflow",
                                                )
                                            })?;
                                            write_uvarint(&mut t17m_back, back_u64);
                                            write_uvarint(&mut t17m_sids, sid);
                                            write_svarint(
                                                &mut t17m_sseq_d,
                                                diff_u64_as_i64(sseq, ps),
                                            );
                                            write_svarint(
                                                &mut t17m_send_d,
                                                send_ms.wrapping_sub(wall_ms),
                                            );
                                            write_uvarint(&mut t17m_reqids, reqid);
                                            write_svarint(
                                                &mut t17m_ts_sd,
                                                ts_s.wrapping_sub(wall_s),
                                            );
                                            t17m_ts_ns.push(ts_ns);
                                            write_uvarint(&mut t17m_rb_ids, u64::from(rb_id));
                                            rec_kinds.push(REC_KALSHI_T17_MATCHED);
                                            stats.kalshi_t17_matched_frames += 1;
                                            continue;
                                        } else {
                                            let ps = match prev_sseq_t17f.get(&(hid, sid)) {
                                                Some(&p) => p,
                                                None => 0,
                                            };
                                            prev_sseq_t17f.insert((hid, sid), sseq);
                                            write_uvarint(&mut t17f_sids, sid);
                                            write_svarint(
                                                &mut t17f_sseq_d,
                                                diff_u64_as_i64(sseq, ps),
                                            );
                                            write_svarint(
                                                &mut t17f_send_d,
                                                send_ms.wrapping_sub(wall_ms),
                                            );
                                            write_uvarint(&mut t17f_reqids, reqid);
                                            write_uvarint(
                                                &mut t17f_creator_ids,
                                                u64::from(creator_id),
                                            );
                                            write_svarint(
                                                &mut t17f_ts_sd,
                                                ts_s.wrapping_sub(wall_s),
                                            );
                                            t17f_ts_ns.push(ts_ns);
                                            t17f_qp.push(q_p);
                                            write_svarint(&mut t17f_qv, q_v);
                                            t17f_pp.push(p_p);
                                            write_svarint(&mut t17f_pv, p_v);
                                            t17f_uuids.extend_from_slice(&uuid16);
                                            write_uvarint(&mut t17f_mt_ids, u64::from(mt_id));
                                            write_uvarint(&mut t17f_et_ids, u64::from(et_id));
                                            write_uvarint(&mut t17f_rb_ids, u64::from(rb_id));
                                            rec_kinds.push(REC_KALSHI_T17_FULL);
                                            stats.kalshi_t17_full_frames += 1;
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // General lossless symbol-bucketed fallback for ALL JSON/text/other binary frames.
                let gkey = (hid, extract_json_group_key(payload));
                let gid = match raw_group_map.get(&gkey) {
                    Some(&id) => id,
                    None => {
                        let id = u32::try_from(raw_buckets.len()).map_err(|_| {
                            io::Error::new(io::ErrorKind::InvalidInput, "raw group overflow")
                        })?;
                        raw_group_map.insert(gkey, id);
                        raw_buckets.push(Vec::new());
                        id
                    }
                };
                let g_idx = usize::try_from(gid)
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "gid overflow"))?;
                raw_buckets[g_idx].push(payload.as_slice());
                write_uvarint(&mut raw_group_ids, u64::from(gid));
                rec_kinds.push(REC_RAW_GROUPED);
                stats.raw_grouped_frames += 1;
            }
            Record::Began { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. }
            | Record::Stopped { .. } => {
                let framed = encode_envelope(env)?;
                // `encode_envelope` already starts with `[u32 body_len][body...]`.
                non_frame_sec.extend_from_slice(&framed);
                rec_kinds.push(REC_NON_FRAME);
                stats.non_frame_records += 1;
            }
        }
    }

    stats.unique_headers = hdr_list.len();
    stats.unique_markets = mkt_list.len();
    stats.unique_creators = creator_list.len();
    stats.unique_strings = str_list.len();
    stats.raw_groups = raw_buckets.len();

    // Write columnar block header directly to `writer`.
    writer.write_all(&COLUMNAR_MAGIC_LEN.to_le_bytes())?;
    writer.write_all(&COLUMNAR_MAGIC_TAG)?;

    let mut meta = Vec::with_capacity(64);
    let put_count = |buf: &mut Vec<u8>, n: usize| -> io::Result<()> {
        let v = u32::try_from(n)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "count exceeds u32"))?;
        buf.extend_from_slice(&v.to_le_bytes());
        Ok(())
    };
    put_count(&mut meta, envelopes.len())?;
    meta.extend_from_slice(&base_seq.to_le_bytes());
    meta.extend_from_slice(&base_mono.to_le_bytes());
    meta.extend_from_slice(&base_wm.to_le_bytes());
    put_count(&mut meta, hdr_list.len())?;
    put_count(&mut meta, mkt_list.len())?;
    put_count(&mut meta, creator_list.len())?;
    put_count(&mut meta, str_list.len())?;
    put_count(&mut meta, raw_buckets.len())?;
    put_count(&mut meta, stats.non_frame_records)?;
    put_count(&mut meta, stats.raw_grouped_frames)?;
    put_count(&mut meta, stats.kalshi_t2_frames)?;
    put_count(&mut meta, stats.kalshi_t5_frames)?;
    put_count(&mut meta, stats.kalshi_t4_frames)?;
    put_count(&mut meta, stats.kalshi_t16_frames)?;
    put_count(&mut meta, stats.kalshi_t17_matched_frames)?;
    put_count(&mut meta, stats.kalshi_t17_full_frames)?;
    write_section(writer, &meta)?;

    // Section: dictionaries.
    let mut hdr_sec = Vec::new();
    for h in &hdr_list {
        for s in [&h.origin, &h.channel, &h.account] {
            let l = u32::try_from(s.len())
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "str len"))?;
            hdr_sec.extend_from_slice(&l.to_le_bytes());
            hdr_sec.extend_from_slice(s.as_bytes());
        }
        hdr_sec.push(h.direction);
        hdr_sec.extend_from_slice(&h.kind.to_le_bytes());
        hdr_sec.extend_from_slice(&h.stream_id.to_le_bytes());
    }
    write_section(writer, &hdr_sec)?;

    let mut mkt_sec = Vec::with_capacity(mkt_list.len() * 48);
    for (uuid, ticker) in &mkt_list {
        mkt_sec.extend_from_slice(uuid);
        let l = u32::try_from(ticker.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "ticker len"))?;
        mkt_sec.extend_from_slice(&l.to_le_bytes());
        mkt_sec.extend_from_slice(ticker);
    }
    write_section(writer, &mkt_sec)?;

    let mut creator_sec = Vec::with_capacity(creator_list.len() * 32);
    for c in &creator_list {
        creator_sec.extend_from_slice(c);
    }
    write_section(writer, &creator_sec)?;

    let mut str_sec = Vec::with_capacity(str_list.len() * 32);
    for s in &str_list {
        let l = u32::try_from(s.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "str len"))?;
        str_sec.extend_from_slice(&l.to_le_bytes());
        str_sec.extend_from_slice(s);
    }
    write_section(writer, &str_sec)?;

    // Section: record skeleton & envelope timestamps.
    write_section(writer, &rec_kinds)?;
    let mut hdr_id_bytes = Vec::with_capacity(frame_hdr_ids.len() * 2);
    write_u16_transposed(&mut hdr_id_bytes, &frame_hdr_ids);
    write_section(writer, &hdr_id_bytes)?;
    write_section(writer, &seq_deltas)?;
    write_section(writer, &mono_deltas)?;
    write_section(writer, &wm_deltas)?;

    // Section 0: Non-frame envelopes.
    write_section(writer, &non_frame_sec)?;

    // Section 1: Zero-overhead symbol-bucketed raw frames.
    write_section(writer, &raw_group_ids)?;
    let mut raw_lens = Vec::with_capacity(stats.raw_grouped_frames * 2);
    for bucket in &raw_buckets {
        for p in bucket {
            let l = u64::try_from(p.len())
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "payload len"))?;
            write_uvarint(&mut raw_lens, l);
        }
    }
    write_section(writer, &raw_lens)?;
    // Stream bucket payload bytes directly in chunks (avoids allocating one giant contiguous copy).
    let mut total_raw_pay: u64 = 0;
    for bucket in &raw_buckets {
        for p in bucket {
            let l = u64::try_from(p.len())
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "payload len"))?;
            total_raw_pay = total_raw_pay
                .checked_add(l)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "raw pay overflow"))?;
        }
    }
    writer.write_all(&total_raw_pay.to_le_bytes())?;
    for bucket in &raw_buckets {
        for p in bucket {
            writer.write_all(p)?;
        }
    }

    // Section 2: Kalshi SBE T=2 OB_DELTA (arrival order + zero-overhead market buckets).
    let mut t2_mid_bytes = Vec::with_capacity(t2_mids.len() * 2);
    for &m in &t2_mids {
        write_uvarint(&mut t2_mid_bytes, u64::from(m));
    }
    write_section(writer, &t2_mid_bytes)?;
    write_section(writer, &t2_sids)?;
    write_section(writer, &t2_sseq_d)?;
    write_section(writer, &t2_send_d)?;
    write_section(writer, &t2_reqids)?;
    let mut t2_px_d = Vec::with_capacity(stats.kalshi_t2_frames * 2);
    let mut t2_qty_col = Vec::with_capacity(stats.kalshi_t2_frames * 2);
    let mut t2_side_col = Vec::with_capacity(stats.kalshi_t2_frames);
    let mut t2_clk_d = Vec::with_capacity(stats.kalshi_t2_frames * 2);
    let mut t2_upd_d = Vec::with_capacity(stats.kalshi_t2_frames);
    for bucket in &t2_buckets {
        let mut prev_px: i64 = 0;
        let mut prev_clk: u64 = 0;
        for row in bucket {
            let px_i = i64::from(row.px);
            write_svarint(&mut t2_px_d, px_i.wrapping_sub(prev_px));
            prev_px = px_i;
            write_svarint(&mut t2_qty_col, row.qty);
            t2_side_col.push(row.side);
            write_svarint(&mut t2_clk_d, diff_u64_as_i64(row.clk, prev_clk));
            prev_clk = row.clk;
            write_svarint(&mut t2_upd_d, row.upd_d);
        }
    }
    write_section(writer, &t2_px_d)?;
    write_section(writer, &t2_qty_col)?;
    write_section(writer, &t2_side_col)?;
    write_section(writer, &t2_clk_d)?;
    write_section(writer, &t2_upd_d)?;

    // Section 3: Kalshi SBE T=5 TICKER (arrival order + zero-overhead market buckets).
    let mut t5_mid_bytes = Vec::with_capacity(t5_mids.len() * 2);
    for &m in &t5_mids {
        write_uvarint(&mut t5_mid_bytes, u64::from(m));
    }
    write_section(writer, &t5_mid_bytes)?;
    write_section(writer, &t5_sids)?;
    write_section(writer, &t5_sseq_d)?;
    write_section(writer, &t5_send_d)?;
    write_section(writer, &t5_reqids)?;
    let mut t5_cols: [Vec<u8>; 11] = [
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    ];
    for bucket in &t5_buckets {
        let mut prev: [i64; 11] = [0; 11];
        for row in bucket {
            let cur: [i64; 11] = [
                row.vol,
                row.oi,
                row.dvol,
                row.doi,
                row.bsz,
                row.asz,
                row.lsz,
                row.ets_d,
                i64::from(row.lpx),
                i64::from(row.bpx),
                i64::from(row.apx),
            ];
            for k in 0..11usize {
                if k == 7 {
                    // `ets_d` is already relative to `send_ms`.
                    write_svarint(&mut t5_cols[k], cur[k]);
                } else {
                    write_svarint(&mut t5_cols[k], cur[k].wrapping_sub(prev[k]));
                    prev[k] = cur[k];
                }
            }
        }
    }
    for col in &t5_cols {
        write_section(writer, col)?;
    }

    // Section 4: Kalshi SBE T=4 TRADE.
    write_section(writer, &t4_sids)?;
    write_section(writer, &t4_sseq_d)?;
    write_section(writer, &t4_send_d)?;
    write_section(writer, &t4_reqids)?;
    write_section(writer, &t4_qty)?;
    write_section(writer, &t4_ets_d)?;
    let mut t4_px_bytes = Vec::with_capacity(t4_px.len() * 2);
    write_u16_transposed(&mut t4_px_bytes, &t4_px);
    write_section(writer, &t4_px_bytes)?;
    write_section(writer, &t4_side)?;
    write_section(writer, &t4_block)?;
    write_section(writer, &t4_uuids)?;
    write_section(writer, &t4_tickers)?;

    // Section 5: Kalshi SBE T=16 RFQ_CREATED.
    write_section(writer, &t16_sids)?;
    write_section(writer, &t16_sseq_d)?;
    write_section(writer, &t16_send_d)?;
    write_section(writer, &t16_reqids)?;
    write_section(writer, &t16_creator_ids)?;
    write_section(writer, &t16_ts_sd)?;
    let mut t16_ns_bytes = Vec::with_capacity(t16_ts_ns.len() * 4);
    write_u32_transposed(&mut t16_ns_bytes, &t16_ts_ns);
    write_section(writer, &t16_ns_bytes)?;
    write_section(writer, &t16_qp)?;
    write_section(writer, &t16_qv)?;
    write_section(writer, &t16_pp)?;
    write_section(writer, &t16_pv)?;
    write_section(writer, &t16_alm)?;
    write_section(writer, &t16_leg_counts)?;
    write_section(writer, &t16_leg_sides)?;
    write_section(writer, &t16_leg_ysv_p)?;
    write_section(writer, &t16_leg_ysv_v)?;
    write_section(writer, &t16_leg_ev_ids)?;
    write_section(writer, &t16_leg_mk_ids)?;
    write_section(writer, &t16_uuids)?;
    write_section(writer, &t16_mt_ids)?;
    write_section(writer, &t16_et_ids)?;
    write_section(writer, &t16_mc_ids)?;
    write_section(writer, &t16_rb_ids)?;

    // Section 6: Kalshi SBE T=17 matched to T=16.
    write_section(writer, &t17m_back)?;
    write_section(writer, &t17m_sids)?;
    write_section(writer, &t17m_sseq_d)?;
    write_section(writer, &t17m_send_d)?;
    write_section(writer, &t17m_reqids)?;
    write_section(writer, &t17m_ts_sd)?;
    let mut t17m_ns_bytes = Vec::with_capacity(t17m_ts_ns.len() * 4);
    write_u32_transposed(&mut t17m_ns_bytes, &t17m_ts_ns);
    write_section(writer, &t17m_ns_bytes)?;
    write_section(writer, &t17m_rb_ids)?;

    // Section 7: Kalshi SBE T=17 full (unmatched/mismatched).
    write_section(writer, &t17f_sids)?;
    write_section(writer, &t17f_sseq_d)?;
    write_section(writer, &t17f_send_d)?;
    write_section(writer, &t17f_reqids)?;
    write_section(writer, &t17f_creator_ids)?;
    write_section(writer, &t17f_ts_sd)?;
    let mut t17f_ns_bytes = Vec::with_capacity(t17f_ts_ns.len() * 4);
    write_u32_transposed(&mut t17f_ns_bytes, &t17f_ts_ns);
    write_section(writer, &t17f_ns_bytes)?;
    write_section(writer, &t17f_qp)?;
    write_section(writer, &t17f_qv)?;
    write_section(writer, &t17f_pp)?;
    write_section(writer, &t17f_pv)?;
    write_section(writer, &t17f_uuids)?;
    write_section(writer, &t17f_mt_ids)?;
    write_section(writer, &t17f_et_ids)?;
    write_section(writer, &t17f_rb_ids)?;

    Ok(stats)
}

fn push_sbe_utf8(out: &mut Vec<u8>, bytes: &[u8]) -> io::Result<()> {
    let l = u32::try_from(bytes.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "sbe utf8 len"))?;
    out.extend_from_slice(&l.to_le_bytes());
    out.extend_from_slice(bytes);
    Ok(())
}

struct DecodedT16Ref {
    creator_hash: [u8; 32],
    mt_id: u32,
    et_id: u32,
    q_p: u8,
    q_v: i64,
    p_p: u8,
    p_v: i64,
    rfq_uuid: [u8; 16],
}

/// Decode one `SACOL001` columnar block from `reader` (starting immediately AFTER the 4-byte
/// [`COLUMNAR_MAGIC_LEN`] sentinel has been consumed), returning the exact bit-identical
/// [`Envelope`] sequence.
pub fn decode_columnar_block<R: Read>(reader: &mut R) -> io::Result<Vec<Envelope>> {
    let mut tag = [0u8; 8];
    reader.read_exact(&mut tag)?;
    if tag != COLUMNAR_MAGIC_TAG {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("unsupported columnar block magic {:?}", tag),
        ));
    }

    let meta_bytes = read_section(reader)?;
    let mut mc = BufCur::new(&meta_bytes);
    let total_records = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "total_records overflow"))?;
    if total_records > MAX_COLUMNAR_RECORDS {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("columnar total_records {total_records} exceeds limit"),
        ));
    }
    let base_seq = mc.u64()?;
    let base_mono = mc.u64()?;
    let base_wm = mc.u64()?;
    let hdr_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "hdr_count"))?;
    let mkt_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "mkt_count"))?;
    let creator_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "creator_count"))?;
    let str_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "str_count"))?;
    let raw_group_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "raw_group_count"))?;
    let non_frame_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "non_frame_count"))?;
    let raw_grouped_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "raw_grouped_count"))?;
    let t2_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t2_count"))?;
    let t5_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t5_count"))?;
    let t4_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t4_count"))?;
    let t16_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t16_count"))?;
    let t17m_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t17m_count"))?;
    let t17f_count = usize::try_from(mc.u32()?)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t17f_count"))?;
    mc.expect_eof()?;

    let frame_count = total_records
        .checked_sub(non_frame_count)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "non_frame_count > total"))?;
    let sum_frames = raw_grouped_count
        .checked_add(t2_count)
        .and_then(|v| v.checked_add(t5_count))
        .and_then(|v| v.checked_add(t4_count))
        .and_then(|v| v.checked_add(t16_count))
        .and_then(|v| v.checked_add(t17m_count))
        .and_then(|v| v.checked_add(t17f_count))
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "frame count sum overflow"))?;
    if sum_frames != frame_count {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "columnar frame counts do not sum to total_records - non_frame_count",
        ));
    }

    // Read dictionaries.
    let hdr_sec = read_section(reader)?;
    let mut hc = BufCur::new(&hdr_sec);
    let mut hdr_list = Vec::with_capacity(hdr_count);
    for _ in 0..hdr_count {
        let origin = hc.string_u32()?;
        let channel = hc.string_u32()?;
        let account = hc.string_u32()?;
        let direction = hc.u8()?;
        let _ = u8_to_dir(direction)?;
        let kind = hc.u16()?;
        let stream_id = hc.u64()?;
        hdr_list.push(StreamHeaderKey {
            origin,
            channel,
            account,
            direction,
            kind,
            stream_id,
        });
    }
    hc.expect_eof()?;

    let mkt_sec = read_section(reader)?;
    let mut mkc = BufCur::new(&mkt_sec);
    let mut mkt_list: Vec<([u8; 16], Vec<u8>)> = Vec::with_capacity(mkt_count);
    for _ in 0..mkt_count {
        let u = copy_16(mkc.take(16)?, 0);
        let t = mkc.bytes_u32()?.to_vec();
        mkt_list.push((u, t));
    }
    mkc.expect_eof()?;

    let creator_sec = read_section(reader)?;
    let mut cc = BufCur::new(&creator_sec);
    let mut creator_list: Vec<[u8; 32]> = Vec::with_capacity(creator_count);
    for _ in 0..creator_count {
        creator_list.push(copy_32(cc.take(32)?, 0));
    }
    cc.expect_eof()?;

    let str_sec = read_section(reader)?;
    let mut sc = BufCur::new(&str_sec);
    let mut str_list: Vec<Vec<u8>> = Vec::with_capacity(str_count);
    for _ in 0..str_count {
        str_list.push(sc.bytes_u32()?.to_vec());
    }
    sc.expect_eof()?;

    // Skeleton columns.
    let rec_kinds = read_section(reader)?;
    if rec_kinds.len() != total_records {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "rec_kinds length mismatch",
        ));
    }
    let hdr_id_sec = read_section(reader)?;
    let mut hic = BufCur::new(&hdr_id_sec);
    let frame_hdr_ids = read_u16_transposed(&mut hic, frame_count)?;
    hic.expect_eof()?;

    let seq_sec = read_section(reader)?;
    let mono_sec = read_section(reader)?;
    let wm_sec = read_section(reader)?;
    let mut seq_c = BufCur::new(&seq_sec);
    let mut mono_c = BufCur::new(&mono_sec);
    let mut wm_c = BufCur::new(&wm_sec);

    // Section 0: Non-frame envelopes.
    let non_frame_sec = read_section(reader)?;
    let mut nfc = BufCur::new(&non_frame_sec);

    // Section 1: Zero-overhead symbol-bucketed raw frames.
    let raw_gid_sec = read_section(reader)?;
    let mut rgc = BufCur::new(&raw_gid_sec);
    let mut raw_gids: Vec<usize> = Vec::with_capacity(raw_grouped_count);
    let mut raw_group_counts = vec![0usize; raw_group_count];
    for _ in 0..raw_grouped_count {
        let gid = usize::try_from(read_uvarint(&mut rgc)?)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "gid overflow"))?;
        if gid >= raw_group_count {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "raw group id out of range",
            ));
        }
        raw_gids.push(gid);
        raw_group_counts[gid] += 1;
    }
    rgc.expect_eof()?;

    let raw_lens_sec = read_section(reader)?;
    let mut rlc = BufCur::new(&raw_lens_sec);
    let mut raw_group_lens: Vec<Vec<usize>> = Vec::with_capacity(raw_group_count);
    let mut expected_pay_bytes: u64 = 0;
    for &cnt in &raw_group_counts {
        let mut lens = Vec::with_capacity(cnt);
        for _ in 0..cnt {
            let l_u64 = read_uvarint(&mut rlc)?;
            let l = usize::try_from(l_u64)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "raw len overflow"))?;
            expected_pay_bytes = expected_pay_bytes.checked_add(l_u64).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "raw pay sum overflow")
            })?;
            lens.push(l);
        }
        raw_group_lens.push(lens);
    }
    rlc.expect_eof()?;

    let mut total_raw_pay_buf = [0u8; 8];
    reader.read_exact(&mut total_raw_pay_buf)?;
    let total_raw_pay = u64::from_le_bytes(total_raw_pay_buf);
    if total_raw_pay != expected_pay_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "raw payload total length mismatch",
        ));
    }
    let mut raw_buckets: Vec<Vec<Vec<u8>>> = Vec::with_capacity(raw_group_count);
    for lens in &raw_group_lens {
        let mut bucket = Vec::with_capacity(lens.len());
        for &l in lens {
            let mut p = vec![0u8; l];
            reader.read_exact(&mut p)?;
            bucket.push(p);
        }
        raw_buckets.push(bucket);
    }
    let mut raw_bucket_pos = vec![0usize; raw_group_count];

    // Section 2: Kalshi SBE T=2 OB_DELTA.
    let t2_mid_sec = read_section(reader)?;
    let t2_sid_sec = read_section(reader)?;
    let t2_sseq_sec = read_section(reader)?;
    let t2_send_sec = read_section(reader)?;
    let t2_req_sec = read_section(reader)?;
    let t2_px_sec = read_section(reader)?;
    let t2_qty_sec = read_section(reader)?;
    let t2_side_sec = read_section(reader)?;
    let t2_clk_sec = read_section(reader)?;
    let t2_upd_sec = read_section(reader)?;

    let mut t2_mc = BufCur::new(&t2_mid_sec);
    let mut t2_mids = Vec::with_capacity(t2_count);
    let mut t2_mkt_counts = vec![0usize; mkt_count];
    for _ in 0..t2_count {
        let mid = usize::try_from(read_uvarint(&mut t2_mc)?)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t2 mid overflow"))?;
        if mid >= mkt_count {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "t2 mid out of range",
            ));
        }
        t2_mids.push(mid);
        t2_mkt_counts[mid] += 1;
    }
    t2_mc.expect_eof()?;

    let mut t2_px_c = BufCur::new(&t2_px_sec);
    let mut t2_qty_c = BufCur::new(&t2_qty_sec);
    let mut t2_side_c = BufCur::new(&t2_side_sec);
    let mut t2_clk_c = BufCur::new(&t2_clk_sec);
    let mut t2_upd_c = BufCur::new(&t2_upd_sec);
    let mut t2_buckets: Vec<Vec<T2BucketRow>> = Vec::with_capacity(mkt_count);
    for &cnt in &t2_mkt_counts {
        let mut bucket = Vec::with_capacity(cnt);
        let mut prev_px: i64 = 0;
        let mut prev_clk: u64 = 0;
        for _ in 0..cnt {
            prev_px = prev_px.wrapping_add(read_svarint(&mut t2_px_c)?);
            let px = u16::try_from(prev_px)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t2 px range"))?;
            let qty = read_svarint(&mut t2_qty_c)?;
            let side = t2_side_c.u8()?;
            prev_clk = add_u64_from_i64(prev_clk, read_svarint(&mut t2_clk_c)?);
            let upd_d = read_svarint(&mut t2_upd_c)?;
            bucket.push(T2BucketRow {
                px,
                qty,
                side,
                clk: prev_clk,
                upd_d,
            });
        }
        t2_buckets.push(bucket);
    }
    t2_px_c.expect_eof()?;
    t2_qty_c.expect_eof()?;
    t2_side_c.expect_eof()?;
    t2_clk_c.expect_eof()?;
    t2_upd_c.expect_eof()?;
    let mut t2_bucket_pos = vec![0usize; mkt_count];
    let mut t2_sid_c = BufCur::new(&t2_sid_sec);
    let mut t2_sseq_c = BufCur::new(&t2_sseq_sec);
    let mut t2_send_c = BufCur::new(&t2_send_sec);
    let mut t2_req_c = BufCur::new(&t2_req_sec);
    let mut prev_sseq_t2: HashMap<(u16, u64), u64> = HashMap::new();

    // Section 3: Kalshi SBE T=5 TICKER.
    let t5_mid_sec = read_section(reader)?;
    let t5_sid_sec = read_section(reader)?;
    let t5_sseq_sec = read_section(reader)?;
    let t5_send_sec = read_section(reader)?;
    let t5_req_sec = read_section(reader)?;
    let mut t5_col_secs: Vec<Vec<u8>> = Vec::with_capacity(11);
    for _ in 0..11 {
        t5_col_secs.push(read_section(reader)?);
    }

    let mut t5_mc = BufCur::new(&t5_mid_sec);
    let mut t5_mids = Vec::with_capacity(t5_count);
    let mut t5_mkt_counts = vec![0usize; mkt_count];
    for _ in 0..t5_count {
        let mid = usize::try_from(read_uvarint(&mut t5_mc)?)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t5 mid overflow"))?;
        if mid >= mkt_count {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "t5 mid out of range",
            ));
        }
        t5_mids.push(mid);
        t5_mkt_counts[mid] += 1;
    }
    t5_mc.expect_eof()?;

    let mut t5_col_cs: Vec<BufCur<'_>> = t5_col_secs.iter().map(|s| BufCur::new(s)).collect();
    let mut t5_buckets: Vec<Vec<T5BucketRow>> = Vec::with_capacity(mkt_count);
    for &cnt in &t5_mkt_counts {
        let mut bucket = Vec::with_capacity(cnt);
        let mut prev: [i64; 11] = [0; 11];
        for _ in 0..cnt {
            let mut vals: [i64; 11] = [0; 11];
            for k in 0..11usize {
                let d = read_svarint(&mut t5_col_cs[k])?;
                if k == 7 {
                    vals[k] = d;
                } else {
                    prev[k] = prev[k].wrapping_add(d);
                    vals[k] = prev[k];
                }
            }
            bucket.push(T5BucketRow {
                vol: vals[0],
                oi: vals[1],
                dvol: vals[2],
                doi: vals[3],
                bsz: vals[4],
                asz: vals[5],
                lsz: vals[6],
                ets_d: vals[7],
                lpx: u16::try_from(vals[8])
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t5 lpx"))?,
                bpx: u16::try_from(vals[9])
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t5 bpx"))?,
                apx: u16::try_from(vals[10])
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "t5 apx"))?,
            });
        }
        t5_buckets.push(bucket);
    }
    for c in &t5_col_cs {
        c.expect_eof()?;
    }
    let mut t5_bucket_pos = vec![0usize; mkt_count];
    let mut t5_sid_c = BufCur::new(&t5_sid_sec);
    let mut t5_sseq_c = BufCur::new(&t5_sseq_sec);
    let mut t5_send_c = BufCur::new(&t5_send_sec);
    let mut t5_req_c = BufCur::new(&t5_req_sec);
    let mut prev_sseq_t5: HashMap<(u16, u64), u64> = HashMap::new();

    // Section 4: Kalshi SBE T=4 TRADE.
    let t4_sid_sec = read_section(reader)?;
    let t4_sseq_sec = read_section(reader)?;
    let t4_send_sec = read_section(reader)?;
    let t4_req_sec = read_section(reader)?;
    let t4_qty_sec = read_section(reader)?;
    let t4_ets_sec = read_section(reader)?;
    let t4_px_sec = read_section(reader)?;
    let t4_side_sec = read_section(reader)?;
    let t4_block_sec = read_section(reader)?;
    let t4_uuid_sec = read_section(reader)?;
    let t4_ticker_sec = read_section(reader)?;

    let mut t4_sid_c = BufCur::new(&t4_sid_sec);
    let mut t4_sseq_c = BufCur::new(&t4_sseq_sec);
    let mut t4_send_c = BufCur::new(&t4_send_sec);
    let mut t4_req_c = BufCur::new(&t4_req_sec);
    let mut t4_qty_c = BufCur::new(&t4_qty_sec);
    let mut t4_ets_c = BufCur::new(&t4_ets_sec);
    let mut t4_px_c = BufCur::new(&t4_px_sec);
    let t4_px_vals = read_u16_transposed(&mut t4_px_c, t4_count)?;
    t4_px_c.expect_eof()?;
    let mut t4_side_c = BufCur::new(&t4_side_sec);
    let mut t4_block_c = BufCur::new(&t4_block_sec);
    let mut t4_uuid_c = BufCur::new(&t4_uuid_sec);
    let mut t4_ticker_c = BufCur::new(&t4_ticker_sec);
    let mut prev_sseq_t4: HashMap<(u16, u64), u64> = HashMap::new();

    // Section 5: Kalshi SBE T=16 RFQ_CREATED.
    let t16_sid_sec = read_section(reader)?;
    let t16_sseq_sec = read_section(reader)?;
    let t16_send_sec = read_section(reader)?;
    let t16_req_sec = read_section(reader)?;
    let t16_cid_sec = read_section(reader)?;
    let t16_ts_sd_sec = read_section(reader)?;
    let t16_ts_ns_sec = read_section(reader)?;
    let t16_qp_sec = read_section(reader)?;
    let t16_qv_sec = read_section(reader)?;
    let t16_pp_sec = read_section(reader)?;
    let t16_pv_sec = read_section(reader)?;
    let t16_alm_sec = read_section(reader)?;
    let t16_lc_sec = read_section(reader)?;
    let t16_lside_sec = read_section(reader)?;
    let t16_lyp_sec = read_section(reader)?;
    let t16_lyv_sec = read_section(reader)?;
    let t16_lev_sec = read_section(reader)?;
    let t16_lmk_sec = read_section(reader)?;
    let t16_uuid_sec = read_section(reader)?;
    let t16_mt_sec = read_section(reader)?;
    let t16_et_sec = read_section(reader)?;
    let t16_mc_sec = read_section(reader)?;
    let t16_rb_sec = read_section(reader)?;

    let mut t16_sid_c = BufCur::new(&t16_sid_sec);
    let mut t16_sseq_c = BufCur::new(&t16_sseq_sec);
    let mut t16_send_c = BufCur::new(&t16_send_sec);
    let mut t16_req_c = BufCur::new(&t16_req_sec);
    let mut t16_cid_c = BufCur::new(&t16_cid_sec);
    let mut t16_ts_sd_c = BufCur::new(&t16_ts_sd_sec);
    let mut t16_ts_ns_c = BufCur::new(&t16_ts_ns_sec);
    let t16_ts_ns_vals = read_u32_transposed(&mut t16_ts_ns_c, t16_count)?;
    t16_ts_ns_c.expect_eof()?;
    let mut t16_qp_c = BufCur::new(&t16_qp_sec);
    let mut t16_qv_c = BufCur::new(&t16_qv_sec);
    let mut t16_pp_c = BufCur::new(&t16_pp_sec);
    let mut t16_pv_c = BufCur::new(&t16_pv_sec);
    let mut t16_alm_c = BufCur::new(&t16_alm_sec);
    let mut t16_lc_c = BufCur::new(&t16_lc_sec);
    let mut t16_lside_c = BufCur::new(&t16_lside_sec);
    let mut t16_lyp_c = BufCur::new(&t16_lyp_sec);
    let mut t16_lyv_c = BufCur::new(&t16_lyv_sec);
    let mut t16_lev_c = BufCur::new(&t16_lev_sec);
    let mut t16_lmk_c = BufCur::new(&t16_lmk_sec);
    let mut t16_uuid_c = BufCur::new(&t16_uuid_sec);
    let mut t16_mt_c = BufCur::new(&t16_mt_sec);
    let mut t16_et_c = BufCur::new(&t16_et_sec);
    let mut t16_mc_c = BufCur::new(&t16_mc_sec);
    let mut t16_rb_c = BufCur::new(&t16_rb_sec);
    let mut prev_sseq_t16: HashMap<(u16, u64), u64> = HashMap::new();
    let mut decoded_t16: Vec<DecodedT16Ref> = Vec::with_capacity(t16_count);

    // Section 6: Kalshi SBE T=17 matched.
    let t17m_back_sec = read_section(reader)?;
    let t17m_sid_sec = read_section(reader)?;
    let t17m_sseq_sec = read_section(reader)?;
    let t17m_send_sec = read_section(reader)?;
    let t17m_req_sec = read_section(reader)?;
    let t17m_ts_sd_sec = read_section(reader)?;
    let t17m_ts_ns_sec = read_section(reader)?;
    let t17m_rb_sec = read_section(reader)?;

    let mut t17m_back_c = BufCur::new(&t17m_back_sec);
    let mut t17m_sid_c = BufCur::new(&t17m_sid_sec);
    let mut t17m_sseq_c = BufCur::new(&t17m_sseq_sec);
    let mut t17m_send_c = BufCur::new(&t17m_send_sec);
    let mut t17m_req_c = BufCur::new(&t17m_req_sec);
    let mut t17m_ts_sd_c = BufCur::new(&t17m_ts_sd_sec);
    let mut t17m_ts_ns_c = BufCur::new(&t17m_ts_ns_sec);
    let t17m_ts_ns_vals = read_u32_transposed(&mut t17m_ts_ns_c, t17m_count)?;
    t17m_ts_ns_c.expect_eof()?;
    let mut t17m_rb_c = BufCur::new(&t17m_rb_sec);
    let mut prev_sseq_t17m: HashMap<(u16, u64), u64> = HashMap::new();

    // Section 7: Kalshi SBE T=17 full.
    let t17f_sid_sec = read_section(reader)?;
    let t17f_sseq_sec = read_section(reader)?;
    let t17f_send_sec = read_section(reader)?;
    let t17f_req_sec = read_section(reader)?;
    let t17f_cid_sec = read_section(reader)?;
    let t17f_ts_sd_sec = read_section(reader)?;
    let t17f_ts_ns_sec = read_section(reader)?;
    let t17f_qp_sec = read_section(reader)?;
    let t17f_qv_sec = read_section(reader)?;
    let t17f_pp_sec = read_section(reader)?;
    let t17f_pv_sec = read_section(reader)?;
    let t17f_uuid_sec = read_section(reader)?;
    let t17f_mt_sec = read_section(reader)?;
    let t17f_et_sec = read_section(reader)?;
    let t17f_rb_sec = read_section(reader)?;

    let mut t17f_sid_c = BufCur::new(&t17f_sid_sec);
    let mut t17f_sseq_c = BufCur::new(&t17f_sseq_sec);
    let mut t17f_send_c = BufCur::new(&t17f_send_sec);
    let mut t17f_req_c = BufCur::new(&t17f_req_sec);
    let mut t17f_cid_c = BufCur::new(&t17f_cid_sec);
    let mut t17f_ts_sd_c = BufCur::new(&t17f_ts_sd_sec);
    let mut t17f_ts_ns_c = BufCur::new(&t17f_ts_ns_sec);
    let t17f_ts_ns_vals = read_u32_transposed(&mut t17f_ts_ns_c, t17f_count)?;
    t17f_ts_ns_c.expect_eof()?;
    let mut t17f_qp_c = BufCur::new(&t17f_qp_sec);
    let mut t17f_qv_c = BufCur::new(&t17f_qv_sec);
    let mut t17f_pp_c = BufCur::new(&t17f_pp_sec);
    let mut t17f_pv_c = BufCur::new(&t17f_pv_sec);
    let mut t17f_uuid_c = BufCur::new(&t17f_uuid_sec);
    let mut t17f_mt_c = BufCur::new(&t17f_mt_sec);
    let mut t17f_et_c = BufCur::new(&t17f_et_sec);
    let mut t17f_rb_c = BufCur::new(&t17f_rb_sec);
    let mut prev_sseq_t17f: HashMap<(u16, u64), u64> = HashMap::new();

    let get_str = |id: u64| -> io::Result<&[u8]> {
        let idx = usize::try_from(id)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "str id overflow"))?;
        str_list
            .get(idx)
            .map(Vec::as_slice)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "str id out of range"))
    };
    let get_creator = |id: u64| -> io::Result<[u8; 32]> {
        let idx = usize::try_from(id)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "creator id overflow"))?;
        creator_list
            .get(idx)
            .copied()
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "creator id out of range"))
    };

    // Reconstruct every Envelope in exact original arrival order.
    let mut out: Vec<Envelope> = Vec::with_capacity(total_records);
    let mut cur_seq = base_seq;
    let mut cur_mono = base_mono;
    let mut cur_wm = base_wm;
    let mut frame_i = 0usize;
    let mut raw_i = 0usize;
    let mut t2_i = 0usize;
    let mut t5_i = 0usize;
    let mut t4_i = 0usize;
    let mut t16_i = 0usize;
    let mut t17m_i = 0usize;
    let mut t17f_i = 0usize;

    for &rk in &rec_kinds {
        cur_seq = add_u64_from_i64(cur_seq, read_svarint(&mut seq_c)?);
        cur_mono = add_u64_from_i64(cur_mono, read_svarint(&mut mono_c)?);
        cur_wm = add_u64_from_i64(cur_wm, read_svarint(&mut wm_c)?);
        let wall_ns = cur_mono.wrapping_add(cur_wm);
        let stamp = Stamp {
            wall_ns,
            monotonic_ns: cur_mono,
        };
        let wall_ms = i64::try_from(wall_ns / 1_000_000)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "wall_ms overflow"))?;
        let wall_s = i64::try_from(wall_ns / 1_000_000_000)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "wall_s overflow"))?;

        if rk == REC_NON_FRAME {
            let body = nfc.bytes_u32()?;
            let env = decode_body(body)?;
            if env.seq != Seq(cur_seq) || env.stamp != stamp {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "columnar non-frame envelope header mismatch",
                ));
            }
            out.push(env);
            continue;
        }

        let hid = *frame_hdr_ids
            .get(frame_i)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "frame_hdr_ids underflow"))?;
        frame_i += 1;
        let hdr = hdr_list
            .get(usize::from(hid))
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "hdr id out of range"))?;

        let payload: Vec<u8> = match rk {
            REC_RAW_GROUPED => {
                let gid = *raw_gids.get(raw_i).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "raw_gids underflow")
                })?;
                raw_i += 1;
                let pos = raw_bucket_pos[gid];
                raw_bucket_pos[gid] += 1;
                std::mem::take(&mut raw_buckets[gid][pos])
            }
            REC_KALSHI_T2 => {
                let mid = t2_mids[t2_i];
                t2_i += 1;
                let sid = read_uvarint(&mut t2_sid_c)?;
                let ps = match prev_sseq_t2.get(&(hid, sid)) {
                    Some(&p) => p,
                    None => 0,
                };
                let sseq = add_u64_from_i64(ps, read_svarint(&mut t2_sseq_c)?);
                prev_sseq_t2.insert((hid, sid), sseq);
                let send_ms = wall_ms.wrapping_add(read_svarint(&mut t2_send_c)?);
                let reqid = read_uvarint(&mut t2_req_c)?;
                let bpos = t2_bucket_pos[mid];
                t2_bucket_pos[mid] += 1;
                let row = &t2_buckets[mid][bpos];
                let (muuid, ticker) = &mkt_list[mid];
                let upd_ms = send_ms.wrapping_add(row.upd_d);

                let mut pay = Vec::with_capacity(87 + ticker.len());
                pay.extend_from_slice(&75u16.to_le_bytes());
                pay.extend_from_slice(&SBE_T_OB_DELTA.to_le_bytes());
                pay.extend_from_slice(&SBE_SCHEMA_ID.to_le_bytes());
                pay.extend_from_slice(&SBE_VERSION.to_le_bytes());
                pay.extend_from_slice(&sid.to_le_bytes());
                pay.extend_from_slice(&sseq.to_le_bytes());
                pay.extend_from_slice(&send_ms.to_le_bytes());
                pay.extend_from_slice(&reqid.to_le_bytes());
                pay.extend_from_slice(&row.clk.to_le_bytes());
                pay.extend_from_slice(muuid);
                pay.extend_from_slice(&row.px.to_le_bytes());
                pay.extend_from_slice(&row.qty.to_le_bytes());
                pay.push(row.side);
                pay.extend_from_slice(&upd_ms.to_le_bytes());
                push_sbe_utf8(&mut pay, ticker)?;
                pay
            }
            REC_KALSHI_T5 => {
                let mid = t5_mids[t5_i];
                t5_i += 1;
                let sid = read_uvarint(&mut t5_sid_c)?;
                let ps = match prev_sseq_t5.get(&(hid, sid)) {
                    Some(&p) => p,
                    None => 0,
                };
                let sseq = add_u64_from_i64(ps, read_svarint(&mut t5_sseq_c)?);
                prev_sseq_t5.insert((hid, sid), sseq);
                let send_ms = wall_ms.wrapping_add(read_svarint(&mut t5_send_c)?);
                let reqid = read_uvarint(&mut t5_req_c)?;
                let bpos = t5_bucket_pos[mid];
                t5_bucket_pos[mid] += 1;
                let row = &t5_buckets[mid][bpos];
                let (muuid, ticker) = &mkt_list[mid];
                let ets = send_ms.wrapping_add(row.ets_d);

                let mut pay = Vec::with_capacity(130 + ticker.len());
                pay.extend_from_slice(&118u16.to_le_bytes());
                pay.extend_from_slice(&SBE_T_TICKER.to_le_bytes());
                pay.extend_from_slice(&SBE_SCHEMA_ID.to_le_bytes());
                pay.extend_from_slice(&SBE_VERSION.to_le_bytes());
                pay.extend_from_slice(&sid.to_le_bytes());
                pay.extend_from_slice(&sseq.to_le_bytes());
                pay.extend_from_slice(&send_ms.to_le_bytes());
                pay.extend_from_slice(&reqid.to_le_bytes());
                pay.extend_from_slice(muuid);
                pay.extend_from_slice(&row.vol.to_le_bytes());
                pay.extend_from_slice(&row.oi.to_le_bytes());
                pay.extend_from_slice(&row.dvol.to_le_bytes());
                pay.extend_from_slice(&row.doi.to_le_bytes());
                pay.extend_from_slice(&row.bsz.to_le_bytes());
                pay.extend_from_slice(&row.asz.to_le_bytes());
                pay.extend_from_slice(&row.lsz.to_le_bytes());
                pay.extend_from_slice(&ets.to_le_bytes());
                pay.extend_from_slice(&row.lpx.to_le_bytes());
                pay.extend_from_slice(&row.bpx.to_le_bytes());
                pay.extend_from_slice(&row.apx.to_le_bytes());
                push_sbe_utf8(&mut pay, ticker)?;
                pay
            }
            REC_KALSHI_T4 => {
                let sid = read_uvarint(&mut t4_sid_c)?;
                let ps = match prev_sseq_t4.get(&(hid, sid)) {
                    Some(&p) => p,
                    None => 0,
                };
                let sseq = add_u64_from_i64(ps, read_svarint(&mut t4_sseq_c)?);
                prev_sseq_t4.insert((hid, sid), sseq);
                let send_ms = wall_ms.wrapping_add(read_svarint(&mut t4_send_c)?);
                let reqid = read_uvarint(&mut t4_req_c)?;
                let qty = read_svarint(&mut t4_qty_c)?;
                let ets = send_ms.wrapping_add(read_svarint(&mut t4_ets_c)?);
                let px = t4_px_vals[t4_i];
                t4_i += 1;
                let side = t4_side_c.u8()?;
                let is_block = t4_block_c.u8()?;
                let tuuid = copy_16(t4_uuid_c.take(16)?, 0);
                let ticker = get_str(read_uvarint(&mut t4_ticker_c)?)?;

                let mut pay = Vec::with_capacity(80 + ticker.len());
                pay.extend_from_slice(&68u16.to_le_bytes());
                pay.extend_from_slice(&SBE_T_TRADE.to_le_bytes());
                pay.extend_from_slice(&SBE_SCHEMA_ID.to_le_bytes());
                pay.extend_from_slice(&SBE_VERSION.to_le_bytes());
                pay.extend_from_slice(&sid.to_le_bytes());
                pay.extend_from_slice(&sseq.to_le_bytes());
                pay.extend_from_slice(&send_ms.to_le_bytes());
                pay.extend_from_slice(&reqid.to_le_bytes());
                pay.extend_from_slice(&qty.to_le_bytes());
                pay.extend_from_slice(&ets.to_le_bytes());
                pay.extend_from_slice(&px.to_le_bytes());
                pay.push(side);
                pay.push(is_block);
                pay.extend_from_slice(&tuuid);
                push_sbe_utf8(&mut pay, ticker)?;
                pay
            }
            REC_KALSHI_T16 => {
                let sid = read_uvarint(&mut t16_sid_c)?;
                let ps = match prev_sseq_t16.get(&(hid, sid)) {
                    Some(&p) => p,
                    None => 0,
                };
                let sseq = add_u64_from_i64(ps, read_svarint(&mut t16_sseq_c)?);
                prev_sseq_t16.insert((hid, sid), sseq);
                let send_ms = wall_ms.wrapping_add(read_svarint(&mut t16_send_c)?);
                let reqid = read_uvarint(&mut t16_req_c)?;
                let chash = get_creator(read_uvarint(&mut t16_cid_c)?)?;
                let ts_s = wall_s.wrapping_add(read_svarint(&mut t16_ts_sd_c)?);
                let ts_ns = t16_ts_ns_vals[t16_i];
                t16_i += 1;
                let q_p = t16_qp_c.u8()?;
                let q_v = read_svarint(&mut t16_qv_c)?;
                let p_p = t16_pp_c.u8()?;
                let p_v = read_svarint(&mut t16_pv_c)?;
                let alm = t16_alm_c.u8()?;
                let leg_n_u64 = read_uvarint(&mut t16_lc_c)?;
                let leg_n_u32 = u32::try_from(leg_n_u64)
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "leg_n"))?;
                let leg_n = usize::try_from(leg_n_u32)
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "leg_n usize"))?;
                let uuid16 = copy_16(t16_uuid_c.take(16)?, 0);
                let mt_id = u32::try_from(read_uvarint(&mut t16_mt_c)?)
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "mt_id"))?;
                let et_id = u32::try_from(read_uvarint(&mut t16_et_c)?)
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "et_id"))?;
                let mc_id = read_uvarint(&mut t16_mc_c)?;
                let rb_id = read_uvarint(&mut t16_rb_c)?;

                let mut pay = Vec::with_capacity(256);
                pay.extend_from_slice(&95u16.to_le_bytes());
                pay.extend_from_slice(&SBE_T_RFQ_CREATED.to_le_bytes());
                pay.extend_from_slice(&SBE_SCHEMA_ID.to_le_bytes());
                pay.extend_from_slice(&SBE_VERSION.to_le_bytes());
                pay.extend_from_slice(&sid.to_le_bytes());
                pay.extend_from_slice(&sseq.to_le_bytes());
                pay.extend_from_slice(&send_ms.to_le_bytes());
                pay.extend_from_slice(&reqid.to_le_bytes());
                pay.extend_from_slice(&chash);
                pay.extend_from_slice(&ts_s.to_le_bytes());
                pay.extend_from_slice(&ts_ns.to_le_bytes());
                pay.push(q_p);
                pay.extend_from_slice(&q_v.to_le_bytes());
                pay.push(p_p);
                pay.extend_from_slice(&p_v.to_le_bytes());
                pay.push(alm);
                pay.extend_from_slice(&10u16.to_le_bytes());
                pay.extend_from_slice(&leg_n_u32.to_le_bytes());
                for _ in 0..leg_n {
                    let l_side = t16_lside_c.u8()?;
                    let l_ysv_p = t16_lyp_c.u8()?;
                    let l_ysv_v = read_svarint(&mut t16_lyv_c)?;
                    pay.push(l_side);
                    pay.push(l_ysv_p);
                    pay.extend_from_slice(&l_ysv_v.to_le_bytes());
                    let ev = get_str(read_uvarint(&mut t16_lev_c)?)?;
                    let mk = get_str(read_uvarint(&mut t16_lmk_c)?)?;
                    push_sbe_utf8(&mut pay, ev)?;
                    push_sbe_utf8(&mut pay, mk)?;
                }
                let uuid_str = format_canonical_lower_uuid(&uuid16);
                push_sbe_utf8(&mut pay, &uuid_str)?;
                push_sbe_utf8(&mut pay, get_str(u64::from(mt_id))?)?;
                push_sbe_utf8(&mut pay, get_str(u64::from(et_id))?)?;
                push_sbe_utf8(&mut pay, get_str(mc_id)?)?;
                push_sbe_utf8(&mut pay, get_str(rb_id)?)?;

                decoded_t16.push(DecodedT16Ref {
                    creator_hash: chash,
                    mt_id,
                    et_id,
                    q_p,
                    q_v,
                    p_p,
                    p_v,
                    rfq_uuid: uuid16,
                });
                pay
            }
            REC_KALSHI_T17_MATCHED => {
                let back = usize::try_from(read_uvarint(&mut t17m_back_c)?)
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "back overflow"))?;
                let ref_idx = decoded_t16.len().checked_sub(back).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "t17 back-reference out of range")
                })?;
                let src = &decoded_t16[ref_idx];
                let sid = read_uvarint(&mut t17m_sid_c)?;
                let ps = match prev_sseq_t17m.get(&(hid, sid)) {
                    Some(&p) => p,
                    None => 0,
                };
                let sseq = add_u64_from_i64(ps, read_svarint(&mut t17m_sseq_c)?);
                prev_sseq_t17m.insert((hid, sid), sseq);
                let send_ms = wall_ms.wrapping_add(read_svarint(&mut t17m_send_c)?);
                let reqid = read_uvarint(&mut t17m_req_c)?;
                let ts_s = wall_s.wrapping_add(read_svarint(&mut t17m_ts_sd_c)?);
                let ts_ns = t17m_ts_ns_vals[t17m_i];
                t17m_i += 1;
                let rb = get_str(read_uvarint(&mut t17m_rb_c)?)?;

                let mut pay = Vec::with_capacity(220);
                pay.extend_from_slice(&94u16.to_le_bytes());
                pay.extend_from_slice(&SBE_T_RFQ_DELETED.to_le_bytes());
                pay.extend_from_slice(&SBE_SCHEMA_ID.to_le_bytes());
                pay.extend_from_slice(&SBE_VERSION.to_le_bytes());
                pay.extend_from_slice(&sid.to_le_bytes());
                pay.extend_from_slice(&sseq.to_le_bytes());
                pay.extend_from_slice(&send_ms.to_le_bytes());
                pay.extend_from_slice(&reqid.to_le_bytes());
                pay.extend_from_slice(&src.creator_hash);
                pay.extend_from_slice(&ts_s.to_le_bytes());
                pay.extend_from_slice(&ts_ns.to_le_bytes());
                pay.push(src.q_p);
                pay.extend_from_slice(&src.q_v.to_le_bytes());
                pay.push(src.p_p);
                pay.extend_from_slice(&src.p_v.to_le_bytes());
                let uuid_str = format_canonical_lower_uuid(&src.rfq_uuid);
                push_sbe_utf8(&mut pay, &uuid_str)?;
                push_sbe_utf8(&mut pay, get_str(u64::from(src.mt_id))?)?;
                push_sbe_utf8(&mut pay, get_str(u64::from(src.et_id))?)?;
                push_sbe_utf8(&mut pay, rb)?;
                pay
            }
            REC_KALSHI_T17_FULL => {
                let sid = read_uvarint(&mut t17f_sid_c)?;
                let ps = match prev_sseq_t17f.get(&(hid, sid)) {
                    Some(&p) => p,
                    None => 0,
                };
                let sseq = add_u64_from_i64(ps, read_svarint(&mut t17f_sseq_c)?);
                prev_sseq_t17f.insert((hid, sid), sseq);
                let send_ms = wall_ms.wrapping_add(read_svarint(&mut t17f_send_c)?);
                let reqid = read_uvarint(&mut t17f_req_c)?;
                let chash = get_creator(read_uvarint(&mut t17f_cid_c)?)?;
                let ts_s = wall_s.wrapping_add(read_svarint(&mut t17f_ts_sd_c)?);
                let ts_ns = t17f_ts_ns_vals[t17f_i];
                t17f_i += 1;
                let q_p = t17f_qp_c.u8()?;
                let q_v = read_svarint(&mut t17f_qv_c)?;
                let p_p = t17f_pp_c.u8()?;
                let p_v = read_svarint(&mut t17f_pv_c)?;
                let uuid16 = copy_16(t17f_uuid_c.take(16)?, 0);
                let mt = get_str(read_uvarint(&mut t17f_mt_c)?)?;
                let et = get_str(read_uvarint(&mut t17f_et_c)?)?;
                let rb = get_str(read_uvarint(&mut t17f_rb_c)?)?;

                let mut pay = Vec::with_capacity(220);
                pay.extend_from_slice(&94u16.to_le_bytes());
                pay.extend_from_slice(&SBE_T_RFQ_DELETED.to_le_bytes());
                pay.extend_from_slice(&SBE_SCHEMA_ID.to_le_bytes());
                pay.extend_from_slice(&SBE_VERSION.to_le_bytes());
                pay.extend_from_slice(&sid.to_le_bytes());
                pay.extend_from_slice(&sseq.to_le_bytes());
                pay.extend_from_slice(&send_ms.to_le_bytes());
                pay.extend_from_slice(&reqid.to_le_bytes());
                pay.extend_from_slice(&chash);
                pay.extend_from_slice(&ts_s.to_le_bytes());
                pay.extend_from_slice(&ts_ns.to_le_bytes());
                pay.push(q_p);
                pay.extend_from_slice(&q_v.to_le_bytes());
                pay.push(p_p);
                pay.extend_from_slice(&p_v.to_le_bytes());
                let uuid_str = format_canonical_lower_uuid(&uuid16);
                push_sbe_utf8(&mut pay, &uuid_str)?;
                push_sbe_utf8(&mut pay, mt)?;
                push_sbe_utf8(&mut pay, et)?;
                push_sbe_utf8(&mut pay, rb)?;
                pay
            }
            other => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("unknown columnar record kind {other}"),
                ));
            }
        };

        out.push(Envelope {
            seq: Seq(cur_seq),
            stamp,
            record: Record::Frame {
                stream_id: hdr.stream_id,
                origin: hdr.origin.clone(),
                channel: hdr.channel.clone(),
                account: hdr.account.clone(),
                direction: u8_to_dir(hdr.direction)?,
                kind: hdr.kind,
                payload,
            },
        });
    }

    // Strict EOF checks across every section cursor.
    seq_c.expect_eof()?;
    mono_c.expect_eof()?;
    wm_c.expect_eof()?;
    nfc.expect_eof()?;
    t2_sid_c.expect_eof()?;
    t2_sseq_c.expect_eof()?;
    t2_send_c.expect_eof()?;
    t2_req_c.expect_eof()?;
    t5_sid_c.expect_eof()?;
    t5_sseq_c.expect_eof()?;
    t5_send_c.expect_eof()?;
    t5_req_c.expect_eof()?;
    t4_sid_c.expect_eof()?;
    t4_sseq_c.expect_eof()?;
    t4_send_c.expect_eof()?;
    t4_req_c.expect_eof()?;
    t4_qty_c.expect_eof()?;
    t4_ets_c.expect_eof()?;
    t4_side_c.expect_eof()?;
    t4_block_c.expect_eof()?;
    t4_uuid_c.expect_eof()?;
    t4_ticker_c.expect_eof()?;
    t16_sid_c.expect_eof()?;
    t16_sseq_c.expect_eof()?;
    t16_send_c.expect_eof()?;
    t16_req_c.expect_eof()?;
    t16_cid_c.expect_eof()?;
    t16_ts_sd_c.expect_eof()?;
    t16_qp_c.expect_eof()?;
    t16_qv_c.expect_eof()?;
    t16_pp_c.expect_eof()?;
    t16_pv_c.expect_eof()?;
    t16_alm_c.expect_eof()?;
    t16_lc_c.expect_eof()?;
    t16_lside_c.expect_eof()?;
    t16_lyp_c.expect_eof()?;
    t16_lyv_c.expect_eof()?;
    t16_lev_c.expect_eof()?;
    t16_lmk_c.expect_eof()?;
    t16_uuid_c.expect_eof()?;
    t16_mt_c.expect_eof()?;
    t16_et_c.expect_eof()?;
    t16_mc_c.expect_eof()?;
    t16_rb_c.expect_eof()?;
    t17m_back_c.expect_eof()?;
    t17m_sid_c.expect_eof()?;
    t17m_sseq_c.expect_eof()?;
    t17m_send_c.expect_eof()?;
    t17m_req_c.expect_eof()?;
    t17m_ts_sd_c.expect_eof()?;
    t17m_rb_c.expect_eof()?;
    t17f_sid_c.expect_eof()?;
    t17f_sseq_c.expect_eof()?;
    t17f_send_c.expect_eof()?;
    t17f_req_c.expect_eof()?;
    t17f_cid_c.expect_eof()?;
    t17f_ts_sd_c.expect_eof()?;
    t17f_qp_c.expect_eof()?;
    t17f_qv_c.expect_eof()?;
    t17f_pp_c.expect_eof()?;
    t17f_pv_c.expect_eof()?;
    t17f_uuid_c.expect_eof()?;
    t17f_mt_c.expect_eof()?;
    t17f_et_c.expect_eof()?;
    t17f_rb_c.expect_eof()?;

    Ok(out)
}
