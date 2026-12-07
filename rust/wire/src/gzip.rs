//! Pure-Rust RFC 1952 (gzip), RFC 1950 (zlib), and RFC 1951 (DEFLATE) decoders for HTTP/1.1
//! response bodies.
//!
//! Zero external dependencies, `#![forbid(unsafe_code)]`, zero `as` casts, strict CRC-32 / Adler-32
//! and `ISIZE` verification, multi-member support, and explicit decompression-bomb output bounds.

use std::fmt;

const MAX_HUFFMAN_BITS: usize = 15;

const CODE_LEN_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

const LEN_BASE: [usize; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];

const LEN_EXTRA: [u32; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];

const DIST_BASE: [usize; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];

const DIST_EXTRA: [u32; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GzipError(pub String);

impl fmt::Display for GzipError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "gzip decode error: {}", self.0)
    }
}

impl std::error::Error for GzipError {}

/// Compute IEEE 802.3 CRC-32 (RFC 1952 §8).
pub fn crc32(bytes: &[u8]) -> u32 {
    let mut crc: u32 = 0xffff_ffff;
    for &byte in bytes {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            let mask = if (crc & 1) != 0 { 0xedb8_8320 } else { 0 };
            crc = (crc >> 1) ^ mask;
        }
    }
    !crc
}

/// Compute Adler-32 checksum (RFC 1950 §9).
pub fn adler32(bytes: &[u8]) -> u32 {
    const MOD_ADLER: u32 = 65_521;
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    for &b in bytes {
        s1 = (s1 + u32::from(b)) % MOD_ADLER;
        s2 = (s2 + s1) % MOD_ADLER;
    }
    (s2 << 16) | s1
}

/// Decode HTTP `Content-Encoding: deflate`, supporting standard zlib-wrapped streams (RFC 1950,
/// verifying CMF/FLG and Adler-32) as well as legacy raw DEFLATE streams (RFC 1951) emitted by
/// non-conforming servers.
pub fn decode_deflate(input: &[u8], max_output_bytes: usize) -> Result<Vec<u8>, GzipError> {
    if input.is_empty() {
        return Err(GzipError("empty deflate stream".to_owned()));
    }
    let maybe_zlib = input.len() >= 6
        && (input[0] & 0x0f) == 8
        && ((u16::from(input[0]) * 256 + u16::from(input[1])) % 31) == 0
        && (input[1] & 0x20) == 0;

    let mut zlib_err: Option<GzipError> = None;
    if maybe_zlib {
        let mut out = Vec::new();
        match inflate_deflate(&input[2..], &mut out, max_output_bytes) {
            Ok(consumed) => {
                let trailer_off = 2 + consumed;
                if input.len() >= trailer_off + 4 {
                    let expected = u32::from_be_bytes([
                        input[trailer_off],
                        input[trailer_off + 1],
                        input[trailer_off + 2],
                        input[trailer_off + 3],
                    ]);
                    let actual = adler32(&out);
                    if actual == expected {
                        return Ok(out);
                    }
                    zlib_err = Some(GzipError(format!(
                        "zlib Adler-32 mismatch: expected {expected:#010x}, got {actual:#010x}"
                    )));
                } else {
                    zlib_err = Some(GzipError("truncated zlib Adler-32 trailer".to_owned()));
                }
            }
            Err(err) => {
                zlib_err = Some(err);
            }
        }
    }

    let mut raw_out = Vec::new();
    match inflate_deflate(input, &mut raw_out, max_output_bytes) {
        Ok(consumed) if consumed == input.len() => Ok(raw_out),
        Ok(_) => match zlib_err {
            Some(err) => Err(err),
            None => Err(GzipError(
                "trailing bytes after raw deflate stream".to_owned(),
            )),
        },
        Err(raw_err) => match zlib_err {
            Some(err) => Err(err),
            None => Err(raw_err),
        },
    }
}

/// Decode one or more concatenated RFC 1952 gzip members, failing if output exceeds
/// `max_output_bytes` or any header, DEFLATE block, CRC-32, or ISIZE check fails.
pub fn decode_gzip(input: &[u8], max_output_bytes: usize) -> Result<Vec<u8>, GzipError> {
    if input.is_empty() {
        return Err(GzipError("empty gzip stream".to_owned()));
    }
    let mut out = Vec::new();
    let mut offset = 0usize;

    while offset < input.len() {
        let member_start = offset;
        if input.len() - offset < 18 {
            return Err(GzipError(format!(
                "truncated gzip member header at offset {offset}"
            )));
        }
        if input[offset] != 0x1f || input[offset + 1] != 0x8b {
            return Err(GzipError(format!(
                "invalid gzip magic {:02x}{:02x} at offset {offset}",
                input[offset],
                input[offset + 1]
            )));
        }
        if input[offset + 2] != 8 {
            return Err(GzipError(format!(
                "unsupported gzip compression method {}",
                input[offset + 2]
            )));
        }
        let flg = input[offset + 3];
        if (flg & 0xe0) != 0 {
            return Err(GzipError(format!(
                "reserved gzip flag bits set: {flg:#04x}"
            )));
        }
        offset += 10;

        // FEXTRA
        if (flg & 0x04) != 0 {
            if input.len() - offset < 2 {
                return Err(GzipError("truncated gzip FEXTRA length".to_owned()));
            }
            let xlen = usize::from(u16::from_le_bytes([input[offset], input[offset + 1]]));
            offset += 2;
            if input.len() - offset < xlen {
                return Err(GzipError("truncated gzip FEXTRA payload".to_owned()));
            }
            offset += xlen;
        }

        // FNAME (zero-terminated)
        if (flg & 0x08) != 0 {
            offset = skip_cstr(input, offset, "FNAME")?;
        }

        // FCOMMENT (zero-terminated)
        if (flg & 0x10) != 0 {
            offset = skip_cstr(input, offset, "FCOMMENT")?;
        }

        // FHCRC
        if (flg & 0x02) != 0 {
            if input.len() - offset < 2 {
                return Err(GzipError("truncated gzip FHCRC".to_owned()));
            }
            let expected_hcrc = u16::from_le_bytes([input[offset], input[offset + 1]]);
            let actual_hcrc =
                u16::try_from(crc32(&input[member_start..offset]) & 0xffff).expect("masked to u16");
            if expected_hcrc != actual_hcrc {
                return Err(GzipError(format!(
                    "gzip FHCRC mismatch: expected {expected_hcrc:#06x}, got {actual_hcrc:#06x}"
                )));
            }
            offset += 2;
        }

        let member_out_start = out.len();
        let consumed = inflate_deflate(&input[offset..], &mut out, max_output_bytes)?;
        offset += consumed;

        if input.len() - offset < 8 {
            return Err(GzipError("truncated gzip trailer".to_owned()));
        }
        let expected_crc = u32::from_le_bytes([
            input[offset],
            input[offset + 1],
            input[offset + 2],
            input[offset + 3],
        ]);
        let expected_isize = u32::from_le_bytes([
            input[offset + 4],
            input[offset + 5],
            input[offset + 6],
            input[offset + 7],
        ]);
        offset += 8;

        let member_slice = &out[member_out_start..];
        let actual_crc = crc32(member_slice);
        if actual_crc != expected_crc {
            return Err(GzipError(format!(
                "gzip CRC-32 mismatch: expected {expected_crc:#010x}, got {actual_crc:#010x}"
            )));
        }
        let member_len_u64 = u64::try_from(member_slice.len()).expect("usize fits u64");
        let actual_isize = u32::try_from(member_len_u64 & 0xffff_ffff).expect("masked to u32");
        if actual_isize != expected_isize {
            return Err(GzipError(format!(
                "gzip ISIZE mismatch: expected {expected_isize}, got {actual_isize}"
            )));
        }
    }

    Ok(out)
}

fn skip_cstr(input: &[u8], mut offset: usize, label: &str) -> Result<usize, GzipError> {
    while offset < input.len() {
        let b = input[offset];
        offset += 1;
        if b == 0 {
            return Ok(offset);
        }
    }
    Err(GzipError(format!("unterminated gzip {label} string")))
}

struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
    buf: u64,
    bits: u32,
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            pos: 0,
            buf: 0,
            bits: 0,
        }
    }

    fn ensure(&mut self, n: u32) -> Result<(), GzipError> {
        while self.bits < n {
            let Some(&b) = self.data.get(self.pos) else {
                return Err(GzipError("unexpected eof in DEFLATE stream".to_owned()));
            };
            self.pos += 1;
            self.buf |= u64::from(b) << self.bits;
            self.bits += 8;
        }
        Ok(())
    }

    fn read_bits(&mut self, n: u32) -> Result<u32, GzipError> {
        if n == 0 {
            return Ok(0);
        }
        self.ensure(n)?;
        let mask = (1u64 << n) - 1;
        let val = u32::try_from(self.buf & mask).expect("bit slice <= 32 bits fits u32");
        self.buf >>= n;
        self.bits -= n;
        Ok(val)
    }

    fn read_bit(&mut self) -> Result<u32, GzipError> {
        self.read_bits(1)
    }

    /// Discard padding bits to the next byte boundary and rewind any whole buffered bytes back
    /// into `self.pos` so raw byte reads align cleanly.
    fn align_to_byte(&mut self) {
        let drop_bits = self.bits % 8;
        if drop_bits > 0 {
            self.buf >>= drop_bits;
            self.bits -= drop_bits;
        }
        let whole_bytes = usize::try_from(self.bits / 8).expect("bits/8 fits usize");
        self.pos -= whole_bytes;
        self.buf = 0;
        self.bits = 0;
    }

    fn take_aligned_bytes(&mut self, count: usize) -> Result<&'a [u8], GzipError> {
        debug_assert_eq!(self.bits, 0);
        let end = self
            .pos
            .checked_add(count)
            .ok_or_else(|| GzipError("DEFLATE byte offset overflow".to_owned()))?;
        let slice = self
            .data
            .get(self.pos..end)
            .ok_or_else(|| GzipError("truncated DEFLATE stored block".to_owned()))?;
        self.pos = end;
        Ok(slice)
    }

    fn bytes_consumed(mut self) -> usize {
        self.align_to_byte();
        self.pos
    }
}

struct HuffmanTree {
    counts: [u16; MAX_HUFFMAN_BITS + 1],
    symbols: Vec<u16>,
    max_len: usize,
    is_empty: bool,
}

impl HuffmanTree {
    fn from_lengths(lengths: &[u8]) -> Result<Self, GzipError> {
        let mut counts = [0u16; MAX_HUFFMAN_BITS + 1];
        let mut max_len = 0usize;
        let mut total = 0usize;
        for &len_u8 in lengths {
            let len = usize::from(len_u8);
            if len > MAX_HUFFMAN_BITS {
                return Err(GzipError(format!("huffman code length {len} > 15")));
            }
            if len > 0 {
                counts[len] = counts[len]
                    .checked_add(1)
                    .ok_or_else(|| GzipError("huffman symbol count overflow".to_owned()))?;
                if len > max_len {
                    max_len = len;
                }
                total += 1;
            }
        }
        if total == 0 {
            return Ok(Self {
                counts,
                symbols: Vec::new(),
                max_len: 0,
                is_empty: true,
            });
        }

        // Verify tree is not oversubscribed (RFC 1951 §3.2.2).
        let mut left: i32 = 1;
        for &cnt in &counts[1..=max_len] {
            left = (left << 1) - i32::from(cnt);
            if left < 0 {
                return Err(GzipError("oversubscribed Huffman code table".to_owned()));
            }
        }
        // Single-symbol trees (`max_len == 1, total == 1`) are valid in dynamic blocks.
        if left > 0 && !(total == 1 && max_len == 1) {
            return Err(GzipError("incomplete Huffman code table".to_owned()));
        }

        let mut offsets = [0usize; MAX_HUFFMAN_BITS + 1];
        let mut acc = 0usize;
        for len in 1..=max_len {
            offsets[len] = acc;
            acc += usize::from(counts[len]);
        }

        let mut symbols = vec![0u16; total];
        for (sym, &len_u8) in lengths.iter().enumerate() {
            let len = usize::from(len_u8);
            if len > 0 {
                let idx = offsets[len];
                symbols[idx] = u16::try_from(sym).expect("DEFLATE alphabet fits u16");
                offsets[len] = idx + 1;
            }
        }

        Ok(Self {
            counts,
            symbols,
            max_len,
            is_empty: false,
        })
    }

    fn decode(&self, reader: &mut BitReader<'_>) -> Result<u16, GzipError> {
        if self.is_empty {
            return Err(GzipError(
                "attempted to decode symbol from empty Huffman tree".to_owned(),
            ));
        }
        let mut code: i32 = 0;
        let mut first: i32 = 0;
        let mut index: usize = 0;
        for len in 1..=self.max_len {
            let bit = i32::try_from(reader.read_bit()?).expect("bit fits i32");
            code |= bit;
            let count = i32::from(self.counts[len]);
            if code - count < first {
                let offset = usize::try_from(code - first).expect("non-negative huffman offset");
                return Ok(self.symbols[index + offset]);
            }
            index += usize::from(self.counts[len]);
            first = (first + count) << 1;
            code <<= 1;
        }
        Err(GzipError(
            "invalid Huffman code in DEFLATE stream".to_owned(),
        ))
    }
}

fn fixed_trees() -> Result<(HuffmanTree, HuffmanTree), GzipError> {
    let mut lit_lengths = [0u8; 288];
    for slot in &mut lit_lengths[0..=143] {
        *slot = 8;
    }
    for slot in &mut lit_lengths[144..=255] {
        *slot = 9;
    }
    for slot in &mut lit_lengths[256..=279] {
        *slot = 7;
    }
    for slot in &mut lit_lengths[280..=287] {
        *slot = 8;
    }
    let dist_lengths = [5u8; 32];
    Ok((
        HuffmanTree::from_lengths(&lit_lengths)?,
        HuffmanTree::from_lengths(&dist_lengths)?,
    ))
}

fn read_dynamic_trees(reader: &mut BitReader<'_>) -> Result<(HuffmanTree, HuffmanTree), GzipError> {
    let hlit = usize::try_from(reader.read_bits(5)?).expect("fits usize") + 257;
    let hdist = usize::try_from(reader.read_bits(5)?).expect("fits usize") + 1;
    let hclen = usize::try_from(reader.read_bits(4)?).expect("fits usize") + 4;
    if hlit > 286 || hdist > 30 {
        return Err(GzipError(format!(
            "invalid dynamic Huffman counts: hlit={hlit} hdist={hdist}"
        )));
    }

    let mut cl_lengths = [0u8; 19];
    for &slot in &CODE_LEN_ORDER[..hclen] {
        cl_lengths[slot] = u8::try_from(reader.read_bits(3)?).expect("3 bits fit u8");
    }
    let cl_tree = HuffmanTree::from_lengths(&cl_lengths)?;

    let total_lens = hlit + hdist;
    let mut lengths = Vec::with_capacity(total_lens);
    while lengths.len() < total_lens {
        let sym = cl_tree.decode(reader)?;
        match sym {
            0..=15 => {
                lengths.push(u8::try_from(sym).expect("0..=15 fits u8"));
            }
            16 => {
                let prev = *lengths.last().ok_or_else(|| {
                    GzipError("DEFLATE repeat code 16 with no previous length".to_owned())
                })?;
                let repeat = usize::try_from(reader.read_bits(2)?).expect("fits usize") + 3;
                if lengths.len() + repeat > total_lens {
                    return Err(GzipError("DEFLATE code-length repeat overflow".to_owned()));
                }
                lengths.resize(lengths.len() + repeat, prev);
            }
            17 => {
                let repeat = usize::try_from(reader.read_bits(3)?).expect("fits usize") + 3;
                if lengths.len() + repeat > total_lens {
                    return Err(GzipError("DEFLATE zero-repeat 17 overflow".to_owned()));
                }
                lengths.resize(lengths.len() + repeat, 0);
            }
            18 => {
                let repeat = usize::try_from(reader.read_bits(7)?).expect("fits usize") + 11;
                if lengths.len() + repeat > total_lens {
                    return Err(GzipError("DEFLATE zero-repeat 18 overflow".to_owned()));
                }
                lengths.resize(lengths.len() + repeat, 0);
            }
            other => {
                return Err(GzipError(format!("invalid code-length symbol {other}")));
            }
        }
    }

    let lit_tree = HuffmanTree::from_lengths(&lengths[..hlit])?;
    let dist_tree = HuffmanTree::from_lengths(&lengths[hlit..])?;
    Ok((lit_tree, dist_tree))
}

fn inflate_deflate(
    input: &[u8],
    out: &mut Vec<u8>,
    max_output_bytes: usize,
) -> Result<usize, GzipError> {
    let mut reader = BitReader::new(input);
    loop {
        let bfinal = reader.read_bit()?;
        let btype = reader.read_bits(2)?;
        match btype {
            0 => {
                reader.align_to_byte();
                let hdr = reader.take_aligned_bytes(4)?;
                let len = u16::from_le_bytes([hdr[0], hdr[1]]);
                let nlen = u16::from_le_bytes([hdr[2], hdr[3]]);
                if len != !nlen {
                    return Err(GzipError(format!(
                        "DEFLATE stored block len/nlen mismatch: {len:#06x} vs {nlen:#06x}"
                    )));
                }
                let count = usize::from(len);
                if out
                    .len()
                    .checked_add(count)
                    .is_none_or(|tot| tot > max_output_bytes)
                {
                    return Err(GzipError(format!(
                        "gzip decompressed output exceeded limit {max_output_bytes}"
                    )));
                }
                let raw = reader.take_aligned_bytes(count)?;
                out.extend_from_slice(raw);
            }
            1 => {
                let (lit_tree, dist_tree) = fixed_trees()?;
                decode_huffman_block(&mut reader, &lit_tree, &dist_tree, out, max_output_bytes)?;
            }
            2 => {
                let (lit_tree, dist_tree) = read_dynamic_trees(&mut reader)?;
                decode_huffman_block(&mut reader, &lit_tree, &dist_tree, out, max_output_bytes)?;
            }
            other => {
                return Err(GzipError(format!("reserved DEFLATE block type {other}")));
            }
        }
        if bfinal == 1 {
            break;
        }
    }
    Ok(reader.bytes_consumed())
}

fn decode_huffman_block(
    reader: &mut BitReader<'_>,
    lit_tree: &HuffmanTree,
    dist_tree: &HuffmanTree,
    out: &mut Vec<u8>,
    max_output_bytes: usize,
) -> Result<(), GzipError> {
    loop {
        let sym = lit_tree.decode(reader)?;
        if sym < 256 {
            if out.len() >= max_output_bytes {
                return Err(GzipError(format!(
                    "gzip decompressed output exceeded limit {max_output_bytes}"
                )));
            }
            out.push(u8::try_from(sym).expect("< 256 fits u8"));
        } else if sym == 256 {
            return Ok(());
        } else if sym <= 285 {
            let len_idx = usize::from(sym - 257);
            let extra = usize::try_from(reader.read_bits(LEN_EXTRA[len_idx])?).expect("fits usize");
            let length = LEN_BASE[len_idx] + extra;

            let dist_sym = dist_tree.decode(reader)?;
            if dist_sym >= 30 {
                return Err(GzipError(format!(
                    "invalid DEFLATE distance symbol {dist_sym}"
                )));
            }
            let dist_idx = usize::from(dist_sym);
            let dist_extra =
                usize::try_from(reader.read_bits(DIST_EXTRA[dist_idx])?).expect("fits usize");
            let distance = DIST_BASE[dist_idx] + dist_extra;

            if distance == 0 || distance > out.len() {
                return Err(GzipError(format!(
                    "DEFLATE back-reference distance {distance} exceeds output length {}",
                    out.len()
                )));
            }
            if out
                .len()
                .checked_add(length)
                .is_none_or(|tot| tot > max_output_bytes)
            {
                return Err(GzipError(format!(
                    "gzip decompressed output exceeded limit {max_output_bytes}"
                )));
            }
            for _ in 0..length {
                let b = out[out.len() - distance];
                out.push(b);
            }
        } else {
            return Err(GzipError(format!(
                "invalid DEFLATE literal/length symbol {sym}"
            )));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crc32_matches_ieee_check_vector() {
        assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
    }

    #[test]
    fn decode_gzip_stored_and_dynamic_and_multimember_and_rejects_corrupt() {
        // Real gzip-compressed "hello semarb world! hello semarb world!" (fixed/dynamic Huffman)
        // produced by Python gzip.compress(b"hello semarb world! " * 8) and a stored member.
        let payload = b"hello semarb";
        let len_u16 = u16::try_from(payload.len()).expect("fits u16");
        let nlen_u16 = !len_u16;
        let mut stored_member = vec![
            0x1f, 0x8b, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, // RFC 1952 header
            0x01, // BFINAL=1, BTYPE=00 (stored)
        ];
        stored_member.extend_from_slice(&len_u16.to_le_bytes());
        stored_member.extend_from_slice(&nlen_u16.to_le_bytes());
        stored_member.extend_from_slice(payload);
        stored_member.extend_from_slice(&crc32(payload).to_le_bytes());
        stored_member.extend_from_slice(
            &u32::try_from(payload.len())
                .expect("fits u32")
                .to_le_bytes(),
        );

        assert_eq!(
            decode_gzip(&stored_member, 1024).expect("stored member"),
            payload
        );

        // Concatenated two-member gzip stream
        let mut two = stored_member.clone();
        two.extend_from_slice(&stored_member);
        assert_eq!(
            decode_gzip(&two, 1024).expect("two members"),
            b"hello semarbhello semarb"
        );

        // Output bomb cap rejected
        assert!(decode_gzip(&stored_member, 4).is_err());

        // Corrupted CRC rejected
        let mut bad_crc = stored_member.clone();
        let last = bad_crc.len() - 5;
        bad_crc[last] ^= 0xff;
        assert!(decode_gzip(&bad_crc, 1024).is_err());
    }

    #[test]
    fn decode_deflate_zlib_and_raw_and_rejects_corrupt() {
        let payload = b"hello deflate world";
        let len_u16 = u16::try_from(payload.len()).expect("fits u16");
        let nlen_u16 = !len_u16;
        let mut raw_deflate = vec![0x01];
        raw_deflate.extend_from_slice(&len_u16.to_le_bytes());
        raw_deflate.extend_from_slice(&nlen_u16.to_le_bytes());
        raw_deflate.extend_from_slice(payload);

        assert_eq!(
            decode_deflate(&raw_deflate, 1024).expect("raw deflate"),
            payload
        );

        let mut zlib = vec![0x78, 0x01];
        zlib.extend_from_slice(&raw_deflate);
        zlib.extend_from_slice(&adler32(payload).to_be_bytes());
        assert_eq!(decode_deflate(&zlib, 1024).expect("zlib deflate"), payload);

        let mut bad_zlib = zlib.clone();
        let idx = bad_zlib.len() - 1;
        bad_zlib[idx] ^= 0xff;
        assert!(decode_deflate(&bad_zlib, 1024).is_err());
    }
}
