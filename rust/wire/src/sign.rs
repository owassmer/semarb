//! Request signers (`aws-lc-rs`): RSA-PSS SHA-256, Ed25519, and ES256/EdDSA JWTs.
//!
//! Private keys stay inside this module and never appear in `Debug` output or on the tape.

use std::fmt;
use std::fmt::Write as _;

use aws_lc_rs::digest::{digest as aws_digest, SHA256};
use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::signature::{
    EcdsaKeyPair, Ed25519KeyPair, RsaKeyPair, ECDSA_P256_SHA256_FIXED_SIGNING, RSA_PSS_SHA256,
};
use base64::Engine as _;

/// Compute SHA-256 over `bytes` via `aws-lc-rs`.
pub fn sha256(bytes: &[u8]) -> [u8; 32] {
    let d = aws_digest(&SHA256, bytes);
    let mut out = [0u8; 32];
    out.copy_from_slice(d.as_ref());
    out
}

/// One HTTP header pair passed straight to the socket (never written to the tape if secret).
#[derive(Clone, PartialEq, Eq)]
pub struct Header {
    pub name: String,
    pub value: String,
    pub secret: bool,
}

impl fmt::Debug for Header {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.secret {
            write!(f, "{}: <secret>", self.name)
        } else {
            write!(f, "{}: {}", self.name, self.value)
        }
    }
}

impl Header {
    pub fn plain(name: impl Into<String>, value: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            value: value.into(),
            secret: false,
        }
    }

    pub fn secret(name: impl Into<String>, value: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            value: value.into(),
            secret: true,
        }
    }
}

#[derive(Debug)]
pub enum SignError {
    InvalidInput(String),
    Pem(String),
    Key(String),
    Crypto(String),
}

impl fmt::Display for SignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SignError::InvalidInput(msg) => write!(f, "signer input: {msg}"),
            SignError::Pem(msg) => write!(f, "PEM: {msg}"),
            SignError::Key(msg) => write!(f, "private key: {msg}"),
            SignError::Crypto(msg) => write!(f, "crypto: {msg}"),
        }
    }
}

impl std::error::Error for SignError {}

/// A private key's text encoding.
#[derive(Clone, Copy)]
pub enum KeyText<'a> {
    Pem(&'a str),
    Ed25519Seed(&'a str),
    Ed25519SeedAndPublicKey(&'a str),
}

/// A parsed private key by cryptographic algorithm.
pub enum PrivateKey {
    Rsa(RsaKeyPair),
    Ed25519(Ed25519KeyPair),
    EcdsaP256(EcdsaKeyPair),
}

impl fmt::Debug for PrivateKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PrivateKey({})", self.algorithm())
    }
}

impl PrivateKey {
    pub fn read(text: KeyText<'_>) -> Result<Self, SignError> {
        match text {
            KeyText::Pem(text) => {
                let (label, der) = pem(text)?;
                match label.as_str() {
                    "PRIVATE KEY" => pkcs8(&der),
                    "RSA PRIVATE KEY" => RsaKeyPair::from_der(&der)
                        .map(PrivateKey::Rsa)
                        .map_err(|err| SignError::Key(format!("PKCS#1 RSA: {err}"))),
                    "EC PRIVATE KEY" => {
                        EcdsaKeyPair::from_private_key_der(&ECDSA_P256_SHA256_FIXED_SIGNING, &der)
                            .map(PrivateKey::EcdsaP256)
                            .map_err(|err| SignError::Key(format!("SEC1 P-256: {err}")))
                    }
                    other => Err(SignError::Pem(format!("unsupported PEM label {other:?}"))),
                }
            }
            KeyText::Ed25519Seed(text) => {
                let seed = base64_bytes(text)?;
                if seed.len() != 32 {
                    return Err(SignError::Key(format!(
                        "Ed25519 seed must be 32 bytes, got {}",
                        seed.len()
                    )));
                }
                Ed25519KeyPair::from_seed_unchecked(&seed)
                    .map(PrivateKey::Ed25519)
                    .map_err(|err| SignError::Key(format!("Ed25519 seed: {err}")))
            }
            KeyText::Ed25519SeedAndPublicKey(text) => {
                let bytes = base64_bytes(text)?;
                if bytes.len() != 64 {
                    return Err(SignError::Key(format!(
                        "Ed25519 seed+pk must be 64 bytes, got {}",
                        bytes.len()
                    )));
                }
                let (seed, pk) = bytes.split_at(32);
                Ed25519KeyPair::from_seed_and_public_key(seed, pk)
                    .map(PrivateKey::Ed25519)
                    .map_err(|err| SignError::Key(format!("Ed25519 seed+pk: {err}")))
            }
        }
    }

    /// Parse a key from env-var text: PEM header, 32-byte Ed25519 seed, 64-byte seed+pk, or
    /// unarmored base64 PKCS#8 DER.
    pub fn parse_auto(raw: &str) -> Result<Self, SignError> {
        let trimmed = raw.trim();
        if trimmed
            .split_once(' ')
            .is_some_and(|(first, _)| first == "-----BEGIN")
        {
            return Self::read(KeyText::Pem(trimmed));
        }
        let decoded = base64_bytes(trimmed)?;
        match decoded.len() {
            32 => Self::read(KeyText::Ed25519Seed(trimmed)),
            64 => Self::read(KeyText::Ed25519SeedAndPublicKey(trimmed)),
            _ => pkcs8(&decoded),
        }
    }

    pub fn algorithm(&self) -> &'static str {
        match self {
            PrivateKey::Rsa(_) => "RSA",
            PrivateKey::Ed25519(_) => "Ed25519",
            PrivateKey::EcdsaP256(_) => "ECDSA P-256",
        }
    }
}

fn hex_lower(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(out, "{b:02x}").expect("write to String");
    }
    out
}

fn base64_bytes(text: &str) -> Result<Vec<u8>, SignError> {
    base64::engine::general_purpose::STANDARD
        .decode(text.trim())
        .map_err(|err| SignError::Key(format!("base64: {err}")))
}

fn boundary<'a>(line: &'a str, opening: &str) -> Option<&'a str> {
    let (word, rest) = line.split_once(' ')?;
    if word != opening {
        return None;
    }
    match rest.split_once("-----")? {
        (label, "") => Some(label),
        (_, _) => None,
    }
}

fn pem(text: &str) -> Result<(String, Vec<u8>), SignError> {
    let mut lines = text.lines().map(str::trim).filter(|line| !line.is_empty());
    let first = lines
        .next()
        .ok_or_else(|| SignError::Pem("empty PEM document".to_owned()))?;
    let label = boundary(first, "-----BEGIN")
        .ok_or_else(|| SignError::Pem("missing -----BEGIN line".to_owned()))?;
    let mut body = String::new();
    loop {
        let line = lines
            .next()
            .ok_or_else(|| SignError::Pem(format!("missing -----END {label}-----")))?;
        match boundary(line, "-----END") {
            Some(end) if end == label => break,
            Some(end) => {
                return Err(SignError::Pem(format!(
                    "mismatched END {end} for BEGIN {label}"
                )))
            }
            None => body.push_str(line),
        }
    }
    if let Some(after) = lines.next() {
        return Err(SignError::Pem(format!("trailing PEM text: {after:?}")));
    }
    let der = base64::engine::general_purpose::STANDARD
        .decode(body.as_bytes())
        .map_err(|err| SignError::Pem(format!("base64: {err}")))?;
    Ok((label.to_owned(), der))
}

const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]; // classified(wire_fact): RFC 8017 ASN.1 OID 1.2.840.113549.1.1.1 rsaEncryption
const ID_ED25519: &[u8] = &[0x2b, 0x65, 0x70]; // classified(wire_fact): RFC 8410 ASN.1 OID 1.3.101.112 id-Ed25519
const ID_EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]; // classified(wire_fact): RFC 5480 ASN.1 OID 1.2.840.10045.2.1 id-ecPublicKey
const PRIME256V1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]; // classified(wire_fact): RFC 5480 ASN.1 OID 1.2.840.10045.3.1.7 secp256r1/prime256v1

enum Parameters<'a> {
    Absent,
    Null,
    Oid(&'a [u8]),
}

fn der_element(input: &[u8], tag: u8) -> Result<(&[u8], &[u8]), SignError> {
    let short = || SignError::Key("truncated PKCS#8 DER".to_owned());
    let (&found, rest) = input.split_first().ok_or_else(short)?;
    if found != tag {
        return Err(SignError::Key(format!(
            "DER tag {found:#04x}, expected {tag:#04x}"
        )));
    }
    let (&first, rest) = rest.split_first().ok_or_else(short)?;
    // classified(wire_fact): ITU-T X.690 §8.1.3.4 ASN.1 DER short-form length high bit 0x80
    let (length, rest) = if first < 0x80 {
        (usize::from(first), rest)
    } else {
        let count = usize::from(first & 0x7f);
        if count == 0 || count > std::mem::size_of::<usize>() || rest.len() < count {
            return Err(short());
        }
        let (octets, rest) = rest.split_at(count);
        let length = octets
            .iter()
            .fold(0usize, |acc, octet| (acc << 8) | usize::from(*octet));
        (length, rest)
    };
    if rest.len() < length {
        return Err(short());
    }
    Ok(rest.split_at(length))
}

fn pkcs8_algorithm(der: &[u8]) -> Result<(&[u8], Parameters<'_>), SignError> {
    let (info, after) = der_element(der, 0x30)?;
    if !after.is_empty() {
        return Err(SignError::Key("trailing bytes after PrivateKeyInfo".to_owned()));
    }
    let (version, rest) = der_element(info, 0x02)?;
    match version {
        [0] | [1] => {}
        other => {
            return Err(SignError::Key(format!(
                "unsupported PKCS#8 version {}",
                hex_lower(other)
            )))
        }
    }
    let (algorithm, _) = der_element(rest, 0x30)?;
    let (oid, parameters) = der_element(algorithm, 0x06)?;
    let parameters = match parameters {
        [] => Parameters::Absent,
        [0x05, 0x00] => Parameters::Null,
        [0x06, ..] => {
            let (curve, trailing) = der_element(parameters, 0x06)?;
            if !trailing.is_empty() {
                return Err(SignError::Key("trailing bytes after curve OID".to_owned()));
            }
            Parameters::Oid(curve)
        }
        other => {
            return Err(SignError::Key(format!(
                "unsupported PKCS#8 parameters {}",
                hex_lower(other)
            )))
        }
    };
    Ok((oid, parameters))
}

fn pkcs8(der: &[u8]) -> Result<PrivateKey, SignError> {
    match pkcs8_algorithm(der)? {
        (RSA_ENCRYPTION, Parameters::Null) => RsaKeyPair::from_pkcs8(der)
            .map(PrivateKey::Rsa)
            .map_err(|err| SignError::Key(format!("PKCS#8 RSA: {err}"))),
        (ID_ED25519, Parameters::Absent) => Ed25519KeyPair::from_pkcs8(der)
            .map(PrivateKey::Ed25519)
            .map_err(|err| SignError::Key(format!("PKCS#8 Ed25519: {err}"))),
        (ID_EC_PUBLIC_KEY, Parameters::Oid(PRIME256V1)) => {
            EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, der)
                .map(PrivateKey::EcdsaP256)
                .map_err(|err| SignError::Key(format!("PKCS#8 P-256: {err}")))
        }
        (oid, _) => Err(SignError::Key(format!(
            "unsupported PKCS#8 OID {}",
            hex_lower(oid)
        ))),
    }
}

fn path_without_query(path: &str) -> &str {
    match path.split_once('?') {
        Some((head, _)) => head,
        None => path,
    }
}

enum MethodPathKey {
    Rsa(RsaKeyPair),
    Ed25519(Ed25519KeyPair),
}

#[derive(Debug, Clone, Copy)]
pub struct HeaderNames<'a> {
    pub key: &'a str,
    pub timestamp: &'a str,
    pub signature: &'a str,
}

/// Signer for Kalshi (RSA-PSS SHA-256 or Ed25519) and Polymarket US (Ed25519) over
/// `"{timestamp_ms}{METHOD}{path_without_query}"`.
pub struct TimestampMethodPathSigner {
    key_id: String,
    key: MethodPathKey,
    rng: SystemRandom,
}

impl fmt::Debug for TimestampMethodPathSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TimestampMethodPathSigner({})", self.algorithm())
    }
}

impl TimestampMethodPathSigner {
    pub fn new(key_id: impl Into<String>, key: PrivateKey) -> Result<Self, SignError> {
        let key_id = key_id.into();
        if key_id.is_empty() {
            return Err(SignError::InvalidInput("empty key_id".to_owned()));
        }
        let key = match key {
            PrivateKey::Rsa(k) => MethodPathKey::Rsa(k),
            PrivateKey::Ed25519(k) => MethodPathKey::Ed25519(k),
            PrivateKey::EcdsaP256(_) => {
                return Err(SignError::Key(
                    "timestamp-method-path requires RSA or Ed25519".to_owned(),
                ))
            }
        };
        Ok(Self {
            key_id,
            key,
            rng: SystemRandom::new(),
        })
    }

    pub fn key_id(&self) -> &str {
        &self.key_id
    }

    pub fn algorithm(&self) -> &'static str {
        match &self.key {
            MethodPathKey::Rsa(_) => "RSA-PSS-SHA256",
            MethodPathKey::Ed25519(_) => "Ed25519",
        }
    }

    pub fn sign_headers(
        &self,
        names: &HeaderNames<'_>,
        method: &str,
        path: &str,
        timestamp_ms: u64,
    ) -> Result<Vec<Header>, SignError> {
        let timestamp = timestamp_ms.to_string();
        let msg = format!(
            "{timestamp}{}{}",
            method.to_ascii_uppercase(),
            path_without_query(path)
        );
        let sig = match &self.key {
            MethodPathKey::Rsa(key) => {
                let mut buf = vec![0u8; key.public_modulus_len()];
                key.sign(&RSA_PSS_SHA256, &self.rng, msg.as_bytes(), &mut buf)
                    .map_err(|err| SignError::Crypto(format!("RSA-PSS: {err}")))?;
                buf
            }
            MethodPathKey::Ed25519(key) => key.sign(msg.as_bytes()).as_ref().to_vec(),
        };
        let encoded = base64::engine::general_purpose::STANDARD.encode(&sig);
        Ok(vec![
            Header::secret(names.key, self.key_id.clone()),
            Header::plain(names.timestamp, timestamp),
            Header::secret(names.signature, encoded),
        ])
    }
}

enum JwtKey {
    Ed25519(Ed25519KeyPair),
    Es256(EcdsaKeyPair),
}

/// Signer for Coinbase CDP short-lived JWTs (ES256 or EdDSA).
pub struct JwtBearerSigner {
    key_name: String,
    key: JwtKey,
    rng: SystemRandom,
}

impl fmt::Debug for JwtBearerSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "JwtBearerSigner({})", self.algorithm())
    }
}

impl JwtBearerSigner {
    pub fn new(key_name: impl Into<String>, key: PrivateKey) -> Result<Self, SignError> {
        let key_name = key_name.into();
        if key_name.is_empty() {
            return Err(SignError::InvalidInput("empty key_name".to_owned()));
        }
        let key = match key {
            PrivateKey::Ed25519(k) => JwtKey::Ed25519(k),
            PrivateKey::EcdsaP256(k) => JwtKey::Es256(k),
            PrivateKey::Rsa(_) => {
                return Err(SignError::Key("JWT requires ES256 or Ed25519".to_owned()))
            }
        };
        Ok(Self {
            key_name,
            key,
            rng: SystemRandom::new(),
        })
    }

    pub fn key_name(&self) -> &str {
        &self.key_name
    }

    pub fn algorithm(&self) -> &'static str {
        match &self.key {
            JwtKey::Ed25519(_) => "EdDSA",
            JwtKey::Es256(_) => "ES256",
        }
    }

    pub fn sign_rest_header(
        &self,
        method: &str,
        host: &str,
        path: &str,
        now_secs: u64,
        ttl_secs: u64,
    ) -> Result<Header, SignError> {
        let uri = format!(
            "{} {host}{}",
            method.to_ascii_uppercase(),
            path_without_query(path)
        );
        let token = self.jwt(Some(&uri), now_secs, ttl_secs)?;
        Ok(Header::secret("Authorization", format!("Bearer {token}")))
    }

    pub fn sign_ws_jwt(&self, now_secs: u64, ttl_secs: u64) -> Result<String, SignError> {
        self.jwt(None, now_secs, ttl_secs)
    }

    fn jwt(&self, uri: Option<&str>, now_secs: u64, ttl_secs: u64) -> Result<String, SignError> {
        let mut nonce = [0u8; 16];
        getrandom::fill(&mut nonce)
            .map_err(|err| SignError::Crypto(format!("nonce: {err}")))?;
        let kid = escape_json(&self.key_name);
        let header = format!(
            r#"{{"alg":"{}","typ":"JWT","kid":"{kid}","nonce":"{}"}}"#,
            self.algorithm(),
            hex_lower(&nonce)
        );
        let exp = now_secs
            .checked_add(ttl_secs)
            .ok_or_else(|| SignError::InvalidInput("JWT expiry overflow".to_owned()))?;
        let payload = match uri {
            Some(uri) => format!(
                r#"{{"sub":"{kid}","iss":"cdp","nbf":{now_secs},"exp":{exp},"uri":"{}"}}"#,
                escape_json(uri)
            ),
            None => format!(r#"{{"sub":"{kid}","iss":"cdp","nbf":{now_secs},"exp":{exp}}}"#),
        };
        let b64 = base64::engine::general_purpose::URL_SAFE_NO_PAD;
        let input = format!(
            "{}.{}",
            b64.encode(header.as_bytes()),
            b64.encode(payload.as_bytes())
        );
        let sig = match &self.key {
            JwtKey::Ed25519(k) => k.sign(input.as_bytes()).as_ref().to_vec(),
            JwtKey::Es256(k) => k
                .sign(&self.rng, input.as_bytes())
                .map_err(|err| SignError::Crypto(format!("ES256: {err}")))?
                .as_ref()
                .to_vec(),
        };
        Ok(format!("{input}.{}", b64.encode(&sig)))
    }
}

fn escape_json(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                write!(out, "\\u{:04x}", u32::from(c)).expect("write to String");
            }
            other => out.push(other),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use aws_lc_rs::encoding::{AsDer as _, Pkcs8V1Der};
    use aws_lc_rs::rsa::KeySize;
    use aws_lc_rs::signature::{
        KeyPair as _, UnparsedPublicKey, ECDSA_P256_SHA256_FIXED, ED25519,
        RSA_PSS_2048_8192_SHA256,
    };

    use super::*;

    fn to_pem(label: &str, der: &[u8]) -> String {
        let body = base64::engine::general_purpose::STANDARD.encode(der);
        format!("-----BEGIN {label}-----\n{body}\n-----END {label}-----\n")
    }

    #[test]
    fn ed25519_rsa_and_es256_jwt_signatures_verify() {
        // Ed25519 (PMUS)
        let seed = base64::engine::general_purpose::STANDARD.encode([0x42u8; 32]);
        let key = PrivateKey::parse_auto(&seed).unwrap();
        let signer = TimestampMethodPathSigner::new("pm-key", key).unwrap();
        let headers = signer
            .sign_headers(
                &HeaderNames {
                    key: "X-PM-Access-Key",
                    timestamp: "X-PM-Timestamp",
                    signature: "X-PM-Signature",
                },
                "GET",
                "/v1/ws/markets?x=1",
                1_796_620_000_123,
            )
            .unwrap();
        let sig = base64::engine::general_purpose::STANDARD
            .decode(&headers[2].value)
            .unwrap();
        let pk = match PrivateKey::parse_auto(&seed).unwrap() {
            PrivateKey::Ed25519(k) => k.public_key().as_ref().to_vec(),
            PrivateKey::Rsa(_) | PrivateKey::EcdsaP256(_) => panic!("expected ed25519"),
        };
        UnparsedPublicKey::new(&ED25519, &pk)
            .verify(b"1796620000123GET/v1/ws/markets", &sig)
            .unwrap();

        // RSA-PSS (Kalshi)
        let rsa = RsaKeyPair::generate(KeySize::Rsa2048).unwrap();
        let pkcs8_der: Pkcs8V1Der<'_> = rsa.as_der().unwrap();
        let pem_rsa = to_pem("PRIVATE KEY", pkcs8_der.as_ref());
        let rsa_pub = rsa.public_key().as_ref().to_vec();
        let k_signer =
            TimestampMethodPathSigner::new("k-id", PrivateKey::parse_auto(&pem_rsa).unwrap())
                .unwrap();
        let k_headers = k_signer
            .sign_headers(
                &HeaderNames {
                    key: "KALSHI-ACCESS-KEY",
                    timestamp: "KALSHI-ACCESS-TIMESTAMP",
                    signature: "KALSHI-ACCESS-SIGNATURE",
                },
                "GET",
                "/trade-api/ws/v2?ignored=1",
                1_796_620_000_456,
            )
            .unwrap();
        let k_sig = base64::engine::general_purpose::STANDARD
            .decode(&k_headers[2].value)
            .unwrap();
        UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA256, &rsa_pub)
            .verify(b"1796620000456GET/trade-api/ws/v2", &k_sig)
            .unwrap();

        // ES256 JWT (Coinbase)
        let ec = EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &SystemRandom::new())
            .unwrap();
        let pem_ec = to_pem("PRIVATE KEY", ec.as_ref());
        let ec_key = PrivateKey::parse_auto(&pem_ec).unwrap();
        let ec_pub = match &ec_key {
            PrivateKey::EcdsaP256(k) => k.public_key().as_ref().to_vec(),
            PrivateKey::Rsa(_) | PrivateKey::Ed25519(_) => panic!("expected p256"),
        };
        let cb = JwtBearerSigner::new("organizations/o/apiKeys/k", ec_key).unwrap();
        let auth = cb
            .sign_rest_header("GET", "api.coinbase.com", "/api/v3/brokerage/accounts", 1_796_620_000, 120)
            .unwrap();
        let (_, jwt) = auth.value.split_once(' ').unwrap();
        let (signed, sig_b64) = jwt.rsplit_once('.').unwrap();
        let jwt_sig = base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(sig_b64)
            .unwrap();
        UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, &ec_pub)
            .verify(signed.as_bytes(), &jwt_sig)
            .unwrap();
    }
}
