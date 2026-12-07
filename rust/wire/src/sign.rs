//! Zero-leak cryptographic request signers held inside `wire`'s credential boundary (`aws-lc-rs`).
//!
//! Private key material never leaves this module and never appears in `Debug` or on the tape:
//! every emitted authentication header or WebSocket JWT uses [`crate::auth::RedactedCredential`]
//! so the socket receives the live signature/token while the tape records only its positive
//! authorized representation (scheme, scoped version, reusability, and byte length).
//!
//! Orthogonal signing schemes (zero venue-specific branching):
//! - **[`TimestampMethodPathSigner`]**: RSA-PSS SHA-256 (salt length = 32) or Ed25519 over
//!   `"{timestamp_ms}{METHOD}{clean_path}"` emitting caller-configured key/timestamp/signature headers.
//! - **[`JwtBearerSigner`]**: Short-lived JWT (`EdDSA` or `ES256`) emitting
//!   `Authorization: Bearer <jwt>` for REST and redacted JSON-injectable JWTs for authenticated WS.
//! - **[`ApiKeyHeaderSigner`] & [`user_agent_header`]**: Redacted static API-key / Bearer headers
//!   and explicit plain `User-Agent` headers for external primary sources (e.g. SEC EDGAR, NOAA/NWS, FRED).
//!
//! Thin compatibility aliases (`KalshiSigner`, `PolymarketUsSigner`, `CoinbaseCdpSigner`) delegate
//! directly to these orthogonal signers for existing callers until Wave 2 finishes migration.

use std::fmt;

use aws_lc_rs::encoding::AsDer;
use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::signature::{
    EcdsaKeyPair, Ed25519KeyPair, KeyPair as _, RsaKeyPair, ECDSA_P256_SHA256_FIXED_SIGNING,
    RSA_PSS_SHA256,
};
use base64::Engine as _;

use crate::auth::{Header, RedactedCredential};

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
            SignError::InvalidInput(msg) => write!(f, "invalid signer input: {msg}"),
            SignError::Pem(msg) => write!(f, "invalid PEM key: {msg}"),
            SignError::Key(msg) => write!(f, "invalid private key: {msg}"),
            SignError::Crypto(msg) => write!(f, "signing failed: {msg}"),
        }
    }
}

impl std::error::Error for SignError {}

/// Strip query string from a request path (both Kalshi and Polymarket US sign the path without
/// query parameters).
fn clean_path(path: &str) -> &str {
    match path.split_once('?') {
        Some((p, _)) => p,
        None => path,
    }
}

/// Decode a single PEM block into `(label, der_bytes)` without pulling an extra crate.
fn decode_pem_block(pem_text: &str) -> Result<(String, Vec<u8>), SignError> {
    let normalized = pem_text.trim().replace("\\n", "\n");
    let mut label: Option<String> = None;
    let mut b64 = String::new();
    for raw_line in normalized.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(rest) = line.strip_prefix("-----BEGIN ") {
            if let Some(lbl) = rest.strip_suffix("-----") {
                label = Some(lbl.trim().to_owned());
                continue;
            }
        }
        if line.starts_with("-----END ") {
            break;
        }
        if label.is_some() {
            b64.push_str(line);
        }
    }
    let Some(lbl) = label else {
        return Err(SignError::Pem(
            "missing -----BEGIN ...----- header".to_owned(),
        ));
    };
    let der = base64::engine::general_purpose::STANDARD
        .decode(b64.as_bytes())
        .map_err(|err| SignError::Pem(format!("base64 decode PEM body: {err}")))?;
    Ok((lbl, der))
}

fn load_ed25519_keypair(secret: &str) -> Result<Ed25519KeyPair, SignError> {
    let cleaned = secret.trim().replace("\\n", "\n");
    if cleaned.contains("-----BEGIN ") {
        let (_, der) = decode_pem_block(&cleaned)?;
        Ed25519KeyPair::from_pkcs8(&der)
            .or_else(|_| Ed25519KeyPair::from_pkcs8_maybe_unchecked(&der))
            .map_err(|err| SignError::Key(format!("ed25519 pkcs8: {err}")))
    } else {
        let raw = base64::engine::general_purpose::STANDARD
            .decode(cleaned.as_bytes())
            .map_err(|err| SignError::Key(format!("ed25519 base64: {err}")))?;
        if let Ok(kp) = Ed25519KeyPair::from_pkcs8(&raw)
            .or_else(|_| Ed25519KeyPair::from_pkcs8_maybe_unchecked(&raw))
        {
            return Ok(kp);
        }
        if raw.len() < 32 {
            return Err(SignError::Key(format!(
                "ed25519 secret must decode to >= 32 bytes, got {}",
                raw.len()
            )));
        }
        Ed25519KeyPair::from_seed_unchecked(&raw[..32])
            .map_err(|err| SignError::Key(format!("ed25519 seed: {err}")))
    }
}

enum TimestampMethodPathKey {
    Rsa(RsaKeyPair),
    Ed25519(Ed25519KeyPair),
}

/// Orthogonal timestamp+method+path request signer supporting RSA-PSS-SHA256 and Ed25519 over
/// `"{timestamp_ms}{METHOD}{clean_path}"` with caller-supplied header names and scheme prefix.
pub struct TimestampMethodPathSigner {
    key_id: String,
    credential_version: String,
    key: TimestampMethodPathKey,
    rng: SystemRandom,
}

impl fmt::Debug for TimestampMethodPathSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TimestampMethodPathSigner")
            .field("credential_version", &self.credential_version)
            .field("alg", &self.algorithm())
            .field("key_id_len", &self.key_id.len())
            .finish()
    }
}

impl TimestampMethodPathSigner {
    pub fn new(
        key_id: impl Into<String>,
        private_key_text: &str,
        credential_version: impl Into<String>,
    ) -> Result<Self, SignError> {
        let key_id = key_id.into().trim().to_owned();
        if key_id.is_empty() || private_key_text.trim().is_empty() {
            return Err(SignError::InvalidInput(
                "signer key_id and private_key must be non-empty".to_owned(),
            ));
        }
        let cleaned = private_key_text.trim().replace("\\n", "\n");
        let key = if cleaned.contains("-----BEGIN ") {
            let (label, der) = decode_pem_block(&cleaned)?;
            if label == "RSA PRIVATE KEY" {
                TimestampMethodPathKey::Rsa(
                    RsaKeyPair::from_der(&der)
                        .map_err(|err| SignError::Key(format!("rsa pkcs1: {err}")))?,
                )
            } else if let Ok(rsa_kp) = RsaKeyPair::from_pkcs8(&der) {
                TimestampMethodPathKey::Rsa(rsa_kp)
            } else if let Ok(ed_kp) = Ed25519KeyPair::from_pkcs8(&der)
                .or_else(|_| Ed25519KeyPair::from_pkcs8_maybe_unchecked(&der))
            {
                TimestampMethodPathKey::Ed25519(ed_kp)
            } else {
                return Err(SignError::Key(format!(
                    "unsupported PEM key label {label:?}"
                )));
            }
        } else {
            TimestampMethodPathKey::Ed25519(load_ed25519_keypair(&cleaned)?)
        };
        Ok(Self {
            key_id,
            credential_version: credential_version.into(),
            key,
            rng: SystemRandom::new(),
        })
    }

    pub fn algorithm(&self) -> &'static str {
        match &self.key {
            TimestampMethodPathKey::Rsa(_) => "RSA-PSS-SHA256",
            TimestampMethodPathKey::Ed25519(_) => "Ed25519",
        }
    }

    /// Public key DER bytes (for RSA SubjectPublicKeyInfo/PKCS1) or raw 32-byte Ed25519 key.
    pub fn public_key_bytes(&self) -> Result<Vec<u8>, SignError> {
        match &self.key {
            TimestampMethodPathKey::Rsa(rsa_kp) => rsa_kp
                .public_key()
                .as_der()
                .map(|d| d.as_ref().to_vec())
                .map_err(|err| SignError::Crypto(format!("rsa pubkey der: {err}"))),
            TimestampMethodPathKey::Ed25519(ed_kp) => Ok(ed_kp.public_key().as_ref().to_vec()),
        }
    }

    /// Build orthogonal timestamp+method+path signed headers (`"{timestamp_ms}{METHOD}{clean_path}"`)
    /// using RSA-PSS-SHA256 or Ed25519 for any origin speaking this authentication scheme.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_custom_headers(
        &self,
        key_header: &str,
        timestamp_header: &str,
        signature_header: &str,
        scheme_prefix: &str,
        method: &str,
        path: &str,
        timestamp_ms: u64,
    ) -> Result<Vec<Header>, SignError> {
        let ts = timestamp_ms.to_string();
        let msg = format!("{ts}{}{}", method.to_ascii_uppercase(), clean_path(path));
        let (alg_tag, sig_bytes) = match &self.key {
            TimestampMethodPathKey::Rsa(rsa_kp) => {
                let mut sig = vec![0u8; rsa_kp.public_modulus_len()];
                rsa_kp
                    .sign(&RSA_PSS_SHA256, &self.rng, msg.as_bytes(), &mut sig)
                    .map_err(|err| SignError::Crypto(format!("rsa-pss sign: {err}")))?;
                ("RSA-PSS", sig)
            }
            TimestampMethodPathKey::Ed25519(ed_kp) => {
                let sig = ed_kp.sign(msg.as_bytes());
                ("ED25519", sig.as_ref().to_vec())
            }
        };
        let sig_b64 = base64::engine::general_purpose::STANDARD.encode(&sig_bytes);
        Ok(vec![
            Header::secret(
                key_header,
                RedactedCredential::new(
                    format!("{scheme_prefix}-KEY-ID"),
                    &self.credential_version,
                    true,
                    &self.key_id,
                ),
            ),
            Header::plain(timestamp_header, ts),
            Header::secret(
                signature_header,
                RedactedCredential::new(
                    format!("{scheme_prefix}-{alg_tag}"),
                    &self.credential_version,
                    false,
                    sig_b64,
                ),
            ),
        ])
    }
}

/// Static redacted API-key / Bearer header signer for arbitrary authenticated REST origins
/// (e.g., FRED, hosted decision-model endpoints, market-data providers).
pub struct ApiKeyHeaderSigner {
    header_name: String,
    scheme: String,
    credential_version: String,
    value_prefix: String,
    secret_value: String,
    user_agent: Option<String>,
}

impl fmt::Debug for ApiKeyHeaderSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ApiKeyHeaderSigner")
            .field("header_name", &self.header_name)
            .field("scheme", &self.scheme)
            .field("credential_version", &self.credential_version)
            .field("secret_len", &self.secret_value.len())
            .field("user_agent", &self.user_agent)
            .finish()
    }
}

impl ApiKeyHeaderSigner {
    pub fn new(
        header_name: impl Into<String>,
        scheme: impl Into<String>,
        credential_version: impl Into<String>,
        value_prefix: impl Into<String>,
        secret_value: impl Into<String>,
        user_agent: Option<String>,
    ) -> Result<Self, SignError> {
        let header_name = header_name.into().trim().to_owned();
        let secret_value = secret_value.into().trim().to_owned();
        if header_name.is_empty() || secret_value.is_empty() {
            return Err(SignError::InvalidInput(
                "ApiKeyHeaderSigner header_name and secret_value must be non-empty".to_owned(),
            ));
        }
        Ok(Self {
            header_name,
            scheme: scheme.into(),
            credential_version: credential_version.into(),
            value_prefix: value_prefix.into(),
            secret_value,
            user_agent,
        })
    }

    pub fn headers(&self) -> Vec<Header> {
        let mut out = vec![Header::secret(
            &self.header_name,
            RedactedCredential::new(
                &self.scheme,
                &self.credential_version,
                true,
                format!("{}{}", self.value_prefix, self.secret_value),
            ),
        )];
        if let Some(ua) = &self.user_agent {
            out.push(user_agent_header(ua.clone()));
        }
        out
    }
}

/// Construct a plain `User-Agent` header for external primary sources that require declared
/// caller identification (e.g., SEC EDGAR, NOAA/NWS, BLS).
pub fn user_agent_header(value: impl Into<String>) -> Header {
    Header::plain("User-Agent", value)
}

/// Compatibility wrapper over [`TimestampMethodPathSigner`] for Polymarket US `X-PM-*` headers.
pub struct PolymarketUsSigner {
    inner: TimestampMethodPathSigner,
    pub_bytes: Vec<u8>,
}

impl fmt::Debug for PolymarketUsSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PolymarketUsSigner")
            .field("inner", &self.inner)
            .finish()
    }
}

impl PolymarketUsSigner {
    pub fn new(
        key_id: impl Into<String>,
        secret_key: &str,
        credential_version: impl Into<String>,
    ) -> Result<Self, SignError> {
        let inner = TimestampMethodPathSigner::new(key_id, secret_key, credential_version)?;
        let pub_bytes = inner.public_key_bytes()?;
        Ok(Self { inner, pub_bytes })
    }

    /// Public key bytes (for verification tests).
    pub fn public_key_bytes(&self) -> &[u8] {
        &self.pub_bytes
    }

    /// Build authorized `X-PM-*` headers for `"{timestamp_ms}{METHOD}{clean_path}"`.
    pub fn sign_headers(&self, method: &str, path: &str, timestamp_ms: u64) -> Vec<Header> {
        self.inner
            .sign_custom_headers(
                "X-PM-Access-Key",
                "X-PM-Timestamp",
                "X-PM-Signature",
                "PMUS",
                method,
                path,
                timestamp_ms,
            )
            .expect("ed25519 signing is infallible")
    }
}

/// Compatibility wrapper over [`TimestampMethodPathSigner`] for Kalshi `KALSHI-ACCESS-*` headers.
#[derive(Debug)]
pub struct KalshiSigner {
    inner: TimestampMethodPathSigner,
}

impl KalshiSigner {
    pub fn new(
        key_id: impl Into<String>,
        private_key_text: &str,
        credential_version: impl Into<String>,
    ) -> Result<Self, SignError> {
        Ok(Self {
            inner: TimestampMethodPathSigner::new(key_id, private_key_text, credential_version)?,
        })
    }

    pub fn public_key_bytes(&self) -> Result<Vec<u8>, SignError> {
        self.inner.public_key_bytes()
    }

    /// Build authorized `KALSHI-ACCESS-*` headers for `"{timestamp_ms}{METHOD}{clean_path}"`.
    pub fn sign_headers(
        &self,
        method: &str,
        path: &str,
        timestamp_ms: u64,
    ) -> Result<Vec<Header>, SignError> {
        self.inner.sign_custom_headers(
            "KALSHI-ACCESS-KEY",
            "KALSHI-ACCESS-TIMESTAMP",
            "KALSHI-ACCESS-SIGNATURE",
            "KALSHI",
            method,
            path,
            timestamp_ms,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn sign_custom_headers(
        &self,
        key_header: &str,
        timestamp_header: &str,
        signature_header: &str,
        scheme_prefix: &str,
        method: &str,
        path: &str,
        timestamp_ms: u64,
    ) -> Result<Vec<Header>, SignError> {
        self.inner.sign_custom_headers(
            key_header,
            timestamp_header,
            signature_header,
            scheme_prefix,
            method,
            path,
            timestamp_ms,
        )
    }
}

enum JwtKey {
    Ed25519(Ed25519KeyPair),
    Es256(EcdsaKeyPair),
}

/// Orthogonal short-lived JWT Bearer signer (`EdDSA` or `ES256`) for REST and authenticated WS.
pub struct JwtBearerSigner {
    key_name: String,
    credential_version: String,
    key: JwtKey,
    rng: SystemRandom,
}

/// Compatibility alias preserving existing `CoinbaseCdpSigner` imports until Wave 2 migration.
pub type CoinbaseCdpSigner = JwtBearerSigner;

impl fmt::Debug for JwtBearerSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("JwtBearerSigner")
            .field("credential_version", &self.credential_version)
            .field("alg", &self.algorithm())
            .field("key_name_len", &self.key_name.len())
            .finish()
    }
}

impl JwtBearerSigner {
    pub fn new(
        key_name: impl Into<String>,
        private_key_text: &str,
        credential_version: impl Into<String>,
    ) -> Result<Self, SignError> {
        let key_name = key_name.into().trim().to_owned();
        if key_name.is_empty() || private_key_text.trim().is_empty() {
            return Err(SignError::InvalidInput(
                "JwtBearerSigner key_name and private_key must be non-empty".to_owned(),
            ));
        }
        let cleaned = private_key_text.trim().replace("\\n", "\n");
        let key = if cleaned.contains("-----BEGIN ") {
            let (label, der) = decode_pem_block(&cleaned)?;
            if label == "EC PRIVATE KEY" {
                JwtKey::Es256(
                    EcdsaKeyPair::from_private_key_der(&ECDSA_P256_SHA256_FIXED_SIGNING, &der)
                        .map_err(|err| SignError::Key(format!("ec sec1: {err}")))?,
                )
            } else if let Ok(ec_kp) =
                EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &der)
            {
                JwtKey::Es256(ec_kp)
            } else if let Ok(ed_kp) = Ed25519KeyPair::from_pkcs8(&der)
                .or_else(|_| Ed25519KeyPair::from_pkcs8_maybe_unchecked(&der))
            {
                JwtKey::Ed25519(ed_kp)
            } else {
                return Err(SignError::Key(format!(
                    "unsupported JWT PEM key label {label:?}"
                )));
            }
        } else {
            JwtKey::Ed25519(load_ed25519_keypair(&cleaned)?)
        };
        Ok(Self {
            key_name,
            credential_version: credential_version.into(),
            key,
            rng: SystemRandom::new(),
        })
    }

    pub fn algorithm(&self) -> &'static str {
        match &self.key {
            JwtKey::Ed25519(_) => "EdDSA",
            JwtKey::Es256(_) => "ES256",
        }
    }

    pub fn public_key_bytes(&self) -> Vec<u8> {
        match &self.key {
            JwtKey::Ed25519(kp) => kp.public_key().as_ref().to_vec(),
            JwtKey::Es256(kp) => kp.public_key().as_ref().to_vec(),
        }
    }

    /// Build a redacted `Authorization: Bearer <jwt>` header for REST.
    pub fn sign_rest_header(
        &self,
        method: &str,
        host: &str,
        path: &str,
        now_secs: u64,
        ttl_secs: u64,
    ) -> Result<Header, SignError> {
        let uri = format!("{} {host}{}", method.to_ascii_uppercase(), clean_path(path));
        let jwt = self.build_jwt(Some(&uri), now_secs, ttl_secs)?;
        Ok(Header::secret(
            "Authorization",
            RedactedCredential::new(
                format!("Bearer-{}", self.algorithm()),
                &self.credential_version,
                true,
                format!("Bearer {jwt}"),
            ),
        ))
    }

    /// Build an authenticated WebSocket `subscribe` JSON pair `(wire_json, tape_json)` where the
    /// live JWT goes ONLY into `wire_json` and `tape_json` holds the authorized redacted marker.
    pub fn build_ws_subscribe_with_redaction(
        &self,
        channel: &str,
        product_ids: &[&str],
        now_secs: u64,
        ttl_secs: u64,
    ) -> Result<(String, String), SignError> {
        self.build_ws_frame_with_redaction("subscribe", channel, product_ids, now_secs, ttl_secs)
    }

    /// Build an authenticated WebSocket JSON command pair `(wire_json, tape_json)` (`"subscribe"`
    /// or `"unsubscribe"`) keeping raw JWT bytes strictly sealed inside `wire::sign`.
    pub fn build_ws_frame_with_redaction(
        &self,
        msg_type: &str,
        channel: &str,
        product_ids: &[&str],
        now_secs: u64,
        ttl_secs: u64,
    ) -> Result<(String, String), SignError> {
        let jwt = self.build_jwt(None, now_secs, ttl_secs)?;
        let cred = RedactedCredential::new(
            format!("CDP-WS-JWT-{}", self.algorithm()),
            &self.credential_version,
            true,
            &jwt,
        );
        let type_esc = escape_json_str(msg_type);
        let ch_esc = escape_json_str(channel);
        let marker = escape_json_str(&cred.authorized_marker());
        if product_ids.is_empty() {
            let wire_json =
                format!(r#"{{"type":"{type_esc}","channel":"{ch_esc}","jwt":"{jwt}"}}"#);
            let tape_json =
                format!(r#"{{"type":"{type_esc}","channel":"{ch_esc}","jwt":"{marker}"}}"#);
            return Ok((wire_json, tape_json));
        }
        let products_json: String = product_ids
            .iter()
            .map(|p| format!("\"{}\"", escape_json_str(p)))
            .collect::<Vec<_>>()
            .join(",");
        let wire_json = format!(
            r#"{{"type":"{type_esc}","channel":"{ch_esc}","product_ids":[{products_json}],"jwt":"{jwt}"}}"#
        );
        let tape_json = format!(
            r#"{{"type":"{type_esc}","channel":"{ch_esc}","product_ids":[{products_json}],"jwt":"{marker}"}}"#
        );
        Ok((wire_json, tape_json))
    }

    fn build_jwt(
        &self,
        uri: Option<&str>,
        now_secs: u64,
        ttl_secs: u64,
    ) -> Result<String, SignError> {
        let mut nonce_raw = [0u8; 16];
        getrandom::fill(&mut nonce_raw)
            .map_err(|err| SignError::Crypto(format!("jwt nonce: {err}")))?;
        let mut nonce_hex = String::with_capacity(32);
        for b in nonce_raw {
            use std::fmt::Write as _;
            let _ = write!(&mut nonce_hex, "{b:02x}");
        }
        let alg = self.algorithm();
        let kid_esc = escape_json_str(&self.key_name);
        let header_json =
            format!(r#"{{"alg":"{alg}","typ":"JWT","kid":"{kid_esc}","nonce":"{nonce_hex}"}}"#);
        let exp = now_secs
            .checked_add(ttl_secs)
            .ok_or_else(|| SignError::InvalidInput("jwt exp overflow".to_owned()))?;
        let payload_json = match uri {
            Some(u) => {
                let u_esc = escape_json_str(u);
                format!(
                    r#"{{"sub":"{kid_esc}","iss":"cdp","nbf":{now_secs},"exp":{exp},"uri":"{u_esc}"}}"#
                )
            }
            None => format!(r#"{{"sub":"{kid_esc}","iss":"cdp","nbf":{now_secs},"exp":{exp}}}"#),
        };

        let b64 = base64::engine::general_purpose::URL_SAFE_NO_PAD;
        let signing_input = format!(
            "{}.{}",
            b64.encode(header_json.as_bytes()),
            b64.encode(payload_json.as_bytes())
        );
        let sig_bytes: Vec<u8> = match &self.key {
            JwtKey::Ed25519(kp) => kp.sign(signing_input.as_bytes()).as_ref().to_vec(),
            JwtKey::Es256(kp) => kp
                .sign(&self.rng, signing_input.as_bytes())
                .map_err(|err| SignError::Crypto(format!("es256 sign: {err}")))?
                .as_ref()
                .to_vec(),
        };
        Ok(format!("{signing_input}.{}", b64.encode(&sig_bytes)))
    }
}

fn escape_json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                use std::fmt::Write as _;
                let _ = write!(&mut out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use aws_lc_rs::encoding::Pkcs8V1Der;
    use aws_lc_rs::rsa::KeySize;
    use aws_lc_rs::signature::{
        UnparsedPublicKey, ECDSA_P256_SHA256_FIXED, ED25519, RSA_PSS_2048_8192_SHA256,
    };

    use super::*;
    use crate::auth::HeaderValue;

    fn to_pem(label: &str, der: &[u8]) -> String {
        let b64 = base64::engine::general_purpose::STANDARD.encode(der);
        format!("-----BEGIN {label}-----\n{b64}\n-----END {label}-----\n")
    }

    #[test]
    fn pmus_ed25519_signer_verifies_and_redacts() {
        let seed = [0x42u8; 32];
        let b64_seed = base64::engine::general_purpose::STANDARD.encode(seed);
        let signer =
            PolymarketUsSigner::new("pm-key-secret-id", &b64_seed, "pmus-v1").expect("pmus signer");
        assert!(!format!("{signer:?}").contains("pm-key-secret-id"));

        let hdrs = signer.sign_headers("GET", "/v1/ws/markets?foo=bar", 1_796_620_000_123);
        assert_eq!(hdrs.len(), 3);
        assert_eq!(hdrs[0].name, "X-PM-Access-Key");
        assert!(matches!(hdrs[0].value, HeaderValue::Secret(_)));
        assert!(!hdrs[0].tape_value().contains("pm-key-secret-id"));
        assert_eq!(hdrs[1].tape_value(), "1796620000123");
        assert!(matches!(hdrs[2].value, HeaderValue::Secret(_)));

        let sig_bytes = base64::engine::general_purpose::STANDARD
            .decode(hdrs[2].wire_value().as_bytes())
            .expect("sig b64");
        let pubkey = UnparsedPublicKey::new(&ED25519, signer.public_key_bytes());
        pubkey
            .verify(b"1796620000123GET/v1/ws/markets", &sig_bytes)
            .expect("valid PMUS Ed25519 signature");
    }

    #[test]
    fn kalshi_rsa_pss_signer_verifies_and_redacts() {
        let rsa_kp = RsaKeyPair::generate(KeySize::Rsa2048).expect("gen rsa2048");
        let pkcs8: Pkcs8V1Der<'_> = rsa_kp.as_der().expect("rsa pkcs8");
        let pem = to_pem("PRIVATE KEY", pkcs8.as_ref());
        let signer = KalshiSigner::new("kalshi-key-secret", &pem, "kalshi-v1").expect("kalshi");
        assert!(!format!("{signer:?}").contains("kalshi-key-secret"));

        let hdrs = signer
            .sign_headers("GET", "/trade-api/ws/v2?ignored=1", 1_796_620_000_456)
            .expect("sign");
        assert_eq!(hdrs[0].name, "KALSHI-ACCESS-KEY");
        assert!(!hdrs[0].tape_value().contains("kalshi-key-secret"));
        assert_eq!(hdrs[1].tape_value(), "1796620000456");

        let sig_bytes = base64::engine::general_purpose::STANDARD
            .decode(hdrs[2].wire_value().as_bytes())
            .expect("sig b64");
        let pub_der = signer.public_key_bytes().expect("pub der");
        let pubkey = UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA256, &pub_der);
        pubkey
            .verify(b"1796620000456GET/trade-api/ws/v2", &sig_bytes)
            .expect("valid Kalshi RSA-PSS-SHA256 signature");
    }

    #[test]
    fn coinbase_cdp_es256_and_eddsa_signers_verify_and_redact() {
        // 1. ES256 P-256
        let ec_doc =
            EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &SystemRandom::new())
                .expect("gen p256");
        let ec_pem = to_pem("PRIVATE KEY", ec_doc.as_ref());
        let ec_signer = CoinbaseCdpSigner::new(
            "organizations/org/apiKeys/secret-kid",
            &ec_pem,
            "cdp-es256-v1",
        )
        .expect("cdp es256");
        assert_eq!(ec_signer.algorithm(), "ES256");
        let rest_hdr = ec_signer
            .sign_rest_header(
                "GET",
                "api.coinbase.com",
                "/api/v3/brokerage/accounts?x=1",
                1_796_620_000,
                120,
            )
            .expect("rest jwt");
        assert!(!rest_hdr.tape_value().contains("eyJ"));
        let jwt = rest_hdr
            .wire_value()
            .strip_prefix("Bearer ")
            .expect("Bearer prefix");
        let parts: Vec<&str> = jwt.split('.').collect();
        assert_eq!(parts.len(), 3);
        let signing_input = format!("{}.{}", parts[0], parts[1]);
        let sig = base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(parts[2].as_bytes())
            .expect("sig");
        let pubkey = UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, ec_signer.public_key_bytes());
        pubkey
            .verify(signing_input.as_bytes(), &sig)
            .expect("valid ES256 JWT");

        // 2. EdDSA WebSocket redacted JSON helper
        let seed = [0x99u8; 32];
        let b64_seed = base64::engine::general_purpose::STANDARD.encode(seed);
        let ed_signer =
            CoinbaseCdpSigner::new("organizations/org/apiKeys/ed-kid", &b64_seed, "cdp-ed-v1")
                .expect("cdp ed");
        let (wire_json, tape_json) = ed_signer
            .build_ws_subscribe_with_redaction("user", &["BTC-USD"], 1_796_620_000, 120)
            .expect("ws sub");
        assert!(wire_json.contains(r#""jwt":"eyJ"#));
        assert!(!tape_json.contains("eyJ"));
        assert!(tape_json.contains("<redacted scheme=CDP-WS-JWT-EdDSA"));
    }

    #[test]
    fn orthogonal_api_key_and_user_agent_redacts_secret() {
        let signer = ApiKeyHeaderSigner::new(
            "X-API-Key",
            "FRED-API-KEY",
            "fred-v1",
            "",
            "super-secret-fred-token",
            Some("SemArb-Research/1.0 (ops@semarb.local)".to_owned()),
        )
        .expect("api key signer");
        assert!(!format!("{signer:?}").contains("super-secret-fred-token"));
        let hdrs = signer.headers();
        assert_eq!(hdrs.len(), 2);
        assert_eq!(hdrs[0].name, "X-API-Key");
        assert_eq!(hdrs[0].wire_value(), "super-secret-fred-token");
        assert!(!hdrs[0].tape_value().contains("super-secret-fred-token"));
        assert_eq!(hdrs[1].name, "User-Agent");
        assert_eq!(
            hdrs[1].tape_value(),
            "SemArb-Research/1.0 (ops@semarb.local)"
        );
    }
}
