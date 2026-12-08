//! Request signers, held inside `wire`'s credential boundary (`aws-lc-rs`).
//!
//! A private key never leaves this module, and reaches neither `Debug` nor the tape. Each header
//! or token a signer makes is a [`RedactedCredential`]: the socket receives it, and the tape its
//! marker, which names the key that made it by the SHA-256 of the key's SubjectPublicKeyInfo.
//!
//! A key is read as its holder states it ([`KeyText`]): a PEM document's label states its
//! encoding, and a PKCS #8 document's algorithm identifier states its algorithm, so each key is
//! read by the one reader of what it states, and a key no reader here reads is refused by name.
//!
//! - [`TimestampMethodPathSigner`]: RSA-PSS with SHA-256 (a 32-byte salt) or Ed25519, over
//!   `"{timestamp_ms}{METHOD}{path}"`, the path without its query, in headers the caller names.
//! - [`JwtBearerSigner`]: a short-lived JWT (ES256 or EdDSA): `Authorization: Bearer` for REST,
//!   and in a WebSocket subscription's JSON.
//! - [`ApiKeyHeaderSigner`] and [`user_agent_header`]: a static key in a header, and a stated
//!   `User-Agent`.

use std::fmt;
use std::fmt::Write as _;

use aws_lc_rs::encoding::{AsDer, PublicKeyX509Der};
use aws_lc_rs::error::Unspecified;
use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::signature::{
    EcdsaKeyPair, Ed25519KeyPair, KeyPair as _, RsaKeyPair, ECDSA_P256_SHA256_FIXED_SIGNING,
    RSA_PSS_SHA256,
};
use base64::Engine as _;
use tape::record::Digest;

use crate::auth::{hex, Header, RedactedCredential};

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
            SignError::InvalidInput(message) => write!(f, "a signer's input: {message}"),
            SignError::Pem(message) => write!(f, "a PEM document: {message}"),
            SignError::Key(message) => write!(f, "a private key: {message}"),
            SignError::Crypto(message) => write!(f, "signing: {message}"),
        }
    }
}

impl std::error::Error for SignError {}

/// A private key's text, as its holder states it.
#[derive(Clone, Copy)]
pub enum KeyText<'a> {
    /// A PEM document (RFC 7468), whose label states its encoding: `PRIVATE KEY` (PKCS #8, RFC
    /// 5958, whose algorithm identifier states the algorithm), `RSA PRIVATE KEY` (PKCS #1, RFC
    /// 8017) or `EC PRIVATE KEY` (SEC 1, RFC 5915, on P-256).
    Pem(&'a str),
    /// An Ed25519 key as the base64 of its 32-byte seed (RFC 8032 section 5.1.5).
    Ed25519Seed(&'a str),
    /// An Ed25519 key as the base64 of 64 bytes: its seed, then its public key, which must be
    /// the seed's.
    Ed25519SeedAndPublicKey(&'a str),
}

/// A private key, by its algorithm.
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

fn spki_of(
    key: &impl AsDer<PublicKeyX509Der<'static>>,
) -> Result<PublicKeyX509Der<'static>, Unspecified> {
    key.as_der()
}

impl PrivateKey {
    /// Read a key as its text states it.
    pub fn read(text: KeyText<'_>) -> Result<Self, SignError> {
        match text {
            KeyText::Pem(text) => {
                let (label, der) = pem(text)?;
                match label.as_str() {
                    "PRIVATE KEY" => pkcs8(&der),
                    "RSA PRIVATE KEY" => RsaKeyPair::from_der(&der)
                        .map(PrivateKey::Rsa)
                        .map_err(|error| SignError::Key(format!("an RSA key in PKCS #1: {error}"))),
                    "EC PRIVATE KEY" => {
                        EcdsaKeyPair::from_private_key_der(&ECDSA_P256_SHA256_FIXED_SIGNING, &der)
                            .map(PrivateKey::EcdsaP256)
                            .map_err(|error| {
                                SignError::Key(format!("a P-256 key in SEC 1: {error}"))
                            })
                    }
                    other => Err(SignError::Pem(format!(
                        "the label {other:?} is no private key encoding read here"
                    ))),
                }
            }
            KeyText::Ed25519Seed(text) => {
                let seed = base64_bytes(text)?;
                if seed.len() != 32 {
                    return Err(SignError::Key(format!(
                        "an Ed25519 seed is 32 bytes, and this is {}",
                        seed.len()
                    )));
                }
                Ed25519KeyPair::from_seed_unchecked(&seed)
                    .map(PrivateKey::Ed25519)
                    .map_err(|error| SignError::Key(format!("an Ed25519 seed: {error}")))
            }
            KeyText::Ed25519SeedAndPublicKey(text) => {
                let bytes = base64_bytes(text)?;
                if bytes.len() != 64 {
                    return Err(SignError::Key(format!(
                        "an Ed25519 seed and public key are 64 bytes, and this is {}",
                        bytes.len()
                    )));
                }
                let (seed, public_key) = bytes.split_at(32);
                Ed25519KeyPair::from_seed_and_public_key(seed, public_key)
                    .map(PrivateKey::Ed25519)
                    .map_err(|error| {
                        SignError::Key(format!("an Ed25519 seed and its public key: {error}"))
                    })
            }
        }
    }

    /// The key's algorithm, by its name.
    pub fn algorithm(&self) -> &'static str {
        match self {
            PrivateKey::Rsa(_) => "RSA",
            PrivateKey::Ed25519(_) => "Ed25519",
            PrivateKey::EcdsaP256(_) => "ECDSA P-256",
        }
    }

    /// The key's SubjectPublicKeyInfo (DER, RFC 5280 section 4.1.2.7).
    pub fn spki(&self) -> Result<Vec<u8>, SignError> {
        let spki = match self {
            PrivateKey::Rsa(key) => spki_of(key.public_key()),
            PrivateKey::Ed25519(key) => spki_of(key.public_key()),
            PrivateKey::EcdsaP256(key) => spki_of(key.public_key()),
        };
        spki.map(|der| der.as_ref().to_vec())
            .map_err(|error| SignError::Crypto(format!("the public key's DER: {error}")))
    }

    /// The SHA-256 of the key's SubjectPublicKeyInfo: its public identity.
    pub fn spki_sha256(&self) -> Result<[u8; 32], SignError> {
        Ok(Digest::of(&self.spki()?).0)
    }
}

fn base64_bytes(text: &str) -> Result<Vec<u8>, SignError> {
    base64::engine::general_purpose::STANDARD
        .decode(text.trim())
        .map_err(|error| SignError::Key(format!("base64: {error}")))
}

/// The label of a boundary line `{opening} {label}-----` (RFC 7468 section 2), where the line is
/// one.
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

/// A PEM document's label and its contents (RFC 7468 section 2): the line
/// `-----BEGIN {label}-----`, base64 lines, then `-----END {label}-----`, and nothing after but
/// empty lines.
fn pem(text: &str) -> Result<(String, Vec<u8>), SignError> {
    let mut lines = text.lines().map(str::trim).filter(|line| !line.is_empty());
    let first = lines
        .next()
        .ok_or_else(|| SignError::Pem("the document is empty".to_owned()))?;
    let label = boundary(first, "-----BEGIN").ok_or_else(|| {
        SignError::Pem("its first line is not `-----BEGIN {label}-----`".to_owned())
    })?;
    let mut body = String::new();
    loop {
        let line = lines
            .next()
            .ok_or_else(|| SignError::Pem(format!("it has no `-----END {label}-----` line")))?;
        match boundary(line, "-----END") {
            Some(end) if end == label => break,
            Some(end) => {
                return Err(SignError::Pem(format!(
                    "`-----END {end}-----` ends a document that began `{label}`"
                )))
            }
            None => body.push_str(line),
        }
    }
    if let Some(after) = lines.next() {
        return Err(SignError::Pem(format!(
            "text follows its end line: {after:?}"
        )));
    }
    let der = base64::engine::general_purpose::STANDARD
        .decode(body.as_bytes())
        .map_err(|error| SignError::Pem(format!("its base64: {error}")))?;
    Ok((label.to_owned(), der))
}

/// rsaEncryption, 1.2.840.113549.1.1.1, as its DER content octets.
const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
/// id-Ed25519, 1.3.101.112 (RFC 8410).
const ID_ED25519: &[u8] = &[0x2b, 0x65, 0x70];
/// id-ecPublicKey, 1.2.840.10045.2.1 (RFC 5480).
const ID_EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
/// prime256v1 (P-256), 1.2.840.10045.3.1.7.
const PRIME256V1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];

/// An AlgorithmIdentifier's parameters (RFC 5280 section 4.1.1.2).
enum Parameters<'a> {
    Absent,
    Null,
    Oid(&'a [u8]),
}

/// The contents of the next DER element of `tag` (X.690 section 8.1), and what follows it.
fn der_element(input: &[u8], tag: u8) -> Result<(&[u8], &[u8]), SignError> {
    let short = || SignError::Key("its PKCS #8 document ends within an element".to_owned());
    let (&found, rest) = input.split_first().ok_or_else(short)?;
    if found != tag {
        return Err(SignError::Key(format!(
            "its PKCS #8 document has an element of tag {found:#04x} where one of {tag:#04x} \
             belongs"
        )));
    }
    let (&first, rest) = rest.split_first().ok_or_else(short)?;
    let (length, rest) = if first < 0x80 {
        (usize::from(first), rest)
    } else {
        let count = usize::from(first & 0x7f);
        if count == 0 || count > std::mem::size_of::<usize>() {
            return Err(SignError::Key(format!(
                "its PKCS #8 document states a length in {count} octets"
            )));
        }
        if rest.len() < count {
            return Err(short());
        }
        let (octets, rest) = rest.split_at(count);
        let length = octets
            .iter()
            .fold(0usize, |length, octet| (length << 8) | usize::from(*octet));
        (length, rest)
    };
    if rest.len() < length {
        return Err(short());
    }
    Ok(rest.split_at(length))
}

/// The algorithm a PKCS #8 PrivateKeyInfo states (RFC 5958 section 2), and its parameters.
fn pkcs8_algorithm(der: &[u8]) -> Result<(&[u8], Parameters<'_>), SignError> {
    let (info, after) = der_element(der, 0x30)?;
    if !after.is_empty() {
        return Err(SignError::Key("bytes follow its PrivateKeyInfo".to_owned()));
    }
    let (version, rest) = der_element(info, 0x02)?;
    match version {
        [0] | [1] => {}
        other => {
            return Err(SignError::Key(format!(
                "its PKCS #8 version is {}, and v1 (0) and v2 (1) are read here",
                hex(other)
            )))
        }
    }
    let (algorithm, _) = der_element(rest, 0x30)?;
    let (oid, parameters) = der_element(algorithm, 0x06)?;
    let parameters = match parameters {
        [] => Parameters::Absent,
        [0x05, 0x00] => Parameters::Null,
        [0x06, ..] => {
            let (curve, after) = der_element(parameters, 0x06)?;
            if !after.is_empty() {
                return Err(SignError::Key(
                    "bytes follow its algorithm's parameters".to_owned(),
                ));
            }
            Parameters::Oid(curve)
        }
        other => {
            return Err(SignError::Key(format!(
                "its algorithm's parameters are of no form read here: {}",
                hex(other)
            )))
        }
    };
    Ok((oid, parameters))
}

/// A PKCS #8 key, read by the reader of the algorithm it states.
fn pkcs8(der: &[u8]) -> Result<PrivateKey, SignError> {
    match pkcs8_algorithm(der)? {
        (RSA_ENCRYPTION, Parameters::Null) => RsaKeyPair::from_pkcs8(der)
            .map(PrivateKey::Rsa)
            .map_err(|error| SignError::Key(format!("an RSA key in PKCS #8: {error}"))),
        (ID_ED25519, Parameters::Absent) => Ed25519KeyPair::from_pkcs8(der)
            .map(PrivateKey::Ed25519)
            .map_err(|error| SignError::Key(format!("an Ed25519 key in PKCS #8: {error}"))),
        (ID_EC_PUBLIC_KEY, Parameters::Oid(PRIME256V1)) => {
            EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, der)
                .map(PrivateKey::EcdsaP256)
                .map_err(|error| SignError::Key(format!("a P-256 key in PKCS #8: {error}")))
        }
        (algorithm, _) => Err(SignError::Key(format!(
            "its PKCS #8 algorithm (OID octets {}, with its parameters) is no signer's here",
            hex(algorithm)
        ))),
    }
}

/// A request path without its query: what Kalshi and Polymarket US sign.
fn path_without_query(path: &str) -> &str {
    match path.split_once('?') {
        Some((path, _)) => path,
        None => path,
    }
}

/// The key a timestamp, method and path signer signs with.
enum MethodPathKey {
    Rsa(RsaKeyPair),
    Ed25519(Ed25519KeyPair),
}

/// The names of the three headers a timestamp, method and path signature goes out in.
#[derive(Debug, Clone, Copy)]
pub struct HeaderNames<'a> {
    pub key: &'a str,
    pub timestamp: &'a str,
    pub signature: &'a str,
}

/// A signer over `"{timestamp_ms}{METHOD}{path}"`: RSA-PSS with SHA-256 or Ed25519, by its key.
pub struct TimestampMethodPathSigner {
    key_id: String,
    credential_version: String,
    key: MethodPathKey,
    spki_sha256: [u8; 32],
    rng: SystemRandom,
}

impl fmt::Debug for TimestampMethodPathSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "TimestampMethodPathSigner({} {} spki_sha256={})",
            self.algorithm(),
            self.credential_version,
            hex(&self.spki_sha256)
        )
    }
}

impl TimestampMethodPathSigner {
    pub fn new(
        key_id: impl Into<String>,
        key: PrivateKey,
        credential_version: impl Into<String>,
    ) -> Result<Self, SignError> {
        let key_id = key_id.into();
        if key_id.is_empty() {
            return Err(SignError::InvalidInput(
                "the key's identifier is empty".to_owned(),
            ));
        }
        let spki_sha256 = key.spki_sha256()?;
        let key = match key {
            PrivateKey::Rsa(key) => MethodPathKey::Rsa(key),
            PrivateKey::Ed25519(key) => MethodPathKey::Ed25519(key),
            PrivateKey::EcdsaP256(_) => {
                return Err(SignError::Key(
                    "this scheme signs with RSA-PSS or Ed25519, and the key is ECDSA P-256"
                        .to_owned(),
                ))
            }
        };
        Ok(Self {
            key_id,
            credential_version: credential_version.into(),
            key,
            spki_sha256,
            rng: SystemRandom::new(),
        })
    }

    pub fn algorithm(&self) -> &'static str {
        match &self.key {
            MethodPathKey::Rsa(_) => "RSA-PSS-SHA256",
            MethodPathKey::Ed25519(_) => "Ed25519",
        }
    }

    /// The SHA-256 of the signing key's SubjectPublicKeyInfo.
    pub fn spki_sha256(&self) -> [u8; 32] {
        self.spki_sha256
    }

    /// The three headers of a signature over `"{timestamp_ms}{METHOD}{path}"`, the path without
    /// its query: the key's identifier and the signature as credentials, the timestamp plain.
    pub fn sign_custom_headers(
        &self,
        names: &HeaderNames<'_>,
        scheme_prefix: &str,
        method: &str,
        path: &str,
        timestamp_ms: u64,
    ) -> Result<Vec<Header>, SignError> {
        let timestamp = timestamp_ms.to_string();
        let message = format!(
            "{timestamp}{}{}",
            method.to_ascii_uppercase(),
            path_without_query(path)
        );
        let (algorithm, signature) = match &self.key {
            MethodPathKey::Rsa(key) => {
                let mut signature = vec![0u8; key.public_modulus_len()];
                key.sign(
                    &RSA_PSS_SHA256,
                    &self.rng,
                    message.as_bytes(),
                    &mut signature,
                )
                .map_err(|error| SignError::Crypto(format!("RSA-PSS: {error}")))?;
                ("RSA-PSS", signature)
            }
            MethodPathKey::Ed25519(key) => {
                ("ED25519", key.sign(message.as_bytes()).as_ref().to_vec())
            }
        };
        let signature = base64::engine::general_purpose::STANDARD.encode(&signature);
        Ok(vec![
            Header::secret(
                names.key,
                RedactedCredential::secret(
                    format!("{scheme_prefix}-KEY-ID"),
                    &self.credential_version,
                    true,
                    &self.key_id,
                ),
            ),
            Header::plain(names.timestamp, timestamp),
            Header::secret(
                names.signature,
                RedactedCredential::signed(
                    format!("{scheme_prefix}-{algorithm}"),
                    &self.credential_version,
                    false,
                    self.spki_sha256,
                    signature,
                ),
            ),
        ])
    }
}

/// A static key in a header, for an origin that authenticates that way.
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
        write!(
            f,
            "ApiKeyHeaderSigner({} {} {})",
            self.header_name, self.scheme, self.credential_version
        )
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
        let header_name = header_name.into();
        let secret_value = secret_value.into();
        if header_name.is_empty() || secret_value.is_empty() {
            return Err(SignError::InvalidInput(
                "the header's name and the secret are both stated".to_owned(),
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
        let mut headers = vec![Header::secret(
            &self.header_name,
            RedactedCredential::secret(
                &self.scheme,
                &self.credential_version,
                true,
                format!("{}{}", self.value_prefix, self.secret_value),
            ),
        )];
        if let Some(user_agent) = &self.user_agent {
            headers.push(user_agent_header(user_agent.clone()));
        }
        headers
    }
}

/// A plain `User-Agent` header, for a source that asks its callers to identify themselves (SEC
/// EDGAR, NWS, BLS).
pub fn user_agent_header(value: impl Into<String>) -> Header {
    Header::plain("User-Agent", value)
}

/// The key a JWT signer signs with.
enum JwtKey {
    Ed25519(Ed25519KeyPair),
    Es256(EcdsaKeyPair),
}

/// A signer of short-lived JWTs (ES256 or EdDSA), by its key.
pub struct JwtBearerSigner {
    key_name: String,
    credential_version: String,
    key: JwtKey,
    spki_sha256: [u8; 32],
    rng: SystemRandom,
}

impl fmt::Debug for JwtBearerSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "JwtBearerSigner({} {} spki_sha256={})",
            self.algorithm(),
            self.credential_version,
            hex(&self.spki_sha256)
        )
    }
}

impl JwtBearerSigner {
    pub fn new(
        key_name: impl Into<String>,
        key: PrivateKey,
        credential_version: impl Into<String>,
    ) -> Result<Self, SignError> {
        let key_name = key_name.into();
        if key_name.is_empty() {
            return Err(SignError::InvalidInput(
                "the key's name is empty".to_owned(),
            ));
        }
        let spki_sha256 = key.spki_sha256()?;
        let key = match key {
            PrivateKey::Ed25519(key) => JwtKey::Ed25519(key),
            PrivateKey::EcdsaP256(key) => JwtKey::Es256(key),
            PrivateKey::Rsa(_) => {
                return Err(SignError::Key(
                    "this scheme signs with ES256 or EdDSA, and the key is RSA".to_owned(),
                ))
            }
        };
        Ok(Self {
            key_name,
            credential_version: credential_version.into(),
            key,
            spki_sha256,
            rng: SystemRandom::new(),
        })
    }

    pub fn algorithm(&self) -> &'static str {
        match &self.key {
            JwtKey::Ed25519(_) => "EdDSA",
            JwtKey::Es256(_) => "ES256",
        }
    }

    /// The SHA-256 of the signing key's SubjectPublicKeyInfo.
    pub fn spki_sha256(&self) -> [u8; 32] {
        self.spki_sha256
    }

    fn credential(&self, scheme: String, token: String) -> RedactedCredential {
        RedactedCredential::signed(
            scheme,
            &self.credential_version,
            true,
            self.spki_sha256,
            token,
        )
    }

    /// `Authorization: Bearer <jwt>` for one REST request, the JWT bound to its method, host and
    /// path.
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
        let jwt = self.jwt(Some(&uri), now_secs, ttl_secs)?;
        Ok(Header::secret(
            "Authorization",
            self.credential(
                format!("Bearer-{}", self.algorithm()),
                format!("Bearer {jwt}"),
            ),
        ))
    }

    /// A WebSocket `subscribe` message's JSON with a JWT in it: `(wire, tape)`, the JWT in the
    /// first and its marker in the second.
    pub fn build_ws_subscribe_with_redaction(
        &self,
        channel: &str,
        product_ids: &[&str],
        now_secs: u64,
        ttl_secs: u64,
    ) -> Result<(String, String), SignError> {
        self.build_ws_frame_with_redaction("subscribe", channel, product_ids, now_secs, ttl_secs)
    }

    /// A WebSocket command's JSON (`subscribe` or `unsubscribe`) with a JWT in it: `(wire,
    /// tape)`, the JWT in the first and its marker in the second.
    pub fn build_ws_frame_with_redaction(
        &self,
        message_type: &str,
        channel: &str,
        product_ids: &[&str],
        now_secs: u64,
        ttl_secs: u64,
    ) -> Result<(String, String), SignError> {
        let jwt = self.jwt(None, now_secs, ttl_secs)?;
        let marker = self
            .credential(format!("CDP-WS-JWT-{}", self.algorithm()), jwt.clone())
            .authorized_marker();
        let head = if product_ids.is_empty() {
            format!(
                r#"{{"type":"{}","channel":"{}","#,
                escape_json(message_type),
                escape_json(channel)
            )
        } else {
            let products: Vec<String> = product_ids
                .iter()
                .map(|product| format!("\"{}\"", escape_json(product)))
                .collect();
            format!(
                r#"{{"type":"{}","channel":"{}","product_ids":[{}],"#,
                escape_json(message_type),
                escape_json(channel),
                products.join(",")
            )
        };
        Ok((
            format!(r#"{head}"jwt":"{jwt}"}}"#),
            format!(r#"{head}"jwt":"{}"}}"#, escape_json(&marker)),
        ))
    }

    fn jwt(&self, uri: Option<&str>, now_secs: u64, ttl_secs: u64) -> Result<String, SignError> {
        let mut nonce = [0u8; 16];
        getrandom::fill(&mut nonce)
            .map_err(|error| SignError::Crypto(format!("a nonce: {error}")))?;
        let kid = escape_json(&self.key_name);
        let header = format!(
            r#"{{"alg":"{}","typ":"JWT","kid":"{kid}","nonce":"{}"}}"#,
            self.algorithm(),
            hex(&nonce)
        );
        let expires = now_secs.checked_add(ttl_secs).ok_or_else(|| {
            SignError::InvalidInput("the JWT's expiry is past 64 bits".to_owned())
        })?;
        let payload = match uri {
            Some(uri) => format!(
                r#"{{"sub":"{kid}","iss":"cdp","nbf":{now_secs},"exp":{expires},"uri":"{}"}}"#,
                escape_json(uri)
            ),
            None => format!(r#"{{"sub":"{kid}","iss":"cdp","nbf":{now_secs},"exp":{expires}}}"#),
        };
        let encoding = base64::engine::general_purpose::URL_SAFE_NO_PAD;
        let input = format!(
            "{}.{}",
            encoding.encode(header.as_bytes()),
            encoding.encode(payload.as_bytes())
        );
        let signature = match &self.key {
            JwtKey::Ed25519(key) => key.sign(input.as_bytes()).as_ref().to_vec(),
            JwtKey::Es256(key) => key
                .sign(&self.rng, input.as_bytes())
                .map_err(|error| SignError::Crypto(format!("ES256: {error}")))?
                .as_ref()
                .to_vec(),
        };
        Ok(format!("{input}.{}", encoding.encode(&signature)))
    }
}

/// A string as JSON string contents (RFC 8259 section 7).
fn escape_json(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            control if control.is_control() => {
                write!(out, "\\u{:04x}", u32::from(control))
                    .expect("writing to a String does not fail");
            }
            other => out.push(other),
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
        let body = base64::engine::general_purpose::STANDARD.encode(der);
        format!("-----BEGIN {label}-----\n{body}\n-----END {label}-----\n")
    }

    fn wire_of(header: &Header) -> &str {
        header.wire_value()
    }

    fn names() -> HeaderNames<'static> {
        HeaderNames {
            key: "X-PM-Access-Key",
            timestamp: "X-PM-Timestamp",
            signature: "X-PM-Signature",
        }
    }

    #[test]
    fn an_ed25519_signature_verifies_and_its_marker_names_the_key() {
        let seed = base64::engine::general_purpose::STANDARD.encode([0x42u8; 32]);
        let key = PrivateKey::read(KeyText::Ed25519Seed(&seed)).unwrap();
        let spki = key.spki().unwrap();
        let signer = TimestampMethodPathSigner::new("pm-key-id", key, "pmus-v1").unwrap();
        let spki_hex = hex(&Digest::of(&spki).0);
        assert_eq!(
            format!("{signer:?}"),
            format!("TimestampMethodPathSigner(Ed25519 pmus-v1 spki_sha256={spki_hex})")
        );
        let headers = signer
            .sign_custom_headers(
                &names(),
                "PMUS",
                "GET",
                "/v1/ws/markets?foo=bar",
                1_796_620_000_123,
            )
            .unwrap();
        assert_eq!(headers.len(), 3);
        assert_eq!(
            headers[0].tape_value(),
            "<redacted scheme=PMUS-KEY-ID version=pmus-v1 reusable=true wire_len=9>"
        );
        assert_eq!(headers[1].tape_value(), "1796620000123");
        assert_eq!(
            headers[2].tape_value(),
            format!(
                "<redacted scheme=PMUS-ED25519 version=pmus-v1 reusable=false wire_len=88 \
                 spki_sha256={spki_hex}>"
            )
        );
        assert!(matches!(headers[2].value, HeaderValue::Secret(_)));
        let signature = base64::engine::general_purpose::STANDARD
            .decode(wire_of(&headers[2]))
            .unwrap();
        let public = match PrivateKey::read(KeyText::Ed25519Seed(&seed)).unwrap() {
            PrivateKey::Ed25519(key) => key.public_key().as_ref().to_vec(),
            PrivateKey::Rsa(_) | PrivateKey::EcdsaP256(_) => panic!("an Ed25519 seed"),
        };
        UnparsedPublicKey::new(&ED25519, &public)
            .verify(b"1796620000123GET/v1/ws/markets", &signature)
            .unwrap();
    }

    #[test]
    fn an_rsa_pss_signature_from_a_pkcs8_document_verifies() {
        let generated = RsaKeyPair::generate(KeySize::Rsa2048).unwrap();
        let pkcs8: Pkcs8V1Der<'_> = generated.as_der().unwrap();
        let pem = to_pem("PRIVATE KEY", pkcs8.as_ref());
        let key = PrivateKey::read(KeyText::Pem(&pem)).unwrap();
        assert_eq!(key.algorithm(), "RSA");
        let spki = spki_of(generated.public_key()).unwrap();
        assert_eq!(key.spki_sha256().unwrap(), Digest::of(spki.as_ref()).0);
        let signer = TimestampMethodPathSigner::new("kalshi-key", key, "kalshi-v1").unwrap();
        let headers = signer
            .sign_custom_headers(
                &HeaderNames {
                    key: "KALSHI-ACCESS-KEY",
                    timestamp: "KALSHI-ACCESS-TIMESTAMP",
                    signature: "KALSHI-ACCESS-SIGNATURE",
                },
                "KALSHI",
                "get",
                "/trade-api/ws/v2?ignored=1",
                1_796_620_000_456,
            )
            .unwrap();
        let signature = base64::engine::general_purpose::STANDARD
            .decode(wire_of(&headers[2]))
            .unwrap();
        UnparsedPublicKey::new(&RSA_PSS_2048_8192_SHA256, spki.as_ref())
            .verify(b"1796620000456GET/trade-api/ws/v2", &signature)
            .unwrap();
    }

    #[test]
    fn a_jwt_verifies_and_the_tape_holds_its_marker() {
        let generated =
            EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &SystemRandom::new())
                .unwrap();
        let pem = to_pem("PRIVATE KEY", generated.as_ref());
        let key = PrivateKey::read(KeyText::Pem(&pem)).unwrap();
        let public = match &key {
            PrivateKey::EcdsaP256(key) => key.public_key().as_ref().to_vec(),
            PrivateKey::Rsa(_) | PrivateKey::Ed25519(_) => panic!("a P-256 key"),
        };
        let signer = JwtBearerSigner::new("organizations/o/apiKeys/k", key, "cdp-v1").unwrap();
        let header = signer
            .sign_rest_header(
                "GET",
                "api.coinbase.com",
                "/api/v3/brokerage/accounts?x=1",
                1_796_620_000,
                120,
            )
            .unwrap();
        let (scheme, jwt) = wire_of(&header).split_once(' ').unwrap();
        assert_eq!(scheme, "Bearer");
        let (signed, signature) = jwt.rsplit_once('.').unwrap();
        let signature = base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(signature)
            .unwrap();
        UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, &public)
            .verify(signed.as_bytes(), &signature)
            .unwrap();
        assert_eq!(
            header.tape_value(),
            format!(
                "<redacted scheme=Bearer-ES256 version=cdp-v1 reusable=true wire_len={} \
                 spki_sha256={}>",
                wire_of(&header).len(),
                hex(&signer.spki_sha256())
            )
        );

        let seed = base64::engine::general_purpose::STANDARD.encode([0x99u8; 32]);
        let eddsa = JwtBearerSigner::new(
            "organizations/o/apiKeys/e",
            PrivateKey::read(KeyText::Ed25519Seed(&seed)).unwrap(),
            "cdp-ed-v1",
        )
        .unwrap();
        let (wire, tape) = eddsa
            .build_ws_subscribe_with_redaction("user", &["BTC-USD"], 1_796_620_000, 120)
            .unwrap();
        let head = r#"{"type":"subscribe","channel":"user","product_ids":["BTC-USD"],"jwt":""#;
        let (wire_head, wire_rest) = wire.split_once(r#""jwt":""#).unwrap();
        assert_eq!(format!("{wire_head}\"jwt\":\""), head);
        let (token, closing) = wire_rest.split_once('"').unwrap();
        assert_eq!(closing, "}");
        let (tape_head, tape_rest) = tape.split_once(r#""jwt":""#).unwrap();
        assert_eq!(tape_head, wire_head);
        assert_eq!(
            tape_rest,
            format!(
                "<redacted scheme=CDP-WS-JWT-EdDSA version=cdp-ed-v1 reusable=true wire_len={} \
                 spki_sha256={}>\"}}",
                token.len(),
                hex(&eddsa.spki_sha256())
            )
        );
    }

    #[test]
    fn a_key_is_read_only_as_it_states_itself() {
        // A PEM document whose end names another label is refused.
        let generated = Ed25519KeyPair::generate_pkcs8(&SystemRandom::new()).unwrap();
        let body = base64::engine::general_purpose::STANDARD.encode(generated.as_ref());
        let crossed =
            format!("-----BEGIN PRIVATE KEY-----\n{body}\n-----END RSA PRIVATE KEY-----\n");
        assert!(matches!(
            PrivateKey::read(KeyText::Pem(&crossed)),
            Err(SignError::Pem(_))
        ));
        // Text after the end line is refused.
        let trailing = format!("{}x\n", to_pem("PRIVATE KEY", generated.as_ref()));
        assert!(matches!(
            PrivateKey::read(KeyText::Pem(&trailing)),
            Err(SignError::Pem(_))
        ));
        // The same document, whole, is an Ed25519 key by its algorithm identifier.
        let whole = to_pem("PRIVATE KEY", generated.as_ref());
        assert_eq!(
            PrivateKey::read(KeyText::Pem(&whole)).unwrap().algorithm(),
            "Ed25519"
        );
        // A PKCS #8 key of an algorithm no signer holds (X25519, 1.3.101.110) is refused by it.
        let mut x25519 = vec![
            0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x6e,
        ];
        x25519.extend_from_slice(&[0x04, 0x22, 0x04, 0x20]);
        x25519.extend_from_slice(&[7u8; 32]);
        let pem = to_pem("PRIVATE KEY", &x25519);
        match PrivateKey::read(KeyText::Pem(&pem)) {
            Err(SignError::Key(message)) => assert_eq!(
                message,
                "its PKCS #8 algorithm (OID octets 2b656e, with its parameters) is no signer's here"
            ),
            other => panic!("refused by its algorithm, not {other:?}"),
        }
        // A seed with a public key that is not its own is refused.
        let mut mismatched = [0x11u8; 64];
        mismatched[40] = 0x12;
        let text = base64::engine::general_purpose::STANDARD.encode(mismatched);
        assert!(matches!(
            PrivateKey::read(KeyText::Ed25519SeedAndPublicKey(&text)),
            Err(SignError::Key(_))
        ));
        // A key of the wrong algorithm for a scheme is refused by the scheme.
        let seed = base64::engine::general_purpose::STANDARD.encode([1u8; 32]);
        let key = PrivateKey::read(KeyText::Ed25519Seed(&seed)).unwrap();
        assert!(matches!(
            JwtBearerSigner::new("k", key, "v").map(|_| ()),
            Ok(())
        ));
        let rsa = RsaKeyPair::generate(KeySize::Rsa2048).unwrap();
        let rsa_pem = to_pem("PRIVATE KEY", rsa.as_der().unwrap().as_ref());
        assert!(matches!(
            JwtBearerSigner::new("k", PrivateKey::read(KeyText::Pem(&rsa_pem)).unwrap(), "v"),
            Err(SignError::Key(_))
        ));
    }

    #[test]
    fn an_api_key_reaches_the_tape_as_its_marker() {
        let signer = ApiKeyHeaderSigner::new(
            "X-API-Key",
            "FRED-API-KEY",
            "fred-v1",
            "",
            "super-secret-fred-token",
            Some("SemArb-Research/1.0".to_owned()),
        )
        .unwrap();
        assert_eq!(
            format!("{signer:?}"),
            "ApiKeyHeaderSigner(X-API-Key FRED-API-KEY fred-v1)"
        );
        let headers = signer.headers();
        assert_eq!(headers.len(), 2);
        assert_eq!(wire_of(&headers[0]), "super-secret-fred-token");
        assert_eq!(
            headers[0].tape_value(),
            "<redacted scheme=FRED-API-KEY version=fred-v1 reusable=true wire_len=23>"
        );
        assert_eq!(headers[1].name, "User-Agent");
        assert_eq!(headers[1].tape_value(), "SemArb-Research/1.0");
    }
}
