//! The keys a run holds: each held for the origin that issued it, and found by the SHA-256 of its
//! SubjectPublicKeyInfo, the digest every marker it makes names.
//!
//! A key signs for an origin because the origin issued it, which neither the key nor the catalog
//! states, so a run is given each key with its origin and the identifier the origin issued it
//! under. How an origin authenticates a request is the origin's own statement, stated here once
//! ([`SCHEMES`]), so the keys a run is given name nothing else. An act names the credential it
//! goes under by that digest in lowercase hex, which is how framing reads it back from the
//! unit's markers, and the ring gives the key held for that origin under that credential, or
//! none.

use std::time::{SystemTime, UNIX_EPOCH};

use crate::auth::{hex, Header};
use crate::sign::{
    HeaderNames, JwtBearerSigner, KeyText, PrivateKey, SignError, TimestampMethodPathSigner,
};

/// How an origin authenticates a request, as its documents state it.
#[derive(Debug, Clone, Copy)]
pub enum Scheme {
    /// A signature of `"{timestamp_ms}{METHOD}{path}"`, the path without its query, made with
    /// the key's own algorithm, in three headers: the identifier the origin issued the key under,
    /// the timestamp, and the signature. `prefix` names the scheme in each marker.
    MethodPath {
        names: HeaderNames<'static>,
        prefix: &'static str,
    },
    /// A JWT bound to the request's method, host and path, in `Authorization: Bearer`, good for
    /// `ttl_secs` seconds from when it is made.
    Jwt { ttl_secs: u64 },
}

/// One origin's way of authenticating its requests.
#[derive(Debug, Clone, Copy)]
pub struct Authenticates {
    /// The origin, by its name in the catalog.
    pub origin: &'static str,
    /// The scheme its documents state.
    pub scheme: Scheme,
    /// The version the markers of its credentials carry.
    pub version: &'static str,
}

/// Each origin's scheme, as its documents in `rows/evidence/sources` state it.
///
/// - `kalshi`: `KALSHI-ACCESS-KEY`, `KALSHI-ACCESS-TIMESTAMP` and `KALSHI-ACCESS-SIGNATURE`, the
///   last a "Base64 signature of the pre-sign text (timestamp + method + path) made with the API
///   key's algorithm - RSA-PSS with SHA-256 for RSA keys, Ed25519 for Ed25519 keys" (the security
///   schemes of each of its endpoint documents).
/// - `polymarket-us`: `X-PM-Access-Key`, `X-PM-Timestamp` and `X-PM-Signature`, the last a
///   "Base64-encoded Ed25519 signature of `timestamp + method + path`" (the security schemes of
///   its OpenAPI documents).
/// - `coinbase`: a JWT for each request, "since the JWTs will expire after 2 minutes" (its
///   WebSocket overview).
pub const SCHEMES: [Authenticates; 3] = [
    Authenticates {
        origin: "kalshi",
        scheme: Scheme::MethodPath {
            names: HeaderNames {
                key: "KALSHI-ACCESS-KEY",
                timestamp: "KALSHI-ACCESS-TIMESTAMP",
                signature: "KALSHI-ACCESS-SIGNATURE",
            },
            prefix: "KALSHI",
        },
        version: "kalshi-v1",
    },
    Authenticates {
        origin: "polymarket-us",
        scheme: Scheme::MethodPath {
            names: HeaderNames {
                key: "X-PM-Access-Key",
                timestamp: "X-PM-Timestamp",
                signature: "X-PM-Signature",
            },
            prefix: "PMUS",
        },
        version: "pmus-v1",
    },
    Authenticates {
        origin: "coinbase",
        scheme: Scheme::Jwt { ttl_secs: 120 },
        version: "cdp-v1",
    },
];

/// A signer, by its origin's scheme.
enum Signer {
    MethodPath {
        signer: TimestampMethodPathSigner,
        names: HeaderNames<'static>,
        prefix: &'static str,
    },
    Jwt {
        signer: JwtBearerSigner,
        ttl_secs: u64,
    },
}

impl Signer {
    fn spki_sha256(&self) -> [u8; 32] {
        match self {
            Signer::MethodPath { signer, .. } => signer.spki_sha256(),
            Signer::Jwt { signer, .. } => signer.spki_sha256(),
        }
    }
}

/// A key held for one origin.
pub struct Held {
    origin: String,
    fingerprint: String,
    signer: Signer,
}

impl Held {
    /// The origin the key is held for.
    pub fn origin(&self) -> &str {
        &self.origin
    }

    /// The SHA-256 of the key's SubjectPublicKeyInfo, in lowercase hex.
    pub fn fingerprint(&self) -> &str {
        &self.fingerprint
    }

    /// The header fields that authenticate a request to the origin under this key, made at
    /// `now`: of its method, the host it goes to, and its target, whose path the signature
    /// covers.
    pub fn headers(
        &self,
        method: &str,
        host: &str,
        target: &str,
        now: SystemTime,
    ) -> Result<Vec<Header>, SignError> {
        let since = now
            .duration_since(UNIX_EPOCH)
            .map_err(|_| SignError::InvalidInput("a time before 1970".to_owned()))?;
        match &self.signer {
            Signer::MethodPath {
                signer,
                names,
                prefix,
            } => {
                let timestamp_ms = u64::try_from(since.as_millis()).map_err(|_| {
                    SignError::InvalidInput("a time past 64 bits of milliseconds".to_owned())
                })?;
                signer.sign_custom_headers(names, prefix, method, target, timestamp_ms)
            }
            Signer::Jwt { signer, ttl_secs } => Ok(vec![signer.sign_rest_header(
                method,
                host,
                target,
                since.as_secs(),
                *ttl_secs,
            )?]),
        }
    }
}

/// The keys a run holds.
#[derive(Default)]
pub struct Ring {
    held: Vec<Held>,
}

impl Ring {
    /// A ring that holds no key.
    pub fn new() -> Ring {
        Ring::default()
    }

    /// Hold a key for the origin that issued it, under the identifier it was issued under.
    /// Refused where no scheme is stated here for the origin, where the origin's scheme does not
    /// sign with the key's algorithm, and where the ring holds the key for the origin already.
    pub fn hold(
        &mut self,
        origin: &str,
        key: KeyText<'_>,
        issued_as: &str,
    ) -> Result<(), SignError> {
        let Some(authenticates) = SCHEMES.iter().find(|stated| stated.origin == origin) else {
            return Err(SignError::InvalidInput(format!(
                "no scheme is stated for the origin {origin:?}"
            )));
        };
        let key = PrivateKey::read(key)?;
        let signer = match authenticates.scheme {
            Scheme::MethodPath { names, prefix } => Signer::MethodPath {
                signer: TimestampMethodPathSigner::new(issued_as, key, authenticates.version)?,
                names,
                prefix,
            },
            Scheme::Jwt { ttl_secs } => Signer::Jwt {
                signer: JwtBearerSigner::new(issued_as, key, authenticates.version)?,
                ttl_secs,
            },
        };
        let fingerprint = hex(&signer.spki_sha256());
        if self.signer(origin, &fingerprint).is_some() {
            return Err(SignError::InvalidInput(format!(
                "the key {fingerprint} is held for {origin} already"
            )));
        }
        self.held.push(Held {
            origin: origin.to_owned(),
            fingerprint,
            signer,
        });
        Ok(())
    }

    /// Every key the ring holds, each for its origin.
    pub fn holdings(&self) -> impl Iterator<Item = &Held> {
        self.held.iter()
    }

    /// The key held for an origin under a credential: the SHA-256 of the key's
    /// SubjectPublicKeyInfo in lowercase hex.
    pub fn signer(&self, origin: &str, credential: &str) -> Option<&Held> {
        self.held
            .iter()
            .find(|held| held.origin == origin && held.fingerprint == credential)
    }
}

#[cfg(test)]
mod tests {
    use aws_lc_rs::encoding::{AsDer as _, Pkcs8V1Der};
    use aws_lc_rs::rand::SystemRandom;
    use aws_lc_rs::rsa::KeySize;
    use aws_lc_rs::signature::{EcdsaKeyPair, RsaKeyPair, ECDSA_P256_SHA256_FIXED_SIGNING};
    use base64::Engine as _;

    use super::*;

    fn seed(byte: u8) -> String {
        base64::engine::general_purpose::STANDARD.encode([byte; 32])
    }

    fn pem(der: &[u8]) -> String {
        let body = base64::engine::general_purpose::STANDARD.encode(der);
        format!("-----BEGIN PRIVATE KEY-----\n{body}\n-----END PRIVATE KEY-----\n")
    }

    /// The key each marker among a request's header fields names.
    fn keys_named(headers: &[Header]) -> Vec<String> {
        headers
            .iter()
            .filter_map(|header| codec::marker::Marker::read(header.tape_value().as_bytes()))
            .filter_map(|marker| marker.key())
            .collect()
    }

    #[test]
    fn a_key_is_found_by_its_origin_and_the_digest_its_markers_name() {
        let mut ring = Ring::new();
        let pmus_seed = seed(0x42);
        ring.hold(
            "polymarket-us",
            KeyText::Ed25519Seed(&pmus_seed),
            "pm-key-id",
        )
        .unwrap();
        let held: Vec<(&str, &str)> = ring
            .holdings()
            .map(|held| (held.origin(), held.fingerprint()))
            .collect();
        let [(origin, fingerprint)] = held.as_slice() else {
            panic!("one key held, not {held:?}");
        };
        assert_eq!(*origin, "polymarket-us");
        let fingerprint = (*fingerprint).to_owned();
        let signer = ring.signer("polymarket-us", &fingerprint).unwrap();
        let headers = signer
            .headers(
                "GET",
                "api.polymarket.us",
                "/v1/account/balances",
                SystemTime::now(),
            )
            .unwrap();
        // What framing reads back as the unit's credential is what the act names it by.
        assert_eq!(keys_named(&headers), vec![fingerprint.clone()]);
        // Found by both: another origin's, or the digest written otherwise, finds nothing.
        assert!(ring.signer("kalshi", &fingerprint).is_none());
        assert!(ring
            .signer("polymarket-us", &fingerprint.to_uppercase())
            .is_none());

        let generated =
            EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &SystemRandom::new())
                .unwrap();
        let coinbase_pem = pem(generated.as_ref());
        ring.hold(
            "coinbase",
            KeyText::Pem(&coinbase_pem),
            "organizations/o/apiKeys/k",
        )
        .unwrap();
        let coinbase = ring
            .holdings()
            .find(|held| held.origin() == "coinbase")
            .unwrap();
        let headers = coinbase
            .headers(
                "GET",
                "api.coinbase.com",
                "/api/v3/brokerage/accounts",
                SystemTime::now(),
            )
            .unwrap();
        assert_eq!(
            keys_named(&headers),
            vec![coinbase.fingerprint().to_owned()]
        );
    }

    #[test]
    fn a_key_is_held_once_for_each_origin_that_issued_it() {
        let mut ring = Ring::new();
        let key = seed(0x07);
        ring.hold("polymarket-us", KeyText::Ed25519Seed(&key), "a")
            .unwrap();
        assert!(matches!(
            ring.hold("polymarket-us", KeyText::Ed25519Seed(&key), "b"),
            Err(SignError::InvalidInput(_))
        ));
        // The same key issued by another origin is held for it too: a second holding.
        ring.hold("kalshi", KeyText::Ed25519Seed(&key), "c")
            .unwrap();
        let held: Vec<&str> = ring.holdings().map(Held::origin).collect();
        assert_eq!(held, ["polymarket-us", "kalshi"]);
    }

    #[test]
    fn a_key_is_held_only_where_its_origin_states_a_scheme_that_signs_with_it() {
        let mut ring = Ring::new();
        let key = seed(0x09);
        assert!(matches!(
            ring.hold("polymarket-exchange", KeyText::Ed25519Seed(&key), "a"),
            Err(SignError::InvalidInput(_))
        ));
        let rsa = RsaKeyPair::generate(KeySize::Rsa2048).unwrap();
        let pkcs8: Pkcs8V1Der<'_> = rsa.as_der().unwrap();
        let rsa_pem = pem(pkcs8.as_ref());
        assert!(matches!(
            ring.hold(
                "coinbase",
                KeyText::Pem(&rsa_pem),
                "organizations/o/apiKeys/r"
            ),
            Err(SignError::Key(_))
        ));
        assert_eq!(ring.holdings().count(), 0);
    }
}
