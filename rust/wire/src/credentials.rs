//! Per-origin credentials keyed directly by `(origin, account_id)`.
//!
//! Private keys live solely in memory inside `Credentials` and are never written to the tape.

use std::collections::BTreeMap;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::sign::{
    Header, HeaderNames, JwtBearerSigner, PrivateKey, SignError, TimestampMethodPathSigner,
};

const KALSHI_HEADERS: HeaderNames<'static> = HeaderNames {
    key: "KALSHI-ACCESS-KEY",
    timestamp: "KALSHI-ACCESS-TIMESTAMP",
    signature: "KALSHI-ACCESS-SIGNATURE",
};

const PMUS_HEADERS: HeaderNames<'static> = HeaderNames {
    key: "X-PM-Access-Key",
    timestamp: "X-PM-Timestamp",
    signature: "X-PM-Signature",
};

/// One origin's authentication mechanism.
pub enum OriginSigner {
    Kalshi(TimestampMethodPathSigner),
    PolymarketUs(TimestampMethodPathSigner),
    Coinbase(JwtBearerSigner),
}

impl OriginSigner {
    pub fn account_id(&self) -> &str {
        match self {
            OriginSigner::Kalshi(s) => s.key_id(),
            OriginSigner::PolymarketUs(s) => s.key_id(),
            OriginSigner::Coinbase(s) => s.key_name(),
        }
    }

    pub fn sign_request(&self, method: &str, host: &str, path: &str) -> Result<Vec<Header>, SignError> {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after Unix epoch");
        let now_ms = u64::try_from(now.as_millis()).expect("ms fit u64");
        let now_secs = now.as_secs();
        match self {
            OriginSigner::Kalshi(s) => s.sign_headers(&KALSHI_HEADERS, method, path, now_ms),
            OriginSigner::PolymarketUs(s) => {
                let mut h = s.sign_headers(&PMUS_HEADERS, method, path, now_ms)?;
                // Polymarket US rate-limits default library user agents.
                h.push(Header::plain("User-Agent", "SemArb/1.0"));
                Ok(h)
            }
            OriginSigner::Coinbase(s) => Ok(vec![s.sign_rest_header(method, host, path, now_secs, 120)?]),
        }
    }

    pub fn sign_coinbase_ws_jwt(&self) -> Result<Option<String>, SignError> {
        let now_secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after Unix epoch")
            .as_secs();
        match self {
            OriginSigner::Coinbase(s) => s.sign_ws_jwt(now_secs, 120).map(Some),
            OriginSigner::Kalshi(_) | OriginSigner::PolymarketUs(_) => Ok(None),
        }
    }
}

/// All credentials held by a custodian run, indexed directly by origin name.
#[derive(Default)]
pub struct Credentials {
    by_origin: BTreeMap<String, OriginSigner>,
}

impl Credentials {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_origin(
        &mut self,
        origin: &str,
        key_id: &str,
        key_raw: &str,
    ) -> Result<(), SignError> {
        let key = PrivateKey::parse_auto(key_raw)?;
        // classified(wire_fact): per-origin cryptographic wire-signing protocol dispatch (RSA-PSS/Ed25519/ES256 JWT)
        let signer = match origin {
            "kalshi" | "kalshi-margin" => {
                OriginSigner::Kalshi(TimestampMethodPathSigner::new(key_id, key)?)
            }
            "polymarket-us" => {
                OriginSigner::PolymarketUs(TimestampMethodPathSigner::new(key_id, key)?)
            }
            "coinbase" => OriginSigner::Coinbase(JwtBearerSigner::new(key_id, key)?),
            other => {
                return Err(SignError::InvalidInput(format!(
                    "unsupported authenticated origin {other:?}"
                )))
            }
        };
        self.by_origin.insert(origin.to_owned(), signer);
        Ok(())
    }

    pub fn get(&self, origin: &str) -> Option<&OriginSigner> {
        self.by_origin.get(origin)
    }

    pub fn account_id(&self, origin: &str) -> &str {
        match self.by_origin.get(origin) {
            Some(signer) => signer.account_id(),
            None => "",
        }
    }
}
