"""Zero-leak multi-venue credential loader & cryptographic request signers (Wave 4A).

Supports:
1. **Polymarket US (`PMUS`)**: Ed25519 request signing for REST (`api.polymarket.us`) and
   WebSocket (`wss://api.polymarket.us/v1/ws/markets`) using `X-PM-Access-Key`,
   `X-PM-Timestamp`, and `X-PM-Signature`.
2. **Kalshi (`KALSHI`)**: RSA-PSS SHA-256 request signing for REST (`api.elections.kalshi.com`),
   WebSocket (`wss://api.elections.kalshi.com/trade-api/ws/v2`), CF Benchmarks 5Hz WS/REST,
   and Kalshi Perpetual Futures (`/margin`) using `KALSHI-ACCESS-KEY`,
   `KALSHI-ACCESS-TIMESTAMP`, and `KALSHI-ACCESS-SIGNATURE`.
3. **Coinbase Advanced / CFM (`COINBASE`)**: Coinbase Developer Platform (CDP) short-lived
   JWT (`EdDSA` for raw 64-byte base64 or PEM Ed25519 keys, `ES256` for EC PEM keys) loaded
   from `cdp_api_key.json`.
4. **Hard Paper-Only Safety Interlock**: `ExecutionMode.PAPER_ONLY` is enforced by default;
   `PM_INTL_SIGNAL` is unconditionally non-executable.

SECURITY: Secret keys are NEVER included in `__repr__`, `summary()`, logs, or exceptions.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass
import enum
import json
import os
from pathlib import Path
import secrets
import time
from typing import Mapping

from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, ed25519, padding, rsa
import jwt


class ExecutionMode(str, enum.Enum):
    """Hard safety interlock gating order execution."""

    READ_ONLY = "read_only"
    PAPER_ONLY = "paper_only"
    LIVE_ARMED = "live_armed"  # Requires explicit dual opt-in; NEVER default!


def _parse_dotenv(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    if not path.exists() or not path.is_file():
        return out
    for raw in path.read_text(errors="ignore").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        if line.startswith("export "):
            line = line[7:].strip()
        key, val = line.split("=", 1)
        k = key.strip()
        v = val.strip()
        if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
            v = v[1:-1]
        if k:
            out[k] = v
    return out


def _load_ed25519_key(secret: str) -> ed25519.Ed25519PrivateKey:
    """Load an Ed25519 private key from either PEM or base64 raw 32/64-byte format."""
    cleaned = secret.strip()
    if "BEGIN " in cleaned:
        loaded = serialization.load_pem_private_key(cleaned.encode("utf-8"), password=None)
        if not isinstance(loaded, ed25519.Ed25519PrivateKey):
            raise ValueError(f"expected Ed25519 private key, got {type(loaded).__name__}")
        return loaded
    raw = base64.b64decode(cleaned)
    if len(raw) < 32:
        raise ValueError("Ed25519 base64 secret must decode to at least 32 bytes")
    # Standard 64-byte NaCl/Ed25519 secret stores the 32-byte private seed in [:32].
    return ed25519.Ed25519PrivateKey.from_private_bytes(raw[:32])


def _load_cdp_signing_key(private_key_str: str) -> tuple[ed25519.Ed25519PrivateKey | ec.EllipticCurvePrivateKey, str]:
    """Load Coinbase CDP private key (PEM Ed25519, PEM ES256, or raw base64 64-byte Ed25519)."""
    cleaned = private_key_str.strip().replace("\\n", "\n")
    if "BEGIN " in cleaned:
        loaded = serialization.load_pem_private_key(cleaned.encode("utf-8"), password=None)
        if isinstance(loaded, ed25519.Ed25519PrivateKey):
            return loaded, "EdDSA"
        if isinstance(loaded, ec.EllipticCurvePrivateKey):
            return loaded, "ES256"
        raise ValueError(f"unsupported Coinbase CDP PEM key type: {type(loaded).__name__}")
    raw = base64.b64decode(cleaned)
    if len(raw) >= 32:
        return ed25519.Ed25519PrivateKey.from_private_bytes(raw[:32]), "EdDSA"
    raise ValueError("unsupported Coinbase CDP private key encoding")


class PolymarketUSSigner:
    """Ed25519 signer for Polymarket US REST (`api.polymarket.us`) and WebSocket (`/v1/ws/*`)."""

    def __init__(self, key_id: str, secret_key: str) -> None:
        if not key_id.strip() or not secret_key.strip():
            raise ValueError("PMUS key_id and secret_key must be non-empty")
        self.key_id = key_id.strip()
        self._private_key = _load_ed25519_key(secret_key)

    def __repr__(self) -> str:
        prefix = self.key_id[:8] + "..." if len(self.key_id) > 8 else "<set>"
        return f"PolymarketUSSigner(key_id={prefix!r}, secret=<REDACTED>)"

    def sign_headers(self, method: str, path: str, *, timestamp_ms: int | None = None) -> dict[str, str]:
        """Build signed `X-PM-*` headers for `timestamp_ms + METHOD + path` (no query string)."""
        ts = str(int(time.time() * 1000) if timestamp_ms is None else int(timestamp_ms))
        clean_path = path.split("?", 1)[0]
        msg = f"{ts}{method.upper()}{clean_path}".encode("utf-8")
        sig_b64 = base64.b64encode(self._private_key.sign(msg)).decode("ascii")
        return {
            "X-PM-Access-Key": self.key_id,
            "X-PM-Timestamp": ts,
            "X-PM-Signature": sig_b64,
        }


class KalshiSigner:
    """RSA-PSS SHA-256 / Ed25519 signer for Kalshi REST, WebSocket, CF Benchmarks, and Perps APIs."""

    def __init__(self, key_id: str, private_key_pem: str) -> None:
        if not key_id.strip() or not private_key_pem.strip():
            raise ValueError("Kalshi key_id and private_key_pem must be non-empty")
        self.key_id = key_id.strip()
        cleaned = private_key_pem.strip().replace("\\n", "\n")
        if "BEGIN " in cleaned:
            loaded = serialization.load_pem_private_key(cleaned.encode("utf-8"), password=None)
        else:
            raw = base64.b64decode(cleaned)
            try:
                loaded = serialization.load_der_private_key(raw, password=None)
            except Exception:
                if len(raw) >= 32:
                    loaded = ed25519.Ed25519PrivateKey.from_private_bytes(raw[:32])
                else:
                    raise
        if not isinstance(loaded, (rsa.RSAPrivateKey, ed25519.Ed25519PrivateKey)):
            raise ValueError(f"expected RSA or Ed25519 private key for Kalshi, got {type(loaded).__name__}")
        self._private_key: rsa.RSAPrivateKey | ed25519.Ed25519PrivateKey = loaded
        self.key_type = "ed25519" if isinstance(loaded, ed25519.Ed25519PrivateKey) else "rsa_pss"

    @classmethod
    def from_key_path(cls, key_id: str, pem_path: str | Path) -> "KalshiSigner":
        p = Path(pem_path).expanduser()
        if not p.exists():
            raise FileNotFoundError(f"Kalshi private key file not found: {p}")
        return cls(key_id=key_id, private_key_pem=p.read_text(encoding="utf-8"))

    def __repr__(self) -> str:
        prefix = self.key_id[:8] + "..." if len(self.key_id) > 8 else "<set>"
        return f"KalshiSigner(key_id={prefix!r}, key_type={self.key_type!r}, private_key=<REDACTED>)"

    def sign_headers(self, method: str, path: str, *, timestamp_ms: int | None = None) -> dict[str, str]:
        """Build signed `KALSHI-ACCESS-*` headers for `timestamp_ms + METHOD + path` (no query string)."""
        ts = str(int(time.time() * 1000) if timestamp_ms is None else int(timestamp_ms))
        clean_path = path.split("?", 1)[0]
        msg = f"{ts}{method.upper()}{clean_path}".encode("utf-8")
        if isinstance(self._private_key, ed25519.Ed25519PrivateKey):
            sig = self._private_key.sign(msg)
        else:
            sig = self._private_key.sign(
                msg,
                padding.PSS(
                    mgf=padding.MGF1(hashes.SHA256()),
                    salt_length=padding.PSS.DIGEST_LENGTH,
                ),
                hashes.SHA256(),
            )
        return {
            "KALSHI-ACCESS-KEY": self.key_id,
            "KALSHI-ACCESS-TIMESTAMP": ts,
            "KALSHI-ACCESS-SIGNATURE": base64.b64encode(sig).decode("ascii"),
        }


class CoinbaseCDPSigner:
    """Coinbase Developer Platform (CDP) JWT signer (`EdDSA` or `ES256`) for Advanced Trade & CFM."""

    def __init__(self, key_name: str, private_key_str: str) -> None:
        if not key_name.strip() or not private_key_str.strip():
            raise ValueError("Coinbase CDP key_name and private_key must be non-empty")
        self.key_name = key_name.strip()
        self._key, self.algorithm = _load_cdp_signing_key(private_key_str)

    @classmethod
    def from_json_file(cls, json_path: str | Path) -> "CoinbaseCDPSigner":
        p = Path(json_path).expanduser()
        if not p.exists():
            raise FileNotFoundError(f"Coinbase CDP key JSON not found: {p}")
        data = json.loads(p.read_text(encoding="utf-8"))
        name = str(data.get("name") or data.get("id") or "").strip()
        priv = str(data.get("privateKey") or "").strip()
        return cls(key_name=name, private_key_str=priv)

    def __repr__(self) -> str:
        tail = self.key_name.split("/")[-1][:8] + "..." if self.key_name else "<set>"
        return f"CoinbaseCDPSigner(key={tail!r}, alg={self.algorithm!r}, private_key=<REDACTED>)"

    def build_rest_jwt(
        self,
        method: str,
        host: str,
        path: str,
        *,
        ttl_seconds: int = 120,
        now_seconds: int | None = None,
    ) -> str:
        """Build a short-lived signed JWT for a Coinbase REST request."""
        now = int(time.time()) if now_seconds is None else int(now_seconds)
        clean_path = path.split("?", 1)[0]
        payload = {
            "sub": self.key_name,
            "iss": "cdp",
            "nbf": now,
            "exp": now + ttl_seconds,
            "uri": f"{method.upper()} {host}{clean_path}",
        }
        headers = {
            "kid": self.key_name,
            "nonce": secrets.token_hex(16),
        }
        token = jwt.encode(payload, self._key, algorithm=self.algorithm, headers=headers)
        return token if isinstance(token, str) else token.decode("ascii")

    def build_ws_jwt(self, *, ttl_seconds: int = 120, now_seconds: int | None = None) -> str:
        """Build a short-lived signed JWT for Coinbase Advanced Trade WebSocket channels."""
        now = int(time.time()) if now_seconds is None else int(now_seconds)
        payload = {
            "sub": self.key_name,
            "iss": "cdp",
            "nbf": now,
            "exp": now + ttl_seconds,
        }
        headers = {
            "kid": self.key_name,
            "nonce": secrets.token_hex(16),
        }
        token = jwt.encode(payload, self._key, algorithm=self.algorithm, headers=headers)
        return token if isinstance(token, str) else token.decode("ascii")

    def auth_headers(self, method: str, host: str, path: str) -> dict[str, str]:
        return {"Authorization": f"Bearer {self.build_rest_jwt(method, host, path)}"}


@dataclass(frozen=True, slots=True)
class CredentialBundle:
    """Zero-leak container holding loaded read-only/authenticated signers across venues."""

    pmus: PolymarketUSSigner | None = None
    kalshi: KalshiSigner | None = None
    coinbase: CoinbaseCDPSigner | None = None
    databento_configured: bool = False
    thetadata_configured: bool = False
    fred_configured: bool = False
    execution_mode: ExecutionMode = ExecutionMode.PAPER_ONLY

    def __repr__(self) -> str:
        return (
            f"CredentialBundle(pmus={self.pmus is not None}, kalshi={self.kalshi is not None}, "
            f"coinbase={self.coinbase is not None}, databento={self.databento_configured}, "
            f"thetadata={self.thetadata_configured}, fred={self.fred_configured}, "
            f"mode={self.execution_mode.value!r})"
        )

    def summary(self) -> dict[str, object]:
        return {
            "pmus_authenticated": self.pmus is not None,
            "kalshi_authenticated": self.kalshi is not None,
            "coinbase_cdp_authenticated": self.coinbase is not None,
            "coinbase_cdp_alg": self.coinbase.algorithm if self.coinbase else None,
            "databento_configured": self.databento_configured,
            "thetadata_configured": self.thetadata_configured,
            "fred_configured": self.fred_configured,
            "execution_mode": self.execution_mode.value,
        }


def load_credentials(
    *,
    env_files: tuple[Path, ...] = (
        Path("/Users/owenwassmer/dev/semarb/.env"),
        Path("/Users/owenwassmer/dev/scenario-ledger/.env"),
    ),
    coinbase_cdp_path: Path | None = Path("/Users/owenwassmer/Downloads/cdp_api_key.json"),
    environ: Mapping[str, str] | None = None,
    execution_mode: ExecutionMode = ExecutionMode.PAPER_ONLY,
) -> CredentialBundle:
    """Safely load venue signers from OS env, `.env` files, and Coinbase CDP JSON.

    Never echoes secrets. Missing credentials degrade gracefully to `None` (public keyless read-only).
    """
    merged: dict[str, str] = {}
    # Reverse priority so earlier env_files override later ones, and OS environ overrides all.
    for path in reversed(env_files):
        try:
            merged.update(_parse_dotenv(path))
        except PermissionError:
            pass
    merged.update(os.environ if environ is None else environ)

    pmus_signer: PolymarketUSSigner | None = None
    if merged.get("PMUS_API_KEY_ID") and merged.get("PMUS_SECRET_KEY"):
        pmus_signer = PolymarketUSSigner(merged["PMUS_API_KEY_ID"], merged["PMUS_SECRET_KEY"])

    kalshi_signer: KalshiSigner | None = None
    k_id = merged.get("KALSHI_API_KEY_ID", "").strip()
    k_raw = (merged.get("KALSHI_PRIVATE_KEY") or merged.get("KALSHI_PRIVATE_KEY_PEM") or "").strip()
    k_path = merged.get("KALSHI_PRIVATE_KEY_PATH", "").strip()
    if k_id and k_raw:
        kalshi_signer = KalshiSigner(k_id, k_raw)
    elif k_id and k_path:
        try:
            kalshi_signer = KalshiSigner.from_key_path(k_id, k_path)
        except (FileNotFoundError, PermissionError):
            kalshi_signer = None

    cb_signer: CoinbaseCDPSigner | None = None
    cb_env_path = merged.get("COINBASE_CDP_KEY_PATH", "").strip()
    cb_candidate = Path(cb_env_path).expanduser() if cb_env_path else coinbase_cdp_path
    if cb_candidate is not None:
        try:
            if cb_candidate.exists():
                cb_signer = CoinbaseCDPSigner.from_json_file(cb_candidate)
        except PermissionError:
            cb_signer = None

    return CredentialBundle(
        pmus=pmus_signer,
        kalshi=kalshi_signer,
        coinbase=cb_signer,
        databento_configured=bool(merged.get("DATABENTO_API_KEY", "").strip()),
        thetadata_configured=bool(merged.get("THETADATA_API_KEY", "").strip()),
        fred_configured=bool(merged.get("FRED_API_KEY", "").strip()),
        execution_mode=execution_mode,
    )
