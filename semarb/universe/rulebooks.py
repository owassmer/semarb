"""Read-only official rulebook & external primary-source signal ingestors (Stage 1).

Bridges structured rulebook-like signals OUTSIDE prediction markets directly into
SemArb's canonical provenance graph (`obs_deps`, `rule_deps`):
1. **PMUS Official CFTC Product-Terms PDFs** (`contractTermsUrl`, 94 product classes):
   extracts legal sections (`Product Name`, `Category`, `Size`, `Margin`, `Underlying`,
   `Source Agency`, `Settlement`, `Contingencies`) via `pdftotext` + content SHA-256.
2. **SEC EDGAR Live Structured Filings** (`data.sec.gov/submissions/` + `efts.sec.gov`):
   real-time `8-K`, `S-1`, `S-4`, `10-K`, `DEF 14A`, `SC 13D/G` corporate ground truth.
3. **FRED Live Macro & Treasury Series** (`DGS3MO`, `DGS2`, `DGS10`, `DFF`, `CPIAUCSL`,
   `UNRATE`, `GDP`, `PCEPI`) via exact rational observations.
4. **NOAA / NWS Live Station Observations** (`api.weather.gov/stations/{id}/observations/latest`)
   for climate & weather contracts.
5. **US OPRA Cross-Asset Model-Free Surface** (`Massive` API across macro indices AND
   single-stock corporate catalysts: `SPY`, `QQQ`, `IWM`, `TLT`, `GLD`, `USO`, `TSLA`,
   `NVDA`, `META`, `GOOGL`, `MSFT`, `JPM`, `COIN`, `IBIT`): computes BOTH Wave 3B
   nonparametric ES upper bounds AND exact model-free Breeden-Litzenberger digital
   probability intervals `[p_lo(K), p_hi(K)]` (zero Black-Scholes!).

STRICTLY READ-ONLY: zero order-submission logic or imports.
"""

from __future__ import annotations

from datetime import date, datetime, timezone
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import time
from typing import Any, Mapping, Sequence

import httpx

from semarb.cross_asset import OptionQuote, model_free_option_es_bound
from semarb.live.feeds import USER_AGENT, _frac, _now_ms
from semarb.live.options_feed import FRED_BASE, MASSIVE_BASE, _load_data_keys
from semarb.universe.models import (
    ExternalSignalRecord,
    OPRACrossAssetSnapshot,
    OPRADigitalBound,
    RulebookDocument,
    sha256_canonical,
)

SEC_USER_AGENT = "SemArbResearch/0.4 (research@semarb.local)"
NOAA_USER_AGENT = "(semarb-research, research@semarb.local)"

DEFAULT_OPRA_UNDERLYINGS: tuple[str, ...] = (
    # Macro & broad US indices / commodities / rates
    "SPY",
    "QQQ",
    "TLT",
    "GLD",
    "USO",
    # Single-stock corporate catalysts & crypto ETFs
    "TSLA",
    "NVDA",
    "META",
    "GOOGL",
    "MSFT",
    "JPM",
    "COIN",
    "IBIT",
)

DEFAULT_FRED_SERIES: tuple[str, ...] = (
    "DGS3MO",
    "DGS2",
    "DGS10",
    "DFF",
    "CPIAUCSL",
    "UNRATE",
)

DEFAULT_NOAA_STATIONS: tuple[str, ...] = (
    "KNYC",  # New York Central Park
    "KMDW",  # Chicago Midway
    "KMIA",  # Miami Intl
    "KLAX",  # Los Angeles
    "KAUS",  # Austin
    "KDCA",  # Washington Reagan
)

# Canonical public-company CIK registry for SEC EDGAR submissions polling
DEFAULT_SEC_CIKS: Mapping[str, str] = {
    "TSLA": "0001318605",
    "NVDA": "0001045810",
    "MSFT": "0000789019",
    "GOOGL": "0001652044",
    "META": "0001326801",
    "JPM": "0000019617",
    "GS": "0000886982",
    "COIN": "0001679788",
    "AAPL": "0000320193",
    "AMZN": "0001018724",
}


# --------------------------------------------------------------------------- #
# 1. PMUS Official Legal Product-Terms PDF Registry (`contractTermsUrl`)
# --------------------------------------------------------------------------- #


PMUS_TERMS_PARSER_VERSION = "v5_scoped_settlement"

_PDF_SECTION_HEADERS = (
    "Underlying",
    "Parameters",
    "Source Agencies",
    "Source Agency",
    "Settlement Criteria",
    "Settlement",
    "Outcome",
    "Contingencies",
    "Expiration",
    "Last Trading Day",
    "Resolution",
    "Dispute",
)


def parse_pmus_product_terms_text(raw_text: str) -> tuple[str, dict[str, str], tuple[str, ...]]:
    """Extract structured legal fields & named source agencies from a PMUS Product-Terms PDF text."""
    lines = [ln.strip() for ln in raw_text.splitlines() if ln.strip()]
    title = ""
    sections: dict[str, str] = {}
    key_val_prefixes = (
        "Product Name:",
        "Category:",
        "Type:",
        "Size:",
        "Minimum Tick:",
        "Position Accountability Level:",
        "Position Limits:",
        "Margin:",
        "Issuance:",
    )
    for ln in lines[:12]:
        if ln.isupper() and len(ln) > 8 and "ATTACHMENT" not in ln:
            title = ln
            break
    if not title and lines:
        title = lines[0][:120]

    for ln in lines[:40]:
        for pref in key_val_prefixes:
            if ln.startswith(pref):
                key = pref[:-1].lower().replace(" ", "_")
                sections[key] = ln[len(pref) :].strip()

    # Slice canonical legal body headings into structured sections (optional trailing ':')
    body = "\n".join(lines)
    header_positions: list[tuple[int, int, str]] = []
    for hdr in _PDF_SECTION_HEADERS:
        m = re.search(rf"(?m)^{re.escape(hdr)}:?\s*$", body)
        if m:
            header_positions.append((m.start(), m.end(), hdr))
    header_positions.sort()
    for idx, (pos, end_hdr, hdr) in enumerate(header_positions):
        end = header_positions[idx + 1][0] if idx + 1 < len(header_positions) else min(len(body), pos + 3500)
        chunk = body[end_hdr:end].strip()
        key = hdr.lower().replace(" ", "_")
        if key == "source_agencies" and "source_agency" not in sections:
            sections["source_agency"] = chunk[:2000]
        if key == "settlement_criteria" and "settlement" not in sections:
            sections["settlement"] = chunk[:2000]
        sections[key] = chunk[:2000]

    # Collect URLs / authoritative agency citations referenced in legal text
    urls = sorted(set(re.findall(r"https?://[^\s,;)>\]]+", body)))
    agencies: list[str] = list(urls[:12])
    sa = sections.get("source_agency", "")
    if sa:
        first_sent = sa.split(".", 1)[0].strip()
        if first_sent and first_sent not in agencies:
            agencies.insert(0, first_sent[:200])

    # Open-world provenance extraction (honoring `s1-lab/WorldConservativity.lean` & `CumulativeWorkspace.lean`):
    # NEVER emit `has_tie_clause = "false"` from the absence of keyword substrings! Absence of a match
    # remains omitted/open (`None`), so Stage 2 NEVER certifies an unverified PDF as tie-free.
    full_low = body.lower()
    product_name_low = sections.get("product_name", "").lower()
    underlying_low = sections.get("underlying", "").lower()
    is_param_rank_template = ("{rank}" in product_name_low) or ("{rank}" in underlying_low)
    sections["is_parameterized_rank_template"] = "true" if is_param_rank_template else "false"
    if any(
        tok in full_low
        for tok in ("multiple participants", "multiple winners", "dead heat", "co-winner", "ties:", "tie for", "tied for")
    ):
        sections["has_tie_clause"] = "true"
    if "tiebreak" in full_low:
        sections["has_tiebreak_rule"] = "true"

    # A template can describe several listing forms. Its conditional payout
    # clause binds only when the venue independently identifies that form.
    normalized = " ".join(full_low.replace("\u200b", "").split())
    conditional = re.search(
        r"(?:in the case of (?:a |an )?|if (?:the |a )?contract is (?:listed as part of a set of |structured as )?|"
        r"where the contract is listed as part of a set of )mutually exclusive",
        normalized,
    )
    if conditional:
        sections["exclusivity_scope"] = "requires_listing_binding"
    # Grouping several questions under one product does not bind the shared
    # result or prevent several independent Yes payouts. Only an unconditional
    # assertion about all contracts for one event establishes that relation.
    all_event_outcomes = re.search(
        r"all outcome contracts for a given \{event\} are mutually exclusive", normalized
    )
    if all_event_outcomes and not conditional:
        sections["is_mutually_exclusive_single_winner"] = "true"
        sections["cardinality_k"] = "1"

    return title, sections, tuple(agencies)


class PMUSProductTermsRegistry:
    """Content-addressed cache & parser for Polymarket US's official CFTC `contractTermsUrl` PDFs."""

    def __init__(
        self,
        *,
        cache_dir: Path | None = None,
        client: httpx.Client | None = None,
        timeout: float = 15.0,
    ) -> None:
        self.cache_dir = cache_dir
        if self.cache_dir is not None:
            self.cache_dir.mkdir(parents=True, exist_ok=True)
        self._owns_client = client is None
        self.http = client or httpx.Client(timeout=timeout, headers={"User-Agent": USER_AGENT})
        self._mem: dict[str, RulebookDocument] = {}

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    @staticmethod
    def _doc_id_from_url(url: str) -> str:
        tail = url.rstrip("/").rsplit("/", 1)[-1]
        if tail.lower().endswith(".pdf"):
            tail = tail[:-4]
        return f"pmus_{tail.upper()}" if tail else f"pmus_{sha256_canonical(url)[:12]}"

    @staticmethod
    def _extract_pdf_text(pdf_bytes: bytes) -> str:
        try:
            out = subprocess.check_output(
                ["pdftotext", "-", "-"],
                input=pdf_bytes,
                stderr=subprocess.DEVNULL,
                timeout=10.0,
            )
            return out.decode("utf-8", errors="replace")
        except Exception:
            # Pure-Python fallback: extract printable ASCII runs if pdftotext unavailable
            return " ".join(re.findall(rb"[ -~]{6,}", pdf_bytes)).decode("ascii", errors="ignore")

    def get_or_fetch(self, url: str, *, force_refresh: bool = False) -> RulebookDocument | None:
        clean_url = url.strip()
        if not clean_url:
            return None
        if not force_refresh and clean_url in self._mem:
            return self._mem[clean_url]

        doc_id = self._doc_id_from_url(clean_url)
        disk_json = (self.cache_dir / f"{doc_id}.json") if self.cache_dir is not None else None
        if not force_refresh and disk_json is not None and disk_json.exists():
            try:
                cached = json.loads(disk_json.read_text(encoding="utf-8"))
                raw_txt = str(cached.get("raw_text") or "")
                # Version-checked cache reuse (s1-lab `readTraceCertificateSound`): re-parse raw text
                # automatically whenever parser version changes so stale structured_sections never persist!
                if cached.get("parser_version") != PMUS_TERMS_PARSER_VERSION and raw_txt:
                    title_p, sections_p, agencies_p = parse_pmus_product_terms_text(raw_txt)
                    cached["title"] = title_p or cached.get("title") or doc_id
                    cached["structured_sections"] = sections_p
                    cached["source_agencies"] = list(agencies_p)
                    cached["parser_version"] = PMUS_TERMS_PARSER_VERSION
                    try:
                        disk_json.write_text(json.dumps(cached, indent=2), encoding="utf-8")
                    except Exception:
                        pass
                doc = RulebookDocument(
                    doc_id=cached["doc_id"],
                    source_kind=cached["source_kind"],
                    uri=cached["uri"],
                    title=cached["title"],
                    raw_text=raw_txt,
                    content_sha256=cached["content_sha256"],
                    structured_sections=dict(cached.get("structured_sections") or {}),
                    source_agencies=tuple(cached.get("source_agencies") or ()),
                    retrieved_at_ms=int(cached.get("retrieved_at_ms") or 0),
                )
                self._mem[clean_url] = doc
                return doc
            except Exception:
                pass

        try:
            resp = self.http.get(clean_url)
            if resp.status_code != 200 or not resp.content:
                return None
            raw_hash = sha256_canonical(resp.content)
            text = self._extract_pdf_text(resp.content)
            title, sections, agencies = parse_pmus_product_terms_text(text)
            doc = RulebookDocument(
                doc_id=doc_id,
                source_kind="pmus_product_terms_pdf",
                uri=clean_url,
                title=title or doc_id,
                raw_text=text,
                content_sha256=raw_hash,
                structured_sections=sections,
                source_agencies=agencies,
                retrieved_at_ms=_now_ms(),
            )
            self._mem[clean_url] = doc
            if disk_json is not None:
                disk_json.write_text(
                    json.dumps(
                        {
                            "doc_id": doc.doc_id,
                            "parser_version": PMUS_TERMS_PARSER_VERSION,
                            "source_kind": doc.source_kind,
                            "uri": doc.uri,
                            "title": doc.title,
                            "raw_text": doc.raw_text,
                            "content_sha256": doc.content_sha256,
                            "structured_sections": dict(doc.structured_sections),
                            "source_agencies": list(doc.source_agencies),
                            "retrieved_at_ms": doc.retrieved_at_ms,
                        },
                        indent=2,
                    ),
                    encoding="utf-8",
                )
            return doc
        except Exception:
            return None


def build_kalshi_rulebook_doc(
    event_id: str,
    title: str,
    rules_primary: str,
    rules_secondary: str,
    settlement_sources: Sequence[str],
) -> RulebookDocument:
    """Wrap Kalshi's explicit CFTC event/market settlement rules into a content-addressed RulebookDocument."""
    combined = f"{rules_primary.strip()}\n\n{rules_secondary.strip()}".strip()
    digest = sha256_canonical({"event_id": event_id, "rules": combined, "sources": list(settlement_sources)})
    return RulebookDocument(
        doc_id=f"kalshi_{event_id}",
        source_kind="kalshi_cftc_rules",
        uri=f"kalshi://event/{event_id}",
        title=title,
        raw_text=combined,
        content_sha256=digest,
        structured_sections={
            "rules_primary": rules_primary.strip(),
            "rules_secondary": rules_secondary.strip(),
        },
        source_agencies=tuple(s for s in settlement_sources if s),
        retrieved_at_ms=_now_ms(),
    )


# --------------------------------------------------------------------------- #
# 2. SEC EDGAR Structured Corporate Filings Ingestor (8-K / S-1 / S-4 / DEF14A)
# --------------------------------------------------------------------------- #


class SECEdgarIngestor:
    """Strictly read-only SEC EDGAR filings ingestor for corporate, IPO, CEO, and M&A ground truth."""

    def __init__(self, *, client: httpx.Client | None = None, timeout: float = 12.0) -> None:
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": SEC_USER_AGENT, "Accept": "application/json"},
        )

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def fetch_company_recent_filings(
        self,
        ticker: str,
        cik: str,
        *,
        forms: tuple[str, ...] = ("8-K", "S-1", "S-4", "10-K", "10-Q", "DEF 14A", "DEFA14A", "SC 13D"),
        limit: int = 10,
    ) -> list[ExternalSignalRecord]:
        cik_pad = str(cik).strip().zfill(10)
        url = f"https://data.sec.gov/submissions/CIK{cik_pad}.json"
        try:
            r = self.http.get(url)
            if r.status_code != 200:
                return []
            data = r.json()
        except Exception:
            return []

        rec = (data.get("filings") or {}).get("recent") or {}
        f_forms = rec.get("form") or []
        f_dates = rec.get("filingDate") or []
        f_accs = rec.get("accessionNumber") or []
        f_descs = rec.get("primaryDocDescription") or []
        f_items = rec.get("items") or []
        entity_name = str(data.get("name") or ticker)

        out: list[ExternalSignalRecord] = []
        now = _now_ms()
        form_set = set(forms)
        for i in range(min(len(f_forms), 60)):
            form = str(f_forms[i] or "")
            if form_set and form not in form_set:
                continue
            acc = str(f_accs[i] or "")
            f_date = str(f_dates[i] or "")
            desc = str(f_descs[i] or "") if i < len(f_descs) else ""
            items = f_items[i] if i < len(f_items) else []
            payload = {
                "ticker": ticker.upper(),
                "cik": cik_pad,
                "entity_name": entity_name,
                "form": form,
                "filing_date": f_date,
                "accession_number": acc,
                "description": desc,
                "items": items,
            }
            out.append(
                ExternalSignalRecord(
                    signal_id=f"sec:{ticker.upper()}:{acc}",
                    source_family="sec_edgar",
                    entity_key=ticker.upper(),
                    observed_at_ms=now,
                    content_sha256=sha256_canonical(payload),
                    payload=payload,
                    uri=url,
                )
            )
            if len(out) >= limit:
                break
        return out

    def fetch_recent_market_wide_filings(
        self,
        *,
        forms: tuple[str, ...] = ("8-K", "S-1", "S-4"),
        lookback_days: int = 3,
        limit: int = 25,
    ) -> list[ExternalSignalRecord]:
        """Poll SEC EFTS full-text search index for brand-new IPO S-1s, M&A S-4s, and material 8-Ks."""
        today = datetime.now(timezone.utc).date()
        start = date.fromordinal(today.toordinal() - max(1, lookback_days))
        url = "https://efts.sec.gov/LATEST/search-index"
        params = {
            "forms": ",".join(forms),
            "dateRange": "custom",
            "startdt": start.isoformat(),
            "enddt": today.isoformat(),
        }
        try:
            r = self.http.get(url, params=params)
            if r.status_code != 200:
                return []
            hits = ((r.json().get("hits") or {}).get("hits") or [])[:limit]
        except Exception:
            return []

        now = _now_ms()
        out: list[ExternalSignalRecord] = []
        for h in hits:
            src = h.get("_source") or {}
            doc_id = str(h.get("_id") or "")
            names = src.get("display_names") or []
            entity = str(names[0]) if names else str(src.get("ciks", ["unknown"])[0] if src.get("ciks") else "unknown")
            payload = {
                "id": doc_id,
                "form": src.get("form"),
                "file_date": src.get("file_date"),
                "display_names": names[:3],
                "items": src.get("items") or [],
                "ciks": src.get("ciks") or [],
                "sics": src.get("sics") or [],
            }
            out.append(
                ExternalSignalRecord(
                    signal_id=f"sec_efts:{doc_id}",
                    source_family="sec_edgar",
                    entity_key=entity[:64],
                    observed_at_ms=now,
                    content_sha256=sha256_canonical(payload),
                    payload=payload,
                    uri=url,
                )
            )
        return out


# --------------------------------------------------------------------------- #
# 3. FRED Macro / Treasury & NOAA / NWS Climate Ingestors
# --------------------------------------------------------------------------- #


class FREDMacroIngestor:
    """Read-only exact-rational FRED macro & Treasury series ingestor."""

    def __init__(self, *, api_key: str | None = None, client: httpx.Client | None = None, timeout: float = 10.0) -> None:
        self._key = _load_data_keys()["fred"] if api_key is None else api_key
        self._owns_client = client is None
        self.http = client or httpx.Client(timeout=timeout, headers={"User-Agent": USER_AGENT})

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def fetch_series(self, series_ids: Sequence[str] = DEFAULT_FRED_SERIES) -> list[ExternalSignalRecord]:
        if not self._key:
            return []
        now = _now_ms()
        out: list[ExternalSignalRecord] = []
        for sid in series_ids:
            try:
                r = self.http.get(
                    FRED_BASE,
                    params={
                        "series_id": sid,
                        "api_key": self._key,
                        "file_type": "json",
                        "sort_order": "desc",
                        "limit": "5",
                    },
                )
                if r.status_code != 200:
                    continue
                for obs in r.json().get("observations") or []:
                    raw_val = str(obs.get("value") or "").strip()
                    if raw_val and raw_val != ".":
                        val_frac = _frac(raw_val)
                        payload = {
                            "series_id": sid,
                            "observation_date": str(obs.get("date") or ""),
                            "value_str": raw_val,
                            "value_float": float(val_frac) if val_frac is not None else None,
                        }
                        out.append(
                            ExternalSignalRecord(
                                signal_id=f"fred:{sid}:{payload['observation_date']}",
                                source_family="fred",
                                entity_key=sid,
                                observed_at_ms=now,
                                content_sha256=sha256_canonical(payload),
                                payload=payload,
                                uri=f"{FRED_BASE}?series_id={sid}",
                            )
                        )
                        break
            except Exception:
                continue
        return out


class NOAANWSIngestor:
    """Read-only NOAA / National Weather Service official station observation ingestor."""

    def __init__(self, *, client: httpx.Client | None = None, timeout: float = 10.0) -> None:
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": NOAA_USER_AGENT, "Accept": "application/geo+json"},
        )

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def fetch_stations(self, station_ids: Sequence[str] = DEFAULT_NOAA_STATIONS) -> list[ExternalSignalRecord]:
        now = _now_ms()
        out: list[ExternalSignalRecord] = []
        for stn in station_ids:
            url = f"https://api.weather.gov/stations/{stn.upper()}/observations/latest"
            try:
                r = self.http.get(url)
                if r.status_code != 200:
                    continue
                props = (r.json().get("properties") or {})
                temp_c = (props.get("temperature") or {}).get("value")
                temp_f = round(float(temp_c) * 9.0 / 5.0 + 32.0, 2) if temp_c is not None else None
                payload = {
                    "station": stn.upper(),
                    "timestamp": props.get("timestamp"),
                    "temperature_c": temp_c,
                    "temperature_f": temp_f,
                    "text_description": props.get("textDescription"),
                }
                out.append(
                    ExternalSignalRecord(
                        signal_id=f"noaa:{stn.upper()}:{props.get('timestamp') or now}",
                        source_family="noaa_nws",
                        entity_key=stn.upper(),
                        observed_at_ms=now,
                        content_sha256=sha256_canonical(payload),
                        payload=payload,
                        uri=url,
                    )
                )
            except Exception:
                continue
        return out


# --------------------------------------------------------------------------- #
# 4. Model-Free US OPRA Digital Probability Bounds (Zero Black-Scholes!)
# --------------------------------------------------------------------------- #


def compute_model_free_digital_bounds_from_puts(
    underlying: str,
    expiration_date: str,
    spot_price: Fraction,
    risk_free_apy: Fraction,
    dte_days: int,
    quotes: Sequence[OptionQuote],
) -> tuple[OPRADigitalBound, ...]:
    """Exact Breeden-Litzenberger no-arbitrage convexity bounds on `Q(S_T >= K)` from put quotes.

    For ordered strikes `K_0 < K_1 < ... < K_{m-1}` with forward put prices `P_f(K)`:
    Because `P_f(K) = E_Q[(K - S_T)_+]` is convex in `K` with subdifferential
    `[Q(S_T < K), Q(S_T <= K)]`:
      left_slope  = (P_f(K_i) - P_f(K_{i-1})) / (K_i - K_{i-1}) <= Q(S_T < K_i)
      right_slope = (P_f(K_{i+1}) - P_f(K_i)) / (K_{i+1} - K_i) >= Q(S_T <= K_i)
    Hence the risk-neutral survival probability `Q(S_T >= K_i) = 1 - Q(S_T < K_i)` satisfies
    (using conservative bid/ask envelopes when available!):
      prob_above_lo = max(0, 1 - right_slope_hi)
      prob_above_hi = min(1, 1 - left_slope_lo)
    with zero distributional or Black-Scholes assumptions!
    """
    ordered = sorted(quotes, key=lambda q: q.strike)
    # Deduplicate identical strikes
    dedup: list[OptionQuote] = []
    for q in ordered:
        if not dedup or q.strike > dedup[-1].strike:
            dedup.append(q)
    if len(dedup) < 3:
        return ()

    fwd_scale = Fraction(1) + risk_free_apy * Fraction(max(1, dte_days), 365)
    bounds: list[OPRADigitalBound] = []
    for i in range(1, len(dedup) - 1):
        ql, qc, qr = dedup[i - 1], dedup[i], dedup[i + 1]
        d_left = qc.strike - ql.strike
        d_right = qr.strike - qc.strike
        if d_left <= 0 or d_right <= 0:
            continue

        # Use conservative bid/ask bounds when present to preserve true market-friction no-arb interval
        pl_lo = ql.bid * fwd_scale if (ql.bid is not None and ql.bid > 0) else ql.forward_put_price
        pl_hi = ql.ask * fwd_scale if (ql.ask is not None and ql.ask > 0) else ql.forward_put_price
        pc_lo = qc.bid * fwd_scale if (qc.bid is not None and qc.bid > 0) else qc.forward_put_price
        pc_hi = qc.ask * fwd_scale if (qc.ask is not None and qc.ask > 0) else qc.forward_put_price
        pr_hi = qr.ask * fwd_scale if (qr.ask is not None and qr.ask > 0) else qr.forward_put_price

        # Minimum plausible left slope (lower bound on CDF Q(S_T < K))
        left_slope_lo = max(Fraction(0), (pc_lo - pl_hi) / d_left)
        # Maximum plausible right slope (upper bound on CDF Q(S_T <= K))
        right_slope_hi = min(Fraction(1), max(Fraction(0), (pr_hi - pc_lo) / d_right))

        p_above_lo = max(Fraction(0), min(Fraction(1), Fraction(1) - right_slope_hi))
        p_above_hi = max(Fraction(0), min(Fraction(1), Fraction(1) - left_slope_lo))
        if p_above_lo > p_above_hi:
            # Handle noisy crossed/stale outer quote by widening conservatively to mid-slope interval
            mid_left = max(Fraction(0), min(Fraction(1), (qc.forward_put_price - ql.forward_put_price) / d_left))
            mid_right = max(Fraction(0), min(Fraction(1), (qr.forward_put_price - qc.forward_put_price) / d_right))
            lo_m = max(Fraction(0), Fraction(1) - max(mid_left, mid_right))
            hi_m = min(Fraction(1), Fraction(1) - min(mid_left, mid_right))
            p_above_lo, p_above_hi = min(lo_m, hi_m), max(lo_m, hi_m)

        bounds.append(
            OPRADigitalBound(
                underlying=underlying.upper(),
                expiration_date=expiration_date,
                strike=qc.strike,
                spot_price=spot_price,
                risk_free_apy=risk_free_apy,
                prob_above_lo=p_above_lo,
                prob_above_hi=p_above_hi,
                left_strike=ql.strike,
                right_strike=qr.strike,
                dte_days=dte_days,
            )
        )
    return tuple(bounds)


class OPRACrossAssetSurfaceIngestor:
    """Multi-underlying US OPRA surface ingestor (macro indices + single-stock corporate catalysts)."""

    def __init__(
        self,
        *,
        massive_key: str | None = None,
        fred_key: str | None = None,
        client: httpx.Client | None = None,
        timeout: float = 12.0,
    ) -> None:
        loaded = _load_data_keys()
        self._massive_key = loaded["massive"] if massive_key is None else massive_key
        self._fred_key = loaded["fred"] if fred_key is None else fred_key
        self._owns_client = client is None
        self.http = client or httpx.Client(timeout=timeout, headers={"User-Agent": USER_AGENT})

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def _fetch_rf(self, fallback: Fraction = Fraction(432, 10_000)) -> Fraction:
        if not self._fred_key:
            return fallback
        try:
            r = self.http.get(
                FRED_BASE,
                params={
                    "series_id": "DGS3MO",
                    "api_key": self._fred_key,
                    "file_type": "json",
                    "sort_order": "desc",
                    "limit": "5",
                },
            )
            if r.status_code == 200:
                for obs in r.json().get("observations") or []:
                    val = str(obs.get("value") or "").strip()
                    if val and val != ".":
                        f = _frac(val)
                        if f is not None and f >= 0:
                            return f / Fraction(100)
        except Exception:
            pass
        return fallback

    def fetch_surface(
        self,
        underlying: str,
        *,
        min_dte_days: int = 3,
        max_dte_days: int = 45,
        risk_free_apy: Fraction | None = None,
    ) -> OPRACrossAssetSnapshot | None:
        if not self._massive_key:
            return None
        rf = self._fetch_rf() if risk_free_apy is None else risk_free_apy
        today = datetime.now(timezone.utc).date()
        exp_gte = date.fromordinal(today.toordinal() + min_dte_days).isoformat()
        exp_lte = date.fromordinal(today.toordinal() + max_dte_days).isoformat()
        try:
            resp = self.http.get(
                f"{MASSIVE_BASE}/v3/snapshot/options/{underlying.upper()}",
                params={
                    "contract_type": "put",
                    "expiration_date.gte": exp_gte,
                    "expiration_date.lte": exp_lte,
                    "limit": "250",
                    "apiKey": self._massive_key,
                },
            )
            if resp.status_code != 200:
                return None
            results = resp.json().get("results") or []
        except Exception:
            return None
        if not results:
            return None

        by_exp: dict[str, list[dict[str, Any]]] = {}
        for row in results:
            exp = str((row.get("details") or {}).get("expiration_date") or "")
            if exp:
                by_exp.setdefault(exp, []).append(row)
        if not by_exp:
            return None

        chosen_exp = next((e for e in sorted(by_exp) if len(by_exp[e]) >= 5), sorted(by_exp)[0])
        chosen_rows = by_exp[chosen_exp]

        spot: Fraction | None = None
        for r in chosen_rows:
            u_px = _frac((r.get("underlying_asset") or {}).get("price"))
            if u_px is not None and u_px > 0:
                spot = u_px
                break
        if spot is None:
            return None

        try:
            dte = max(1, (date.fromisoformat(chosen_exp) - today).days)
        except ValueError:
            dte = 14
        fwd_scale = Fraction(1) + rf * Fraction(dte, 365)

        quotes: list[OptionQuote] = []
        for r in chosen_rows:
            strike = _frac((r.get("details") or {}).get("strike_price"))
            if strike is None or strike <= 0:
                continue
            lq = r.get("last_quote") or {}
            day = r.get("day") or {}
            bid = _frac(lq.get("bid"))
            ask = _frac(lq.get("ask"))
            close = _frac(day.get("close"))
            if ask is not None and ask > 0:
                p0 = (bid + ask) / 2 if (bid is not None and bid > 0 and ask >= bid) else ask
            elif close is not None and close > 0:
                p0 = close
            else:
                continue
            quotes.append(OptionQuote(strike=strike, forward_put_price=p0 * fwd_scale, bid=bid, ask=ask))

        if len(quotes) < 3:
            return None

        es_usd: Fraction | None = None
        es_pct: float | None = None
        try:
            es = model_free_option_es_bound(spot, quotes, beta=Fraction(1, 20), lambda_bar=Fraction(1))
            es_usd = es.upper_bound_per_share
            es_pct = round(float(es_usd) / float(spot) * 100.0, 2) if spot > 0 else None
        except Exception:
            pass

        digitals = compute_model_free_digital_bounds_from_puts(
            underlying=underlying.upper(),
            expiration_date=chosen_exp,
            spot_price=spot,
            risk_free_apy=rf,
            dte_days=dte,
            quotes=quotes,
        )
        now = _now_ms()
        digest = sha256_canonical(
            {
                "u": underlying.upper(),
                "exp": chosen_exp,
                "spot": str(spot),
                "n": len(quotes),
                "digitals": [(str(d.strike), str(d.prob_above_lo), str(d.prob_above_hi)) for d in digitals[:20]],
            }
        )
        return OPRACrossAssetSnapshot(
            underlying=underlying.upper(),
            expiration_date=chosen_exp,
            spot_price=spot,
            risk_free_apy=rf,
            dte_days=dte,
            quotes_used=len(quotes),
            es95_upper_bound_usd=es_usd,
            es95_upper_bound_pct=es_pct,
            digital_bounds=digitals,
            retrieved_at_ms=now,
            content_sha256=digest,
        )

    def fetch_many(
        self,
        underlyings: Sequence[str] = DEFAULT_OPRA_UNDERLYINGS,
        *,
        min_dte_days: int = 3,
        max_dte_days: int = 45,
    ) -> dict[str, OPRACrossAssetSnapshot]:
        rf = self._fetch_rf()
        out: dict[str, OPRACrossAssetSnapshot] = {}
        for u in underlyings:
            snap = self.fetch_surface(u, min_dte_days=min_dte_days, max_dte_days=max_dte_days, risk_free_apy=rf)
            if snap is not None:
                out[snap.underlying] = snap
        return out
