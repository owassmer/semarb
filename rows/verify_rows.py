#!/usr/bin/env python3
"""Canonical verifier for rows/ against the exact kernel specifications.

Zero external dependencies (Python 3 stdlib only). Zero regex. Zero hardcoded row lists.

Verifies 1:1 structural and semantic alignment with:
  - docs/local/audits/code-review/2026-12-07-evidence-statement.md (§§2, 3, 4, 5, 6, 7, 9)
  - docs/local/audits/code-review/2026-12-07-view-statement.md (§5 whole-registry ownership, §11.1)
  - lean/SemArb/World/{Evidence,Schema,Amount}.lean & lean/SemArb/SpecTests.lean
"""
from __future__ import annotations

import base64
import copy
import datetime
import decimal
import fractions
import hashlib
import json
import math
import pathlib
import struct
import sys
from typing import Any

ROWS_DIR = pathlib.Path(__file__).resolve().parent
SOURCES_DIR = ROWS_DIR / "evidence" / "sources"
FIXTURES_DIR = ROWS_DIR / "evidence" / "fixtures"

VALID_KINDS = {
    "party", "source", "agreement", "role", "asset", "clock", "protocol",
    "state", "step", "interest", "occurrence", "quantity", "marginGroup", "registry",
}
VALID_STRATA = {"recordObs", "corpusDecl", "defEq", "normConseq", "queryHyp"}
VALID_ENCODINGS = {"json", "sbe", "twsText", "twsProto", "binary"}
VALID_COVERAGE = {
    "none", "perSubscriptionSeq", "perConnectionSeq", "snapshotAtClock", "pagedToDecodedEnd",
    "requestScopedStream", "requestResponse", "snapshotFile", "sampledKeepClass",
    "unsequencedBestEffort",
}
VALID_REVISION = {"appendOnly", "revisesByKey", "latestBySourceClock", "latestBySequence"}
VALID_LEGAL_RELATIONS = {"duty", "permission", "power", "immunity"}
VALID_CONDUCTS = {
    "pay", "keep", "trade", "accept", "hold", "move", "refrain", "entitle",
    "report", "fix", "convert", "halt", "bust", "liquidate", "amend", "terminate",
}
VALID_ROUNDING = {"down", "up", "halfUp", "halfEven"}
VALID_LEG_COMBINE = {"sum", "product", "least", "greatest"}
VALID_NORMALIZED_OPS = {"create", "cancel", "modify", "confirm", "preview"}
VALID_TEMPLATES = {
    "report", "fix", "convert", "halt", "bust", "liquidate", "amend", "terminate",
    "bookSnapshot", "bookDelta", "trade", "fill", "interestStep", "refusal", "listingTerms",
    "transferStep", "posting", "attestation", "entitlement",
    "versionIssued", "versionWithdrawn", "begun", "roleAssigned", "ended", "transportNotice",
}
VALID_MECH_KINDS = {"publisher", "power", "venue", "rail", "keeper", "issuer", "parties", "stream"}


# =============================================================================
# §2 Exact Lossless RFC 8259 JSON -> Tree Parser (zero regex, zero float!)
# =============================================================================

def t_obj(fields: list[tuple[str, dict[str, Any]]]) -> dict[str, Any]:
    return {"kind": "object", "fields": fields}


def t_arr(items: list[dict[str, Any]]) -> dict[str, Any]:
    return {"kind": "array", "items": items}


def t_tok(tk: str, val: Any) -> dict[str, Any]:
    return {"kind": "token", "token": {"kind": tk, "value": val}}


def t_refused(reason: str) -> dict[str, Any]:
    return {"kind": "refused", "reason": reason}


class ExactJsonParser:
    """RFC 8259 recursive-descent parser preserving verbatim decimal bytes and rejecting duplicate keys."""

    def __init__(self, text: str) -> None:
        self.s = text
        self.n = len(text)
        self.i = 0

    def _ws(self) -> None:
        while self.i < self.n and self.s[self.i] in " \t\r\n":
            self.i += 1

    def parse(self) -> dict[str, Any]:
        self._ws()
        node = self._value()
        self._ws()
        if self.i != self.n:
            return t_refused(f"trailing_bytes_at_{self.i}")
        return node

    def _value(self) -> dict[str, Any]:
        self._ws()
        if self.i >= self.n:
            return t_refused("unexpected_eof")
        ch = self.s[self.i]
        if ch == "{":
            return self._object()
        if ch == "[":
            return self._array()
        if ch == '"':
            res = self._string()
            return t_tok("text", res) if isinstance(res, str) else res
        if ch == "t" and self.s.startswith("true", self.i):
            self.i += 4
            return t_tok("bool", True)
        if ch == "f" and self.s.startswith("false", self.i):
            self.i += 5
            return t_tok("bool", False)
        if ch == "n" and self.s.startswith("null", self.i):
            self.i += 4
            return t_tok("null", None)
        if ch == "-" or ("0" <= ch <= "9"):
            return self._number()
        return t_refused(f"unexpected_char_{ch!r}_at_{self.i}")

    def _string(self) -> str | dict[str, Any]:
        assert self.s[self.i] == '"'
        start = self.i
        self.i += 1
        while self.i < self.n:
            ch = self.s[self.i]
            if ch == "\\":
                self.i += 2
                continue
            if ch == '"':
                raw = self.s[start:self.i + 1]
                self.i += 1
                try:
                    return json.loads(raw)
                except json.JSONDecodeError as e:
                    return t_refused(f"invalid_string:{e}")
            self.i += 1
        return t_refused("unterminated_string")

    def _number(self) -> dict[str, Any]:
        start = self.i
        if self.i < self.n and self.s[self.i] == "-":
            self.i += 1
        if self.i >= self.n:
            return t_refused("invalid_number_sign")
        if self.s[self.i] == "0":
            self.i += 1
        elif "1" <= self.s[self.i] <= "9":
            while self.i < self.n and "0" <= self.s[self.i] <= "9":
                self.i += 1
        else:
            return t_refused("invalid_number_int")
        if self.i < self.n and self.s[self.i] == ".":
            self.i += 1
            frac_start = self.i
            while self.i < self.n and "0" <= self.s[self.i] <= "9":
                self.i += 1
            if self.i == frac_start:
                return t_refused("invalid_number_frac")
        if self.i < self.n and self.s[self.i] in "eE":
            self.i += 1
            if self.i < self.n and self.s[self.i] in "+-":
                self.i += 1
            exp_start = self.i
            while self.i < self.n and "0" <= self.s[self.i] <= "9":
                self.i += 1
            if self.i == exp_start:
                return t_refused("invalid_number_exp")
        return t_tok("number", self.s[start:self.i])

    def _object(self) -> dict[str, Any]:
        self.i += 1
        self._ws()
        fields: list[tuple[str, dict[str, Any]]] = []
        if self.i < self.n and self.s[self.i] == "}":
            self.i += 1
            return t_obj(fields)
        while True:
            self._ws()
            if self.i >= self.n or self.s[self.i] != '"':
                return t_refused(f"expected_object_key_at_{self.i}")
            key = self._string()
            if not isinstance(key, str):
                return key
            self._ws()
            if self.i >= self.n or self.s[self.i] != ":":
                return t_refused(f"expected_colon_at_{self.i}")
            self.i += 1
            val = self._value()
            fields.append((key, val))
            self._ws()
            if self.i < self.n and self.s[self.i] == ",":
                self.i += 1
                continue
            if self.i < self.n and self.s[self.i] == "}":
                self.i += 1
                return t_obj(fields)
            return t_refused(f"expected_comma_or_rbrace_at_{self.i}")

    def _array(self) -> dict[str, Any]:
        self.i += 1
        self._ws()
        items: list[dict[str, Any]] = []
        if self.i < self.n and self.s[self.i] == "]":
            self.i += 1
            return t_arr(items)
        while True:
            items.append(self._value())
            self._ws()
            if self.i < self.n and self.s[self.i] == ",":
                self.i += 1
                continue
            if self.i < self.n and self.s[self.i] == "]":
                self.i += 1
                return t_arr(items)
            return t_refused(f"expected_comma_or_rbracket_at_{self.i}")


def json_text_to_tree(text: str) -> dict[str, Any]:
    return ExactJsonParser(text).parse()


def py_to_tree(obj: Any) -> dict[str, Any]:
    if obj is None:
        return t_tok("null", None)
    if isinstance(obj, bool):
        return t_tok("bool", obj)
    if isinstance(obj, int):
        return t_tok("number", str(obj))
    if isinstance(obj, float):
        return t_tok("number", repr(obj))
    if isinstance(obj, str):
        return t_tok("text", obj)
    if isinstance(obj, list):
        return t_arr([py_to_tree(x) for x in obj])
    if isinstance(obj, dict):
        return t_obj([(str(k), py_to_tree(v)) for k, v in obj.items()])
    return t_refused(f"unsupported_py_type:{type(obj).__name__}")


def lookup_path(node: dict[str, Any], segs: list[dict[str, Any]]) -> tuple[str, Any]:
    """§2 path walk: returns ('node', node) | ('absent', None) | ('refused', reason) | ('misplaced', idx)."""
    cur = node
    for idx, seg in enumerate(segs):
        ck = cur["kind"]
        if ck == "refused":
            return ("refused", cur["reason"])
        if "key" in seg:
            if ck != "object":
                return ("misplaced", idx)
            k = seg["key"]
            matches = [fv for fk, fv in cur["fields"] if fk == k]
            if not matches:
                return ("absent", None)
            if len(matches) > 1:
                return ("refused", f"duplicate_key:{k}")
            cur = matches[0]
        elif "index" in seg:
            if ck != "array":
                return ("misplaced", idx)
            i = seg["index"]
            if i < 0 or i >= len(cur["items"]):
                return ("absent", None)
            cur = cur["items"][i]
        else:
            return ("misplaced", idx)
    if cur["kind"] == "refused":
        return ("refused", cur["reason"])
    return ("node", cur)


def parse_exact_decimal_with_extent(
    raw: str,
    max_exponent: int | None = None,
    allow_any_exponent: bool = False,
) -> tuple[fractions.Fraction | None, str | None]:
    """Exact §3.3 positional decimal numeral -> (Fraction, None) or (None, 'malformed'|'beyond_form').

    Per §3.3 & §8.12:
    - Positional notation: optional '+' or '-', digits with at most one '.' among them, before
      them ('.5'), or after them ('1.'), and at least one digit; leading zeros ('007', '03.787')
      are valid numerals.
    - `max_exponent=None` (with `allow_any_exponent=False`) means plain decimal (no exponent part;
      an exponent mark 'e'/'E' stops the numeral and returns 'malformed').
    - `max_exponent=N` admits exponents with `|e| <= N` and rejects `|e| > N` as 'beyond_form'.
    """
    if not raw:
        return None, "malformed"
    s = raw
    i = 0
    n = len(s)
    neg = False
    if s[i] in "+-":
        neg = s[i] == "-"
        i += 1
        if i >= n:
            return None, "malformed"
    int_start = i
    while i < n and "0" <= s[i] <= "9":
        i += 1
    int_part = s[int_start:i]
    frac_part = ""
    if i < n and s[i] == ".":
        i += 1
        frac_start = i
        while i < n and "0" <= s[i] <= "9":
            i += 1
        frac_part = s[frac_start:i]
    digits = int_part + frac_part
    if not digits:
        return None, "malformed"
    exp_val: int | None = None
    if i < n and s[i] in "eE":
        if not allow_any_exponent and max_exponent is None:
            return None, "malformed"
        i += 1
        exp_sign = 1
        if i < n and s[i] in "+-":
            if s[i] == "-":
                exp_sign = -1
            i += 1
        es = i
        while i < n and "0" <= s[i] <= "9":
            i += 1
        if i == es:
            return None, "malformed"
        exp_val = exp_sign * int(s[es:i])
    if i != n:
        return None, "malformed"
    if exp_val is not None and not allow_any_exponent and max_exponent is not None:
        if abs(exp_val) > max_exponent:
            return None, "beyond_form"
    num_int = int(digits)
    if neg:
        num_int = -num_int
    scale10 = (exp_val or 0) - len(frac_part)
    if scale10 >= 0:
        return fractions.Fraction(num_int * (10 ** scale10), 1), None
    return fractions.Fraction(num_int, 10 ** (-scale10)), None


def parse_exact_decimal(raw: str) -> fractions.Fraction | None:
    """Exact positional decimal string -> Fraction (zero float, zero regex, zero hardcoded cap)."""
    val, _ = parse_exact_decimal_with_extent(raw, allow_any_exponent=True)
    return val


def _is_gregorian_leap(y: int) -> bool:
    return (y % 4 == 0) and (y % 100 != 0 or y % 400 == 0)


def _days_in_month(y: int, m: int) -> int:
    if m in (1, 3, 5, 7, 8, 10, 12):
        return 31
    if m in (4, 6, 9, 11):
        return 30
    if m == 2:
        return 29 if _is_gregorian_leap(y) else 28
    return 0


def _days_from_civil(y: int, m: int, d: int) -> int:
    """Exact proleptic Gregorian days since 1970-01-01 (year 0 is leap year 0; unbounded signed)."""
    yr = y - (1 if m <= 2 else 0)
    era = yr // 400
    yoe = yr - era * 400
    doy = (153 * (m + (9 if m <= 2 else -3)) + 2) // 5 + d - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146097 + doe - 719468


def eval_calendar_instant(
    year: int,
    month: int,
    day: int,
    hour: int = 0,
    minute: int = 0,
    second: fractions.Fraction = fractions.Fraction(0),
    offset_dir: str = "ahead",
    offset_hours: int = 0,
    offset_minutes: int = 0,
) -> tuple[int | None, str | None]:
    """§3.3 pure proleptic Gregorian calendar arithmetic (fields -> unbounded signed Unix ns).

    Range check precedence (§3.3): month -> day -> hour -> minute -> second -> offset_minutes;
    then leap_second (60 <= second < 61); then too_fine (second * 10^9 not whole).
    Hour == 24 is valid iff minute == 0 and second == 0 (end of that day).
    """
    if year < 0:
        return None, "out_of_range:year"
    if month < 1 or month > 12:
        return None, "out_of_range:month"
    dim = _days_in_month(year, month)
    if day < 1 or day > dim:
        return None, "out_of_range:day"
    if hour < 0 or hour > 24 or (hour == 24 and (minute != 0 or second != 0)):
        return None, "out_of_range:hour"
    if minute < 0 or minute > 59:
        return None, "out_of_range:minute"
    if second < 0 or second >= 61:
        return None, "out_of_range:second"
    if offset_dir not in ("ahead", "behind"):
        return None, "out_of_range:offset_direction"
    if offset_hours < 0:
        return None, "out_of_range:offset_hours"
    if offset_minutes < 0 or offset_minutes > 59:
        return None, "out_of_range:offset_minutes"
    if second >= 60:
        return None, "leap_second"
    sec_ns = second * fractions.Fraction(1_000_000_000, 1)
    if sec_ns.denominator != 1:
        return None, "too_fine"
    sign = 1 if offset_dir == "ahead" else -1
    offset_s = sign * (offset_hours * 3600 + offset_minutes * 60)
    utc_base_s = _days_from_civil(year, month, day) * 86400 + hour * 3600 + minute * 60 - offset_s
    return utc_base_s * 1_000_000_000 + int(sec_ns), None


def slice_rfc3339_tree(raw: str) -> dict[str, Any]:
    """Codec-layer compute-nothing RFC 3339 syntax slicer (§3.3 & §9; mirrors codec::tree::slice_rfc3339_node)."""
    if len(raw) < 20 or raw[4] != "-" or raw[7] != "-" or raw[10] not in ("T", "t"):
        return t_refused("rfc3339_syntax")
    yr, mo, dy = raw[0:4], raw[5:7], raw[8:10]
    if not (yr.isascii() and yr.isdigit() and mo.isascii() and mo.isdigit() and dy.isascii() and dy.isdigit()):
        return t_refused("rfc3339_syntax:date_digits")
    rest = raw[11:]
    if rest.endswith(("Z", "z")):
        time_part = rest[:-1]
        off_dir, off_h, off_m = rest[-1], "00", "00"
    elif len(rest) >= 6 and rest[-6] in ("+", "-") and rest[-3] == ":":
        time_part = rest[:-6]
        off_dir, off_h, off_m = rest[-6], rest[-5:-3], rest[-2:]
        if not (off_h.isascii() and off_h.isdigit() and off_m.isascii() and off_m.isdigit()):
            return t_refused("rfc3339_syntax:offset_digits")
    else:
        return t_refused("rfc3339_syntax:missing_offset")
    if len(time_part) < 8 or time_part[2] != ":" or time_part[5] != ":":
        return t_refused("rfc3339_syntax:time_separator")
    hh, mm, sec_whole = time_part[0:2], time_part[3:5], time_part[6:8]
    if not (hh.isascii() and hh.isdigit() and mm.isascii() and mm.isdigit() and sec_whole.isascii() and sec_whole.isdigit()):
        return t_refused("rfc3339_syntax:time_digits")
    sec_tok = time_part[6:]
    if len(sec_tok) > 2:
        if sec_tok[2] != "." or not sec_tok[3:] or not (sec_tok[3:].isascii() and sec_tok[3:].isdigit()):
            return t_refused("rfc3339_syntax:fraction_digits")
    return t_obj([
        ("year", t_tok("text", yr)),
        ("month", t_tok("text", mo)),
        ("day", t_tok("text", dy)),
        ("hour", t_tok("text", hh)),
        ("minute", t_tok("text", mm)),
        ("second", t_tok("text", sec_tok)),
        ("offsetDirection", t_tok("text", off_dir)),
        ("offsetHours", t_tok("text", off_h)),
        ("offsetMinutes", t_tok("text", off_m)),
    ])


# Codec-layer formatted date-time paths per origin (mirrors rust/codec per-grammar project_node 1:1).
CODEC_RFC3339_PATHS_BY_ORIGIN: dict[str, list[tuple[str, ...]]] = {
    "kalshi": [
        ("msg", "created_ts"),
        ("msg", "deleted_ts"),
        ("created_time",),
        ("close_time",),
        ("markets", "*", "created_time"),
        ("markets", "*", "close_time"),
        ("orders", "*", "last_update_time"),
        ("fills", "*", "created_time"),
        ("settlements", "*", "settled_time"),
        ("series", "*", "last_updated_ts"),
        ("events", "*", "last_updated_ts"),
    ],
    "polymarket-us": [
        ("trade", "tradeTime"),
        ("marketData", "transactTime"),
        ("rfqEvent", "rfqCreated", "rfq", "createdTime"),
        ("rfqEvent", "rfqClosed", "rfq", "createdTime"),
        ("rfqEvent", "rfqTrade", "trade", "executedTime"),
        ("positionSubscription", "updateTime"),
        ("accountBalancesUpdate", "balanceChange", "updateTime"),
        ("market", "updatedAt"),
        ("activities", "*", "accountBalanceChange", "updateTime"),
        ("activities", "*", "trade", "aggressorExecution", "transactTime"),
        ("markets", "*", "createdAt"),
    ],
    "coinbase": [
        ("timestamp",),
        ("events", "*", "trades", "*", "time"),
        ("events", "*", "updates", "*", "event_time"),
        ("accounts", "*", "updated_at"),
    ],
    "forecastex": [
        ("expiration_date",),
        ("pair_time",),
    ],
    "nws": [
        ("properties", "timestamp"),
    ],
}


def slice_tree_path_in_place(node: dict[str, Any], path: tuple[str, ...], sliced_raws: list[tuple[str, dict[str, Any]]]) -> None:
    if not path:
        if node.get("kind") == "token" and node["token"]["kind"] == "text":
            raw = node["token"]["value"]
            if not raw:
                node.clear()
                node.update(t_refused("rfc3339_syntax:empty"))
                return
            sliced = slice_rfc3339_tree(raw)
            node.clear()
            node.update(sliced)
            sliced_raws.append((raw, node))
        return
    head, tail = path[0], path[1:]
    if head == "*":
        if node.get("kind") == "array":
            for item in node["items"]:
                slice_tree_path_in_place(item, tail, sliced_raws)
    elif node.get("kind") == "object":
        matches = [i for i, (k, _) in enumerate(node["fields"]) if k == head]
        if len(matches) == 1:
            slice_tree_path_in_place(node["fields"][matches[0]][1], tail, sliced_raws)


def pb_parse_fields(buf: bytes) -> list[tuple[int, str, Any]]:
    i, n = 0, len(buf)
    out: list[tuple[int, str, Any]] = []
    while i < n:
        tag, shift = 0, 0
        while i < n:
            b = buf[i]; i += 1
            tag |= (b & 0x7f) << shift
            if not (b & 0x80):
                break
            shift += 7
        fnum, wtype = tag >> 3, tag & 7
        if wtype == 0:
            v, shift = 0, 0
            while i < n:
                b = buf[i]; i += 1
                v |= (b & 0x7f) << shift
                if not (b & 0x80):
                    break
                shift += 7
            out.append((fnum, "varint", v))
        elif wtype == 1 and i + 8 <= n:
            out.append((fnum, "fixed64", struct.unpack_from("<d", buf, i)[0]))
            i += 8
        elif wtype == 2:
            ln, shift = 0, 0
            while i < n:
                b = buf[i]; i += 1
                ln |= (b & 0x7f) << shift
                if not (b & 0x80):
                    break
                shift += 7
            out.append((fnum, "bytes", buf[i:i + ln]))
            i += ln
        elif wtype == 5 and i + 4 <= n:
            out.append((fnum, "fixed32", struct.unpack_from("<f", buf, i)[0]))
            i += 4
        else:
            break
    return out


def decode_binary_tree(fixture: dict[str, Any], raw_bytes: bytes) -> dict[str, Any]:
    """Pure raw-byte §2 binary projector (ZERO decoded_wire_fields fallback, strict UTF-8/ASCII refusal)."""
    enc = fixture["encoding"]
    fields: dict[str, Any] = {"raw_len": len(raw_bytes)}
    try:
        if enc == "sbe":
            if len(raw_bytes) >= 40:
                bl, tid, sch, ver = struct.unpack_from("<HHHH", raw_bytes, 0)
                sid, seq, send_ts, req_id = struct.unpack_from("<QQqQ", raw_bytes, 8)
                fields.update({
                    "blockLength": bl, "templateId": tid, "schemaId": sch, "version": ver,
                    "sid": sid, "seq": seq, "sendingTsMs": send_ts, "requestId": req_id,
                })
                off = 8 + bl
                if tid == 1 and off <= len(raw_bytes):
                    for _gname in ("yes_levels", "no_levels"):
                        if off + 6 <= len(raw_bytes):
                            gbl, gcnt = struct.unpack_from("<HI", raw_bytes, off)
                            off += 6 + gbl * gcnt
                    if off + 4 <= len(raw_bytes):
                        slen = struct.unpack_from("<I", raw_bytes, off)[0]
                        off += 4
                        if off + slen <= len(raw_bytes):
                            fields["market_ticker"] = raw_bytes[off:off + slen].decode("utf-8")
                elif tid in (2, 4) and off + 4 <= len(raw_bytes):
                    slen = struct.unpack_from("<I", raw_bytes, off)[0]
                    off += 4
                    if off + slen <= len(raw_bytes):
                        fields["market_ticker"] = raw_bytes[off:off + slen].decode("utf-8")
                elif tid == 33 and off + 4 <= len(raw_bytes):
                    slen = struct.unpack_from("<I", raw_bytes, off)[0]
                    off += 4
                    if off + slen <= len(raw_bytes):
                        fields["index_name"] = raw_bytes[off:off + slen].decode("utf-8")
                elif tid == 34 and len(raw_bytes) >= 64:
                    # Template 34 (PythValue): i64@40 = rawPrice, i64@48 = sourceTsMs, i64@56 = publishTsMs
                    raw_px, src_ts_ms, pub_ts_ms = struct.unpack_from("<qqq", raw_bytes, 40)
                    fields.update({"rawPrice": raw_px, "sourceTsMs": src_ts_ms, "publishTsMs": pub_ts_ms})
        elif enc == "tws_proto":
            if raw_bytes.endswith(b"\x00") and raw_bytes.count(b"\x00") == 2 and raw_bytes.split(b"\x00")[0].isdigit():
                parts = raw_bytes.decode("ascii").split("\x00")[:-1]
                fields.update({"handshake": True, "serverVersion": int(parts[0]), "connectionTime": parts[1]})
            elif len(raw_bytes) >= 4:
                wmid = struct.unpack(">I", raw_bytes[:4])[0]
                cmid = wmid - 200 if wmid > 200 else wmid
                fields.update({"handshake": False, "wireMsgId": wmid, "canonicalMsgId": cmid, "isProtobuf": wmid > 200})
                pfields = pb_parse_fields(raw_bytes[4:])
                if cmid == 15:  # ManagedAccounts
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "bytes":
                            fields["accountsList"] = fv.decode("utf-8")
                elif cmid == 9:  # NextValidId
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "varint":
                            fields["orderId"] = fv
                elif cmid == 4:  # ErrorMessage
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "varint":
                            fields["id"] = fv - (1 << 64) if fv >= (1 << 63) else fv
                        elif fn == 2 and ft == "varint":
                            fields["errorTime"] = fv
                        elif fn == 3 and ft == "varint":
                            fields["errorCode"] = fv
                        elif fn == 4 and ft == "bytes":
                            fields["errorMsg"] = fv.decode("utf-8")
                elif cmid == 3:  # OrderStatus
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "varint":
                            fields["orderId"] = fv
                        elif fn == 2 and ft == "bytes":
                            fields["status"] = fv.decode("utf-8")
                        elif fn == 3 and ft == "bytes":
                            fields["filled"] = fv.decode("utf-8")
                        elif fn == 4 and ft == "bytes":
                            fields["remaining"] = fv.decode("utf-8")
                        elif fn == 5 and ft == "fixed64":
                            fields["avgFillPrice"] = repr(fv)
                        elif fn == 6 and ft == "varint":
                            fields["permId"] = fv
                elif cmid == 6:  # AccountValue
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "bytes":
                            fields["key"] = fv.decode("utf-8")
                        elif fn == 2 and ft == "bytes":
                            fields["value"] = fv.decode("utf-8")
                        elif fn == 3 and ft == "bytes":
                            fields["currency"] = fv.decode("utf-8")
                        elif fn == 4 and ft == "bytes":
                            fields["account"] = fv.decode("utf-8")
                elif cmid == 11:  # ExecutionDetails
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "varint":
                            fields["reqId"] = fv
                        elif fn == 3 and ft == "bytes":
                            for sfn, sft, sfv in pb_parse_fields(fv):
                                if sfn == 1 and sft == "varint":
                                    fields["orderId"] = sfv
                                elif sfn == 2 and sft == "bytes":
                                    fields["execId"] = sfv.decode("utf-8")
                                elif sfn == 3 and sft == "bytes":
                                    fields["time"] = sfv.decode("utf-8")
                                elif sfn == 4 and sft == "bytes":
                                    fields["account"] = sfv.decode("utf-8")
                elif cmid == 61:  # Position
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "bytes":
                            fields["account"] = fv.decode("utf-8")
                        elif fn == 2 and ft == "bytes":
                            for sfn, sft, sfv in pb_parse_fields(fv):
                                if sfn == 1 and sft == "varint":
                                    fields["conId"] = sfv
                                elif sfn == 2 and sft == "bytes":
                                    fields["symbol"] = sfv.decode("utf-8")
                        elif fn == 3 and ft == "bytes":
                            fields["position"] = fv.decode("utf-8")
                        elif fn == 4 and ft == "fixed64":
                            fields["avgCost"] = repr(fv)
                elif cmid == 63:  # AccountSummary
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "varint":
                            fields["reqId"] = fv
                        elif fn == 2 and ft == "bytes":
                            fields["account"] = fv.decode("utf-8")
                        elif fn == 3 and ft == "bytes":
                            fields["tag"] = fv.decode("utf-8")
                        elif fn == 4 and ft == "bytes":
                            fields["value"] = fv.decode("utf-8")
                        elif fn == 5 and ft == "bytes":
                            fields["currency"] = fv.decode("utf-8")
                elif cmid in (1, 2, 46, 58, 12):  # TickPrice, TickSize, TickString, MarketDataType, MarketDepth
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "varint":
                            fields["reqId"] = fv
                        elif fn == 2 and ft == "varint":
                            fields["marketDataType" if cmid == 58 else "tickType"] = fv
                        elif fn == 2 and ft == "bytes" and cmid == 12:
                            depth_obj: dict[str, Any] = {}
                            for sfn, sft, sfv in pb_parse_fields(fv):
                                if sfn == 1 and sft == "varint":
                                    depth_obj["position"] = sfv
                                elif sfn == 2 and sft == "varint":
                                    depth_obj["operation"] = sfv
                                elif sfn == 3 and sft == "varint":
                                    depth_obj["side"] = sfv
                                elif sfn == 4 and sft == "fixed64":
                                    depth_obj["price"] = repr(sfv)
                                elif sfn == 5 and sft == "bytes":
                                    depth_obj["size"] = sfv.decode("utf-8")
                            if depth_obj:
                                fields["marketDepthData"] = depth_obj
                        elif fn == 3 and ft == "fixed64" and cmid == 1:
                            fields["price"] = repr(fv)
                        elif fn == 3 and ft == "bytes" and cmid in (2, 46):
                            fields["size" if cmid == 2 else "value"] = fv.decode("utf-8")
                elif cmid == 5:  # OpenOrder (incl. whatIf OrderState)
                    for fn, ft, fv in pfields:
                        if fn == 1 and ft == "varint":
                            fields["orderId"] = fv
                        elif fn == 3 and ft == "bytes":
                            ord_obj: dict[str, Any] = {}
                            for sfn, sft, sfv in pb_parse_fields(fv):
                                if sfn == 12 and sft == "bytes":
                                    ord_obj["account"] = sfv.decode("utf-8")
                            if ord_obj:
                                fields["order"] = ord_obj
                        elif fn == 4 and ft == "bytes":
                            st_obj: dict[str, Any] = {}
                            for sfn, sft, sfv in pb_parse_fields(fv):
                                if sfn == 1 and sft == "bytes":
                                    st_obj["status"] = sfv.decode("utf-8")
                                elif sfn == 5 and sft == "fixed64":
                                    st_obj["initMarginChange"] = repr(sfv)
                                elif sfn == 6 and sft == "fixed64":
                                    st_obj["maintMarginChange"] = repr(sfv)
                                elif sfn == 7 and sft == "fixed64":
                                    st_obj["equityWithLoanChange"] = repr(sfv)
                                elif sfn == 11 and sft == "fixed64":
                                    st_obj["commissionAndFees"] = repr(sfv)
                            if st_obj:
                                fields["whatIfSummary"] = st_obj
        elif enc == "tws_text":
            parts = raw_bytes.decode("ascii").split("\x00")
            if parts and parts[-1] == "":
                parts = parts[:-1]
            if len(parts) == 2 and parts[0].isdigit() and len(parts[1]) >= 15 and " " in parts[1]:
                fields.update({"handshake": True, "serverVersion": int(parts[0]), "connectionTime": parts[1]})
            elif parts and parts[0].isdigit():
                mid = int(parts[0])
                fields.update({"handshake": False, "msgId": mid, "fields": parts})
                if mid == 15 and len(parts) >= 3:
                    fields["accountsList"] = parts[2]
                elif mid == 9 and len(parts) >= 3 and parts[2].isdigit():
                    fields["orderId"] = int(parts[2])
                elif mid == 4 and len(parts) >= 5:
                    fields["id"] = int(parts[2])
                    fields["errorCode"] = int(parts[3])
                    fields["errorMsg"] = parts[4]
        elif enc == "binary":
            if len(raw_bytes) >= 48 and fixture.get("channel") == "ntp/v4":
                li = (raw_bytes[0] >> 6) & 0x03
                vn = (raw_bytes[0] >> 3) & 0x07
                mode = raw_bytes[0] & 0x07
                stratum = raw_bytes[1]
                root_delay, root_disp = struct.unpack_from("!iI", raw_bytes, 4)
                orig_ts, recv_ts, xmit_ts = struct.unpack_from("!QQQ", raw_bytes, 24)
                fields.update({
                    "li": li, "version": vn, "mode": mode, "stratum": stratum,
                    "rootDelay": root_delay, "rootDispersion": root_disp,
                    "originTs": orig_ts, "receiveTs": recv_ts, "transmitTs": xmit_ts,
                })
    except UnicodeDecodeError as e:
        return t_refused(f"invalid_utf8:{e}")
    return py_to_tree(fields)


def _eval_sliced_rfc3339_to_ns(node: dict[str, Any]) -> int | None:
    if node.get("kind") != "object":
        return None
    fmap = {k: v["token"]["value"] for k, v in node["fields"]}
    sec_val, _ = parse_exact_decimal_with_extent(fmap["second"], max_exponent=None)
    if sec_val is None:
        return None
    odir = "behind" if fmap["offsetDirection"] == "-" else "ahead"
    ns, err = eval_calendar_instant(
        int(fmap["year"]), int(fmap["month"]), int(fmap["day"]),
        int(fmap["hour"]), int(fmap["minute"]), sec_val,
        odir, int(fmap["offsetHours"]), int(fmap["offsetMinutes"]),
    )
    return ns if err is None else None


def _independent_iso_tieout_ns(raw: str) -> int | None:
    """Independent Python stdlib tie-out check for fixture RFC 3339 timestamps (§9)."""
    # Python fromisoformat handles up to microseconds; extract exact fractional nanoseconds separately.
    t_idx = raw.find("T") if "T" in raw else raw.find("t")
    if t_idx < 0:
        return None
    date_part = raw[:t_idx]
    rest = raw[t_idx + 1:]
    if rest.endswith(("Z", "z")):
        time_part, tz_str = rest[:-1], "+00:00"
    else:
        time_part, tz_str = rest[:-6], rest[-6:]
    if "." in time_part:
        hms, frac = time_part.split(".", 1)
        frac_ns = int(frac.ljust(9, "0")[:9])
    else:
        hms, frac_ns = time_part, 0
    dt = datetime.datetime.fromisoformat(f"{date_part}T{hms}{tz_str}")
    epoch = datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)
    delta = dt.astimezone(datetime.timezone.utc) - epoch
    return (delta.days * 86400 + delta.seconds) * 1_000_000_000 + frac_ns


def project_fixture_to_tree(fp: pathlib.Path) -> tuple[dict[str, Any], dict[str, Any], list[str]]:
    """Projects a fixture file into a §2 Tree with codec-sliced date-time fields + intake metadata."""
    errs: list[str] = []
    raw_text = fp.read_text()
    outer_tree = json_text_to_tree(raw_text)
    fix = json.loads(raw_text)
    if fix["encoding"] == "json":
        res_kind, pay_node = lookup_path(outer_tree, [{"key": "payload"}])
        if res_kind != "node":
            errs.append(f"fixture {fp}: payload lookup failed ({res_kind})")
            tree = t_refused("missing_payload")
        else:
            tree = copy.deepcopy(pay_node)
        digest_hex = hashlib.sha256(json.dumps(fix["payload"], sort_keys=True).encode("utf-8")).hexdigest()
    else:
        raw_bytes = base64.b64decode(fix["payload_b64"])
        digest_hex = hashlib.sha256(raw_bytes).hexdigest()
        if digest_hex != fix["payload_sha256"]:
            errs.append(f"fixture {fp}: payload_sha256 mismatch")
        tree = decode_binary_tree(fix, raw_bytes)

    # Codec-layer slicing of formatted date-time strings + independent calendar tie-out (§3.3 & §9).
    sliced_raws: list[tuple[str, dict[str, Any]]] = []
    for path in CODEC_RFC3339_PATHS_BY_ORIGIN.get(fix["origin"], []):
        slice_tree_path_in_place(tree, path, sliced_raws)
    for raw_ts, sliced_node in sliced_raws:
        cal_ns = _eval_sliced_rfc3339_to_ns(sliced_node)
        ref_ns = _independent_iso_tieout_ns(raw_ts)
        if cal_ns is None or ref_ns is None or cal_ns != ref_ns:
            errs.append(f"fixture {fp}: date-time tie-out mismatch for {raw_ts!r}: cal={cal_ns} ref={ref_ns}")

    if tree["kind"] == "object":
        existing_keys = {k for k, _ in tree["fields"]}
        if "_record_digest" not in existing_keys:
            tree["fields"].append(("_record_digest", t_tok("text", digest_hex)))
        if "_received_ts_ns" not in existing_keys:
            if "captured_ts_ns" in fix:
                recv_ns = fix["captured_ts_ns"]
            elif isinstance(fix.get("captured_utc"), str):
                recv_ns = _eval_sliced_rfc3339_to_ns(slice_rfc3339_tree(fix["captured_utc"]))
                if recv_ns is None:
                    errs.append(f"fixture {fp}: invalid captured_utc {fix['captured_utc']!r}")
            else:
                errs.append(f"fixture {fp}: missing captured_utc / captured_ts_ns (no fallback allowed)")
                recv_ns = None
            if recv_ns is not None:
                tree["fields"].append(("_received_ts_ns", t_tok("number", str(recv_ns))))
    return fix, tree, errs


# =============================================================================
# §3.2 3-Valued Kleene Guard Evaluator
# =============================================================================

def tokens_equal(a: dict[str, Any], b: dict[str, Any]) -> bool:
    if a["kind"] != b["kind"]:
        return False
    k = a["kind"]
    if k == "number":
        fa = parse_exact_decimal(str(a["value"]))
        fb = parse_exact_decimal(str(b["value"]))
        return fa is not None and fb is not None and fa == fb
    return a["value"] == b["value"]


def eval_guard(guard: dict[str, Any], node: dict[str, Any]) -> str:
    """Returns 'true' | 'false' | 'undecided' per §3.2 Kleene logic."""
    k = guard["kind"]
    if k == "always":
        return "true"
    if k == "equals":
        rk, rv = lookup_path(node, guard["path"])
        if rk in ("refused", "misplaced"):
            return "undecided"
        if rk == "absent":
            return "false"
        if rv["kind"] != "token":
            return "false"
        tok = rv["token"]
        gtok = guard["token"]
        if tok["kind"] != gtok["kind"]:
            return "false"
        if tok["kind"] == "number":
            fa, _ = parse_exact_decimal_with_extent(str(tok["value"]), max_exponent=guard.get("maxExponent"))
            fb, _ = parse_exact_decimal_with_extent(str(gtok["value"]), max_exponent=guard.get("maxExponent"))
            if fa is None or fb is None:
                return "undecided"
            return "true" if fa == fb else "false"
        return "true" if tok["value"] == gtok["value"] else "false"
    if k == "present":
        rk, _ = lookup_path(node, guard["path"])
        if rk in ("refused", "misplaced"):
            return "undecided"
        return "true" if rk == "node" else "false"
    if k == "absent":
        rk, _ = lookup_path(node, guard["path"])
        if rk in ("refused", "misplaced"):
            return "undecided"
        return "true" if rk == "absent" else "false"
    if k == "and":
        l = eval_guard(guard["left"], node)
        r = eval_guard(guard["right"], node)
        if l == "false" or r == "false":
            return "false"
        if l == "true" and r == "true":
            return "true"
        return "undecided"
    if k == "or":
        l = eval_guard(guard["left"], node)
        r = eval_guard(guard["right"], node)
        if l == "true" or r == "true":
            return "true"
        if l == "false" and r == "false":
            return "false"
        return "undecided"
    return "undecided"


# =============================================================================
# §3.5 & §6 Row Compiler + Dimensional Expr Type Checker
# =============================================================================

def check_scoped_name(obj: Any, ctx: str, errors: list[str]) -> None:
    if not isinstance(obj, dict) or set(obj.keys()) != {"registry", "code"}:
        errors.append(f"{ctx}: invalid ScopedName {obj!r}")
        return
    if not isinstance(obj["registry"], str) or not obj["registry"]:
        errors.append(f"{ctx}: empty ScopedName.registry")
    if not isinstance(obj["code"], str) or not obj["code"]:
        errors.append(f"{ctx}: empty ScopedName.code")


def check_passage(p: Any, doc_bytes_by_sha: dict[str, bytes], ctx: str, errors: list[str]) -> None:
    if not isinstance(p, dict) or set(p.keys()) != {"version", "span"}:
        errors.append(f"{ctx}: invalid Passage {p!r}")
        return
    ver = p["version"]
    span = p["span"]
    if not isinstance(ver, dict) or set(ver.keys()) != {"source", "digest"}:
        errors.append(f"{ctx}: invalid SourceVersion {ver!r}")
        return
    check_scoped_name(ver["source"], f"{ctx}.source", errors)
    sha = ver["digest"]
    if not isinstance(sha, str) or len(sha) != 64 or sha not in doc_bytes_by_sha:
        errors.append(f"{ctx}: unknown or invalid digest {sha!r}")
        return
    if not isinstance(span, dict) or set(span.keys()) != {"start", "stop"}:
        errors.append(f"{ctx}: invalid ByteSpan {span!r}")
        return
    a, b = span["start"], span["stop"]
    doc_len = len(doc_bytes_by_sha[sha])
    if not (isinstance(a, int) and isinstance(b, int) and 0 <= a < b <= doc_len):
        errors.append(f"{ctx}: out-of-range or empty ByteSpan [{a}, {b}) for doc len {doc_len}")


def check_path_segs(segs: Any, ctx: str, errors: list[str]) -> None:
    if not isinstance(segs, list):
        errors.append(f"{ctx}: path must be a list of typed segments")
        return
    for i, s in enumerate(segs):
        if not isinstance(s, dict):
            errors.append(f"{ctx}[{i}]: segment must be object")
        elif set(s.keys()) == {"key"}:
            if not isinstance(s["key"], str) or not s["key"]:
                errors.append(f"{ctx}[{i}]: empty key segment")
            elif "[*]" in s["key"] or "[0]" in s["key"]:
                errors.append(f"{ctx}[{i}]: legacy bracket hack in key {s['key']!r}")
        elif set(s.keys()) == {"index"}:
            if not isinstance(s["index"], int) or isinstance(s["index"], bool) or s["index"] < 0:
                errors.append(f"{ctx}[{i}]: invalid index segment {s['index']!r}")
        else:
            errors.append(f"{ctx}[{i}]: invalid segment keys {s!r}")


def check_guard_ast(g: Any, ctx: str, errors: list[str]) -> None:
    if not isinstance(g, dict) or "kind" not in g:
        errors.append(f"{ctx}: invalid Guard {g!r}")
        return
    k = g["kind"]
    if k == "always":
        return
    if k == "equals":
        check_path_segs(g.get("path"), f"{ctx}.path", errors)
        tok = g.get("token")
        if not isinstance(tok, dict) or tok.get("kind") not in ("text", "number", "bool", "null"):
            errors.append(f"{ctx}: invalid token {tok!r}")
    elif k in ("present", "absent"):
        check_path_segs(g.get("path"), f"{ctx}.path", errors)
    elif k in ("and", "or"):
        check_guard_ast(g.get("left"), f"{ctx}.left", errors)
        check_guard_ast(g.get("right"), f"{ctx}.right", errors)
    else:
        errors.append(f"{ctx}: unsupported Guard kind {k!r} (headerEquals forbidden in v4)")


def dim_atom(d: dict[str, Any] | None) -> tuple[Any, ...] | None:
    """Base dimension atom matching exact::unit::Shape (ratio & count are pure -> None)."""
    if d is None:
        return None
    k = d["kind"]
    if k in ("ratio", "count"):
        return None
    if k == "asset":
        a = d["asset"]
        return ("asset", a["registry"], a["code"])
    if k == "boundAsset":
        return ("boundAsset", d["binding"])
    if k in ("listingQuoteAsset", "listingBaseUnit"):
        raise ValueError(f"retired placeholder dimension {k!r} forbidden per settled §3.5")
    return (k,)


def shape_normalize(m: dict[tuple[Any, ...], int]) -> tuple[tuple[tuple[Any, ...], int], ...]:
    return tuple(sorted((k, v) for k, v in m.items() if v != 0))


def shape_mul(
    a: tuple[tuple[tuple[Any, ...], int], ...],
    b: tuple[tuple[tuple[Any, ...], int], ...],
) -> tuple[tuple[tuple[Any, ...], int], ...]:
    out = dict(a)
    for k, v in b:
        out[k] = out.get(k, 0) + v
    return shape_normalize(out)


def shape_div(
    a: tuple[tuple[tuple[Any, ...], int], ...],
    b: tuple[tuple[tuple[Any, ...], int], ...],
) -> tuple[tuple[tuple[Any, ...], int], ...]:
    out = dict(a)
    for k, v in b:
        out[k] = out.get(k, 0) - v
    return shape_normalize(out)


def unit_dim(u: dict[str, Any]) -> tuple[tuple[tuple[Any, ...], int], ...]:
    """Free abelian group shape of a stated numerator/denominator pair (1:1 exact::unit::Shape)."""
    m: dict[tuple[Any, ...], int] = {}
    num = dim_atom(u["numerator"])
    den = dim_atom(u.get("denominator"))
    if num is not None:
        m[num] = m.get(num, 0) + 1
    if den is not None:
        m[den] = m.get(den, 0) - 1
    return shape_normalize(m)


def check_scale(sc: Any, ctx: str, errors: list[str]) -> bool:
    if not isinstance(sc, dict) or not isinstance(sc.get("num"), int) or not isinstance(sc.get("den"), int) or sc["num"] <= 0 or sc["den"] <= 0:
        errors.append(f"{ctx}: §6 refusal — non-positive scale {sc!r}")
        return False
    return True


def check_unit(u: Any, ctx: str, errors: list[str]) -> bool:
    """Validate world.json asset UnitSpec."""
    if not isinstance(u, dict) or "numerator" not in u or "scale" not in u:
        errors.append(f"{ctx}: invalid UnitSpec")
        return False
    return check_scale(u["scale"], ctx, errors)


def check_dim_spec(dim: Any, ctx: str, errors: list[str]) -> bool:
    """Validate settled §3.5 number dimension spec (subject / assetSlot / stated)."""
    if not isinstance(dim, dict) or "kind" not in dim:
        errors.append(f"{ctx}: invalid dimension spec {dim!r}")
        return False
    dk = dim["kind"]
    if dk in ("subjectPrice", "subjectQuantity"):
        return True
    if dk == "stepField":
        if not isinstance(dim.get("field"), str) or not dim["field"]:
            errors.append(f"{ctx}: stepField missing field name")
            return False
        return True
    if dk == "subjectParameter":
        if not isinstance(dim.get("parameter"), str) or not dim["parameter"]:
            errors.append(f"{ctx}: subjectParameter missing parameter name")
            return False
        return True
    if dk == "legInstrumentPrice":
        if not isinstance(dim.get("instrumentSlot"), str) or not dim["instrumentSlot"]:
            errors.append(f"{ctx}: legInstrumentPrice missing instrumentSlot")
            return False
        return True
    if dk == "assetSlot":
        if not isinstance(dim.get("slot"), str) or not dim["slot"]:
            errors.append(f"{ctx}: assetSlot missing slot")
            return False
        return True
    if dk == "stated":
        if "numerator" not in dim:
            errors.append(f"{ctx}: stated dimension missing numerator")
            return False
        for part in (dim.get("numerator"), dim.get("denominator")):
            if part is not None and part.get("kind") in ("listingQuoteAsset", "listingBaseUnit", "contracts"):
                errors.append(f"{ctx}: §3.5 refusal — retired dimension {part.get('kind')!r} forbidden")
                return False
        return True
    errors.append(f"{ctx}: unknown dimension kind {dk!r}")
    return False


def dim_spec_shape(dim: dict[str, Any]) -> tuple[tuple[tuple[Any, ...], int], ...]:
    """Free commutative group Shape for settled §3.5 dimension spec."""
    dk = dim["kind"]
    if dk == "subjectPrice":
        return ((("subjectPrice",), 1),)
    if dk == "subjectQuantity":
        return ((("subjectQuantity",), 1),)
    if dk == "stepField":
        return ((("stepField", dim["field"]), 1),)
    if dk == "subjectParameter":
        return ((("subjectParameter", dim["parameter"]), 1),)
    if dk == "legInstrumentPrice":
        return ((("legInstrumentPrice", dim["instrumentSlot"]), 1),)
    if dk == "assetSlot":
        return ((("assetSlot", dim["slot"]), 1),)
    if dk == "stated":
        return unit_dim(dim)
    raise ValueError(f"unknown dimension kind {dk!r}")


def is_stated_shape(shape: tuple[tuple[tuple[Any, ...], int], ...]) -> bool:
    for atom, _ in shape:
        if atom[0] in ("subjectPrice", "subjectQuantity", "stepField", "subjectParameter", "legInstrumentPrice", "assetSlot"):
            return False
    return True


def is_enclosing_scope(binding_scope: int, target_scope: int, parent_of: dict[int, int]) -> bool:
    cur = target_scope
    while True:
        if cur == binding_scope:
            return True
        if cur == 0:
            return False
        if cur not in parent_of:
            return False
        cur = parent_of[cur]


def is_subject_price_dim(shape: tuple[tuple[tuple[Any, ...], int], ...]) -> bool:
    return shape == ((("subjectPrice",), 1),)


def is_subject_qty_dim(shape: tuple[tuple[tuple[Any, ...], int], ...]) -> bool:
    return shape == ((("subjectQuantity",), 1),)


def is_asset_slot_dim(shape: tuple[tuple[tuple[Any, ...], int], ...], slot: str = "asset") -> bool:
    return shape == ((("assetSlot", slot), 1),)


def compile_row(row: dict[str, Any], doc_bytes_by_sha: dict[str, bytes]) -> tuple[list[str], int]:
    """§6 Row Compiler: returns (refusal_errors, verified_passages_count)."""
    errors: list[str] = []
    passages_count = 0
    rid = row.get("rowId", {}).get("code", "<unknown>")

    check_scoped_name(row.get("rowId"), f"{rid}.rowId", errors)
    check_scoped_name(row.get("party"), f"{rid}.party", errors)
    check_scoped_name(row.get("reader"), f"{rid}.reader", errors)

    if "force" in row or any("force" in o for o in row.get("outputs") or []):
        errors.append(f"{rid}: derived `force` MUST NOT be stored on row")

    if not isinstance(row.get("version"), int) or row["version"] < 1:
        errors.append(f"{rid}: invalid version")
    if not isinstance(row.get("origin"), str) or not row["origin"]:
        errors.append(f"{rid}: empty origin")
    if not row.get("channels"):
        errors.append(f"{rid}: empty channels")
    if row.get("direction") not in ("received", "sent", "stated"):
        errors.append(f"{rid}: invalid direction {row.get('direction')!r}")
    if row.get("encoding", {}).get("kind") not in VALID_ENCODINGS:
        errors.append(f"{rid}: invalid encoding")
    if row.get("stratum") not in VALID_STRATA:
        errors.append(f"{rid}: invalid stratum")
    if row.get("revisionRule", {}).get("kind") not in VALID_REVISION:
        errors.append(f"{rid}: invalid revisionRule")

    check_guard_ast(row.get("guard"), f"{rid}.guard", errors)

    # §6 Rule 1: passages non-empty
    passages = row.get("passages") or []
    if not passages:
        errors.append(f"{rid}: §6 refusal — row has no passage")
    for idx, p in enumerate(passages):
        check_passage(p, doc_bytes_by_sha, f"{rid}.passages[{idx}]", errors)
        passages_count += 1

    # §11.1 emitsInSourceTimeOrder
    eisto = row.get("emitsInSourceTimeOrder")
    if eisto is not None:
        if not isinstance(eisto, dict) or "licensingPassage" not in eisto:
            errors.append(f"{rid}: invalid emitsInSourceTimeOrder")
        else:
            check_passage(eisto["licensingPassage"], doc_bytes_by_sha, f"{rid}.emitsInSourceTimeOrder.licensingPassage", errors)
            passages_count += 1

    # Groups (scope tree)
    groups = row.get("groups") or []
    parent_of: dict[int, int] = {}
    group_by_id: dict[int, dict[str, Any]] = {}
    for g in groups:
        gid = g.get("id")
        ps = g.get("parentScope")
        if not isinstance(gid, int) or gid < 1 or gid in group_by_id:
            errors.append(f"{rid}: invalid or duplicate group id {gid!r}")
            continue
        if ps != 0 and ps not in group_by_id:
            errors.append(f"{rid}: group {gid} parentScope {ps} not declared before child")
        group_by_id[gid] = g
        parent_of[gid] = ps
        check_path_segs(g.get("path"), f"{rid}.groups[{gid}].path", errors)
        pres = g.get("presence") or {}
        pk = pres.get("kind")
        if pk == "emptyWhenAbsent":
            check_passage(pres.get("licensingPassage"), doc_bytes_by_sha, f"{rid}.groups[{gid}].licensingPassage", errors)
            passages_count += 1
        elif pk not in ("required", "optional"):
            errors.append(f"{rid}.groups[{gid}]: invalid group presence {pres!r}")

    # Bindings
    bindings = row.get("bindings") or []
    for idx, b in enumerate(bindings):
        if b.get("id") != idx:
            errors.append(f"{rid}: binding[{idx}] id mismatch ({b.get('id')})")
        sc = b.get("scope")
        if sc != 0 and sc not in group_by_id:
            errors.append(f"{rid}: binding[{idx}] invalid scope {sc}")
        if b.get("presence") not in ("required", "optional"):
            errors.append(f"{rid}.bindings[{idx}]: invalid presence {b.get('presence')!r}")
        bk = b.get("kind") or {}
        kk = bk.get("kind")
        is_compound_instant = kk == "instant" and (bk.get("form") or {}).get("kind") in ("date", "dateTime")
        if is_compound_instant:
            if b.get("path") is not None:
                errors.append(f"{rid}.bindings[{idx}]: compound calendar instant must have path=null")
        else:
            check_path_segs(b.get("path"), f"{rid}.bindings[{idx}].path", errors)
        if kk == "key":
            if bk.get("nameKind") not in VALID_KINDS or not bk.get("registry"):
                errors.append(f"{rid}.bindings[{idx}]: invalid key binding {bk!r}")
        elif kk == "number":
            check_scale(bk.get("scale"), f"{rid}.bindings[{idx}].scale", errors)
            check_dim_spec(bk.get("dimension"), f"{rid}.bindings[{idx}].dimension", errors)
        elif kk == "count":
            pass
        elif kk == "instant":
            check_scoped_name(bk.get("clock"), f"{rid}.bindings[{idx}].clock", errors)
            prec = bk.get("precision", {}).get("stepNs", 0)
            if not isinstance(prec, int) or prec <= 0:
                errors.append(f"{rid}.bindings[{idx}]: §6 refusal — non-positive instant precision {prec!r}")
            form = bk.get("form") or {}
            fk = form.get("kind")
            if fk == "count":
                if not isinstance(form.get("stepNs"), int) or form["stepNs"] <= 0:
                    errors.append(f"{rid}.bindings[{idx}]: §6 refusal — non-positive count stepNs")
            elif fk not in ("date", "dateTime"):
                errors.append(f"{rid}.bindings[{idx}]: invalid instant form {form!r} (only count/date/dateTime allowed per §3.3)")
        elif kk == "text":
            pass
        elif kk == "flag":
            pass
        elif kk == "digest":
            pass
        elif kk == "choice":
            # §6 Rule 5: choice table cannot list a token twice!
            seen_toks: list[dict[str, Any]] = []
            for entry in bk.get("table") or []:
                tok = entry.get("token")
                if not isinstance(tok, dict):
                    errors.append(f"{rid}.bindings[{idx}]: malformed choice token")
                    continue
                if any(tokens_equal(tok, prev) for prev in seen_toks):
                    errors.append(f"{rid}.bindings[{idx}]: §6 refusal — duplicate token {tok!r} in choice table")
                seen_toks.append(tok)
        else:
            errors.append(f"{rid}.bindings[{idx}]: unknown binding kind {kk!r}")

    def check_binding_ref(bid: Any, target_scope: int, expected_kinds: set[str], allow_optional: bool, ctx: str, expected_name_kind: str | None = None, expected_sym_type: Any = None) -> dict[str, Any] | None:
        if not isinstance(bid, int) or bid < 0 or bid >= len(bindings):
            errors.append(f"{ctx}: §6 refusal — nonexistent binding {bid!r}")
            return None
        b = bindings[bid]
        if not is_enclosing_scope(b["scope"], target_scope, parent_of):
            errors.append(f"{ctx}: §6 refusal — binding {bid} (scope {b['scope']}) does not enclose scope {target_scope}")
        if not allow_optional and b["presence"] == "optional":
            errors.append(f"{ctx}: §6 refusal — required slot reads optional binding {bid}")
        bk = b["kind"]["kind"]
        if bk not in expected_kinds:
            errors.append(f"{ctx}: §6 refusal — binding {bid} has kind {bk!r}, expected {sorted(expected_kinds)}")
            return None
        if expected_name_kind is not None:
            if bk == "key" and b["kind"]["nameKind"] != expected_name_kind:
                errors.append(f"{ctx}: §6 refusal — key binding {bid} has nameKind {b['kind']['nameKind']!r}, expected {expected_name_kind!r}")
            elif bk == "choice" and b["kind"]["symbolType"] != {"name": expected_name_kind}:
                errors.append(f"{ctx}: §6 refusal — choice binding {bid} has symbolType {b['kind']['symbolType']!r}, expected name {expected_name_kind!r}")
        if expected_sym_type is not None and bk == "choice":
            if b["kind"]["symbolType"] != expected_sym_type:
                errors.append(f"{ctx}: §6 refusal — choice binding {bid} has symbolType {b['kind']['symbolType']!r}, expected {expected_sym_type!r}")
        return b

    # Validate compound calendar instant references (§3.3)
    for idx, b in enumerate(bindings):
        bk = b.get("kind") or {}
        if bk.get("kind") != "instant":
            continue
        form = bk.get("form") or {}
        fk = form.get("kind")
        if fk not in ("date", "dateTime"):
            continue
        sc = b["scope"]
        allow_opt = b["presence"] == "optional"
        for field in ("year", "month", "day"):
            check_binding_ref(form.get(field), sc, {"count"}, allow_opt, f"{rid}.bindings[{idx}].{field}")
        if fk == "dateTime":
            for field in ("hour", "minute"):
                check_binding_ref(form.get(field), sc, {"count"}, allow_opt, f"{rid}.bindings[{idx}].{field}")
            check_binding_ref(form.get("second"), sc, {"number", "count"}, allow_opt, f"{rid}.bindings[{idx}].second")
        off = form.get("offset") or {}
        ok_off = off.get("kind")
        if ok_off == "none":
            pass
        elif ok_off == "stated":
            if off.get("direction") not in ("ahead", "behind") or not isinstance(off.get("hours"), int) or not isinstance(off.get("minutes"), int):
                errors.append(f"{rid}.bindings[{idx}].offset: invalid stated offset {off!r}")
        elif ok_off == "fromMessage":
            check_binding_ref(off.get("direction"), sc, {"choice"}, allow_opt, f"{rid}.bindings[{idx}].offset.direction", expected_sym_type="direction")
            check_binding_ref(off.get("hours"), sc, {"count"}, allow_opt, f"{rid}.bindings[{idx}].offset.hours")
            check_binding_ref(off.get("minutes"), sc, {"count"}, allow_opt, f"{rid}.bindings[{idx}].offset.minutes")
        else:
            errors.append(f"{rid}.bindings[{idx}].offset: unknown offset kind {ok_off!r}")

    def check_name_slot(slot: Any, target_scope: int, name_kind: str, allow_optional: bool, ctx: str) -> None:
        if slot is None:
            if not allow_optional:
                errors.append(f"{ctx}: missing required name slot")
            return
        sk = slot.get("kind")
        if sk == "constName":
            if slot.get("nameKind") != name_kind:
                errors.append(f"{ctx}: constName kind {slot.get('nameKind')!r} != {name_kind!r}")
            check_scoped_name(slot.get("name"), ctx, errors)
        elif sk == "binding":
            check_binding_ref(slot.get("binding"), target_scope, {"key", "choice"}, allow_optional, ctx, expected_name_kind=name_kind)
        else:
            errors.append(f"{ctx}: invalid name slot {slot!r}")

    def check_sym_slot(slot: Any, target_scope: int, sym_type: str, allow_optional: bool, ctx: str) -> None:
        if slot is None:
            if not allow_optional:
                errors.append(f"{ctx}: missing required symbol slot")
            return
        sk = slot.get("kind")
        if sk == "constSymbol":
            if slot.get("symbolType") != sym_type:
                errors.append(f"{ctx}: constSymbol type {slot.get('symbolType')!r} != {sym_type!r}")
        elif sk == "binding":
            exp_kinds = {"choice", "flag"} if sym_type == "flag" else {"choice"}
            check_binding_ref(slot.get("binding"), target_scope, exp_kinds, allow_optional, ctx, expected_sym_type=sym_type)
        else:
            errors.append(f"{ctx}: invalid symbol slot {slot!r}")

    def check_text_slot(slot: Any, target_scope: int, allow_optional: bool, ctx: str) -> None:
        if slot is None:
            if not allow_optional:
                errors.append(f"{ctx}: missing required text slot")
            return
        sk = slot.get("kind")
        if sk == "constText":
            if not isinstance(slot.get("value"), str):
                errors.append(f"{ctx}: invalid constText")
        elif sk == "binding":
            check_binding_ref(slot.get("binding"), target_scope, {"text"}, allow_optional, ctx)
        else:
            errors.append(f"{ctx}: invalid text slot {slot!r}")

    def check_expr(expr: Any, target_scope: int, allow_optional: bool, ctx: str) -> tuple[tuple[tuple[Any, ...], int], ...] | None:
        """§6 Rule 4: exact free-abelian-group dimensional Expr type checker (1:1 exact::unit::Shape)."""
        if not isinstance(expr, dict) or "kind" not in expr:
            errors.append(f"{ctx}: invalid Expr {expr!r}")
            return None
        k = expr["kind"]
        if k == "const":
            v = expr.get("value")
            if not isinstance(v, dict) or not isinstance(v.get("num"), int) or not isinstance(v.get("den"), int) or v["den"] <= 0:
                errors.append(f"{ctx}: invalid rational const {v!r}")
            ok_sc = check_scale(expr.get("scale"), f"{ctx}.scale", errors)
            ok_dm = check_dim_spec(expr.get("dimension"), f"{ctx}.dimension", errors)
            if not (ok_sc and ok_dm):
                return None
            return dim_spec_shape(expr["dimension"])
        if k == "binding":
            b = check_binding_ref(expr.get("binding"), target_scope, {"number", "count"}, allow_optional, ctx)
            if b is None:
                return None
            if b["kind"]["kind"] == "count":
                return ()
            if not check_dim_spec(b["kind"].get("dimension"), f"{ctx}.dimension", errors):
                return None
            return dim_spec_shape(b["kind"]["dimension"])
        if k == "neg":
            return check_expr(expr.get("a"), target_scope, allow_optional, f"{ctx}.a")
        if k in ("add", "least", "greatest"):
            da = check_expr(expr.get("a"), target_scope, allow_optional, f"{ctx}.a")
            db = check_expr(expr.get("b"), target_scope, allow_optional, f"{ctx}.b")
            if da is not None and db is not None and da != db:
                errors.append(f"{ctx}: §6 refusal — {k} unequal dimensions {da} vs {db}")
                return None
            return da
        if k == "mul":
            da = check_expr(expr.get("a"), target_scope, allow_optional, f"{ctx}.a")
            db = check_expr(expr.get("b"), target_scope, allow_optional, f"{ctx}.b")
            if da is None or db is None:
                return None
            return shape_mul(da, db)
        if k == "ifLe":
            da = check_expr(expr.get("a"), target_scope, allow_optional, f"{ctx}.a")
            db = check_expr(expr.get("b"), target_scope, allow_optional, f"{ctx}.b")
            dw = check_expr(expr.get("whenLe"), target_scope, allow_optional, f"{ctx}.whenLe")
            do = check_expr(expr.get("otherwise"), target_scope, allow_optional, f"{ctx}.otherwise")
            if da is not None and db is not None and da != db:
                errors.append(f"{ctx}: §6 refusal — ifLe condition dimensions mismatch {da} vs {db}")
            if dw is not None and do is not None and dw != do:
                errors.append(f"{ctx}: §6 refusal — ifLe branch dimensions mismatch {dw} vs {do}")
                return None
            return dw
        if k == "round":
            if expr.get("mode") not in VALID_ROUNDING:
                errors.append(f"{ctx}: invalid rounding mode")
            q = expr.get("quantum")
            if not isinstance(q, dict) or q.get("num", 0) <= 0 or q.get("den", 0) <= 0:
                errors.append(f"{ctx}: §6 refusal — non-positive rounding quantum")
            return check_expr(expr.get("a"), target_scope, allow_optional, f"{ctx}.a")
        if k == "divOr":
            da = check_expr(expr.get("a"), target_scope, allow_optional, f"{ctx}.a")
            db = check_expr(expr.get("b"), target_scope, allow_optional, f"{ctx}.b")
            do = check_expr(expr.get("otherwise"), target_scope, allow_optional, f"{ctx}.otherwise")
            if da is None or db is None or do is None:
                return None
            quot = shape_div(da, db)
            if quot != do:
                errors.append(f"{ctx}: §6 refusal — divOr quotient dimension {quot} != otherwise {do}")
                return None
            return quot
        errors.append(f"{ctx}: unknown Expr kind {k!r}")
        return None

    # Coverage reading (§3.6)
    cov = row.get("coverage") or {}
    ck = cov.get("kind")
    if ck not in VALID_COVERAGE:
        errors.append(f"{rid}: invalid coverage kind {ck!r}")
    elif ck == "perSubscriptionSeq":
        check_binding_ref(cov.get("subKeyBinding"), 0, {"key"}, False, f"{rid}.coverage.subKeyBinding")
        check_binding_ref(cov.get("seqBinding"), 0, {"count"}, False, f"{rid}.coverage.seqBinding")
    elif ck == "perConnectionSeq":
        check_binding_ref(cov.get("seqBinding"), 0, {"count"}, False, f"{rid}.coverage.seqBinding")
    elif ck == "pagedToDecodedEnd":
        check_binding_ref(cov.get("cursorBinding"), 0, {"text"}, True, f"{rid}.coverage.cursorBinding")
    elif ck == "requestScopedStream":
        check_binding_ref(cov.get("reqIdBinding"), 0, {"key"}, False, f"{rid}.coverage.reqIdBinding")
        if cov.get("endGuard") is not None:
            check_guard_ast(cov["endGuard"], f"{rid}.coverage.endGuard", errors)
    elif ck == "snapshotAtClock":
        check_binding_ref(cov.get("clockBinding"), 0, {"text", "instant", "count"}, True, f"{rid}.coverage.clockBinding")

    # §6 Rule 1: outputs non-empty
    outputs = row.get("outputs") or []
    if not outputs:
        errors.append(f"{rid}: §6 refusal — row has no output")

    for oidx, out in enumerate(outputs):
        octx = f"{rid}.outputs[{oidx}]"
        sc = out.get("scope")
        if sc != 0 and sc not in group_by_id:
            errors.append(f"{octx}: invalid output scope {sc}")
            continue
        check_guard_ast(out.get("guard"), f"{octx}.guard", errors)

        # EntryKey non-empty (§6 Rule 1)
        ek = out.get("entryKey") or {}
        ek_bs = ek.get("bindings") or []
        if not ek.get("registry") or not ek_bs:
            errors.append(f"{octx}: §6 refusal — output has no entryKey")
        for kbid in ek_bs:
            check_binding_ref(kbid, sc, {"key", "count", "number", "instant", "text", "choice", "digest"}, False, f"{octx}.entryKey")
        if ek.get("statedTime") is not None:
            check_binding_ref(ek["statedTime"], sc, {"instant"}, True, f"{octx}.entryKey.statedTime")
        if ek.get("statedSeq") is not None:
            check_binding_ref(ek["statedSeq"], sc, {"count"}, True, f"{octx}.entryKey.statedSeq")
        if out.get("validTime") is not None:
            check_binding_ref(out["validTime"], sc, {"instant"}, True, f"{octx}.validTime")

        # Mechanism slots
        mech = out.get("mechanism") or {}
        mk = mech.get("kind")
        if mk not in VALID_MECH_KINDS:
            errors.append(f"{octx}: invalid mechanism kind {mk!r}")
        elif mk == "publisher":
            check_name_slot(mech.get("party"), sc, "party", False, f"{octx}.mech.party")
            check_name_slot(mech.get("quantity"), sc, "quantity", False, f"{octx}.mech.quantity")
        elif mk == "power":
            check_name_slot(mech.get("agreement"), sc, "agreement", False, f"{octx}.mech.agreement")
            check_name_slot(mech.get("provision"), sc, "agreement", False, f"{octx}.mech.provision")
        elif mk == "venue":
            check_name_slot(mech.get("listing"), sc, "agreement", False, f"{octx}.mech.listing")
        elif mk == "keeper":
            check_name_slot(mech.get("account"), sc, "agreement", False, f"{octx}.mech.account")
        elif mk == "issuer":
            check_name_slot(mech.get("source"), sc, "source", False, f"{octx}.mech.source")
        elif mk == "parties":
            check_name_slot(mech.get("agreement"), sc, "agreement", False, f"{octx}.mech.agreement")
        elif mk == "rail":
            check_name_slot(mech.get("agreement"), sc, "agreement", False, f"{octx}.mech.agreement")

        # Template slots (§5 & §6 Rules 3, 4, 6)
        tpl = out.get("template") or {}
        tk = tpl.get("kind")
        if tk not in VALID_TEMPLATES:
            errors.append(f"{octx}: invalid template kind {tk!r}")
            continue

        if tk == "report":
            dv = check_expr(tpl.get("value"), sc, False, f"{octx}.report.value")
            if dv is not None and not is_stated_shape(dv):
                errors.append(f"{octx}.report.value: §5 refusal — report value must carry stated dimension, got {dv}")
        elif tk == "fix":
            dv = check_expr(tpl.get("value"), sc, False, f"{octx}.fix.value")
            if dv is not None and not is_stated_shape(dv):
                errors.append(f"{octx}.fix.value: §5 refusal — fix value must carry stated dimension, got {dv}")
            check_sym_slot(tpl.get("basis"), sc, "basis", False, f"{octx}.fix.basis")
            if tpl.get("preliminary") is not None:
                check_sym_slot(tpl["preliminary"], sc, "flag", True, f"{octx}.fix.preliminary")
            if tpl.get("label") is not None:
                check_text_slot(tpl["label"], sc, True, f"{octx}.fix.label")
        elif tk == "bookSnapshot":
            check_name_slot(tpl.get("protocol"), sc, "protocol", False, f"{octx}.bookSnapshot.protocol")
            for side_name in ("bids", "asks"):
                ls = tpl.get(side_name) or {}
                gid = ls.get("group")
                # §6 Rule 6: list slot group MUST be a strict child of output scope!
                if gid not in group_by_id or group_by_id[gid]["parentScope"] != sc:
                    errors.append(f"{octx}.bookSnapshot.{side_name}: §6 refusal — list slot group {gid!r} is not a child of output scope {sc}")
                else:
                    dp = check_expr(ls.get("price"), gid, False, f"{octx}.bookSnapshot.{side_name}.price")
                    dq = check_expr(ls.get("quantity"), gid, False, f"{octx}.bookSnapshot.{side_name}.quantity")
                    if dp is not None and not is_subject_price_dim(dp):
                        errors.append(f"{octx}.bookSnapshot.{side_name}.price: §6 refusal — expected subjectPrice dim, got {dp}")
                    if dq is not None and not is_subject_qty_dim(dq):
                        errors.append(f"{octx}.bookSnapshot.{side_name}.quantity: §6 refusal — expected subjectQuantity dim, got {dq}")
        elif tk == "bookDelta":
            check_name_slot(tpl.get("protocol"), sc, "protocol", False, f"{octx}.bookDelta.protocol")
            check_sym_slot(tpl.get("side"), sc, "side", False, f"{octx}.bookDelta.side")
            dp = check_expr(tpl.get("price"), sc, False, f"{octx}.bookDelta.price")
            dq = check_expr(tpl.get("newQuantity"), sc, False, f"{octx}.bookDelta.newQuantity")
            if dp is not None and not is_subject_price_dim(dp):
                errors.append(f"{octx}.bookDelta.price: §6 refusal — expected subjectPrice dim, got {dp}")
            if dq is not None and not is_subject_qty_dim(dq):
                errors.append(f"{octx}.bookDelta.newQuantity: §6 refusal — expected subjectQuantity dim, got {dq}")
        elif tk == "trade":
            check_name_slot(tpl.get("protocol"), sc, "protocol", False, f"{octx}.trade.protocol")
            check_name_slot(tpl.get("trade"), sc, "occurrence", False, f"{octx}.trade.trade")
            check_sym_slot(tpl.get("aggressor"), sc, "side", False, f"{octx}.trade.aggressor")
            dp = check_expr(tpl.get("price"), sc, False, f"{octx}.trade.price")
            dq = check_expr(tpl.get("quantity"), sc, False, f"{octx}.trade.quantity")
            if dp is not None and not is_subject_price_dim(dp):
                errors.append(f"{octx}.trade.price: §6 refusal — expected subjectPrice dim, got {dp}")
            if dq is not None and not is_subject_qty_dim(dq):
                errors.append(f"{octx}.trade.quantity: §6 refusal — expected subjectQuantity dim, got {dq}")
        elif tk == "fill":
            check_name_slot(tpl.get("interest"), sc, "interest", False, f"{octx}.fill.interest")
            check_name_slot(tpl.get("account"), sc, "agreement", False, f"{octx}.fill.account")
            check_name_slot(tpl.get("route"), sc, "agreement", False, f"{octx}.fill.route")
            check_name_slot(tpl.get("liquidityRole"), sc, "role", False, f"{octx}.fill.liquidityRole")
            check_name_slot(tpl.get("trade"), sc, "occurrence", False, f"{octx}.fill.trade")
            dp = check_expr(tpl.get("price"), sc, False, f"{octx}.fill.price")
            dq = check_expr(tpl.get("quantity"), sc, False, f"{octx}.fill.quantity")
            if dp is not None and not is_subject_price_dim(dp):
                errors.append(f"{octx}.fill.price: §6 refusal — expected subjectPrice dim, got {dp}")
            if dq is not None and not is_subject_qty_dim(dq):
                errors.append(f"{octx}.fill.quantity: §6 refusal — expected subjectQuantity dim, got {dq}")
        elif tk == "interestStep":
            check_name_slot(tpl.get("interest"), sc, "interest", False, f"{octx}.interestStep.interest")
            check_name_slot(tpl.get("protocol"), sc, "protocol", False, f"{octx}.interestStep.protocol")
            check_name_slot(tpl.get("step"), sc, "step", False, f"{octx}.interestStep.step")
            if tpl.get("account") is not None:
                check_name_slot(tpl["account"], sc, "agreement", True, f"{octx}.interestStep.account")
            if tpl.get("causingAct") is not None:
                check_name_slot(tpl["causingAct"], sc, "occurrence", True, f"{octx}.interestStep.causingAct")
            for pidx, fitem in enumerate(tpl.get("fields") or []):
                check_name_slot(fitem.get("name"), sc, "quantity", False, f"{octx}.interestStep.fields[{pidx}].name")
                fv = fitem.get("value") or {}
                if fv.get("kind") in ("number", "optionalNumber"):
                    df = check_expr(fv.get("expr"), sc, fv.get("kind") == "optionalNumber", f"{octx}.interestStep.fields[{pidx}].expr")
                    if df is not None and fitem.get("name", {}).get("kind") == "constName":
                        fname = fitem["name"]["name"]["code"]
                        if df != ((("stepField", fname), 1),):
                            errors.append(f"{octx}.interestStep.fields[{pidx}]: §5 refusal — expected stepField({fname!r}), got {df}")
        elif tk == "listingTerms":
            for pidx, pitem in enumerate(tpl.get("parameters") or []):
                check_name_slot(pitem.get("name"), sc, "quantity", False, f"{octx}.listingTerms.parameters[{pidx}].name")
                pv = pitem.get("value") or {}
                pk = pv.get("kind")
                if pk in ("number", "optionalNumber"):
                    dp = check_expr(pv.get("expr"), sc, pk == "optionalNumber", f"{octx}.listingTerms.parameters[{pidx}].expr")
                    if dp is not None and pitem.get("name", {}).get("kind") == "constName":
                        pname = pitem["name"]["name"]["code"]
                        if dp != ((("subjectParameter", pname), 1),):
                            errors.append(f"{octx}.listingTerms.parameters[{pidx}]: §5 refusal — expected subjectParameter({pname!r}), got {dp}")
                elif pk == "flag":
                    check_sym_slot(pv.get("flag"), sc, "flag", False, f"{octx}.listingTerms.parameters[{pidx}].flag")
                elif pk == "optionalFlag":
                    check_sym_slot(pv.get("flag"), sc, "flag", True, f"{octx}.listingTerms.parameters[{pidx}].flag")
                elif pk == "asset":
                    check_name_slot(pv.get("asset"), sc, "asset", False, f"{octx}.listingTerms.parameters[{pidx}].asset")
                elif pk == "quantityName":
                    check_name_slot(pv.get("quantity"), sc, "quantity", False, f"{octx}.listingTerms.parameters[{pidx}].quantity")
            if tpl.get("tradingState") is not None:
                check_name_slot(tpl["tradingState"], sc, "state", True, f"{octx}.listingTerms.tradingState")
        elif tk == "posting":
            check_name_slot(tpl.get("term"), sc, "agreement", False, f"{octx}.posting.term")
            check_name_slot(tpl.get("asset"), sc, "asset", False, f"{octx}.posting.asset")
            check_name_slot(tpl.get("target"), sc, "quantity", False, f"{octx}.posting.target")
            da = check_expr(tpl.get("amount"), sc, False, f"{octx}.posting.amount")
            if da is not None and not is_asset_slot_dim(da, "asset"):
                errors.append(f"{octx}.posting.amount: §6 refusal — posting amount must have assetSlot(asset) dimension, got {da}")
            if tpl.get("resultingBalance") is not None:
                dr = check_expr(tpl["resultingBalance"], sc, True, f"{octx}.posting.resultingBalance")
                if dr is not None and not is_asset_slot_dim(dr, "asset"):
                    errors.append(f"{octx}.posting.resultingBalance: §6 refusal — resultingBalance must have assetSlot(asset) dimension, got {dr}")
        elif tk == "attestation":
            check_name_slot(tpl.get("projection"), sc, "quantity", False, f"{octx}.attestation.projection")
            check_name_slot(tpl.get("asset"), sc, "asset", False, f"{octx}.attestation.asset")
            check_name_slot(tpl.get("basis"), sc, "quantity", False, f"{octx}.attestation.basis")
            dv = check_expr(tpl.get("value"), sc, False, f"{octx}.attestation.value")
            if dv is not None and not is_stated_shape(dv):
                errors.append(f"{octx}.attestation.value: §5 refusal — attestation value must carry stated dimension, got {dv}")
        elif tk == "entitlement":
            for vidx, vitem in enumerate(tpl.get("values") or []):
                check_name_slot(vitem.get("name"), sc, "quantity", False, f"{octx}.entitlement.values[{vidx}].name")
                vv = vitem.get("value") or {}
                check_expr(vv.get("expr"), sc, vv.get("kind") == "optionalNumber", f"{octx}.entitlement.values[{vidx}].expr")
        elif tk == "versionIssued":
            check_binding_ref(tpl.get("versionDigest", {}).get("binding"), sc, {"digest"}, False, f"{octx}.versionIssued.versionDigest")
            check_binding_ref(tpl.get("effective", {}).get("binding"), sc, {"instant"}, False, f"{octx}.versionIssued.effective")
        elif tk == "ended":
            check_binding_ref(tpl.get("effective", {}).get("binding"), sc, {"instant"}, False, f"{octx}.ended.effective")
        elif tk == "transportNotice":
            check_text_slot(tpl.get("code"), sc, False, f"{octx}.transportNotice.code")
            check_text_slot(tpl.get("detail"), sc, False, f"{octx}.transportNotice.detail")

    return errors, passages_count


# =============================================================================
# §4 Total Evaluator
# =============================================================================

def read_binding(b: dict[str, Any], scope_node: dict[str, Any]) -> tuple[str, Any]:
    """§3.3 binding read: ('value', v) | ('absent', None) | ('unreadable', reason) | ('outside_the_set', tok) | ('refused', reason)."""
    rk, rv = lookup_path(scope_node, b["path"])
    if rk == "absent":
        return ("absent", None)
    if rk == "refused":
        return ("refused", rv)
    if rk == "misplaced":
        return ("unreadable", f"misplaced_at_{rv}")
    if rv["kind"] != "token":
        return ("unreadable", f"expected_token_got_{rv['kind']}")
    tok = rv["token"]
    tk, tv = tok["kind"], tok["value"]
    bk = b["kind"]
    kk = bk["kind"]

    if kk == "choice":
        for entry in bk["table"]:
            if tokens_equal(tok, entry["token"]):
                return ("value", entry["symbol"])
        return ("outside_the_set", tok)

    if tk == "null":
        # Strict §3.3: "Null is a token: a binding reads it only if it is a choice whose table lists it."
        return ("unreadable", "unexpected_null")

    if kk == "key":
        if tk in ("text", "number"):
            return ("value", {"registry": bk["registry"], "code": str(tv)})
        return ("unreadable", f"key_expected_text_or_number_got_{tk}")
    if kk == "number":
        if tk not in ("number", "text"):
            return ("unreadable", f"number_expected_number_or_text_got_{tk}")
        max_exp = bk.get("maxExponent")
        val, err_kind = parse_exact_decimal_with_extent(str(tv), max_exponent=max_exp)
        if val is None:
            return ("unreadable", f"{err_kind}:{tv!r}")
        sc = bk["scale"]
        return ("value", val * fractions.Fraction(sc["num"], sc["den"]))
    if kk == "count":
        if tk not in ("number", "text"):
            return ("unreadable", f"count_expected_number_or_text_got_{tk}")
        max_exp = bk.get("maxExponent")
        val, err_kind = parse_exact_decimal_with_extent(str(tv), max_exponent=max_exp)
        if val is None:
            return ("unreadable", f"{err_kind}:{tv!r}")
        if val.denominator != 1 or val < 0:
            return ("unreadable", f"count_not_nat:{tv!r}")
        return ("value", int(val))
    if kk == "instant":
        form = bk["form"]
        if form["kind"] == "count":
            if tk not in ("number", "text"):
                return ("unreadable", f"count_instant_expected_number_got_{tk}")
            val, err_kind = parse_exact_decimal_with_extent(str(tv), max_exponent=bk.get("maxExponent"))
            if val is None:
                return ("unreadable", f"{err_kind}:{tv!r}")
            ns_rat = val * fractions.Fraction(form["stepNs"], 1)
            if ns_rat.denominator != 1:
                return ("unreadable", f"not_whole:{tv!r}")
            return ("value", int(ns_rat))
        return ("unreadable", f"unknown_leaf_instant_form:{form!r}")
    if kk == "text":
        if tk != "text":
            return ("unreadable", f"text_expected_text_got_{tk}")
        return ("value", tv)
    if kk == "flag":
        if tk != "bool":
            return ("unreadable", f"flag_expected_bool_got_{tk}")
        return ("value", tv)
    if kk == "digest":
        if tk != "text" or len(tv) != 64 or any(c not in "0123456789abcdefABCDEF" for c in tv):
            return ("unreadable", f"invalid_digest:{tv!r}")
        return ("value", tv.lower())
    return ("unreadable", f"unknown_binding_kind:{kk}")


def eval_slot_expr(expr: dict[str, Any], bvals: dict[int, tuple[str, Any]], jobs: list[dict[str, Any]], ctx: str, allow_optional: bool) -> tuple[bool, fractions.Fraction | None]:
    k = expr["kind"]
    if k == "const":
        v = expr["value"]
        sc = expr["scale"]
        return True, fractions.Fraction(v["num"], v["den"]) * fractions.Fraction(sc["num"], sc["den"])
    if k == "binding":
        bid = expr["binding"]
        st, val = bvals[bid]
        if st == "value":
            return True, fractions.Fraction(val)
        if st == "absent" and allow_optional:
            return True, None
        jobs.append({"reason": f"expr_binding_{st}", "binding": bid, "detail": val, "ctx": ctx})
        return False, None
    if k == "neg":
        ok, a = eval_slot_expr(expr["a"], bvals, jobs, ctx, allow_optional)
        return (ok, -a if a is not None else None) if ok else (False, None)
    if k in ("add", "mul", "least", "greatest"):
        ok1, a = eval_slot_expr(expr["a"], bvals, jobs, ctx, allow_optional)
        ok2, b = eval_slot_expr(expr["b"], bvals, jobs, ctx, allow_optional)
        if not (ok1 and ok2):
            return False, None
        if a is None or b is None:
            return True, None
        if k == "add":
            return True, a + b
        if k == "mul":
            return True, a * b
        if k == "least":
            return True, min(a, b)
        return True, max(a, b)
    if k == "round":
        ok, a = eval_slot_expr(expr["a"], bvals, jobs, ctx, allow_optional)
        if not ok or a is None:
            return ok, None
        return True, round_apply(expr["mode"], to_frac(expr["quantum"]), a)
    if k == "ifLe":
        ok1, a = eval_slot_expr(expr["a"], bvals, jobs, ctx, allow_optional)
        ok2, b = eval_slot_expr(expr["b"], bvals, jobs, ctx, allow_optional)
        ok3, w = eval_slot_expr(expr["whenLe"], bvals, jobs, ctx, allow_optional)
        ok4, o = eval_slot_expr(expr["otherwise"], bvals, jobs, ctx, allow_optional)
        if not (ok1 and ok2 and ok3 and ok4):
            return False, None
        if a is None or b is None:
            return True, None
        return True, (w if a <= b else o)
    if k == "divOr":
        ok1, a = eval_slot_expr(expr["a"], bvals, jobs, ctx, allow_optional)
        ok2, b = eval_slot_expr(expr["b"], bvals, jobs, ctx, allow_optional)
        ok3, o = eval_slot_expr(expr["otherwise"], bvals, jobs, ctx, allow_optional)
        if not (ok1 and ok2 and ok3):
            return False, None
        if a is None or b is None or o is None:
            return True, None
        return True, (o if b == 0 else a / b)
    return False, None


def eval_establishes(
    rows: list[dict[str, Any]],
    origin: str,
    channel: str,
    direction: str,
    encoding_kind: str,
    tree: dict[str, Any],
) -> dict[str, Any]:
    """§4 total evaluator over one arrived record's §2 Tree."""
    candidates = [
        r for r in rows
        if r["origin"] == origin
        and channel in r["channels"]
        and r["direction"] == direction
        and r["encoding"]["kind"] == encoding_kind
    ]
    if not candidates:
        return {"matched_row": None, "assertions": [], "observations": [], "jobs": [{"reason": "no_row_reads_message"}]}

    matched: list[dict[str, Any]] = []
    undecided: list[str] = []
    for r in candidates:
        res = eval_guard(r["guard"], tree)
        if res == "true":
            matched.append(r)
        elif res == "undecided":
            undecided.append(r["rowId"]["code"])

    if undecided:
        return {"matched_row": None, "assertions": [], "observations": [], "jobs": [{"reason": "message_kind_undecided", "rows": undecided}]}
    if len(matched) == 0:
        return {"matched_row": None, "assertions": [], "observations": [], "jobs": [{"reason": "no_row_reads_message"}]}
    if len(matched) > 1:
        return {"matched_row": None, "assertions": [], "observations": [], "jobs": [{"reason": "several_rows_read_message", "rows": [r["rowId"]["code"] for r in matched]}]}

    row = matched[0]
    rid = row["rowId"]["code"]
    groups_by_parent: dict[int, list[dict[str, Any]]] = {}
    for g in row["groups"]:
        groups_by_parent.setdefault(g["parentScope"], []).append(g)
    bindings_by_scope: dict[int, list[dict[str, Any]]] = {}
    for b in row["bindings"]:
        bindings_by_scope.setdefault(b["scope"], []).append(b)
    outputs_by_scope: dict[int, list[dict[str, Any]]] = {}
    for o in row["outputs"]:
        outputs_by_scope.setdefault(o["scope"], []).append(o)

    assertions: list[dict[str, Any]] = []
    observations: list[dict[str, Any]] = []
    jobs: list[dict[str, Any]] = []

    def resolve_name(slot: dict[str, Any], bvals: dict[int, tuple[str, Any]], ojobs: list[dict[str, Any]], allow_opt: bool, ctx: str) -> tuple[bool, Any]:
        if slot["kind"] == "constName":
            return True, slot["name"]
        bid = slot["binding"]
        st, val = bvals[bid]
        if st == "value":
            return True, val
        if st == "absent" and allow_opt:
            return True, None
        ojobs.append({"row": rid, "binding": bid, "reason": st, "detail": val, "ctx": ctx})
        return False, None

    def resolve_sym(slot: dict[str, Any], bvals: dict[int, tuple[str, Any]], ojobs: list[dict[str, Any]], allow_opt: bool, ctx: str) -> tuple[bool, Any]:
        if slot["kind"] == "constSymbol":
            return True, slot["value"]
        bid = slot["binding"]
        st, val = bvals[bid]
        if st == "value":
            return True, val
        if st == "absent" and allow_opt:
            return True, None
        ojobs.append({"row": rid, "binding": bid, "reason": st, "detail": val, "ctx": ctx})
        return False, None

    def resolve_text(slot: dict[str, Any], bvals: dict[int, tuple[str, Any]], ojobs: list[dict[str, Any]], allow_opt: bool, ctx: str) -> tuple[bool, Any]:
        if slot["kind"] == "constText":
            return True, slot["value"]
        bid = slot["binding"]
        st, val = bvals[bid]
        if st == "value":
            return True, val
        if st == "absent" and allow_opt:
            return True, None
        ojobs.append({"row": rid, "binding": bid, "reason": st, "detail": val, "ctx": ctx})
        return False, None

    def resolve_group_items(g: dict[str, Any], parent_node: dict[str, Any]) -> tuple[bool, list[dict[str, Any]]]:
        rk, rv = lookup_path(parent_node, g["path"])
        pk = g["presence"]["kind"]
        if rk == "absent":
            if pk in ("emptyWhenAbsent", "optional"):
                return True, []
            jobs.append({"row": rid, "group": g["id"], "reason": "absent_required_group"})
            return False, []
        if rk in ("refused", "misplaced"):
            jobs.append({"row": rid, "group": g["id"], "reason": f"group_{rk}", "detail": rv})
            return False, []
        if rv["kind"] != "array":
            # Strict §3.3 & §4.4: null is a token, NEVER absent and NEVER an array!
            jobs.append({"row": rid, "group": g["id"], "reason": f"group_not_array:{rv['kind']}"})
            return False, []
        return True, rv["items"]

    def read_calendar_instant_binding(b: dict[str, Any], local_env: dict[int, tuple[str, Any]]) -> tuple[str, Any]:
        form = b["kind"]["form"]
        fk = form["kind"]
        off = form["offset"]
        req_ids = [form["year"], form["month"], form["day"]]
        if fk == "dateTime":
            req_ids.extend([form["hour"], form["minute"], form["second"]])
        if off["kind"] == "fromMessage":
            req_ids.extend([off["direction"], off["hours"], off["minutes"]])
        states = [local_env[cid] for cid in req_ids]
        if all(st == "absent" for st, _ in states):
            return ("absent", None)
        for st, val in states:
            if st != "value":
                return (st, val)
        y = local_env[form["year"]][1]
        mo = local_env[form["month"]][1]
        dy = local_env[form["day"]][1]
        hh = local_env[form["hour"]][1] if fk == "dateTime" else 0
        mm = local_env[form["minute"]][1] if fk == "dateTime" else 0
        ss = fractions.Fraction(local_env[form["second"]][1]) if fk == "dateTime" else fractions.Fraction(0)
        if off["kind"] == "none":
            odir, oh, om = "ahead", 0, 0
        elif off["kind"] == "stated":
            odir, oh, om = off["direction"], off["hours"], off["minutes"]
        else:
            odir = local_env[off["direction"]][1]
            oh = local_env[off["hours"]][1]
            om = local_env[off["minutes"]][1]
        ns, err = eval_calendar_instant(y, mo, dy, hh, mm, ss, odir, oh, om)
        if err is not None:
            return ("unreadable", err)
        return ("value", ns)

    root_env: dict[int, tuple[str, Any]] = {}

    def eval_scope(scope_id: int, scope_node: dict[str, Any], env: dict[int, tuple[str, Any]]) -> None:
        local_env = dict(env)
        scope_bindings = bindings_by_scope.get(scope_id, [])
        for b in scope_bindings:
            if b.get("path") is not None:
                local_env[b["id"]] = read_binding(b, scope_node)
        for b in scope_bindings:
            if b.get("path") is None:
                local_env[b["id"]] = read_calendar_instant_binding(b, local_env)
        if scope_id == 0:
            root_env.update(local_env)

        # Evaluate outputs belonging directly to this scope
        for oidx, out in enumerate(outputs_by_scope.get(scope_id, [])):
            og = eval_guard(out["guard"], scope_node)
            if og == "false":
                continue
            if og == "undecided":
                jobs.append({"row": rid, "output": oidx, "reason": "output_guard_undecided"})
                continue

            ojobs: list[dict[str, Any]] = []
            ok = True

            # Resolve mechanism
            mech = out["mechanism"]
            mk = mech["kind"]
            rmech: dict[str, Any] = {"kind": mk}
            if mk == "publisher":
                o1, p1 = resolve_name(mech["party"], local_env, ojobs, False, "mech.party")
                o2, p2 = resolve_name(mech["quantity"], local_env, ojobs, False, "mech.quantity")
                ok = ok and o1 and o2
                rmech.update({"party": p1, "quantity": p2})
            elif mk == "venue":
                o1, p1 = resolve_name(mech["listing"], local_env, ojobs, False, "mech.listing")
                ok = ok and o1
                rmech["listing"] = p1
            elif mk == "keeper":
                o1, p1 = resolve_name(mech["account"], local_env, ojobs, False, "mech.account")
                ok = ok and o1
                rmech["account"] = p1
            elif mk == "issuer":
                o1, p1 = resolve_name(mech["source"], local_env, ojobs, False, "mech.source")
                ok = ok and o1
                rmech["source"] = p1
            elif mk == "power":
                o1, p1 = resolve_name(mech["agreement"], local_env, ojobs, False, "mech.agreement")
                o2, p2 = resolve_name(mech["provision"], local_env, ojobs, False, "mech.provision")
                ok = ok and o1 and o2
                rmech.update({"agreement": p1, "provision": p2})
            elif mk in ("parties", "rail"):
                o1, p1 = resolve_name(mech["agreement"], local_env, ojobs, False, "mech.agreement")
                ok = ok and o1
                rmech["agreement"] = p1

            # Resolve entry key
            ek_vals = []
            for kbid in out["entryKey"]["bindings"]:
                st, val = local_env[kbid]
                if st != "value":
                    ojobs.append({"row": rid, "binding": kbid, "reason": st, "detail": val, "ctx": "entryKey"})
                    ok = False
                else:
                    ek_vals.append(val)
            for opt_k in ("statedTime", "statedSeq"):
                obid = out["entryKey"].get(opt_k)
                if obid is not None:
                    st, val = local_env[obid]
                    if st not in ("value", "absent"):
                        ojobs.append({"row": rid, "binding": obid, "reason": st, "detail": val, "ctx": opt_k})
                        ok = False
            if out.get("validTime") is not None:
                vbid = out["validTime"]
                st, val = local_env[vbid]
                if st not in ("value", "absent"):
                    ojobs.append({"row": rid, "binding": vbid, "reason": st, "detail": val, "ctx": "validTime"})
                    ok = False

            # Resolve template slots
            tpl = out["template"]
            tk = tpl["kind"]
            entry: dict[str, Any] = {"kind": tk}
            if tk == "report":
                o1, v1 = eval_slot_expr(tpl["value"], local_env, ojobs, "report.value", False)
                ok = ok and o1
                entry["value"] = v1
            elif tk == "fix":
                o1, v1 = eval_slot_expr(tpl["value"], local_env, ojobs, "fix.value", False)
                o2, v2 = resolve_sym(tpl["basis"], local_env, ojobs, False, "fix.basis")
                ok = ok and o1 and o2
                entry.update({"value": v1, "basis": v2, "preliminary": None, "label": None})
                if tpl.get("preliminary") is not None:
                    o3, v3 = resolve_sym(tpl["preliminary"], local_env, ojobs, True, "fix.preliminary")
                    ok = ok and o3
                    entry["preliminary"] = v3
                if tpl.get("label") is not None:
                    o4, v4 = resolve_text(tpl["label"], local_env, ojobs, True, "fix.label")
                    ok = ok and o4
                    entry["label"] = v4
            elif tk == "bookSnapshot":
                o0, pr = resolve_name(tpl["protocol"], local_env, ojobs, False, "bookSnapshot.protocol")
                ok = ok and o0
                entry["protocol"] = pr
                for side_name in ("bids", "asks"):
                    ls = tpl[side_name]
                    g = next(x for x in row["groups"] if x["id"] == ls["group"])
                    gok, items = resolve_group_items(g, scope_node)
                    ok = ok and gok
                    levels = []
                    if gok:
                        for item in items:
                            ienv = dict(local_env)
                            for cb in bindings_by_scope.get(g["id"], []):
                                ienv[cb["id"]] = read_binding(cb, item)
                            opx, px = eval_slot_expr(ls["price"], ienv, ojobs, f"{side_name}.price", False)
                            oqt, qt = eval_slot_expr(ls["quantity"], ienv, ojobs, f"{side_name}.quantity", False)
                            ok = ok and opx and oqt
                            if opx and oqt:
                                levels.append((px, qt))
                    entry[side_name] = levels
            elif tk == "bookDelta":
                o0, pr = resolve_name(tpl["protocol"], local_env, ojobs, False, "bookDelta.protocol")
                o1, sd = resolve_sym(tpl["side"], local_env, ojobs, False, "bookDelta.side")
                o2, px = eval_slot_expr(tpl["price"], local_env, ojobs, "bookDelta.price", False)
                o3, qt = eval_slot_expr(tpl["newQuantity"], local_env, ojobs, "bookDelta.newQuantity", False)
                ok = ok and o0 and o1 and o2 and o3
                entry.update({"protocol": pr, "side": sd, "price": px, "newQuantity": qt})
            elif tk == "trade":
                o0, pr = resolve_name(tpl["protocol"], local_env, ojobs, False, "trade.protocol")
                o1, tr = resolve_name(tpl["trade"], local_env, ojobs, False, "trade.trade")
                o2, ag = resolve_sym(tpl["aggressor"], local_env, ojobs, False, "trade.aggressor")
                o3, px = eval_slot_expr(tpl["price"], local_env, ojobs, "trade.price", False)
                o4, qt = eval_slot_expr(tpl["quantity"], local_env, ojobs, "trade.quantity", False)
                ok = ok and o0 and o1 and o2 and o3 and o4
                entry.update({"protocol": pr, "trade": tr, "aggressor": ag, "price": px, "quantity": qt})
            elif tk == "fill":
                o0, it = resolve_name(tpl["interest"], local_env, ojobs, False, "fill.interest")
                o1, ac = resolve_name(tpl["account"], local_env, ojobs, False, "fill.account")
                o2, rt = resolve_name(tpl["route"], local_env, ojobs, False, "fill.route")
                o3, lr = resolve_name(tpl["liquidityRole"], local_env, ojobs, False, "fill.liquidityRole")
                o4, tr = resolve_name(tpl["trade"], local_env, ojobs, False, "fill.trade")
                o5, px = eval_slot_expr(tpl["price"], local_env, ojobs, "fill.price", False)
                o6, qt = eval_slot_expr(tpl["quantity"], local_env, ojobs, "fill.quantity", False)
                ok = ok and o0 and o1 and o2 and o3 and o4 and o5 and o6
                entry.update({"interest": it, "account": ac, "route": rt, "liquidityRole": lr, "trade": tr, "price": px, "quantity": qt})
            elif tk == "interestStep":
                o0, it = resolve_name(tpl["interest"], local_env, ojobs, False, "interestStep.interest")
                o1, pr = resolve_name(tpl["protocol"], local_env, ojobs, False, "interestStep.protocol")
                o2, stp = resolve_name(tpl["step"], local_env, ojobs, False, "interestStep.step")
                ok = ok and o0 and o1 and o2
                fvals = {}
                for fi in tpl.get("fields") or []:
                    on, nm = resolve_name(fi["name"], local_env, ojobs, False, "interestStep.field.name")
                    fv = fi["value"]
                    ov, val = eval_slot_expr(fv["expr"], local_env, ojobs, "interestStep.field.val", fv["kind"] == "optionalNumber")
                    ok = ok and on and ov
                    if on:
                        fvals[nm["code"]] = val
                entry.update({"interest": it, "protocol": pr, "step": stp, "fields": fvals})
            elif tk == "listingTerms":
                pvals = {}
                for pi in tpl.get("parameters") or []:
                    on, nm = resolve_name(pi["name"], local_env, ojobs, False, "listingTerms.param.name")
                    pv = pi["value"]
                    pk = pv["kind"]
                    if pk in ("number", "optionalNumber"):
                        ov, val = eval_slot_expr(pv["expr"], local_env, ojobs, f"param.{nm}", pk == "optionalNumber")
                    elif pk in ("flag", "optionalFlag"):
                        ov, val = resolve_sym(pv["flag"], local_env, ojobs, pk == "optionalFlag", f"param.{nm}")
                    elif pk == "asset":
                        ov, val = resolve_name(pv["asset"], local_env, ojobs, False, f"param.{nm}")
                    elif pk == "quantityName":
                        ov, val = resolve_name(pv["quantity"], local_env, ojobs, False, f"param.{nm}")
                    else:
                        ov, val = False, None
                    ok = ok and on and ov
                    if on:
                        pvals[nm["code"]] = val
                tst = None
                if tpl.get("tradingState") is not None:
                    ot, tst = resolve_name(tpl["tradingState"], local_env, ojobs, True, "listingTerms.tradingState")
                    ok = ok and ot
                entry.update({"parameters": pvals, "tradingState": tst})
            elif tk == "posting":
                o0, tm = resolve_name(tpl["term"], local_env, ojobs, False, "posting.term")
                o1, as_ = resolve_name(tpl["asset"], local_env, ojobs, False, "posting.asset")
                o2, tg = resolve_name(tpl["target"], local_env, ojobs, False, "posting.target")
                o3, am = eval_slot_expr(tpl["amount"], local_env, ojobs, "posting.amount", False)
                ok = ok and o0 and o1 and o2 and o3
                rb_val = None
                if tpl.get("resultingBalance") is not None:
                    o4, rb_val = eval_slot_expr(tpl["resultingBalance"], local_env, ojobs, "posting.resultingBalance", True)
                    ok = ok and o4
                entry.update({"term": tm, "asset": as_, "target": tg, "amount": am, "resultingBalance": rb_val})
            elif tk == "attestation":
                o0, pj = resolve_name(tpl["projection"], local_env, ojobs, False, "attestation.projection")
                o1, as_ = resolve_name(tpl["asset"], local_env, ojobs, False, "attestation.asset")
                o2, bs = resolve_name(tpl["basis"], local_env, ojobs, False, "attestation.basis")
                o3, vl = eval_slot_expr(tpl["value"], local_env, ojobs, "attestation.value", False)
                ok = ok and o0 and o1 and o2 and o3
                entry.update({"projection": pj, "asset": as_, "basis": bs, "value": vl})
            elif tk == "entitlement":
                evals = {}
                for vi in tpl.get("values") or []:
                    on, nm = resolve_name(vi["name"], local_env, ojobs, False, "entitlement.name")
                    vv = vi["value"]
                    ov, val = eval_slot_expr(vv["expr"], local_env, ojobs, "entitlement.val", vv["kind"] == "optionalNumber")
                    ok = ok and on and ov
                    if on:
                        evals[nm["code"]] = val
                entry["values"] = evals
            elif tk == "versionIssued":
                st1, dig = local_env[tpl["versionDigest"]["binding"]]
                st2, eff = local_env[tpl["effective"]["binding"]]
                if st1 != "value":
                    ojobs.append({"row": rid, "reason": st1, "ctx": "versionDigest"})
                    ok = False
                if st2 != "value":
                    ojobs.append({"row": rid, "reason": st2, "ctx": "effective"})
                    ok = False
                entry.update({"versionDigest": dig, "effective": eff})
            elif tk == "ended":
                st1, eff = local_env[tpl["effective"]["binding"]]
                if st1 != "value":
                    ojobs.append({"row": rid, "reason": st1, "ctx": "ended.effective"})
                    ok = False
                entry["effective"] = eff
            elif tk == "transportNotice":
                o0, cd = resolve_text(tpl["code"], local_env, ojobs, False, "transportNotice.code")
                o1, dt = resolve_text(tpl["detail"], local_env, ojobs, False, "transportNotice.detail")
                ok = ok and o0 and o1
                entry.update({"code": cd, "detail": dt})

            if ok and not ojobs:
                assertions.append({
                    "row": rid,
                    "party": row["party"],
                    "mechanism": rmech,
                    "entryKey": {"registry": out["entryKey"]["registry"], "parts": ek_vals},
                    "entry": entry,
                })
            else:
                jobs.extend(ojobs)

        # Recurse into child groups that own outputs or further child groups (skip list-slot-only groups evaluated inside bookSnapshot!)
        list_slot_groups = set()
        for out in outputs_by_scope.get(scope_id, []):
            t = out["template"]
            if t["kind"] == "bookSnapshot":
                list_slot_groups.add(t["bids"]["group"])
                list_slot_groups.add(t["asks"]["group"])

        for g in groups_by_parent.get(scope_id, []):
            if g["id"] in list_slot_groups:
                continue
            gok, items = resolve_group_items(g, scope_node)
            if not gok:
                continue
            for item in items:
                eval_scope(g["id"], item, local_env)

    # Evaluate root scope + coverage readings (§4 Step 3)
    eval_scope(0, tree, {})

    cov = row["coverage"]
    ck = cov["kind"]
    if ck == "perSubscriptionSeq":
        s1, v1 = root_env[cov["subKeyBinding"]]
        s2, v2 = root_env[cov["seqBinding"]]
        if s1 == "value" and s2 == "value":
            observations.append({"kind": ck, "sub": v1, "seq": v2})
        else:
            jobs.append({"row": rid, "reason": "coverage_unreadable", "detail": (s1, s2)})
    elif ck == "perConnectionSeq":
        s2, v2 = root_env[cov["seqBinding"]]
        if s2 == "value":
            observations.append({"kind": ck, "seq": v2})
        else:
            jobs.append({"row": rid, "reason": "coverage_unreadable", "detail": s2})
    elif ck == "pagedToDecodedEnd":
        s1, v1 = root_env[cov["cursorBinding"]]
        if s1 in ("value", "absent"):
            observations.append({"kind": ck, "cursor": v1})
        else:
            jobs.append({"row": rid, "reason": "coverage_unreadable", "detail": s1})
    elif ck == "requestScopedStream":
        s1, v1 = root_env[cov["reqIdBinding"]]
        if s1 == "value":
            eg = eval_guard(cov["endGuard"], tree) if cov.get("endGuard") else "false"
            observations.append({"kind": ck, "reqId": v1, "ended": eg})
        else:
            jobs.append({"row": rid, "reason": "coverage_unreadable", "detail": s1})
    elif ck == "snapshotAtClock":
        s1, v1 = root_env[cov["clockBinding"]]
        if s1 in ("value", "absent"):
            observations.append({"kind": ck, "clock": v1})
        else:
            jobs.append({"row": rid, "reason": "coverage_unreadable", "detail": s1})
    elif ck != "none":
        observations.append({"kind": ck})

    return {"matched_row": rid, "assertions": assertions, "observations": observations, "jobs": jobs}


# =============================================================================
# §5 Whole-Registry Force Derivation (ZERO scopePrefix!)
# =============================================================================

def derive_force_whole_registry(
    party_code: str,
    mechanism: dict[str, Any],
    mech_writers_by_key: dict[tuple[str, str], str],
) -> tuple[str, str | None]:
    """Derives constitutive vs reportive per 2026-12-07-view-statement.md §5 (whole registry only)."""
    mk = mechanism["kind"]
    if mk == "stream":
        return "constitutive", None
    if mk == "publisher":
        writer = mechanism["party"]["code"]
        return ("constitutive" if party_code == writer else "reportive"), None
    slot = mechanism.get("listing") or mechanism.get("account") or mechanism.get("source") or mechanism.get("agreement")
    reg = slot["registry"]
    writer = mech_writers_by_key.get((mk, reg))
    if writer is None:
        return "reportive", f"no whole-registry writer established for ({mk}, {reg})"
    return ("constitutive" if party_code == writer else "reportive"), None


def can_establish_whole(cov: dict[str, Any]) -> bool:
    k = cov["kind"]
    if k in ("perSubscriptionSeq", "perConnectionSeq", "snapshotAtClock", "pagedToDecodedEnd", "requestResponse", "snapshotFile"):
        return True
    if k == "requestScopedStream":
        return cov.get("endGuard") is not None
    return False


# =============================================================================
# Exact Rational AmountExpr Evaluator (1:1 SemArb.World.Amount)
# =============================================================================

def to_frac(obj: dict[str, int]) -> fractions.Fraction:
    return fractions.Fraction(obj["num"], obj["den"])


def round_apply(mode: str, quantum: fractions.Fraction, x: fractions.Fraction) -> fractions.Fraction:
    assert quantum > 0
    s = x / quantum
    fl = math.floor(s)
    rem = s - fl
    if mode == "down":
        steps = fl
    elif mode == "up":
        steps = fl if rem == 0 else fl + 1
    elif mode == "halfUp":
        steps = fl if rem < fractions.Fraction(1, 2) else fl + 1
    elif mode == "halfEven":
        half = fractions.Fraction(1, 2)
        if rem < half:
            steps = fl
        elif rem > half:
            steps = fl + 1
        else:
            steps = fl if (fl % 2 == 0) else fl + 1
    else:
        raise ValueError(f"Unknown Rounding mode {mode}")
    return quantum * steps


def eval_amount_expr(expr: dict[str, Any], env: dict[str, fractions.Fraction]) -> fractions.Fraction:
    k = expr["kind"]
    if k == "const":
        return to_frac(expr["value"])
    if k == "input":
        nm = expr["name"]
        nk = nm["kind"]
        if nk == "slot":
            key = f"slot:{nm['slotId']}"
        elif nk == "param":
            key = f"param:{nm['paramName']}"
        elif nk == "stepField":
            key = f"stepField:{nm['fieldName']}"
        elif nk == "accountBalance":
            key = f"accountBalance:{nm['asset']['code']}"
        else:
            key = nk
        return env[key]
    if k == "add":
        return eval_amount_expr(expr["a"], env) + eval_amount_expr(expr["b"], env)
    if k == "mul":
        return eval_amount_expr(expr["a"], env) * eval_amount_expr(expr["b"], env)
    if k == "neg":
        return -eval_amount_expr(expr["a"], env)
    if k == "divOr":
        d = eval_amount_expr(expr["b"], env)
        return eval_amount_expr(expr["otherwise"], env) if d == 0 else eval_amount_expr(expr["a"], env) / d
    if k == "least":
        return min(eval_amount_expr(expr["a"], env), eval_amount_expr(expr["b"], env))
    if k == "greatest":
        return max(eval_amount_expr(expr["a"], env), eval_amount_expr(expr["b"], env))
    if k == "ifLe":
        if eval_amount_expr(expr["a"], env) <= eval_amount_expr(expr["b"], env):
            return eval_amount_expr(expr["whenLe"], env)
        return eval_amount_expr(expr["otherwise"], env)
    if k == "round":
        return round_apply(expr["mode"], to_frac(expr["quantum"]), eval_amount_expr(expr["a"], env))
    raise ValueError(f"Unsupported AmountExpr kind {k}")


def check_amount_expr_ast(expr: Any, ctx: str, errors: list[str]) -> None:
    if not isinstance(expr, dict) or "kind" not in expr:
        errors.append(f"{ctx}: invalid AmountExpr")
        return
    k = expr["kind"]
    if k == "const":
        v = expr.get("value")
        if not isinstance(v, dict) or not isinstance(v.get("num"), int) or not isinstance(v.get("den"), int) or v["den"] <= 0:
            errors.append(f"{ctx}: invalid rational const {v!r}")
    elif k == "input":
        if not isinstance(expr.get("name"), dict) or "kind" not in expr["name"]:
            errors.append(f"{ctx}: invalid input name")
    elif k in ("add", "mul", "least", "greatest"):
        check_amount_expr_ast(expr.get("a"), f"{ctx}.a", errors)
        check_amount_expr_ast(expr.get("b"), f"{ctx}.b", errors)
    elif k == "neg":
        check_amount_expr_ast(expr.get("a"), f"{ctx}.a", errors)
    elif k == "divOr":
        for sub in ("a", "b", "otherwise"):
            check_amount_expr_ast(expr.get(sub), f"{ctx}.{sub}", errors)
    elif k == "ifLe":
        for sub in ("a", "b", "whenLe", "otherwise"):
            check_amount_expr_ast(expr.get(sub), f"{ctx}.{sub}", errors)
    elif k == "round":
        if expr.get("mode") not in VALID_ROUNDING:
            errors.append(f"{ctx}: invalid rounding mode")
        q = expr.get("quantum")
        if not isinstance(q, dict) or q.get("num", 0) <= 0 or q.get("den", 0) <= 0:
            errors.append(f"{ctx}: non-positive Quantum")
        check_amount_expr_ast(expr.get("a"), f"{ctx}.a", errors)
    elif k == "overLegs":
        if expr.get("combine") not in VALID_LEG_COMBINE:
            errors.append(f"{ctx}: invalid LegCombine")
        check_amount_expr_ast(expr.get("body"), f"{ctx}.body", errors)
    else:
        errors.append(f"{ctx}: unknown AmountExpr kind {k!r}")


# =============================================================================
# §6 Compile Refusal & §7 Wrong-System Negative-Control Self-Tests
# =============================================================================

def run_negative_controls(
    rows: list[dict[str, Any]],
    row_by_code: dict[str, dict[str, Any]],
    doc_bytes_by_sha: dict[str, bytes],
) -> int:
    passed = 0
    F = fractions.Fraction

    # Control 1 (§6.1): row with no passage / no output / empty entryKey is refused
    r_np = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_np["passages"] = []
    assert any("no passage" in e for e in compile_row(r_np, doc_bytes_by_sha)[0])
    r_no = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_no["outputs"] = []
    assert any("no output" in e for e in compile_row(r_no, doc_bytes_by_sha)[0])
    r_nk = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_nk["outputs"][0]["entryKey"]["bindings"] = []
    assert any("no entryKey" in e for e in compile_row(r_nk, doc_bytes_by_sha)[0])
    passed += 1

    # Control 2 (§6.2): nonexistent binding / wrong kind / out-of-scope binding is refused
    r_ne = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_ne["outputs"][0]["template"]["price"] = {"kind": "binding", "binding": 999}
    assert any("nonexistent binding" in e for e in compile_row(r_ne, doc_bytes_by_sha)[0])
    r_os = copy.deepcopy(row_by_code["kalshi.ws_v2.orderbook_snapshot"])
    # Output is at scope 0; binding 4 is inside child group 1 -> must refuse!
    r_os["outputs"][0]["entryKey"]["bindings"].append(4)
    assert any("does not enclose" in e for e in compile_row(r_os, doc_bytes_by_sha)[0])
    passed += 1

    # Control 3 (§6.3): required slot reading optional binding is refused
    r_opt = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_opt["bindings"][5]["presence"] = "optional"  # yes_price
    assert any("required slot reads optional" in e for e in compile_row(r_opt, doc_bytes_by_sha)[0])
    passed += 1

    # Control 4 (§6.4): adding unequal dimensions or wrong slot dimension is refused
    r_dim = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    # Add price (USD/ct) + qty (ct) -> dimension mismatch!
    r_dim["outputs"][0]["template"]["price"] = {"kind": "add", "a": {"kind": "binding", "binding": 5}, "b": {"kind": "binding", "binding": 6}}
    assert any("unequal dimensions" in e for e in compile_row(r_dim, doc_bytes_by_sha)[0])
    passed += 1

    # Control 5 (§6.5): duplicate token in choice table is refused
    r_dup = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_dup["bindings"][4]["kind"]["table"].append({"token": {"kind": "text", "value": "yes"}, "symbol": "sell"})
    assert any("duplicate token" in e for e in compile_row(r_dup, doc_bytes_by_sha)[0])
    passed += 1

    # Control 6 (§6.6): list slot group not a child of output scope is refused
    r_ls = copy.deepcopy(row_by_code["kalshi.ws_v2.orderbook_snapshot"])
    r_ls["groups"][1]["parentScope"] = 1  # group 2 nested under group 1, NOT child of scope 0!
    assert any("not a child of output scope" in e for e in compile_row(r_ls, doc_bytes_by_sha)[0])
    passed += 1

    # Control 7 (§6.7): non-positive scale or precision is refused
    r_sc = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_sc["bindings"][5]["kind"]["scale"] = {"num": 0, "den": 1}
    assert any("non-positive scale" in e for e in compile_row(r_sc, doc_bytes_by_sha)[0])
    r_pr = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_pr["bindings"][7]["kind"]["precision"]["stepNs"] = 0
    assert any("non-positive instant precision" in e for e in compile_row(r_pr, doc_bytes_by_sha)[0])
    passed += 1

    # Control 8 (§4 & §7): ambiguous 2-row match emits 0 assertions and 1 job
    dup_rows = [row_by_code["kalshi.ws_v2.trade"], copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])]
    dup_rows[1]["rowId"] = {"registry": "semarb.rows", "code": "kalshi.ws_v2.trade_duplicate"}
    t_trade = json_text_to_tree(json.dumps({"type": "trade", "sid": 1, "seq": 1, "msg": {"market_ticker": "M", "trade_id": "T", "taker_side": "yes", "yes_price_dollars": "0.5300", "count_fp": "10", "ts_ms": 1700000000000}}))
    amb = eval_establishes(dup_rows, "kalshi", "kalshi/trade-api/ws/v2", "received", "json", t_trade)
    assert amb["assertions"] == [] and len(amb["jobs"]) == 1 and amb["jobs"][0]["reason"] == "several_rows_read_message"
    passed += 1

    # Control 9 (§3.2): Kleene 3-valued logic with Refused subtree
    ref_tree = t_obj([("type", t_refused("corrupt_field")), ("other", t_tok("text", "x"))])
    g_u = {"kind": "equals", "path": [{"key": "type"}], "token": {"kind": "text", "value": "trade"}}
    g_f = {"kind": "equals", "path": [{"key": "other"}], "token": {"kind": "text", "value": "y"}}
    g_t = {"kind": "equals", "path": [{"key": "other"}], "token": {"kind": "text", "value": "x"}}
    assert eval_guard(g_u, ref_tree) == "undecided"
    assert eval_guard({"kind": "and", "left": g_f, "right": g_u}, ref_tree) == "false"
    assert eval_guard({"kind": "or", "left": g_t, "right": g_u}, ref_tree) == "true"
    assert eval_guard({"kind": "and", "left": g_t, "right": g_u}, ref_tree) == "undecided"
    und = eval_establishes([row_by_code["kalshi.ws_v2.trade"]], "kalshi", "kalshi/trade-api/ws/v2", "received", "json", ref_tree)
    assert und["assertions"] == [] and und["jobs"][0]["reason"] == "message_kind_undecided"
    passed += 1

    # Control 10 (§7): unknown choice token opens outside_the_set job instead of defaulting
    t_bad_side = json_text_to_tree(json.dumps({"type": "trade", "sid": 1, "seq": 1, "msg": {"market_ticker": "M", "trade_id": "T", "taker_side": "maybe", "yes_price_dollars": "0.5300", "count_fp": "10", "ts_ms": 1700000000000}}))
    bad_ev = eval_establishes([row_by_code["kalshi.ws_v2.trade"]], "kalshi", "kalshi/trade-api/ws/v2", "received", "json", t_bad_side)
    assert bad_ev["assertions"] == [] and any(j["reason"] == "outside_the_set" for j in bad_ev["jobs"])
    passed += 1

    # Control 11 (§7): absent optional settlementPreliminaryFlag yields None (NEVER False!), and EVENT_TIER_2 daily MTM emits NO fix/tier1 output!
    _, t_pmus, _ = project_fixture_to_tree(FIXTURES_DIR / "polymarket-us" / "book_closed_tier1.json")
    ev_pm = eval_establishes(rows, "polymarket-us", "polymarket-us/v1/ws/markets", "received", "json", t_pmus)
    assert ev_pm["jobs"] == [] and len(ev_pm["assertions"]) == 2
    tier1_out = next(a for a in ev_pm["assertions"] if a["entry"]["kind"] == "listingTerms")
    assert tier1_out["entry"]["parameters"]["settlement_preliminary_flag"] is None
    _, t_mtm, _ = project_fixture_to_tree(FIXTURES_DIR / "polymarket-us" / "book_open_tier2_mtm.json")
    ev_mtm = eval_establishes(rows, "polymarket-us", "polymarket-us/v1/ws/markets", "received", "json", t_mtm)
    assert ev_mtm["jobs"] == [] and len(ev_mtm["assertions"]) == 1 and ev_mtm["assertions"][0]["entry"]["kind"] == "bookSnapshot"
    passed += 1

    # Control 12 (§3.3 / §8.2): multi-event Coinbase l2_data frame emits assertions for BOTH events in order!
    multi_cb = json_text_to_tree(json.dumps({
        "channel": "l2_data", "sequence_num": 9, "timestamp": "2026-12-07T04:00:00.123456Z",
        "events": [
            {"type": "snapshot", "product_id": "BTC-USD", "updates": [{"side": "bid", "price_level": "50000.50", "new_quantity": "1.25", "event_time": "2026-12-07T04:00:00.100000Z"}]},
            {"type": "update", "product_id": "ETH-USD", "updates": [{"side": "offer", "price_level": "1500.00", "new_quantity": "0", "event_time": "2026-12-07T04:00:00.120000Z"}]},
        ],
    }))
    _cb_sliced: list[tuple[str, dict[str, Any]]] = []
    for sp in CODEC_RFC3339_PATHS_BY_ORIGIN["coinbase"]:
        slice_tree_path_in_place(multi_cb, sp, _cb_sliced)
    ev_cb = eval_establishes(rows, "coinbase", "coinbase/advanced-trade/ws/public", "received", "json", multi_cb)
    assert ev_cb["jobs"] == [] and len(ev_cb["assertions"]) == 2
    assert ev_cb["assertions"][0]["mechanism"]["listing"]["code"] == "BTC-USD"
    assert ev_cb["assertions"][0]["entry"]["price"] == F(100001, 2)
    assert ev_cb["assertions"][1]["mechanism"]["listing"]["code"] == "ETH-USD"
    assert ev_cb["assertions"][1]["entry"]["newQuantity"] == F(0)
    passed += 1

    # Control 13 (§3.5 & §7): unit multiplier scales (Kalshi 1/1 -> $0.53 exact; Chainlink 1/10^18 -> exact USD) + exact decimal separation
    ev_tr = eval_establishes([row_by_code["kalshi.ws_v2.trade"]], "kalshi", "kalshi/trade-api/ws/v2", "received", "json", t_trade)
    assert ev_tr["jobs"] == [] and ev_tr["assertions"][0]["entry"]["price"] == F(53, 100)
    _, t_cl, _ = project_fixture_to_tree(FIXTURES_DIR / "sources" / "chainlink_streams_v3_report.json")
    ev_cl = eval_establishes(rows, "chainlink", "chainlink/streams", "received", "json", t_cl)
    assert ev_cl["jobs"] == [] and ev_cl["assertions"][0]["entry"]["value"] == F(378864, 100)
    t_dec = json_text_to_tree('{"a": 0.1, "b": 0.10000000000000001}')
    _, na = lookup_path(t_dec, [{"key": "a"}])
    _, nb = lookup_path(t_dec, [{"key": "b"}])
    assert na["token"]["value"] == "0.1" and nb["token"]["value"] == "0.10000000000000001"
    assert parse_exact_decimal(na["token"]["value"]) != parse_exact_decimal(nb["token"]["value"])
    # Duplicate JSON key per §2: preserved in object; path through duplicated key reads as refused
    # while sibling keys remain readable.
    t_dup_obj = json_text_to_tree('{"a": 1, "a": 2, "b": 3}')
    assert lookup_path(t_dup_obj, [{"key": "a"}])[0] == "refused"
    assert lookup_path(t_dup_obj, [{"key": "b"}]) == ("node", t_tok("number", "3"))
    passed += 1

    # Control 14 (§3.3 calendar arithmetic): range precedence, hour=24:00:00 end-of-day,
    # leap_second (60 <= s < 61), out_of_range:second (s >= 61), and sub-nanosecond too_fine!
    assert eval_calendar_instant(2026, 12, 7, 23, 59, F(59))[1] is None
    assert eval_calendar_instant(2026, 12, 7, 23, 59, F(60)) == (None, "leap_second")
    assert eval_calendar_instant(2026, 12, 7, 23, 59, F(60) + F(1, 10**10)) == (None, "leap_second")
    assert eval_calendar_instant(2026, 12, 7, 23, 59, F(61)) == (None, "out_of_range:second")
    assert eval_calendar_instant(2026, 12, 7, 0, 0, F(123456789, 10**9))[1] is None
    assert eval_calendar_instant(2026, 12, 7, 0, 0, F(1, 10**10)) == (None, "too_fine")
    # Hour 24:00:00 equals next day 00:00:00; hour 24 with non-zero minute/second is out_of_range:hour!
    ns_eod, err_eod = eval_calendar_instant(2026, 12, 7, 24, 0, F(0))
    ns_next, err_next = eval_calendar_instant(2026, 12, 8, 0, 0, F(0))
    assert err_eod is None and err_next is None and ns_eod == ns_next
    assert eval_calendar_instant(2026, 12, 7, 24, 1, F(0)) == (None, "out_of_range:hour")
    assert eval_calendar_instant(2026, 12, 7, 24, 0, F(1)) == (None, "out_of_range:hour")
    # Exact §3.3 range-check precedence: month -> day -> hour -> minute -> second -> offset_minutes
    assert eval_calendar_instant(2026, 13, 35, 25, 65, F(70), "ahead", 0, 75) == (None, "out_of_range:month")
    assert eval_calendar_instant(2026, 2, 30, 25, 65, F(70), "ahead", 0, 75) == (None, "out_of_range:day")
    assert eval_calendar_instant(2026, 12, 7, 25, 65, F(70), "ahead", 0, 75) == (None, "out_of_range:hour")
    assert eval_calendar_instant(2026, 12, 7, 23, 65, F(70), "ahead", 0, 75) == (None, "out_of_range:minute")
    assert eval_calendar_instant(2026, 12, 7, 23, 59, F(70), "ahead", 0, 75) == (None, "out_of_range:second")
    assert eval_calendar_instant(2026, 12, 7, 23, 59, F(60), "ahead", 0, 75) == (None, "out_of_range:offset_minutes")
    passed += 1

    # Control 15 (§3.3 strict null): JSON null on an optional non-choice binding opens a job (NEVER silent absent!)
    t_null_opt = json_text_to_tree(json.dumps({
        "subscriptionType": "SUBSCRIPTION_TYPE_MARKET_DATA",
        "marketData": {
            "marketSlug": "m1", "state": "MARKET_STATE_OPEN", "bids": [], "offers": [],
            "stats": {
                "settlementPriceCalculationMethod": "SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1",
                "settlementPx": {"value": "1.00"},
                "settlementPreliminaryFlag": None,
            },
        }
    }))
    ev_null = eval_establishes([row_by_code["pmus.ws_markets.book_and_stats"]], "polymarket-us", "polymarket-us/v1/ws/markets", "received", "json", t_null_opt)
    assert any(j["reason"] == "unreadable" and j["detail"] == "unexpected_null" for j in ev_null["jobs"])
    passed += 1

    # Control 16 (§3.5 exact::unit::Shape): assetSlot^2 refused for posting; subjectPrice^2 refused for trade;
    # divOr checks quotient == otherwise; ifLe & divOr evaluate!
    r_px2 = copy.deepcopy(row_by_code["kalshi.ws_v2.trade"])
    r_px2["outputs"][0]["template"]["price"] = {"kind": "mul", "a": {"kind": "binding", "binding": 5}, "b": {"kind": "binding", "binding": 5}}
    assert any("expected subjectPrice dim" in e for e in compile_row(r_px2, doc_bytes_by_sha)[0])
    r_usd2 = copy.deepcopy(row_by_code["kalshi.ws_v2.fill"])
    # Output 1 is keeper.posting (assetSlot(asset)); binding 6 is fee_cost (assetSlot(asset)). Multiplying -> assetSlot^2 MUST be refused!
    r_usd2["outputs"][1]["template"]["amount"] = {"kind": "mul", "a": {"kind": "binding", "binding": 6}, "b": {"kind": "binding", "binding": 6}}
    assert any("posting amount must have assetSlot(asset) dimension" in e for e in compile_row(r_usd2, doc_bytes_by_sha)[0])
    r_divbad = copy.deepcopy(row_by_code["kalshi.ws_v2.fill"])
    # assetSlot(asset) / subjectQuantity != assetSlot(asset) -> divOr otherwise mismatch MUST be refused!
    r_divbad["outputs"][1]["template"]["amount"] = {
        "kind": "divOr",
        "a": {"kind": "binding", "binding": 6},  # assetSlot(asset)
        "b": {"kind": "binding", "binding": 5},  # subjectQuantity
        "otherwise": {"kind": "binding", "binding": 6},  # assetSlot(asset) != quotient!
    }
    assert any("divOr quotient dimension" in e for e in compile_row(r_divbad, doc_bytes_by_sha)[0])
    ev_jobs: list[dict[str, Any]] = []
    pure_dim = {"kind": "stated", "numerator": {"kind": "ratio"}, "denominator": None}
    unit_sc = {"num": 1, "den": 1}
    ok_if, val_if = eval_slot_expr(
        {"kind": "ifLe", "a": {"kind": "const", "value": {"num": 1, "den": 1}, "scale": unit_sc, "dimension": pure_dim},
         "b": {"kind": "const", "value": {"num": 2, "den": 1}, "scale": unit_sc, "dimension": pure_dim},
         "whenLe": {"kind": "divOr", "a": {"kind": "const", "value": {"num": 6, "den": 1}, "scale": unit_sc, "dimension": pure_dim},
                    "b": {"kind": "const", "value": {"num": 3, "den": 1}, "scale": unit_sc, "dimension": pure_dim},
                    "otherwise": {"kind": "const", "value": {"num": 0, "den": 1}, "scale": unit_sc, "dimension": pure_dim}},
         "otherwise": {"kind": "const", "value": {"num": 9, "den": 1}, "scale": unit_sc, "dimension": pure_dim}},
        {}, ev_jobs, "ctrl16", False,
    )
    assert ok_if and val_if == F(2, 1) and not ev_jobs
    passed += 1

    # Control 17 (Zero sentinel assets, zero listing placeholders, zero privileged date-time layouts):
    est_raw_text = (ROWS_DIR / "establishes.json").read_text()
    world_raw_text = (ROWS_DIR / "world.json").read_text()
    for forbidden in ("base_asset", "listingQuoteAsset", "listingBaseUnit", '"kind": "contracts"', '"rfc3339"', '"unix"'):
        assert forbidden not in est_raw_text, f"forbidden token {forbidden!r} found in establishes.json"
    assert "base_asset" not in world_raw_text
    passed += 1

    # Control 18 (§3.2 & §3.3 positional numerals + per-binding maxExponent):
    # Positional notation (+1, 007, .5, 1., 03.787) accepted; plain-decimal (maxExponent=None) refuses
    # exponent mark as `malformed`; explicit maxExponent admits |e| <= N and refuses |e| > N as `beyond_form`;
    # guard equals(path, number) returns `undecided` when the frame's token is not a numeral under guard maxExponent.
    b_plain = {"id": 0, "name": "p", "scope": 0, "path": [{"key": "p"}], "presence": "required",
               "kind": {"kind": "number", "scale": {"num": 1, "den": 1},
                        "dimension": {"kind": "stated", "numerator": {"kind": "ratio"}, "denominator": None}}}
    for tok_s, exp_val in [("+1", F(1)), ("007", F(7)), (".5", F(1, 2)), ("1.", F(1)), ("03.787", F(3787, 1000)), ("-.25", F(-1, 4))]:
        st_pos, val_pos = read_binding(b_plain, t_obj([("p", t_tok("text", tok_s))]))
        assert st_pos == "value" and val_pos == exp_val, f"positional numeral {tok_s!r} failed: {(st_pos, val_pos)}"
    for bad_s in (".", "+", "-", "1_000", " 1", "1 "):
        st_bad, det_bad = read_binding(b_plain, t_obj([("p", t_tok("text", bad_s))]))
        assert st_bad == "unreadable" and str(det_bad).startswith("malformed:")
    st_plain, det_plain = read_binding(b_plain, t_obj([("p", t_tok("number", "1e2"))]))
    assert st_plain == "unreadable" and str(det_plain).startswith("malformed:")
    g_num_plain = {"kind": "equals", "path": [{"key": "p"}], "token": {"kind": "number", "value": "100"}}
    assert eval_guard(g_num_plain, t_obj([("p", t_tok("number", "1e2"))])) == "undecided"
    assert eval_guard({"kind": "equals", "path": [{"key": "p"}], "token": {"kind": "number", "value": "100"}, "maxExponent": 4},
                      t_obj([("p", t_tok("number", "1e2"))])) == "true"
    b_sci = copy.deepcopy(b_plain)
    b_sci["kind"]["maxExponent"] = 6
    st_ok, val_ok = read_binding(b_sci, t_obj([("p", t_tok("number", "1.5e6"))]))
    assert st_ok == "value" and val_ok == F(1500000, 1)
    st_hi, det_hi = read_binding(b_sci, t_obj([("p", t_tok("number", "1e7"))]))
    assert st_hi == "unreadable" and str(det_hi).startswith("beyond_form:")
    st_mal, det_mal = read_binding(b_sci, t_obj([("p", t_tok("text", "1e"))]))
    assert st_mal == "unreadable" and str(det_mal).startswith("malformed:")
    passed += 1

    # Control 19 (Strict UTF-8/ASCII refusal in binary projector, zero silent replacement):
    bad_sbe = struct.pack("<HHHHQQqQI", 32, 4, 1, 1, 1, 1, 0, 0, 2) + b"\xff\xfe"
    t_bad_utf8 = decode_binary_tree({"encoding": "sbe"}, bad_sbe)
    assert t_bad_utf8["kind"] == "refused" and str(t_bad_utf8.get("reason", "")).startswith("invalid_utf8:")
    passed += 1

    # Control 20 (§3.3 & §9 unbounded signed integer instants: year 0000 leap year, negative pre-1970,
    # post-2554 past 2^64, -00:00 offset 0, and negative count(stepNs)):
    ns_0000_02_29, err_0 = eval_calendar_instant(0, 2, 29, 0, 0, F(0))
    ns_0000_03_01, err_1 = eval_calendar_instant(0, 3, 1, 0, 0, F(0))
    assert err_0 is None and err_1 is None and ns_0000_02_29 is not None and ns_0000_03_01 is not None
    assert ns_0000_03_01 - ns_0000_02_29 == 86400 * 1_000_000_000
    assert eval_calendar_instant(1, 2, 29, 0, 0, F(0)) == (None, "out_of_range:day")
    ns_pre, err_pre = eval_calendar_instant(1969, 12, 31, 23, 59, F(595, 10), "behind", 0, 0)
    assert err_pre is None and ns_pre == -500_000_000
    ns_far, err_far = eval_calendar_instant(9999, 12, 31, 23, 59, F(59) + F(999999999, 10**9))
    assert err_far is None and ns_far is not None and ns_far > (1 << 64)
    b_cnt = {"id": 0, "name": "t", "scope": 0, "path": [{"key": "t"}], "presence": "required",
             "kind": {"kind": "instant", "clock": {"registry": "semarb.clocks", "code": "utc"},
                      "precision": {"stepNs": 1}, "form": {"kind": "count", "stepNs": 1_000_000_000}}}
    st_neg, val_neg = read_binding(b_cnt, t_obj([("t", t_tok("number", "-1.5"))]))
    assert st_neg == "value" and val_neg == -1_500_000_000
    passed += 1

    # Control 21 (§3.3 count(step) non-whole nanosecond refusal):
    b_cnt_ns = copy.deepcopy(b_cnt)
    b_cnt_ns["kind"]["form"]["stepNs"] = 1
    st_nw, det_nw = read_binding(b_cnt_ns, t_obj([("t", t_tok("number", "1.5"))]))
    assert st_nw == "unreadable" and str(det_nw).startswith("not_whole:")
    passed += 1

    # Control 22 (Strict §3.3 & §4.4 zero-fallback: JSON null on emptyWhenAbsent group opens a job,
    # and empty string "" on a codec date-time path refuses cleanly as rfc3339_syntax:empty):
    t_null_grp = json_text_to_tree(json.dumps({
        "type": "orderbook_snapshot", "sid": 1, "seq": 1,
        "msg": {"market_ticker": "M", "yes_dollars_fp": None, "no_dollars_fp": []},
    }))
    ev_ng = eval_establishes([row_by_code["kalshi.ws_v2.orderbook_snapshot"]], "kalshi", "kalshi/trade-api/ws/v2", "received", "json", t_null_grp)
    assert ev_ng["assertions"] == [] and any(j["reason"] == "group_not_array:token" for j in ev_ng["jobs"])
    t_empty_dt = json_text_to_tree(json.dumps({"timestamp": ""}))
    _empty_raws: list[tuple[str, dict[str, Any]]] = []
    slice_tree_path_in_place(t_empty_dt, ("timestamp",), _empty_raws)
    rk_ed, rv_ed = lookup_path(t_empty_dt, [{"key": "timestamp"}])
    assert rk_ed == "refused" and rv_ed == "rfc3339_syntax:empty"
    passed += 1

    return passed


def main() -> int:
    errors: list[str] = []

    # 1. Verify all whole issuer documents in manifest.json
    manifest = json.loads((SOURCES_DIR / "manifest.json").read_text())
    doc_bytes_by_sha: dict[str, bytes] = {}
    for entry in manifest["documents"]:
        fname = entry["file"]
        sha = entry["sha256"]
        if not fname.startswith(sha + "."):
            errors.append(f"SOURCE NOT SHA-NAMED: {fname}")
        p = SOURCES_DIR / fname
        if not p.exists():
            errors.append(f"SOURCE MISSING: {p}")
            continue
        raw = p.read_bytes()
        if hashlib.sha256(raw).hexdigest() != sha:
            errors.append(f"SOURCE SHA MISMATCH: {fname}")
        if len(raw) != entry["bytes"]:
            errors.append(f"SOURCE LEN MISMATCH: {fname}")
        doc_bytes_by_sha[sha] = raw

    # 2. Load and validate world.json (Schema v4 — ZERO scopePrefix, exact multiplier scales)
    world = json.loads((ROWS_DIR / "world.json").read_text())
    if "writerAttributions" in world:
        errors.append("world.json: legacy scopePrefix writerAttributions MUST be retired in v4")
    for idx, p in enumerate(world["parties"]):
        check_scoped_name(p["party"], f"world.parties[{idx}]", errors)
    for idx, a in enumerate(world["assets"]):
        check_scoped_name(a["asset"], f"world.assets[{idx}]", errors)
        check_unit(a["unit"], f"world.assets[{idx}].unit", errors)
    for idx, c in enumerate(world["clocks"]):
        check_scoped_name(c["clock"], f"world.clocks[{idx}]", errors)
        if c["precision"]["stepNs"] <= 0:
            errors.append(f"world.clocks[{idx}]: non-positive stepNs")

    world_passages = 0
    for idx, mg in enumerate(world["marginGroups"]):
        check_scoped_name(mg["group"], f"world.marginGroups[{idx}]", errors)
        check_passage(mg["passage"], doc_bytes_by_sha, f"world.marginGroups[{idx}].passage", errors)
        world_passages += 1

    protocol_steps_checked = 0
    for idx, proto in enumerate(world["protocols"]):
        check_scoped_name(proto["protocol"], f"world.protocols[{idx}]", errors)
        check_passage(proto["passage"], doc_bytes_by_sha, f"world.protocols[{idx}].passage", errors)
        world_passages += 1
        for sidx, st in enumerate(proto["steps"]):
            check_amount_expr_ast(st["validity"], f"world.protocols[{idx}].steps[{sidx}].validity", errors)
            for fidx, fld in enumerate(st.get("fields") or []):
                check_unit(fld["unit"], f"world.protocols[{idx}].steps[{sidx}].fields[{fidx}].unit", errors)
            wb = st.get("wireBinding")
            ctx = f"world.protocols[{idx}].steps[{sidx}].wireBinding"
            if not isinstance(wb, dict):
                errors.append(f"{ctx}: missing wireBinding")
            else:
                protocol_steps_checked += 1
                if wb.get("normalizedOp") not in VALID_NORMALIZED_OPS:
                    errors.append(f"{ctx}: invalid normalizedOp")
                if wb.get("writesLog") and wb.get("retryOnIndeterminateWrite"):
                    errors.append(f"{ctx}: log-writing step MUST NOT retry on indeterminate write")
                check_passage(wb.get("bindingPassage"), doc_bytes_by_sha, f"{ctx}.bindingPassage", errors)
                world_passages += 1

    prov_by_locator: dict[str, dict[str, Any]] = {}
    for idx, prov in enumerate(world["provisions"]):
        prov_by_locator[prov["id"]["locator"]] = prov
        check_scoped_name(prov["id"]["source"], f"world.provisions[{idx}].id.source", errors)
        check_passage(prov["passage"], doc_bytes_by_sha, f"world.provisions[{idx}].passage", errors)
        world_passages += 1
        for ap_idx, ap in enumerate(prov.get("additionalPassages") or []):
            check_passage(ap, doc_bytes_by_sha, f"world.provisions[{idx}].additionalPassages[{ap_idx}]", errors)
            world_passages += 1
        cond = prov["content"]["conduct"]
        if cond["kind"] == "pay":
            check_amount_expr_ast(cond["amount"], f"world.provisions[{idx}].amount", errors)
        elif cond["kind"] == "accept":
            check_amount_expr_ast(cond["shortfall"], f"world.provisions[{idx}].shortfall", errors)
        elif cond["kind"] == "fix":
            for f in ("valueRule", "discretionLo", "discretionHi"):
                check_amount_expr_ast(cond[f], f"world.provisions[{idx}].{f}", errors)
        elif cond["kind"] == "convert":
            check_amount_expr_ast(cond["cashPerUnit"], f"world.provisions[{idx}].cashPerUnit", errors)

    # §5 registryOwners + mechanismWriters (whole-registry only!)
    registry_owners: dict[str, str] = {}
    for idx, ro in enumerate(world.get("registryOwners") or []):
        reg = ro.get("registry")
        if not reg or reg in registry_owners:
            errors.append(f"world.registryOwners[{idx}]: empty or duplicate registry {reg!r}")
        else:
            registry_owners[reg] = ro["owner"]["code"]
        check_scoped_name(ro.get("owner"), f"world.registryOwners[{idx}].owner", errors)
        check_passage(ro.get("passage"), doc_bytes_by_sha, f"world.registryOwners[{idx}].passage", errors)
        world_passages += 1

    mech_writers_by_key: dict[tuple[str, str], str] = {}
    for idx, mw in enumerate(world.get("mechanismWriters") or []):
        if "scopePrefix" in mw:
            errors.append(f"world.mechanismWriters[{idx}]: scopePrefix forbidden per view-statement §5")
        mk, reg = mw.get("mechanismKind"), mw.get("registry")
        if reg not in registry_owners:
            errors.append(f"world.mechanismWriters[{idx}]: registry {reg!r} missing from registryOwners")
        key = (mk, reg)
        if key in mech_writers_by_key:
            errors.append(f"world.mechanismWriters[{idx}]: duplicate writer for {key}")
        mech_writers_by_key[key] = mw["writer"]["code"]
        check_scoped_name(mw.get("writer"), f"world.mechanismWriters[{idx}].writer", errors)
        check_passage(mw.get("passage"), doc_bytes_by_sha, f"world.mechanismWriters[{idx}].passage", errors)
        world_passages += 1

    # 3. Exact rational SpecTests #1-#8 (unchanged exact rational proofs)
    F = fractions.Fraction
    spec_checks = 0
    q1 = F(1, 1)
    assert round_apply("down", q1, F(1, 2)) == 0 and round_apply("up", q1, F(1, 2)) == 1
    assert round_apply("halfUp", q1, F(1, 2)) == 1 and round_apply("halfEven", q1, F(1, 2)) == 0
    assert round_apply("halfEven", q1, F(3, 2)) == 2 and round_apply("halfEven", q1, F(-3, 2)) == -2
    spec_checks += 1
    assert eval_amount_expr(prov_by_locator["Fee Schedule (2026-07-07) p.8 KXMVE Combo Maker Fee (M=2 -> 0.035)"]["content"]["conduct"]["amount"], {"fillPrice": F(1, 2), "fillQty": F(100)}) == F(88, 100)
    spec_checks += 1
    k_taker = prov_by_locator["Fee Schedule (2026-07-07) p.2 Taker Fee + Direct Member $0.0001 Accumulator"]["content"]["conduct"]["amount"]
    exact_fill = F(7, 100) * F(33, 100) * F(67, 100)
    pe, pc, chs = F(0), F(0), []
    for _ in range(3):
        c = eval_amount_expr(k_taker, {"fillPrice": F(33, 100), "fillQty": F(1), "fillMultiplier": F(1), "slot:0": pe, "slot:1": pc})
        chs.append(c); pe += exact_fill; pc += c
    assert chs == [F(155, 10000)] * 3 and pc == F(465, 10000)
    spec_checks += 1
    pm_taker = prov_by_locator["Standard Trading API Taker Fee (Theta=0.0695, Banker's Rounding Multi-Fill Cap)"]["content"]["conduct"]["amount"]
    assert eval_amount_expr(pm_taker, {"fillPrice": F(1, 2), "fillQty": F(100), "slot:0": F(0), "slot:1": F(0)}) == F(174, 100)
    spec_checks += 1
    assert eval_amount_expr(prov_by_locator["Combo Maker Fee (0.03 * C * P * (1-P))"]["content"]["conduct"]["amount"], {"fillPrice": F(1, 10), "fillQty": F(100)}) == F(27, 100)
    assert eval_amount_expr(prov_by_locator["Combo Taker Fee (C * P * [Theta*(1-P) + 0.06*(1-P)^4])"]["content"]["conduct"]["amount"], {"fillPrice": F(1, 10), "fillQty": F(100)}) == F(102, 100)
    spec_checks += 1
    ibkr_acc = prov_by_locator["IBKR ForecastEx & CME Event Full-Collateral Admission (AvailableFunds = EquityWithLoan - InitMargin)"]["content"]["conduct"]["shortfall"]
    assert eval_amount_expr(ibkr_acc, {"stepField:qty": F(10), "stepField:limitPrice": F(47, 100), "param:fee_per_contract": F(1, 100), "accountBalance:USD": F(480, 100)}) == F(0)
    assert eval_amount_expr(ibkr_acc, {"stepField:qty": F(10), "stepField:limitPrice": F(47, 100), "param:fee_per_contract": F(1, 100), "accountBalance:USD": F(479, 100)}) == F(1, 100)
    spec_checks += 1
    k_post_direct = prov_by_locator["Fee Rounding — Direct Member Per-Fill $0.0001 Signed Balance-Alignment & Capped Rebate Posting Transition"]["content"]["conduct"]["amount"]
    p_981, q_001, acc, tot = F(981, 1000), F(1, 100), F(0), F(0)
    for _ in range(200):
        nf = eval_amount_expr(k_post_direct, {"fillPrice": p_981, "fillQty": q_001, "fillMultiplier": F(1), "param:fee_coeff": F(7, 100), "param:revenue_sign": F(-1), "slot:0": acc})
        tf = round_apply("up", F(1, 1000000), F(7, 100) * q_001 * p_981 * (F(1) - p_981))
        rd = -(p_981 * q_001) - tf
        rf = rd - round_apply("down", F(1, 10000), rd)
        rb = round_apply("down", F(1, 10000), min(acc + rf, tf + rf))
        acc = acc + rf - rb
        tot += p_981 * q_001 + nf
    assert tot == F(198, 100)
    single_2 = eval_amount_expr(k_post_direct, {"fillPrice": p_981, "fillQty": F(2), "fillMultiplier": F(1), "param:fee_coeff": F(7, 100), "param:revenue_sign": F(-1), "slot:0": F(0)})
    assert F(2) * p_981 + single_2 == F(19647, 10000)
    k_post_fcm = prov_by_locator["Fee Rounding — FCM-Cleared Member Per-Fill $0.01 Signed Balance-Alignment & Capped Rebate Posting Transition"]["content"]["conduct"]["amount"]
    assert eval_amount_expr(k_post_fcm, {"fillPrice": F(55, 100), "fillQty": F(1, 10), "fillMultiplier": F(1), "param:fee_coeff": F(147, 1000), "param:revenue_sign": F(-1), "slot:0": F(0)}) == F(5, 1000)
    spec_checks += 1
    cb_fee = prov_by_locator["Coinbase Advanced Trade Spot & Derivatives Tiered Maker/Taker Fee Law (Transaction Summary Attested Rates)"]["content"]["conduct"]["amount"]
    assert eval_amount_expr(cb_fee, {"fillPrice": F(50000), "fillQty": F(1, 100), "param:tier_fee_rate": F(9, 1000)}) == F(45, 10)
    cde_margin = prov_by_locator["Coinbase Derivatives (CDE) Initial Margin Admission (Intraday vs Overnight Margin Window)"]["content"]["conduct"]["shortfall"]
    exact_id = F(1) * F(1, 100) * F(46825) * F(100079, 1000000)
    assert eval_amount_expr(cde_margin, {"stepField:qty": F(1), "param:contract_size": F(1, 100), "stepField:limitPrice": F(46825), "param:margin_rate": F(100079, 1000000), "accountBalance:USD": exact_id}) == F(0)
    spec_checks += 1

    # 4. Compile ALL v5 rows in establishes.json (§3.3, §3.5, §5, §6)
    est_doc = json.loads((ROWS_DIR / "establishes.json").read_text())
    if est_doc.get("schemaVersion") != 5:
        errors.append(f"establishes.json: expected schemaVersion=5, got {est_doc.get('schemaVersion')!r}")
    rows = est_doc["rows"]
    row_by_code: dict[str, dict[str, Any]] = {}
    est_passages = 0
    cannot_whole_rows: list[str] = []
    reportive_rows: set[str] = set()
    direct_pub_rows: set[str] = set()
    relayed_pub_rows: set[str] = set()

    for r in rows:
        rid = r["rowId"]["code"]
        if rid in row_by_code:
            errors.append(f"DUPLICATE rowId: {rid}")
        row_by_code[rid] = r
        comp_errs, pcnt = compile_row(r, doc_bytes_by_sha)
        errors.extend(comp_errs)
        est_passages += pcnt
        if not can_establish_whole(r["coverage"]):
            cannot_whole_rows.append(rid)

        # Whole-registry force check across every output template
        bmap = {b["id"]: b for b in r["bindings"]}
        for oidx, o in enumerate(r["outputs"]):
            m = o["mechanism"]
            mk = m["kind"]
            if mk == "publisher":
                pub = m["party"]["name"]["code"]
                if r["party"]["code"] == pub:
                    direct_pub_rows.add(rid)
                else:
                    relayed_pub_rows.add(rid)
                    reportive_rows.add(rid)
            elif mk != "stream":
                slot = m.get("listing") or m.get("account") or m.get("source") or m.get("agreement")
                reg = slot["name"]["registry"] if slot["kind"] == "constName" else bmap[slot["binding"]]["kind"]["registry"]
                f_val, f_err = derive_force_whole_registry(r["party"]["code"], {"kind": mk, "listing": {"registry": reg}}, mech_writers_by_key)
                if f_err:
                    errors.append(f"{rid}.outputs[{oidx}]: {f_err}")
                if f_val == "reportive":
                    reportive_rows.add(rid)

    if not direct_pub_rows or not relayed_pub_rows or reportive_rows != relayed_pub_rows:
        errors.append(f"DERIVED FORCE MISMATCH: direct={len(direct_pub_rows)} relayed={sorted(relayed_pub_rows)} reportive={sorted(reportive_rows)}")

    # 5. Evaluate ALL 119 fixtures through §2 Tree + §4 Total Evaluator (both declared & native channels!)
    enc_fixture_to_lean = {"json": "json", "sbe": "sbe", "tws_text": "twsText", "tws_proto": "twsProto", "binary": "binary"}
    fixture_files = sorted(FIXTURES_DIR.rglob("*.json"))
    matched_by_row: dict[str, set[str]] = {rid: set() for rid in row_by_code}
    total_assertions = 0

    for fp in fixture_files:
        rel = fp.relative_to(FIXTURES_DIR).with_suffix("").as_posix()
        fix, tree, perrs = project_fixture_to_tree(fp)
        errors.extend(perrs)
        enc_lean = enc_fixture_to_lean[fix["encoding"]]

        res = eval_establishes(rows, fix["origin"], fix["channel"], "received", enc_lean, tree)
        if res["matched_row"] is None or res["jobs"]:
            errors.append(f"FIXTURE {rel}: eval_establishes failed row={res['matched_row']!r} jobs={res['jobs']!r}")
            continue
        rid = res["matched_row"]
        matched_by_row[rid].add(rel)
        total_assertions += len(res["assertions"])

        # Verify whole-registry force derivation on every emitted assertion
        for a in res["assertions"]:
            f_val, f_err = derive_force_whole_registry(a["party"]["code"], a["mechanism"], mech_writers_by_key)
            if f_err:
                errors.append(f"FIXTURE {rel} ({rid}): {f_err}")

        # Verify native channel parity
        native_ch = row_by_code[rid]["channels"][-1]
        nres = eval_establishes(rows, fix["origin"], native_ch, "received", enc_lean, tree)
        if nres["matched_row"] != rid or nres["jobs"]:
            errors.append(f"FIXTURE {rel} on native channel {native_ch!r}: row={nres['matched_row']!r} jobs={nres['jobs']!r}")

    # Bidirectional linkage
    for rid, r in row_by_code.items():
        declared = set(r["fixtures"])
        actual = matched_by_row[rid]
        if not actual:
            errors.append(f"ROW {rid}: 0 archived fixtures matched")
        if declared != actual:
            errors.append(f"ROW {rid}: fixture mismatch declared={sorted(declared)} actual={sorted(actual)}")

    # 6. Run all 14 §6/§7 negative-control self-tests!
    neg_controls = 0
    if not errors:
        neg_controls = run_negative_controls(rows, row_by_code, doc_bytes_by_sha)

    if errors:
        print(f"FAILED with {len(errors)} errors:", file=sys.stderr)
        for e in errors[:50]:
            print("  -", e, file=sys.stderr)
        return 1

    print(
        f"OK: whole_issuer_docs={len(doc_bytes_by_sha)} "
        f"establishes_rows={len(rows)} "
        f"registry_owners={len(registry_owners)} "
        f"mechanism_writers={len(mech_writers_by_key)} "
        f"world_provisions={len(world['provisions'])} "
        f"world_protocols={len(world['protocols'])} "
        f"protocol_steps={protocol_steps_checked} "
        f"verified_passages={est_passages + world_passages} "
        f"fixtures={len(fixture_files)} "
        f"emitted_assertions={total_assertions} "
        f"reportive_derived={len(reportive_rows)} "
        f"direct_publishers={len(direct_pub_rows)} "
        f"non_whole_protocols={len(cannot_whole_rows)} "
        f"spec_tests={spec_checks} "
        f"negative_controls={neg_controls} "
        f"errors=0"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
