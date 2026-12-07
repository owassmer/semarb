#!/usr/bin/env python3
"""Canonical verifier for /Users/owenwassmer/dev/semarb/rows/ against Lean 4 contracts.

Zero external dependencies (Python 3 stdlib only). Checks 1:1 structural and semantic
alignment with:
  - lean/SemArb/World/Evidence.lean (Establishes, MatchClause, CoverageProtocol,
    EntityKeyBinding, InstantBinding, FieldBinding/FieldPresence, OutputTarget/OutputSpec,
    RevisionRule, OpenPremise, Passage, derived forceOf, derived canEstablishWhole)
  - lean/SemArb/World/Schema.lean   (PartySpec, AssetSpec, ClockSpec, MarginGroupSpec,
    ProtocolSpec, Provision, Conduct, UnitSpec, Quantum, PosDuration)
  - lean/SemArb/World/Amount.lean   (Rounding, LegCombine, ScalarExpr, Expr)
  - lean/SemArb/SpecTests.lean      (Exact rational evaluation of every sourced fee & funding law)

Also checks:
  - Every archived issuer document in evidence/sources/manifest.json (SHA-256 & byte length);
  - Every Passage [start, stop) byte span across establishes.json and world.json;
  - MECE unique classification (len(matches) == 1) and positive field/type soundness across
    all 75 real captured wire fixtures in evidence/fixtures/ (on both legacy & native channels);
  - Derived forceOf (never stored on rows): proves relayed external feeds derive `reportive`
    while authoritative venue/keeper/determiner records derive `constitutive`.
"""
from __future__ import annotations

import base64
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
ABSENT = object()

VALID_KINDS = {
    "party", "source", "agreement", "role", "asset", "clock", "protocol",
    "state", "step", "interest", "occurrence", "quantity", "marginGroup", "registry",
}
VALID_STRATA = {"recordObs", "corpusDecl", "defEq", "normConseq", "queryHyp"}
VALID_ENCODINGS = {"json", "sbe", "twsText", "twsProto", "binary"}
VALID_COVERAGE = {
    "perSubscriptionSeq", "perConnectionSeq", "snapshotAtClock", "pagedToDecodedEnd",
    "requestScopedStream", "requestResponse", "snapshotFile", "sampledKeepClass",
    "unsequencedBestEffort",
}
VALID_REVISION = {"appendOnly", "revisesByKey", "latestBySourceClock", "latestBySequence"}
VALID_OUTPUT_TARGETS = {
    "publisherReport", "powerExercise", "venueEntry", "railTransfer", "keeperPosting",
    "keeperAttestation", "keeperEntitlement", "issuerVersion", "partiesEvent",
    "coverageCheckpoint", "transportNotice",
}
VALID_LEGAL_RELATIONS = {"duty", "permission", "power", "immunity"}
VALID_CONDUCTS = {
    "pay", "keep", "trade", "accept", "hold", "move", "refrain", "entitle",
    "report", "fix", "convert", "halt", "bust", "liquidate", "amend", "terminate",
}
VALID_ROUNDING = {"down", "up", "halfUp", "halfEven"}
VALID_LEG_COMBINE = {"sum", "product", "least", "greatest"}
VALID_NORMALIZED_OPS = {"create", "cancel", "modify", "confirm", "preview"}


def can_establish_whole(cov: dict[str, Any]) -> bool:
    k = cov["kind"]
    if k in ("perSubscriptionSeq", "perConnectionSeq", "snapshotAtClock",
             "pagedToDecodedEnd", "requestResponse", "snapshotFile"):
        return True
    if k == "requestScopedStream":
        return cov.get("endMarker") is not None
    if k in ("sampledKeepClass", "unsequencedBestEffort"):
        return False
    raise ValueError(f"Unknown CoverageProtocol {k}")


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
    if not (isinstance(a, int) and isinstance(b, int) and 0 <= a <= b <= doc_len and b > a):
        errors.append(f"{ctx}: out-of-range or empty ByteSpan [{a}, {b}) for doc len {doc_len}")


def check_wire_val(v: Any, ctx: str, errors: list[str]) -> None:
    if not isinstance(v, dict) or "kind" not in v:
        errors.append(f"{ctx}: invalid WireValue {v!r}")
        return
    k = v["kind"]
    if k == "str" and isinstance(v.get("value"), str):
        return
    if k == "int" and isinstance(v.get("value"), int) and not isinstance(v.get("value"), bool):
        return
    if k == "bool" and isinstance(v.get("value"), bool):
        return
    if k == "rat" and isinstance(v.get("value"), dict):
        return
    errors.append(f"{ctx}: malformed WireValue {v!r}")


def unwrap_wire_val(v: dict[str, Any]) -> Any:
    return v["value"]


def check_match_clause(mc: Any, ctx: str, errors: list[str]) -> None:
    if not isinstance(mc, dict) or "kind" not in mc:
        errors.append(f"{ctx}: invalid MatchClause {mc!r}")
        return
    k = mc["kind"]
    if k == "always":
        return
    if k == "fieldEquals":
        if not isinstance(mc.get("path"), list):
            errors.append(f"{ctx}: fieldEquals.path must be list")
        check_wire_val(mc.get("expected"), f"{ctx}.expected", errors)
    elif k in ("fieldPresent", "fieldAbsent"):
        if not isinstance(mc.get("path"), list):
            errors.append(f"{ctx}: {k}.path must be list")
    elif k == "headerEquals":
        if not isinstance(mc.get("headerKey"), str) or not mc["headerKey"]:
            errors.append(f"{ctx}: headerEquals.headerKey empty")
        check_wire_val(mc.get("expected"), f"{ctx}.expected", errors)
    elif k in ("and", "or"):
        check_match_clause(mc.get("left"), f"{ctx}.left", errors)
        check_match_clause(mc.get("right"), f"{ctx}.right", errors)
    else:
        errors.append(f"{ctx}: unknown MatchClause kind {k!r}")


def get_path_parts(obj: Any, parts: list[str]) -> Any:
    if not parts:
        return obj
    cur = obj
    for idx, part in enumerate(parts):
        if part.endswith("[*]"):
            key = part[:-3]
            if not isinstance(cur, dict) or key not in cur:
                return ABSENT
            arr = cur[key]
            if not isinstance(arr, list):
                return ABSENT
            rest = parts[idx + 1:]
            if not rest:
                return arr
            return [get_path_parts(el, rest) for el in arr]
        if part.endswith("]") and "[" in part:
            key, idx_s = part[:-1].split("[", 1)
            if not isinstance(cur, dict) or key not in cur:
                return ABSENT
            arr = cur[key]
            i = int(idx_s)
            if not isinstance(arr, list) or i >= len(arr):
                return ABSENT
            cur = arr[i]
        else:
            if not isinstance(cur, dict) or part not in cur:
                return ABSENT
            cur = cur[part]
    return cur


def eval_match_clause(mc: dict[str, Any], payload: Any, bin_hdr: dict[str, Any] | None) -> bool:
    k = mc["kind"]
    if k == "always":
        return True
    if k == "fieldEquals":
        return get_path_parts(payload, mc["path"]) == unwrap_wire_val(mc["expected"])
    if k == "fieldPresent":
        v = get_path_parts(payload, mc["path"])
        return v is not ABSENT and v is not None
    if k == "fieldAbsent":
        v = get_path_parts(payload, mc["path"])
        return v is ABSENT or v is None
    if k == "headerEquals":
        if bin_hdr is None:
            return False
        return bin_hdr.get(mc["headerKey"]) == unwrap_wire_val(mc["expected"])
    if k == "and":
        return eval_match_clause(mc["left"], payload, bin_hdr) and eval_match_clause(mc["right"], payload, bin_hdr)
    if k == "or":
        return eval_match_clause(mc["left"], payload, bin_hdr) or eval_match_clause(mc["right"], payload, bin_hdr)
    raise ValueError(f"Unknown MatchClause {k}")


def check_wire_type(val: Any, wtype: str, allowed: list[Any] | None = None) -> tuple[bool, str]:
    if isinstance(val, list) and wtype not in ("array", "any"):
        if not val:
            return True, "empty_list"
        for el in val:
            if el is ABSENT:
                return False, "absent element in list projection"
            ok, msg = check_wire_type(el, wtype, allowed)
            if not ok:
                return False, msg
        return True, "ok"
    if val is None:
        return False, "unexpected null"
    if allowed and val not in allowed:
        return False, f"value {val!r} not in closed allowedValues {allowed!r}"
    if wtype == "any":
        return True, "ok"
    if wtype == "string":
        return (isinstance(val, str) and len(val) > 0), f"expected non-empty string, got {val!r}"
    if wtype == "string_allow_empty":
        return isinstance(val, str), f"expected string, got {val!r}"
    if wtype == "decimal_string":
        if not isinstance(val, str):
            return False, f"expected decimal_string, got {type(val).__name__}"
        try:
            decimal.Decimal(val)
            return True, "ok"
        except decimal.InvalidOperation:
            return False, f"invalid decimal_string {val!r}"
    if wtype == "decimal_or_number":
        if isinstance(val, bool):
            return False, f"expected decimal_or_number, got bool"
        if isinstance(val, (int, float)):
            return True, "ok"
        if isinstance(val, str):
            try:
                decimal.Decimal(val)
                return True, "ok"
            except decimal.InvalidOperation:
                return False, f"invalid decimal {val!r}"
        return False, f"expected decimal_or_number, got {type(val).__name__}"
    if wtype == "integer":
        return (isinstance(val, int) and not isinstance(val, bool)), f"expected integer, got {val!r}"
    if wtype == "number":
        return (isinstance(val, (int, float)) and not isinstance(val, bool)), f"expected number, got {val!r}"
    if wtype == "boolean":
        return isinstance(val, bool), f"expected boolean, got {val!r}"
    if wtype == "object":
        return isinstance(val, dict), f"expected object, got {type(val).__name__}"
    if wtype == "array":
        return isinstance(val, list), f"expected array, got {type(val).__name__}"
    if wtype == "rfc3339":
        if not isinstance(val, str):
            return False, f"expected rfc3339, got {type(val).__name__}"
        try:
            datetime.datetime.fromisoformat(val.replace("Z", "+00:00"))
            return True, "ok"
        except ValueError as e:
            return False, f"invalid rfc3339 {val!r}: {e}"
    if wtype in ("unix_s", "unix_ms", "unix_us"):
        return (isinstance(val, int) and not isinstance(val, bool) and val > 0), f"expected pos int {wtype}, got {val!r}"
    if wtype == "json_string":
        if not isinstance(val, str):
            return False, f"expected json_string, got {type(val).__name__}"
        try:
            json.loads(val)
            return True, "ok"
        except json.JSONDecodeError as e:
            return False, f"invalid inner JSON: {e}"
    return False, f"unknown wireType {wtype!r}"


def decode_binary_header(fixture: dict[str, Any]) -> dict[str, Any]:
    raw = base64.b64decode(fixture["payload_b64"])
    enc = fixture["encoding"]
    out: dict[str, Any] = {"raw_len": len(raw)}
    if enc == "sbe":
        if len(raw) >= 24:
            bl, tid, sch, ver = struct.unpack_from("<HHHH", raw, 0)
            sid, seq = struct.unpack_from("<QQ", raw, 8)
            out.update({"blockLength": bl, "templateId": tid, "schemaId": sch, "version": ver, "sid": sid, "seq": seq})
    elif enc == "tws_proto":
        if raw.endswith(b"\x00") and raw.count(b"\x00") == 2 and raw.split(b"\x00")[0].isdigit():
            parts = raw.decode("ascii", errors="replace").split("\x00")[:-1]
            out.update({"handshake": True, "serverVersion": int(parts[0]), "connectionTime": parts[1]})
        elif len(raw) >= 4:
            wmid = struct.unpack(">I", raw[:4])[0]
            out.update({"handshake": False, "wireMsgId": wmid, "canonicalMsgId": wmid - 200 if wmid > 200 else wmid, "isProtobuf": wmid > 200})
    elif enc == "tws_text":
        parts = raw.decode("ascii", errors="replace").split("\x00")
        if parts and parts[-1] == "":
            parts = parts[:-1]
        if len(parts) == 2 and parts[0].isdigit() and len(parts[1]) >= 15 and " " in parts[1]:
            out.update({"handshake": True, "serverVersion": int(parts[0]), "connectionTime": parts[1]})
        elif parts and parts[0].isdigit():
            out.update({"handshake": False, "msgId": int(parts[0]), "fields": parts})
    elif enc == "binary":
        if len(raw) >= 48 and fixture.get("channel") == "ntp/v4":
            li = (raw[0] >> 6) & 0x03
            vn = (raw[0] >> 3) & 0x07
            mode = raw[0] & 0x07
            stratum = raw[1]
            root_delay, root_disp = struct.unpack_from("!iI", raw, 4)
            orig_ts, recv_ts, xmit_ts = struct.unpack_from("!QQQ", raw, 24)
            out.update({
                "li": li,
                "version": vn,
                "mode": mode,
                "stratum": stratum,
                "rootDelay": root_delay,
                "rootDispersion": root_disp,
                "originTs": orig_ts,
                "receiveTs": recv_ts,
                "transmitTs": xmit_ts,
            })
    if "decoded_wire_fields" in fixture:
        for k, v in fixture["decoded_wire_fields"].items():
            out.setdefault(k, v)
    return out


# ---- Exact rational AmountExpr evaluator (1:1 SemArb.World.Amount) ----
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
        if key not in env:
            raise KeyError(f"Missing AmountExpr input {key}")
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
        q = to_frac(expr["quantum"])
        return round_apply(expr["mode"], q, eval_amount_expr(expr["a"], env))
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
        check_amount_expr_ast(expr.get("a"), f"{ctx}.a", errors)
        check_amount_expr_ast(expr.get("b"), f"{ctx}.b", errors)
        check_amount_expr_ast(expr.get("otherwise"), f"{ctx}.otherwise", errors)
    elif k == "ifLe":
        for sub in ("a", "b", "whenLe", "otherwise"):
            check_amount_expr_ast(expr.get(sub), f"{ctx}.{sub}", errors)
    elif k == "round":
        if expr.get("mode") not in VALID_ROUNDING:
            errors.append(f"{ctx}: invalid rounding mode {expr.get('mode')!r}")
        q = expr.get("quantum")
        if not isinstance(q, dict) or q.get("num", 0) <= 0 or q.get("den", 0) <= 0:
            errors.append(f"{ctx}: non-positive Quantum {q!r}")
        check_amount_expr_ast(expr.get("a"), f"{ctx}.a", errors)
    elif k == "overLegs":
        if expr.get("combine") not in VALID_LEG_COMBINE:
            errors.append(f"{ctx}: invalid LegCombine")
        check_amount_expr_ast(expr.get("body"), f"{ctx}.body", errors)
    else:
        errors.append(f"{ctx}: unknown AmountExpr kind {k!r}")


def derive_force(origin_code: str, target: dict[str, Any], row_id: str, attributions: list[dict[str, Any]]) -> str:
    """Realizes SemArb.World.forceOf: constitutive iff origin == writerOf(mechanism)."""
    tk = target["kind"]
    if tk == "publisherReport":
        writer = target["publisher"]["code"]
        return "constitutive" if origin_code == writer else "reportive"
    if tk in ("transportNotice", "coverageCheckpoint"):
        return "constitutive"
    mech_map = {
        "venueEntry": "venue",
        "powerExercise": "power",
        "partiesEvent": "power",
        "keeperPosting": "keeper",
        "keeperAttestation": "keeper",
        "keeperEntitlement": "keeper",
        "issuerVersion": "issuer",
    }
    mk = mech_map.get(tk)
    if mk is None:
        return "constitutive"
    if tk == "issuerVersion":
        src_code = target["source"]["code"]
        for a in attributions:
            if a["mechanismKind"] == "issuer" and src_code.startswith(a["scopePrefix"]):
                return "constitutive" if origin_code == a["writer"]["code"] else "reportive"
    for a in attributions:
        if a["mechanismKind"] == mk and (row_id.startswith(a["scopePrefix"]) or origin_code.startswith(a["scopePrefix"])):
            return "constitutive" if origin_code == a["writer"]["code"] else "reportive"
    return "reportive"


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
        actual_sha = hashlib.sha256(raw).hexdigest()
        if actual_sha != sha:
            errors.append(f"SOURCE SHA MISMATCH: {fname}")
        if len(raw) != entry["bytes"]:
            errors.append(f"SOURCE LEN MISMATCH: {fname}")
        doc_bytes_by_sha[sha] = raw

    # 2. Load and validate world.json (1:1 Schema.lean + Amount.lean)
    world = json.loads((ROWS_DIR / "world.json").read_text())
    for idx, p in enumerate(world["parties"]):
        check_scoped_name(p["party"], f"world.parties[{idx}]", errors)
    for idx, a in enumerate(world["assets"]):
        check_scoped_name(a["asset"], f"world.assets[{idx}]", errors)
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
            wb = st.get("wireBinding")
            ctx = f"world.protocols[{idx}].steps[{sidx}].wireBinding"
            if not isinstance(wb, dict):
                errors.append(f"{ctx}: missing required wireBinding metadata")
            else:
                protocol_steps_checked += 1
                if wb.get("normalizedOp") not in VALID_NORMALIZED_OPS:
                    errors.append(f"{ctx}: invalid normalizedOp {wb.get('normalizedOp')!r}")
                wl = wb.get("writesLog")
                rw = wb.get("retryOnIndeterminateWrite")
                if not isinstance(wl, bool) or not isinstance(rw, bool):
                    errors.append(f"{ctx}: writesLog and retryOnIndeterminateWrite must be bool")
                elif wl and rw:
                    errors.append(f"{ctx}: log-writing step MUST NOT set retryOnIndeterminateWrite=true")
                tr = wb.get("transport")
                if not isinstance(tr, str) or not tr:
                    errors.append(f"{ctx}: missing transport")
                elif tr == "http1_tls":
                    if not isinstance(wb.get("httpMethod"), str) or not wb["httpMethod"]:
                        errors.append(f"{ctx}: http1_tls requires non-empty httpMethod")
                    if not isinstance(wb.get("pathTemplate"), str) or not wb["pathTemplate"]:
                        errors.append(f"{ctx}: http1_tls requires non-empty pathTemplate")
                elif tr == "tws_tcp":
                    if not isinstance(wb.get("twsMsgKind"), str) or not wb["twsMsgKind"]:
                        errors.append(f"{ctx}: tws_tcp requires non-empty twsMsgKind")
                check_passage(wb.get("bindingPassage"), doc_bytes_by_sha, f"{ctx}.bindingPassage", errors)
                world_passages += 1

    prov_by_locator: dict[str, dict[str, Any]] = {}
    for idx, prov in enumerate(world["provisions"]):
        loc = prov["id"]["locator"]
        prov_by_locator[loc] = prov
        check_scoped_name(prov["id"]["source"], f"world.provisions[{idx}].id.source", errors)
        check_passage(prov["passage"], doc_bytes_by_sha, f"world.provisions[{idx}].passage", errors)
        for ap_idx, ap in enumerate(prov.get("additionalPassages") or []):
            check_passage(ap, doc_bytes_by_sha, f"world.provisions[{idx}].additionalPassages[{ap_idx}]", errors)
        content = prov["content"]
        if content["relation"] not in VALID_LEGAL_RELATIONS:
            errors.append(f"world.provisions[{idx}]: invalid LegalRelation")
        cond = content["conduct"]
        if cond["kind"] not in VALID_CONDUCTS:
            errors.append(f"world.provisions[{idx}]: invalid Conduct {cond['kind']!r}")
        if cond["kind"] == "pay":
            check_amount_expr_ast(cond["amount"], f"world.provisions[{idx}].amount", errors)
        elif cond["kind"] == "accept":
            check_amount_expr_ast(cond["shortfall"], f"world.provisions[{idx}].shortfall", errors)
        elif cond["kind"] == "fix":
            for f in ("valueRule", "discretionLo", "discretionHi"):
                check_amount_expr_ast(cond[f], f"world.provisions[{idx}].{f}", errors)
        elif cond["kind"] == "convert":
            check_amount_expr_ast(cond["cashPerUnit"], f"world.provisions[{idx}].cashPerUnit", errors)

    # 3. Exact rational evaluation against SpecTests.lean & primary fee tables
    F = fractions.Fraction
    spec_checks = 0
    # 3a. Rounding ties (SpecTests.rounding_ties_exact)
    q1 = F(1, 1)
    assert round_apply("down", q1, F(1, 2)) == 0
    assert round_apply("up", q1, F(1, 2)) == 1
    assert round_apply("halfUp", q1, F(1, 2)) == 1
    assert round_apply("halfEven", q1, F(1, 2)) == 0
    assert round_apply("halfEven", q1, F(3, 2)) == 2
    assert round_apply("down", q1, F(-1, 2)) == -1
    assert round_apply("up", q1, F(-1, 2)) == 0
    assert round_apply("halfUp", q1, F(-1, 2)) == 0
    assert round_apply("halfEven", q1, F(-1, 2)) == 0
    assert round_apply("halfEven", q1, F(-3, 2)) == -2
    spec_checks += 1

    # 3b. Kalshi KXMVE combo maker: 100 @ $0.50 = $0.88 (SpecTests.kalshi_kxmve_combo_maker_100_at_50c)
    k_kxmve = prov_by_locator["Fee Schedule (2026-07-07) p.8 KXMVE Combo Maker Fee (M=2 -> 0.035)"]["content"]["conduct"]["amount"]
    assert eval_amount_expr(k_kxmve, {"fillPrice": F(1, 2), "fillQty": F(100)}) == F(88, 100)
    spec_checks += 1

    # 3c. Kalshi $0.0001 centicent 3-fill accumulator @ $0.33 (SpecTests.kalshi_centicent_accumulator_three_fills)
    k_taker = prov_by_locator["Fee Schedule (2026-07-07) p.2 Taker Fee + Direct Member $0.0001 Accumulator"]["content"]["conduct"]["amount"]
    exact_fill = F(7, 100) * F(1) * F(33, 100) * F(67, 100)
    prior_e, prior_c = F(0), F(0)
    charges = []
    for _ in range(3):
        ch = eval_amount_expr(k_taker, {"fillPrice": F(33, 100), "fillQty": F(1), "fillMultiplier": F(1), "slot:0": prior_e, "slot:1": prior_c})
        charges.append(ch)
        prior_e += exact_fill
        prior_c += ch
    assert charges == [F(155, 10000), F(155, 10000), F(155, 10000)]
    assert prior_c == F(465, 10000) == round_apply("up", F(1, 10000), prior_e)
    spec_checks += 1

    # 3d. PMUS straight taker 100 @ $0.50 = $1.74 & 3-fill banker's cap-down ($0.01, $0.00, $0.01 = $0.02)
    pm_taker = prov_by_locator["Standard Trading API Taker Fee (Theta=0.0695, Banker's Rounding Multi-Fill Cap)"]["content"]["conduct"]["amount"]
    assert eval_amount_expr(pm_taker, {"fillPrice": F(1, 2), "fillQty": F(100), "slot:0": F(0), "slot:1": F(0)}) == F(174, 100)
    # Construct fill with exact fee = $0.006 (e.g., qty=100*6/1000 / (0.0695*0.25)) -> test multi-fill cap logic
    exact_p_f = F(6, 1000)
    q_for_006 = exact_p_f / (F(695, 10000) * F(1, 4))
    pe, pc = F(0), F(0)
    pm_ch = []
    for _ in range(3):
        ch = eval_amount_expr(pm_taker, {"fillPrice": F(1, 2), "fillQty": q_for_006, "slot:0": pe, "slot:1": pc})
        pm_ch.append(ch)
        pe += exact_p_f
        pc += ch
    assert pm_ch == [F(1, 100), F(0), F(1, 100)] and pc == F(2, 100)
    spec_checks += 1

    # 3e. PMUS combo maker (100 @ $0.10 = $0.27) & combo taker (100 @ $0.10 = $1.02) from fees.md
    pm_cm = prov_by_locator["Combo Maker Fee (0.03 * C * P * (1-P))"]["content"]["conduct"]["amount"]
    assert eval_amount_expr(pm_cm, {"fillPrice": F(1, 10), "fillQty": F(100)}) == F(27, 100)
    pm_ct = prov_by_locator["Combo Taker Fee (C * P * [Theta*(1-P) + 0.06*(1-P)^4])"]["content"]["conduct"]["amount"]
    assert eval_amount_expr(pm_ct, {"fillPrice": F(1, 10), "fillQty": F(100)}) == F(102, 100)
    assert eval_amount_expr(pm_ct, {"fillPrice": F(1, 5), "fillQty": F(100)}) == F(160, 100)
    spec_checks += 1

    # 3f. ForecastEx ($0.01/ct) & CME Event Contract ($0.02/ct) + IBKR whatIf funding (SpecTests.ibkr_forecastex_and_cme_funding_exact)
    fx_fee = prov_by_locator["ForecastEx Transaction Fee ($0.01/contract each side)"]["content"]["conduct"]["amount"]
    cme_fee = prov_by_locator["CME Event Contracts via IBKR ($0.02/contract Fee)"]["content"]["conduct"]["amount"]
    ibkr_acc = prov_by_locator["IBKR ForecastEx & CME Event Full-Collateral Admission (AvailableFunds = EquityWithLoan - InitMargin)"]["content"]["conduct"]["shortfall"]
    assert eval_amount_expr(fx_fee, {"fillQty": F(10)}) == F(10, 100)
    assert eval_amount_expr(cme_fee, {"fillQty": F(5)}) == F(10, 100)
    # 10 @ $0.47 + $0.01 = $4.80 exact; admitted at $4.80 (shortfall == 0), refused at $4.79 (shortfall == +0.01)
    assert eval_amount_expr(ibkr_acc, {"stepField:qty": F(10), "stepField:limitPrice": F(47, 100), "param:fee_per_contract": F(1, 100), "accountBalance:USD": F(480, 100)}) == F(0)
    assert eval_amount_expr(ibkr_acc, {"stepField:qty": F(10), "stepField:limitPrice": F(47, 100), "param:fee_per_contract": F(1, 100), "accountBalance:USD": F(479, 100)}) == F(1, 100)
    # 5 @ $0.60 + $0.02 = $3.10 exact
    assert eval_amount_expr(ibkr_acc, {"stepField:qty": F(5), "stepField:limitPrice": F(60, 100), "param:fee_per_contract": F(2, 100), "accountBalance:USD": F(310, 100)}) == F(0)
    spec_checks += 1

    # 3g. Kalshi direct-member $0.0001 signed balance-alignment + capped-rebate posting transition
    #     (Sierra $0.981 200 x 0.01 ct witness: $1.9800 total debit vs $1.9647 single-fill debit)
    #     and Kalshi FCM $0.01 worked examples from docs.kalshi.com/getting_started/fee_rounding.md.
    k_post_direct = prov_by_locator[
        "Fee Rounding — Direct Member Per-Fill $0.0001 Signed Balance-Alignment & Capped Rebate Posting Transition"
    ]["content"]["conduct"]["amount"]
    p_981 = F(981, 1000)
    q_001 = F(1, 100)
    acc = F(0)
    total_debit = F(0)
    for _ in range(200):
        env_fill = {
            "fillPrice": p_981,
            "fillQty": q_001,
            "fillMultiplier": F(1),
            "param:fee_coeff": F(7, 100),
            "param:revenue_sign": F(-1),
            "slot:0": acc,
        }
        net_fee = eval_amount_expr(k_post_direct, env_fill)
        # Per-fill: trade_fee=$0.000014, aligned_change=-$0.009900, rounding_fee=$0.000076,
        # gross_fee=$0.000090 < $0.000100 => rebate=$0 on every single fill!
        trade_fee = round_apply("up", F(1, 1000000), F(7, 100) * q_001 * p_981 * (F(1) - p_981))
        raw_delta = -(p_981 * q_001) - trade_fee
        aligned = round_apply("down", F(1, 10000), raw_delta)
        rounding_fee = raw_delta - aligned
        gross_fee = trade_fee + rounding_fee
        rebate = round_apply("down", F(1, 10000), min(acc + rounding_fee, gross_fee))
        assert rebate == F(0)
        assert net_fee == F(90, 1000000)
        acc = acc + rounding_fee - rebate
        total_debit += p_981 * q_001 + net_fee
    assert total_debit == F(198, 100)  # Exact $1.9800!
    single_2ct_fee = eval_amount_expr(k_post_direct, {
        "fillPrice": p_981,
        "fillQty": F(2),
        "fillMultiplier": F(1),
        "param:fee_coeff": F(7, 100),
        "param:revenue_sign": F(-1),
        "slot:0": F(0),
    })
    assert F(2) * p_981 + single_2ct_fee == F(19647, 10000)  # Exact $1.9647 single-fill debit!

    # FCM $0.01 worked example: signed revenue -$0.055 (0.1 ct @ $0.55), coeff chosen so model_fee=$0.00363825
    k_post_fcm = prov_by_locator[
        "Fee Rounding — FCM-Cleared Member Per-Fill $0.01 Signed Balance-Alignment & Capped Rebate Posting Transition"
    ]["content"]["conduct"]["amount"]
    # At P=0.55, C=0.1, P*(1-P)*C = 0.02475; coeff = 0.00363825 / 0.02475 = 0.147
    fcm_net_fee = eval_amount_expr(k_post_fcm, {
        "fillPrice": F(55, 100),
        "fillQty": F(1, 10),
        "fillMultiplier": F(1),
        "param:fee_coeff": F(147, 1000),
        "param:revenue_sign": F(-1),
        "slot:0": F(0),
    })
    assert fcm_net_fee == F(5, 1000)  # $0.003639 + $0.001361 = $0.005 exact -> -$0.06 balance change!
    # 3-fill rebate check: when prior accumulator is $0.008 and gross_fee is $0.012, rebate == $0.010!
    fcm_rebated_fee = eval_amount_expr(k_post_fcm, {
        "fillPrice": F(50, 100),
        "fillQty": F(1),
        "fillMultiplier": F(1),
        "param:fee_coeff": F(48, 1000),  # model_fee = 0.048 * 0.25 = $0.012 -> raw_delta=-0.512 -> aligned=-0.52, rounding=$0.008, gross=$0.020
        "param:revenue_sign": F(-1),
        "slot:0": F(4, 1000),  # prior acc $0.004 + rounding $0.008 = $0.012 -> rebate $0.010 -> net $0.010!
    })
    assert fcm_rebated_fee == F(1, 100)
    spec_checks += 1

    # 3h. Coinbase Advanced Trade tiered fee + CDE BIP-20DEC30-CDE initial margin & hourly funding
    cb_fee = prov_by_locator[
        "Coinbase Advanced Trade Spot & Derivatives Tiered Maker/Taker Fee Law (Transaction Summary Attested Rates)"
    ]["content"]["conduct"]["amount"]
    assert eval_amount_expr(cb_fee, {"fillPrice": F(50000), "fillQty": F(1, 100), "param:tier_fee_rate": F(9, 1000)}) == F(45, 10)
    assert eval_amount_expr(cb_fee, {"fillPrice": F(50000), "fillQty": F(1, 100), "param:tier_fee_rate": F(5, 1000)}) == F(25, 10)

    cde_margin = prov_by_locator[
        "Coinbase Derivatives (CDE) Initial Margin Admission (Intraday vs Overnight Margin Window)"
    ]["content"]["conduct"]["shortfall"]
    # Real BIP-20DEC30-CDE: 1 ct * 0.01 BTC * $46,825 * 0.100079 intraday = $46.86199175
    exact_intraday = F(1) * F(1, 100) * F(46825) * F(100079, 1000000)
    assert eval_amount_expr(cde_margin, {
        "stepField:qty": F(1), "param:contract_size": F(1, 100), "stepField:limitPrice": F(46825),
        "param:margin_rate": F(100079, 1000000), "accountBalance:USD": exact_intraday,
    }) == F(0)
    assert eval_amount_expr(cde_margin, {
        "stepField:qty": F(1), "param:contract_size": F(1, 100), "stepField:limitPrice": F(46825),
        "param:margin_rate": F(100079, 1000000), "accountBalance:USD": exact_intraday - F(1, 100),
    }) == F(1, 100)
    # Overnight margin rate 0.21025 > intraday 0.100079 -> same balance fails overnight admission!
    assert eval_amount_expr(cde_margin, {
        "stepField:qty": F(1), "param:contract_size": F(1, 100), "stepField:limitPrice": F(46825),
        "param:margin_rate": F(21025, 100000), "accountBalance:USD": exact_intraday,
    }) > F(0)

    cde_funding = prov_by_locator[
        "Coinbase Derivatives (CDE) Perpetual-Style Futures Hourly Funding Transfer"
    ]["content"]["conduct"]["amount"]
    assert eval_amount_expr(cde_funding, {
        "fillQty": F(1), "param:contract_size": F(1, 100),
        "param:index_price": F(4687103399, 100000), "param:funding_rate": F(3, 1000000),
    }) == F(4687103399, 100000) * F(3, 100000000)
    spec_checks += 1

    # 4. Load and validate establishes.json (1:1 SemArb.World.Establishes)
    est_doc = json.loads((ROWS_DIR / "establishes.json").read_text())
    rows = est_doc["rows"]
    row_by_code: dict[str, dict[str, Any]] = {}
    total_passages = 0
    reportive_rows: list[str] = []
    cannot_whole_rows: list[str] = []

    for r in rows:
        check_scoped_name(r.get("rowId"), "establishes.rowId", errors)
        rid = r["rowId"]["code"]
        if rid in row_by_code:
            errors.append(f"DUPLICATE rowId: {rid}")
        row_by_code[rid] = r

        # Force MUST NEVER be stored anywhere on a row (Evidence.lean §2)
        if "force" in r or any("force" in o for o in r.get("outputs") or []):
            errors.append(f"ROW {rid}: derived property `force` MUST NOT be stored on Establishes row")

        check_scoped_name(r.get("origin"), f"{rid}.origin", errors)
        check_scoped_name(r.get("reader"), f"{rid}.reader", errors)
        if not isinstance(r.get("version"), int) or r["version"] < 1:
            errors.append(f"ROW {rid}: invalid version")
        if not r.get("channels"):
            errors.append(f"ROW {rid}: empty channels")
        if r.get("encoding", {}).get("kind") not in VALID_ENCODINGS:
            errors.append(f"ROW {rid}: invalid WireEncoding {r.get('encoding')!r}")
        check_match_clause(r.get("matchCond"), f"{rid}.matchCond", errors)
        if r.get("stratum") not in VALID_STRATA:
            errors.append(f"ROW {rid}: invalid ProvenanceStratum {r.get('stratum')!r}")
        cov = r.get("coverageProtocol") or {}
        if cov.get("kind") not in VALID_COVERAGE:
            errors.append(f"ROW {rid}: invalid CoverageProtocol {cov!r}")
        elif not can_establish_whole(cov):
            cannot_whole_rows.append(rid)

        if r.get("revisionRule", {}).get("kind") not in VALID_REVISION:
            errors.append(f"ROW {rid}: invalid RevisionRule {r.get('revisionRule')!r}")

        for ek in r.get("entityKeys") or []:
            if ek.get("kind") not in VALID_KINDS:
                errors.append(f"ROW {rid}: invalid EntityKeyBinding.kind {ek.get('kind')!r}")
            if not isinstance(ek.get("path"), list):
                errors.append(f"ROW {rid}: EntityKeyBinding.path must be list")

        for inst in r.get("instants") or []:
            check_scoped_name(inst.get("clock"), f"{rid}.instant.clock", errors)
            if inst.get("precision", {}).get("stepNs", 0) <= 0:
                errors.append(f"ROW {rid}: InstantBinding.precision.stepNs must be > 0")

        field_roles = set()
        for f in r.get("fields") or []:
            field_roles.add(f["role"])
            pres = f.get("presence") or {}
            pk = pres.get("kind")
            if pk == "absentMeansEmptyCollection":
                check_passage(pres.get("licensingPassage"), doc_bytes_by_sha, f"{rid}.{f['role']}.licensingPassage", errors)
                total_passages += 1
            elif pk not in ("required", "optionalNoDefault"):
                errors.append(f"ROW {rid}.{f['role']}: invalid FieldPresence {pres!r}")
            for av in f.get("allowedValues") or []:
                check_wire_val(av, f"{rid}.{f['role']}.allowedValues", errors)

        # outputs_nonempty + typed entityKey role referential integrity
        ek_roles = {ek["role"]: ek["kind"] for ek in (r.get("entityKeys") or [])}
        outs = r.get("outputs") or []
        if not outs:
            errors.append(f"ROW {rid}: outputs_nonempty violated")
        for oidx, o in enumerate(outs):
            tgt = o.get("target") or {}
            tk = tgt.get("kind")
            if tk not in VALID_OUTPUT_TARGETS:
                errors.append(f"ROW {rid}.outputs[{oidx}]: invalid OutputTarget {tk!r}")
            for role_field in ("listingKeyRole", "quantityKeyRole", "agreementKeyRole", "accountKeyRole", "mechanismKeyRole"):
                if role_field in tgt and tgt[role_field] not in ek_roles:
                    errors.append(f"ROW {rid}.outputs[{oidx}]: {role_field}={tgt[role_field]!r} not declared in entityKeys {sorted(ek_roles)}")
            check_match_clause(o.get("guard"), f"{rid}.outputs[{oidx}].guard", errors)
            for fr in o.get("fieldRoles") or []:
                if fr not in field_roles:
                    errors.append(f"ROW {rid}.outputs[{oidx}]: unknown fieldRole {fr!r}")
            force = derive_force(r["origin"]["code"], tgt, rid, world["writerAttributions"])
            if tgt.get("kind") == "publisherReport":
                expected_force = "constitutive" if r["origin"]["code"] == tgt["publisher"]["code"] else "reportive"
                if force != expected_force:
                    errors.append(
                        f"ROW {rid}.outputs[{oidx}]: publisherReport force mismatch: expected={expected_force} actual={force}"
                    )
            if force == "reportive":
                reportive_rows.append(rid)

        for op in r.get("openPremises") or []:
            check_scoped_name(op.get("establishingRow"), f"{rid}.openPremise.establishingRow", errors)

        # passages_nonempty
        passages_list = r.get("passages") or []
        if not passages_list:
            errors.append(f"ROW {rid}: passages_nonempty violated")
        for pidx, p in enumerate(passages_list):
            check_passage(p, doc_bytes_by_sha, f"{rid}.passages[{pidx}]", errors)
            total_passages += 1

    # Verify derived forceOf structurally (non-vacuous check: both relayed reportive AND direct
    # constitutive publisher reports must be present; zero hardcoded row-ID lists!).
    direct_pub_rows = [
        r["rowId"]["code"]
        for r in rows
        for o in r.get("outputs") or []
        if o["target"]["kind"] == "publisherReport" and r["origin"]["code"] == o["target"]["publisher"]["code"]
    ]
    relayed_pub_rows = [
        r["rowId"]["code"]
        for r in rows
        for o in r.get("outputs") or []
        if o["target"]["kind"] == "publisherReport" and r["origin"]["code"] != o["target"]["publisher"]["code"]
    ]
    if not relayed_pub_rows or not direct_pub_rows:
        errors.append(f"DERIVED FORCE NON-VACUITY FAILED: direct={len(direct_pub_rows)} relayed={len(relayed_pub_rows)}")
    if set(reportive_rows) != set(relayed_pub_rows):
        errors.append(f"DERIVED FORCE MISMATCH: expected_relayed={sorted(set(relayed_pub_rows))} actual_reportive={sorted(set(reportive_rows))}")

    # 5. Verify ALL archived wire fixtures against canonical establishes.json (MECE unique match + positive types)
    enc_fixture_to_lean = {
        "json": "json",
        "sbe": "sbe",
        "tws_text": "twsText",
        "tws_proto": "twsProto",
        "binary": "binary",
    }
    fixture_files = sorted(FIXTURES_DIR.rglob("*.json"))
    matched_by_row: dict[str, set[str]] = {rid: set() for rid in row_by_code}

    for fp in fixture_files:
        rel = fp.relative_to(FIXTURES_DIR).with_suffix("").as_posix()
        fix = json.loads(fp.read_text())
        enc_lean = enc_fixture_to_lean[fix["encoding"]]

        bin_hdr = None
        if fix["encoding"] != "json":
            raw = base64.b64decode(fix["payload_b64"])
            if hashlib.sha256(raw).hexdigest() != fix["payload_sha256"]:
                errors.append(f"FIXTURE {rel}: payload_sha256 mismatch")
            bin_hdr = decode_binary_header(fix)

        payload = fix["payload"] if fix["encoding"] == "json" else bin_hdr
        matches: list[dict[str, Any]] = []
        for r in rows:
            if r["origin"]["code"] != fix["origin"]:
                continue
            if fix["channel"] not in r["channels"]:
                continue
            if r["encoding"]["kind"] != enc_lean:
                continue
            if eval_match_clause(r["matchCond"], payload, bin_hdr):
                matches.append(r)

        if len(matches) != 1:
            errors.append(f"FIXTURE {rel}: expected 1 MECE match, got {len(matches)}: {[m['rowId']['code'] for m in matches]}")
            continue

        row = matches[0]
        rid = row["rowId"]["code"]
        matched_by_row[rid].add(rel)

        # Positive field/type soundness (zero silent defaults!)
        if fix["encoding"] == "json":
            for ek in row["entityKeys"]:
                val = get_path_parts(payload, ek["path"])
                if val is ABSENT:
                    if not ek["optional"]:
                        errors.append(f"FIXTURE {rel} ({rid}): missing required entityKey {ek['role']} at {ek['path']}")
                else:
                    ok, msg = check_wire_type(val, ek["wireType"])
                    if not ok:
                        errors.append(f"FIXTURE {rel} ({rid}): entityKey {ek['role']} {msg}")
            for inst in row["instants"]:
                val = get_path_parts(payload, inst["path"])
                if val is ABSENT:
                    if not inst["optional"]:
                        errors.append(f"FIXTURE {rel} ({rid}): missing required instant {inst['role']} at {inst['path']}")
                else:
                    ok, msg = check_wire_type(val, inst["wireType"])
                    if not ok:
                        errors.append(f"FIXTURE {rel} ({rid}): instant {inst['role']} {msg}")
            for f in row["fields"]:
                val = get_path_parts(payload, f["path"])
                pk = f["presence"]["kind"]
                if val is ABSENT or val is None:
                    if pk == "required":
                        errors.append(f"FIXTURE {rel} ({rid}): missing required field {f['role']} at {f['path']}")
                else:
                    allowed = [unwrap_wire_val(av) for av in f["allowedValues"]] or None
                    ok, msg = check_wire_type(val, f["wireType"], allowed)
                    if not ok:
                        errors.append(f"FIXTURE {rel} ({rid}): field {f['role']} {msg}")

        # Verify native channel MECE uniqueness too!
        native_ch = row["channels"][-1]
        native_matches = [
            r["rowId"]["code"]
            for r in rows
            if r["origin"]["code"] == fix["origin"]
            and native_ch in r["channels"]
            and r["encoding"]["kind"] == enc_lean
            and eval_match_clause(r["matchCond"], payload, bin_hdr)
        ]
        if len(native_matches) != 1:
            errors.append(f"FIXTURE {rel} on native channel {native_ch!r}: expected 1 MECE match, got {native_matches}")

    # Bidirectional linkage check
    for rid, r in row_by_code.items():
        declared = set(r["fixtures"])
        actual = matched_by_row[rid]
        if not actual:
            errors.append(f"ROW {rid}: 0 archived fixtures matched")
        if declared != actual:
            errors.append(f"ROW {rid}: fixture mismatch declared={sorted(declared)} actual={sorted(actual)}")

    if errors:
        print(f"FAILED with {len(errors)} errors:", file=sys.stderr)
        for e in errors[:50]:
            print("  -", e, file=sys.stderr)
        return 1

    print(
        f"OK: whole_issuer_docs={len(doc_bytes_by_sha)} "
        f"establishes_rows={len(rows)} "
        f"world_provisions={len(world['provisions'])} "
        f"world_protocols={len(world['protocols'])} "
        f"protocol_steps={protocol_steps_checked} "
        f"verified_passages={total_passages + world_passages} "
        f"fixtures={len(fixture_files)} "
        f"reportive_derived={len(set(reportive_rows))} "
        f"direct_publishers={len(set(direct_pub_rows))} "
        f"non_whole_protocols={len(cannot_whole_rows)} "
        f"spec_tests={spec_checks} "
        f"errors=0"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
