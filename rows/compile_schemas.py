#!/usr/bin/env python3
"""Universal deterministic Schema-to-Shape compiler for SemArb (`rows/`).

Compiles archived primary issuer machine-readable schemas directly into
`exact::description::{Telling, Group, Shape, Part, Presence, Additional, Others, Unsaid, Binding}`
JSON (a catalog, `schemaVersion: 6`, such as `rows/compiled/pure.json`), separating orthogonal
coordinates:

  1. Primary wire structure (`rows/evidence/sources/` + `rows/sources/<origin>.json` + `rows/wire_schemas.json`):
     - OpenAPI 3.0 / 3.1 (JSON and Markdown-embedded YAML)
     - AsyncAPI / Mintlify `receiveMessages` YAML (`jsonPayloadSchema`)
     - FIX SBE XML (`<sbe:message>`, `<field>`, `<group>`, `<data>`, `<enum>`, `<composite>`)
     - Archived CSV header rows (line 1)
     - Declarative JSON Schema (`rows/wire_schemas.json`, supporting cross-doc `$doc_ref` into OpenAPI schemas)
  2. Audited empirical schema departures (`rows/schema_departures.json`):
     - Strictly tape/fixture-proved divergences where a venue's live frames violate its own schema.
     - Omitted completely in `--mode pure` so pure venue schema fidelity can be measured honestly.
  3. Orthogonal semantic meaning overlay, stated at the publisher's own types (`load_meaning`):
     `rows/meaning/<doc_key>/{schemas,parameters,messages}/<Name>.json`, one file per component,
     its places relative to the component and placed at every place a row holds it (each node a
     `$ref` resolved is marked with the component it came from); `operations/<name>.json` for
     what an operation states inline; and, until a venue's meaning is stated by component, a flat
     `<rowId>.json` per row. Every component a row holds that no meaning covers is printed, by
     name, with its row count (`uncovered:`). Each grammar's date-time places come from the
     schemas' formats where its source states none, and the catalog states them (`grammars`):
     - Registries, scales/measures/exponents, closed semantic tables (`SideOf`/`BasisOf`/`FlagOf`/`CountOf`/
       `DirectionOf`), `also` secondary readings, `Unsaid` / `ListOrNone` citations, `Instant` definitions,
       `NotHeld` justifications for non-economic display fields, and `exactOutputs` / `outputs`.

Zero regex. Zero venue-specific branches in compiler logic. Deterministic output.
"""

from __future__ import annotations

import argparse
import copy
import csv
import io
import json
import re
import pathlib
import sys
import urllib.parse
import xml.etree.ElementTree as ET
from typing import Any

try:
    import yaml
except ImportError:
    sys.stderr.write(
        "compile_schemas.py requires PyYAML (run with /Users/owenwassmer/dev/semarb/.venv/bin/python)\n"
    )
    sys.exit(2)


ROWS_DIR = pathlib.Path(__file__).resolve().parent
SOURCES_DIR = ROWS_DIR / "evidence" / "sources"


def load_manifest() -> dict[str, dict[str, Any]]:
    man = json.loads((SOURCES_DIR / "manifest.json").read_text(encoding="utf-8"))
    return {d["doc_key"]: d for d in man["documents"]}


# The sections an origin's sources file holds, as lists of entries and as entries by key, and the
# sections of the shared file, which are no origin's.
ORIGIN_LISTS = (
    "channels",
    "rows",
    "apis",
    "asyncapis",
    "sent",
    "schedules",
    "writers",
    "protocols",
    "fillPay",
    "draws",
    "folds",
    "leastFills",
    "balancePrecisions",
    "orders",
    "precedences",
    "payouts",
    "termValues",
)
ORIGIN_MAPS = ("asked", "channelServers", "takes")
SHARED_SECTIONS = ("schemaVersion", "dialects", "queryListsAsked")


def load_sources(directory: pathlib.Path) -> tuple[dict[str, Any], dict[str, str]]:
    """The sources, merged from one file per origin (`<origin>.json`, holding that origin's entries
    of every section) and one shared file (`shared.json`, holding the sections that are no
    origin's): each list section is every file's entries in the order of the files' names, and each
    keyed section every file's keys. Returned with the origin whose file states each `asked` row,
    which the compiler holds to the row's own once the rows are generated.

    Refused, by file: a file of any other name, a member no reader reads, an entry that states
    another origin than its file's (a channel by its flow's, every other entry by its own; a
    server list by the origin its key names), a writer whose party no channel or API of its file
    speaks as, and a key stated twice."""
    merged: dict[str, Any] = {section: [] for section in ORIGIN_LISTS}
    merged.update({section: {} for section in ORIGIN_MAPS})
    asked_by: dict[str, str] = {}
    shared: dict[str, Any] | None = None
    for path in sorted(directory.iterdir()):
        if not path.is_file() or path.suffix != ".json":
            raise ValueError(f"{path}: the sources directory holds only <origin>.json files and shared.json")
        held = json.loads(path.read_text(encoding="utf-8"))
        if path.stem == "shared":
            unread = sorted(set(held) - set(SHARED_SECTIONS))
            if unread:
                raise ValueError(f"{path}: {unread} are no shared sections")
            shared = held
            continue
        origin = held.get("origin")
        if origin != path.stem:
            raise ValueError(f"{path}: an origin's file is named for the origin it states, not {origin!r}")
        unread = sorted(set(held) - {"origin"} - set(ORIGIN_LISTS) - set(ORIGIN_MAPS))
        if unread:
            raise ValueError(f"{path}: {unread} are no sections of an origin's sources")
        parties = {ch["party"]["code"] for ch in held.get("channels", [])}
        parties |= {api["party"]["code"] for api in held.get("apis", [])}
        for section in ORIGIN_LISTS:
            for entry in held.get(section, []):
                if section == "writers":
                    if entry["party"]["code"] not in parties:
                        raise ValueError(
                            f"{path}: the writer of {entry['registry']!r} is a party no channel or API of {origin} speaks as"
                        )
                else:
                    stated = entry["flow"]["origin"] if section == "channels" else entry["origin"]
                    if stated != origin:
                        raise ValueError(f"{path}: a {section} entry of origin {stated!r}")
                merged[section].append(entry)
        for key, servers in held.get("channelServers", {}).items():
            if key.partition("|")[0] != origin:
                raise ValueError(f"{path}: channelServers {key!r} names another origin")
            if key in merged["channelServers"]:
                raise ValueError(f"{path}: channelServers {key!r} is stated twice")
            merged["channelServers"][key] = servers
        for row_id, entries in held.get("asked", {}).items():
            if row_id in merged["asked"]:
                raise ValueError(f"{path}: how {row_id!r} asks its lists is stated twice")
            merged["asked"][row_id] = entries
            asked_by[row_id] = origin
        for row_id, entries in held.get("takes", {}).items():
            if row_id in merged["takes"]:
                raise ValueError(f"{path}: where {row_id!r} takes its values from is stated twice")
            if asked_by.get(row_id, origin) != origin:
                raise ValueError(f"{path}: {row_id!r} is stated in two origins' sources")
            merged["takes"][row_id] = entries
            asked_by[row_id] = origin
    if shared is None:
        raise ValueError(f"{directory}: no shared.json")
    merged.update(shared)
    return merged, asked_by


def citation_for_doc(
    manifest: dict[str, dict[str, Any]],
    doc_key: str,
    start: int = 0,
    stop: int | None = None,
) -> dict[str, Any]:
    doc = manifest[doc_key]
    raw_len = doc["bytes"]
    s_stop = raw_len if stop is None else stop
    if not (0 <= start <= s_stop <= raw_len):
        raise ValueError(f"invalid citation span ({start}, {s_stop}) for {doc_key} (len={raw_len})")
    return {
        "source": {"registry": "source", "code": doc_key},
        "version": doc["sha256"],
        "span": {"start": start, "stop": s_stop},
    }


def yaml_fence(line: str) -> str | None:
    """The fence a line opens a fenced code block with, where its info string's first word is
    `yaml` (CommonMark section 4.5: a run of three or more backticks, then the info string)."""
    stripped = line.strip()
    run = 0
    while run < len(stripped) and stripped[run] == "`":
        run += 1
    if run < 3:
        return None
    words = stripped[run:].split()
    if words and words[0] == "yaml":
        return stripped[:run]
    return None


def extract_yaml_fence(text: str) -> tuple[str, int, int]:
    """Extract the first fenced YAML block from a Markdown document with exact byte offsets."""
    raw = text.encode("utf-8")
    lines = text.splitlines(keepends=True)
    offset = 0
    in_block = False
    fence = ""
    start_off = 0
    buf: list[str] = []
    for ln in lines:
        stripped = ln.strip()
        opening = None if in_block else yaml_fence(ln)
        if opening is not None:
            in_block = True
            fence = opening
            start_off = offset + len(ln.encode("utf-8"))
        elif in_block and stripped == fence:
            return "".join(buf), start_off, offset
        elif in_block:
            buf.append(ln)
        offset += len(ln.encode("utf-8"))
    if in_block:
        return "".join(buf), start_off, len(raw)
    raise ValueError("no fenced YAML block found in markdown document")


class SchemaStore:
    """Lazy cache of parsed archived OpenAPI, AsyncAPI, SBE XML, CSV, and wire schemas."""

    def __init__(self, manifest: dict[str, dict[str, Any]], wire_schemas: dict[str, Any]):
        self.manifest = manifest
        self.wire_schemas = wire_schemas
        self._docs: dict[str, Any] = {}
        self._spans: dict[str, tuple[int, int]] = {}
        # The document each parsed document is, by the parse's identity: a component is named by
        # its document and its pointer.
        self._key_of: dict[int, str] = {}

    def component_id(self, owner_doc: Any, pointer: str) -> str | None:
        """The component a local reference names: its document's key and its pointer, where the
        pointer is into the document's `components` and the document is an archived one; none for a
        reference of a transcribed wire schema, which is no publisher's component."""
        key = self._key_of.get(id(owner_doc))
        if key is None or not pointer.startswith("#/components/"):
            return None
        return f"{key}{pointer}"

    def load_doc(self, doc_key: str) -> tuple[Any, tuple[int, int]]:
        if doc_key in self._docs:
            return self._docs[doc_key], self._spans[doc_key]
        entry = self.manifest[doc_key]
        path = SOURCES_DIR / entry["file"]
        ext = path.suffix.lower()
        raw_bytes = path.read_bytes()
        if ext == ".json":
            try:
                parsed = json.loads(raw_bytes.decode("utf-8"))
            except json.JSONDecodeError:
                parsed = yaml.safe_load(raw_bytes.decode("utf-8"))
            span = (0, len(raw_bytes))
        elif ext == ".md":
            txt = raw_bytes.decode("utf-8")
            ytxt, s0, s1 = extract_yaml_fence(txt)
            parsed = yaml.safe_load(ytxt)
            span = (s0, s1)
        elif ext in (".yaml", ".yml"):
            # A YAML document whole: a publisher's machine-readable specification as it serves it.
            parsed = yaml.safe_load(raw_bytes.decode("utf-8"))
            span = (0, len(raw_bytes))
        elif ext == ".xml":
            parsed = ET.fromstring(raw_bytes)
            span = (0, len(raw_bytes))
        elif ext == ".csv":
            first_nl = raw_bytes.find(b"\n")
            hdr_end = len(raw_bytes) if first_nl == -1 else first_nl
            hdr_line = raw_bytes[:hdr_end].decode("utf-8").rstrip("\r")
            cols = next(csv.reader(io.StringIO(hdr_line)))
            parsed = cols
            span = (0, hdr_end)
        else:
            raise ValueError(f"unsupported schema file extension {ext} for {doc_key}")
        self._docs[doc_key] = parsed
        self._spans[doc_key] = span
        self._key_of[id(parsed)] = doc_key
        return parsed, span

    def resolve_pointer(self, doc: Any, ref: str) -> Any:
        # A local reference is a URI of an empty base and a fragment that is a JSON Pointer
        # (RFC 6901): `#`, then each token after a `/`.
        base, sep, pointer = ref.partition("#")
        tokens = pointer.split("/")
        if sep != "#" or base != "" or tokens[0] != "":
            raise ValueError(f"unsupported non-local $ref: {ref}")
        cur = doc
        for part in tokens[1:]:
            key = part.replace("~1", "/").replace("~0", "~")
            if isinstance(cur, dict) and key in cur:
                cur = cur[key]
            else:
                raise KeyError(f"broken $ref {ref} at segment {key}")
        return cur

    def expand_schema(
        self,
        schema: Any,
        owner_doc: Any,
        seen_refs: frozenset[str] = frozenset(),
    ) -> dict[str, Any]:
        """Deterministically resolve `$ref`, `$doc_ref`, and `allOf` into a normalized JSON Schema dict."""
        if not isinstance(schema, dict):
            return {"_opaque": True}

        if "$doc_ref" in schema:
            target_dk, ptr = schema["$doc_ref"]
            ref_id = f"{target_dk}:{ptr}"
            if ref_id in seen_refs:
                return {"_recursive_opaque": True}
            target_doc, _ = self.load_doc(target_dk)
            resolved = self.resolve_pointer(target_doc, ptr)
            base = self.expand_schema(resolved, target_doc, seen_refs | {ref_id})
            overlay = {k: v for k, v in schema.items() if k != "$doc_ref"}
            if overlay:
                merged = copy.deepcopy(base)
                merged.update(overlay)
                return mark(merged, self.component_id(target_doc, ptr))
            return mark(base, self.component_id(target_doc, ptr))

        if "$ref" in schema:
            ptr = schema["$ref"]
            ref_id = f"{id(owner_doc)}:{ptr}"
            if ref_id in seen_refs:
                return {"_recursive_opaque": True}
            resolved = self.resolve_pointer(owner_doc, ptr)
            base = self.expand_schema(resolved, owner_doc, seen_refs | {ref_id})
            overlay = {k: v for k, v in schema.items() if k != "$ref"}
            if overlay:
                merged = copy.deepcopy(base)
                for k, v in overlay.items():
                    if k == "nullable" and v:
                        merged["nullable"] = True
                    elif k not in merged:
                        merged[k] = v
                return mark(merged, self.component_id(owner_doc, ptr))
            return mark(base, self.component_id(owner_doc, ptr))

        out = dict(schema)

        if "allOf" in out and isinstance(out["allOf"], list):
            merged_props: dict[str, Any] = {}
            merged_req: list[str] = []
            merged_type: Any = out.get("type")
            merged_nullable = bool(out.get("nullable", False))
            merged_extra: dict[str, Any] = {}
            # One branch is that branch's component; several merged are none of theirs.
            sole_marks: list[str] = []
            for sub in out["allOf"]:
                exp = self.expand_schema(sub, owner_doc, seen_refs)
                if len(out["allOf"]) == 1:
                    sole_marks = list(exp.get("_components", []))
                if exp.get("nullable"):
                    merged_nullable = True
                if "type" in exp and merged_type is None:
                    merged_type = exp["type"]
                if "properties" in exp and isinstance(exp["properties"], dict):
                    for pk, pv in exp["properties"].items():
                        merged_props[pk] = pv
                if "required" in exp and isinstance(exp["required"], list):
                    for rk in exp["required"]:
                        if rk not in merged_req:
                            merged_req.append(rk)
                for ek in ("enum", "const", "format", "items", "additionalProperties", "oneOf", "anyOf"):
                    if ek in exp and ek not in merged_extra:
                        merged_extra[ek] = exp[ek]
            if isinstance(out.get("properties"), dict):
                merged_props.update(out["properties"])
            if isinstance(out.get("required"), list):
                for rk in out["required"]:
                    if rk not in merged_req:
                        merged_req.append(rk)
            res: dict[str, Any] = dict(merged_extra)
            if merged_type is not None:
                res["type"] = merged_type
            elif merged_props:
                res["type"] = "object"
            if merged_props:
                res["properties"] = merged_props
            if merged_req:
                res["required"] = merged_req
            if merged_nullable:
                res["nullable"] = True
            for k in ("description", "title", "x-enum-name"):
                if k in out:
                    res[k] = out[k]
            if sole_marks:
                res["_components"] = sole_marks
            out = res

        # Normalize oneOf / anyOf ONLY when it represents nullable (T | null).
        # Never merge distinct object variants into one permissive union object: discriminated
        # variants belong in a channel Telling (one row each); non-discriminated nested unions
        # stay explicitly typed as Form::Any NotHeld.
        for union_key in ("anyOf", "oneOf"):
            if union_key in out and isinstance(out[union_key], list):
                branches = [self.expand_schema(b, owner_doc, seen_refs) for b in out[union_key]]
                non_null = [b for b in branches if b.get("type") != "null"]
                has_null = len(non_null) < len(branches)
                if len(non_null) == 1:
                    single = copy.deepcopy(non_null[0])
                    if has_null or out.get("nullable"):
                        single["nullable"] = True
                    out = single
                    break
                elif len(non_null) > 1:
                    types = []
                    for b in non_null:
                        t = b.get("type")
                        if isinstance(t, list):
                            types.extend(t)
                        elif isinstance(t, str):
                            types.append(t)
                        elif isinstance(b.get("properties"), dict):
                            types.append("object")
                    out = {
                        "_union_types": sorted(set(types)) or ["variant"],
                        "_union_count": len(non_null),
                        "nullable": has_null or bool(out.get("nullable")),
                    }
                    break

        # Recursively expand child schemas
        if isinstance(out.get("properties"), dict):
            out["properties"] = {
                k: self.expand_schema(v, owner_doc, seen_refs)
                for k, v in out["properties"].items()
            }
        if isinstance(out.get("items"), dict):
            out["items"] = self.expand_schema(out["items"], owner_doc, seen_refs)
        elif isinstance(out.get("items"), list):
            out["items"] = [self.expand_schema(x, owner_doc, seen_refs) for x in out["items"]]
        if isinstance(out.get("prefixItems"), list):
            out["prefixItems"] = [
                self.expand_schema(x, owner_doc, seen_refs) for x in out["prefixItems"]
            ]
        if isinstance(out.get("additionalProperties"), dict):
            out["additionalProperties"] = self.expand_schema(
                out["additionalProperties"], owner_doc, seen_refs
            )

        return out

    def extract_source_schema(self, spec: dict[str, Any]) -> tuple[dict[str, Any], str, tuple[int, int]]:
        """Extract normalized JSON Schema AST from any supported primary schema frontend."""
        kind = spec["source"]
        if kind == "openapi":
            dk = spec["doc_key"]
            doc, span = self.load_doc(dk)
            path_tpl = spec["openapi_path"]
            method = spec["method"].lower()
            status = str(spec["status"])
            op = doc["paths"][path_tpl][method]
            resp = op["responses"][status]
            if "$ref" in resp:
                resp = self.resolve_pointer(doc, resp["$ref"])
            content = resp.get("content") or {}
            media = spec.get("media_type")
            body_schema: dict[str, Any] | None = None
            if content:
                if media is None:
                    # The row names the media type, or the response states exactly one.
                    if len(content) != 1:
                        raise ValueError(
                            f"{dk} {method.upper()} {path_tpl} {status}: the response states "
                            f"{sorted(content)} and the row names none"
                        )
                    (media,) = content.keys()
                body_schema = self.expand_schema(content[media]["schema"], doc)
            elif media is not None:
                raise ValueError(
                    f"{dk} {method.upper()} {path_tpl} {status}: the row names {media} and the "
                    "response states no content"
                )
            if spec.get("wrap_http_exchange", False):
                request = self.request_of_operation(dk, path_tpl, method, False)
                return build_http_exchange_schema(request, status, body_schema), dk, span
            if body_schema is None:
                raise ValueError(f"{dk} {method.upper()} {path_tpl} {status}: no content to describe")
            return body_schema, dk, span

        if kind == "openapi_request":
            dk = spec["doc_key"]
            _, span = self.load_doc(dk)
            return self.request_of_operation(dk, spec["openapi_path"], spec["method"], True), dk, span

        if kind == "asyncapi_send":
            # A kind of message the desk sends: the variants the documents state of it, merged.
            schemas = []
            for ref in spec["messages"]:
                doc, _ = self.load_doc(ref["doc_key"])
                found = [m for m in doc.get("sendMessages") or [] if m.get("id") == ref["message_id"]]
                if len(found) != 1:
                    raise KeyError(f"{ref['doc_key']} states {len(found)} send messages {ref['message_id']!r}")
                schemas.append(self.expand_schema(found[0]["jsonPayloadSchema"], doc))
            dk = spec["messages"][0]["doc_key"]
            _, span = self.load_doc(dk)
            return merge_variants(schemas), dk, span

        if kind == "asyncapi3":
            # Messages of an AsyncAPI 3.0 document (its components' messages): the variants of one
            # kind merged, each place the row is told by held to its value, and each member an act
            # carries marked so.
            dk = spec["doc_key"]
            doc, span = self.load_doc(dk)
            messages = doc["components"]["messages"]
            # Each payload is its message component, beside the schema component it refers to.
            merged = merge_variants(
                [
                    mark(self.expand_schema(messages[name]["payload"], doc), f"{dk}#/components/messages/{name}")
                    for name in spec["messages"]
                ]
            )
            for cut in spec.get("restrict", []):
                merged = held_to(merged, cut["path"], cut["value"])
            for key, coordinate in spec.get("carries", {}).items():
                props = merged.get("properties")
                if not isinstance(props, dict) or key not in props:
                    raise KeyError(f"{dk} {spec['messages']}: an act carries {key!r}, which the message does not state")
                props[key] = dict(props[key], _carries=copy.deepcopy(coordinate))
            return merged, dk, span

        if kind == "asyncapi":
            dk = spec["doc_key"]
            doc, span = self.load_doc(dk)
            msg_id = spec["message_id"]
            for m in doc.get("receiveMessages", []):
                if m.get("id") == msg_id:
                    jps = m.get("jsonPayloadSchema")
                    if jps is None:
                        raise ValueError(f"asyncapi message {msg_id} in {dk} lacks jsonPayloadSchema")
                    return self.expand_schema(jps, doc), dk, span
            raise KeyError(f"asyncapi message_id {msg_id!r} not found in {dk}")

        if kind == "sbe_xml":
            dk = spec["doc_key"]
            root, span = self.load_doc(dk)
            tid = int(spec["template_id"])
            return compile_sbe_xml_message_to_json_schema(root, tid), dk, span

        if kind == "csv_header":
            dk = spec["doc_key"]
            cols, span = self.load_doc(dk)
            props = {col: {"type": "string"} for col in cols}
            return {"type": "object", "properties": props, "required": list(cols)}, dk, span

        if kind == "wire_schema":
            wkey = spec["wire_key"]
            wspec = self.wire_schemas[wkey]
            dk = wspec["doc_key"]
            raw_schema = self.expand_schema(wspec["schema"], wspec)
            doc_entry = self.manifest[dk]
            span = (0, doc_entry["bytes"])
            if spec.get("wrap_http_exchange", False):
                request = self.request_of_wire(wkey, False)
                return build_http_exchange_schema(request, int(spec["status"]), raw_schema), dk, span
            return raw_schema, dk, span

        if kind == "wire_request":
            wkey = spec["wire_key"]
            dk = self.wire_schemas[wkey]["doc_key"]
            return self.request_of_wire(wkey, True), dk, (0, self.manifest[dk]["bytes"])

        raise ValueError(f"unknown schema source kind {kind!r}")

    def parameter(self, doc: Any, param: dict[str, Any]) -> dict[str, Any]:
        if "$ref" in param:
            return self.resolve_pointer(doc, param["$ref"])
        return param

    def request_of_operation(
        self, doc_key: str, path_tpl: str, method: str, carried_record: bool
    ) -> dict[str, Any]:
        """The request an OpenAPI operation states (OpenAPI 3, section 4.8.10): its method, its
        path (the servers' base path, then the template's segments), each query parameter the
        path item and the operation state (the operation's taking the place of the path item's of
        the same name), and its JSON body. `carried_record` where the request is a sent row's
        root, whose `record` carries the act's place on the tape."""
        doc, _ = self.load_doc(doc_key)
        item = doc["paths"][path_tpl]
        op = item[method.lower()]
        params: dict[tuple[str, str], dict[str, Any]] = {}
        # The parameter component each parameter is, where it is one.
        components: dict[tuple[str, str], list[str]] = {}
        for raw in list(item.get("parameters") or []) + list(op.get("parameters") or []):
            p = self.parameter(doc, raw)
            params[(p["in"], p["name"])] = p
            named = self.component_id(doc, raw["$ref"]) if "$ref" in raw else None
            components[(p["in"], p["name"])] = [named] if named else []
        segments: list[dict[str, Any]] = [
            {"literal": s} for s in server_base_segments(doc, doc_key)
        ]
        for seg in path_tpl.split("/"):
            if seg == "":
                continue
            names = template_expressions(seg)
            if not names:
                segments.append({"literal": seg})
                continue
            if not (len(names) == 1 and seg == "{" + names[0] + "}"):
                # Expressions beside other text (`{x},{y}`): the segment's value is one text,
                # whose parameters no row reads apart.
                for part in names:
                    if ("path", part) not in params:
                        raise KeyError(f"{doc_key} {path_tpl}: no parameter states the path's {{{part}}}")
                segments.append({"param": seg, "schema": {"type": "string"}})
                continue
            (name,) = names
            if ("path", name) not in params:
                raise KeyError(f"{doc_key} {path_tpl}: no parameter states the path's {{{name}}}")
            segments.append(
                {
                    "param": name,
                    "schema": self.expand_schema(params[("path", name)]["schema"], doc),
                    "components": components[("path", name)],
                }
            )
        query = []
        for (where, name), p in params.items():
            if where == "query":
                query.append(
                    {
                        "name": name,
                        "required": bool(p.get("required", False)),
                        "explode": p.get("explode", p.get("style", "form") == "form"),
                        "schema": self.expand_schema(p["schema"], doc),
                        "components": components[(where, name)],
                    }
                )
            elif where not in ("path", "header", "cookie"):
                raise ValueError(f"{doc_key} {path_tpl}: a parameter in {where!r}")
        body = None
        body_required = False
        if "requestBody" in op:
            rb = self.parameter(doc, op["requestBody"])
            rb_content = rb.get("content") or {}
            if list(rb_content.keys()) != ["application/json"]:
                raise ValueError(f"{doc_key} {path_tpl}: a request body of {sorted(rb_content)}")
            body = self.expand_schema(rb_content["application/json"]["schema"], doc)
            body_required = bool(rb.get("required", False))
        return build_http_request_schema(method.upper(), segments, query, body, body_required, carried_record)

    def request_of_wire(self, wire_key: str, carried_record: bool) -> dict[str, Any]:
        """The request a wire schema transcribes from its publisher's document, in the form of
        `request_of_operation`: `{method, segments, query, body?}`."""
        wspec = self.wire_schemas[wire_key]
        req = wspec["request"]
        segments = []
        for seg in req["segments"]:
            if "literal" in seg:
                segments.append({"literal": seg["literal"]})
            else:
                segments.append({"param": seg["param"], "schema": self.expand_schema(seg["schema"], wspec)})
        query = [
            {
                "name": q["name"],
                "required": q["required"],
                "explode": q["explode"],
                "schema": self.expand_schema(q["schema"], wspec),
            }
            for q in req["query"]
        ]
        body = None
        if "body" in req:
            body = self.expand_schema(req["body"], wspec)
        return build_http_request_schema(req["method"], segments, query, body, "body" in req, carried_record)


def template_expressions(segment: str) -> list[str]:
    """The names of the template expressions `{name}` a path segment holds, in order (RFC 6570
    level 1), read character by character; braces that do not pair are refused."""
    names: list[str] = []
    current: list[str] | None = None
    for ch in segment:
        if ch == "{":
            if current is not None:
                raise ValueError(f"a path segment {segment!r} opens an expression inside one")
            current = []
        elif ch == "}":
            if not current:
                raise ValueError(f"a path segment {segment!r} closes no expression or an empty one")
            names.append("".join(current))
            current = None
        elif current is not None:
            current.append(ch)
    if current is not None:
        raise ValueError(f"a path segment {segment!r} leaves an expression open")
    return names


def template_parameter(segment: str) -> str | None:
    """The parameter a path segment is, where the whole segment is one template expression
    `{name}` (RFC 6570 level 1); none where it holds no expression. A segment that holds
    expressions beside other text, or several, is refused here: its value is one text, which
    `request_of_operation` describes as such."""
    names = template_expressions(segment)
    if not names:
        return None
    if len(names) == 1 and segment == "{" + names[0] + "}":
        return names[0]
    raise ValueError(f"a path segment {segment!r} is more than one template expression")


def server_base_segments(doc: Any, doc_key: str) -> list[str]:
    """The segments of the path every server of the document is at (OpenAPI 3, section 4.8.5).
    Servers that differ in their path are no one base."""
    servers = doc.get("servers") or []
    if not servers:
        raise ValueError(f"{doc_key} states no server")
    paths = {urllib.parse.urlsplit(s["url"]).path for s in servers}
    if len(paths) != 1:
        raise ValueError(f"{doc_key}: its servers are at different paths {sorted(paths)}")
    (path,) = paths
    return [seg for seg in path.split("/") if seg != ""]


def as_text(schema: dict[str, Any]) -> dict[str, Any]:
    """A parameter's value as a request holds it: text (a path segment, or a query value),
    written as its schema states it. A parameter's null (OpenAPI 3.1's `[T, "null"]`) is written
    by leaving the parameter out, since text has no null, so the one other type stands."""
    t = schema.get("type")
    if isinstance(t, list):
        stated = [one for one in t if one != "null"]
        if len(stated) != 1:
            raise ValueError(f"a parameter of types {t!r} is no one text")
        (t,) = stated
    if isinstance(schema.get("enum"), list):
        values = [v if isinstance(v, str) else json.dumps(v) for v in schema["enum"]]
        return {"type": "string", "enum": values, "x-enum-name": schema.get("x-enum-name")}
    if t == "integer":
        return {"type": "integer", "_written": "text"}
    if t == "number":
        return {"type": "number", "_written": "text"}
    if t == "boolean":
        return {"type": "string", "enum": ["true", "false"], "x-enum-name": "boolean"}
    if t == "string" or t is None:
        return {"type": "string"}
    raise ValueError(f"a parameter of type {t!r} is not text")


def build_http_request_schema(
    method: str,
    segments: list[dict[str, Any]],
    query: list[dict[str, Any]],
    body: dict[str, Any] | None,
    body_required: bool,
    carried_record: bool,
) -> dict[str, Any]:
    """The tree `codec::tree::http_request_node` builds of a request of this operation:
    `{record, method, path, query, body?}`. `record` is the tape's record number of the
    request's first sent part, which a sent row states as the place that carries the act's
    record (`carried_record`): framing writes it in the read-back, and the act leaves it out; each literal segment of the path is itself and each parameter
    its value as text; the query holds each key once with the list of its values, a scalar
    parameter one value and a list (exploded, OpenAPI's form style) any number; nothing the
    operation does not state is in a request of it."""
    path_items = []
    for seg in segments:
        if "literal" in seg:
            path_items.append({"type": "string", "enum": [seg["literal"]], "x-enum-name": "path"})
        else:
            path_items.append(marked(as_text(seg["schema"]), seg.get("components", [])))
    query_props: dict[str, Any] = {}
    query_req: list[str] = []
    for q in query:
        sc = q["schema"]
        # A parameter component is the parameter's value: a scalar's one value, a list's list, and
        # a list written in one value that value's text.
        named = q.get("components", [])
        if sc.get("type") == "array" and not q["explode"]:
            # A list written in one value (form style, not exploded: its items joined by commas,
            # OpenAPI 3 section 4.8.12.4) is that one value's text, whose items no row reads apart.
            query_props[q["name"]] = {
                "type": "array",
                "prefixItems": [marked({"type": "string"}, named)],
                "minItems": 1,
                "maxItems": 1,
            }
        elif sc.get("type") == "array":
            query_props[q["name"]] = marked({"type": "array", "items": as_text(sc.get("items") or {})}, named)
        else:
            query_props[q["name"]] = {
                "type": "array",
                "prefixItems": [marked(as_text(sc), named)],
                "minItems": 1,
                "maxItems": 1,
            }
        if q["required"]:
            query_req.append(q["name"])
    props: dict[str, Any] = {
        "record": {"type": "integer", "_carries": {"kind": "record"}} if carried_record else {"type": "integer"},
        "method": {"type": "string", "enum": [method], "x-enum-name": "method"},
        "path": {
            "type": "array",
            "prefixItems": path_items,
            "minItems": len(path_items),
            "maxItems": len(path_items),
        },
        "query": {"type": "object", "properties": query_props, "required": query_req, "_closed": True},
    }
    required = ["record", "method", "path", "query"]
    if body is not None:
        props["body"] = body
        if body_required:
            required.append("body")
    return {"type": "object", "properties": props, "required": required, "_closed": True}


def mark(node: Any, component: str | None) -> Any:
    """A schema node marked as the component it was resolved from, beside any it already is (a
    reference to a reference is both)."""
    if component is not None and isinstance(node, dict):
        held = node.setdefault("_components", [])
        if component not in held:
            held.append(component)
    return node


def marked(node: dict[str, Any], components: list[str]) -> dict[str, Any]:
    """A schema node marked as each of these components."""
    for component in components:
        mark(node, component)
    return node


def merge_variants(schemas: list[dict[str, Any]]) -> dict[str, Any]:
    """The messages several documented variants of one kind of message may be: each property any
    variant states, required where every variant requires it, and a property several state
    merged the same way. A merged node is each component every variant at it is."""
    if not schemas:
        raise ValueError("no variant to merge")
    if len(schemas) == 1:
        return copy.deepcopy(schemas[0])
    common = [c for c in schemas[0].get("_components", []) if all(c in s.get("_components", []) for s in schemas)]
    return marked(merged_variants(schemas), common)


def merged_variants(schemas: list[dict[str, Any]]) -> dict[str, Any]:
    """`merge_variants` of two or more variants, before the components they share are marked."""
    objects = [s for s in schemas if isinstance(s.get("properties"), dict)]
    if len(objects) != len(schemas):
        if all(s == schemas[0] for s in schemas):
            return copy.deepcopy(schemas[0])
        enums = [s.get("enum") for s in schemas]
        if all(isinstance(e, list) for e in enums) and all(s.get("type") == schemas[0].get("type") for s in schemas):
            merged = copy.deepcopy(schemas[0])
            merged.pop("_components", None)
            merged["enum"] = list(dict.fromkeys(v for e in enums for v in e))
            return merged
        consts = [s.get("const") for s in schemas]
        if all(c is not None for c in consts) and all(s.get("type") == schemas[0].get("type") for s in schemas):
            return {"type": schemas[0].get("type"), "enum": list(dict.fromkeys(consts))}
        types = {s.get("type") for s in schemas}
        if len(types) == 1:
            merged = {
                k: v for k, v in schemas[0].items() if k not in ("enum", "const", "default", "description", "_components")
            }
            return merged
        # Variants that state one place in different forms (an object in one, a list in another)
        # and are told apart by nothing at it: a union the place's shape cannot read apart.
        return {
            "_union_types": sorted(str(t) for t in types),
            "_union_count": len(schemas),
            "nullable": any(is_schema_nullable(s) for s in schemas),
        }
    keys: list[str] = []
    for s in schemas:
        for k in s["properties"]:
            if k not in keys:
                keys.append(k)
    props = {}
    for k in keys:
        stated = [s["properties"][k] for s in schemas if k in s["properties"]]
        props[k] = merge_variants(stated)
    required = [k for k in keys if all(k in (s.get("required") or []) for s in schemas)]
    return {"type": "object", "properties": props, "required": required}


def build_http_exchange_schema(
    request: dict[str, Any],
    status: int | str,
    body_schema: dict[str, Any] | None,
) -> dict[str, Any]:
    """Canonical HTTP exchange envelope schema matching `codec::tree::http_exchange_node`: the
    request, the one its operation states, then the response, whose body is there exactly where
    the response states content (RFC 9110 section 6.4: a response with no content has none)."""
    status_schema: dict[str, Any] = {"type": "integer"}
    if re.fullmatch(r"[1-5][0-9]{2}", str(status)):
        status_schema["const"] = int(status)
    properties: dict[str, Any] = {
        "request": request,
        "status": status_schema,
        "headers": {"_opaque_headers": True},
    }
    required = ["request", "status", "headers"]
    if body_schema is not None:
        properties["body"] = body_schema
        required.append("body")
    return {"type": "object", "properties": properties, "required": required, "_closed": True}


def compile_sbe_xml_message_to_json_schema(root: ET.Element, template_id: int) -> dict[str, Any]:
    """Compile a FIX SBE XML `<sbe:message>` directly into normalized JSON Schema matching `kalshi_ws_sbe_v1`."""
    types_by_name: dict[str, ET.Element] = {}
    enums_by_name: dict[str, list[int]] = {}
    composites_by_name: dict[str, ET.Element] = {}

    for el in root.iter():
        tag = el.tag.split("}")[-1]
        name = el.attrib.get("name")
        if not name:
            continue
        if tag == "type":
            types_by_name[name] = el
        elif tag == "enum":
            vals = []
            for vv in el:
                if vv.tag.split("}")[-1] == "validValue" and vv.text is not None:
                    vals.append(int(vv.text.strip()))
            enums_by_name[name] = vals
        elif tag == "composite":
            composites_by_name[name] = el

    target_msg = None
    for el in root:
        if el.tag.split("}")[-1] == "message" and int(el.attrib.get("id", -1)) == template_id:
            target_msg = el
            break
    if target_msg is None:
        raise KeyError(f"SBE template_id={template_id} not found in XML schema")

    # SBE header fields projected by `codec::kalshi_ws_sbe_v1::project_node`
    props: dict[str, Any] = {
        "templateId": {"type": "integer", "const": template_id},
        "schemaId": {"type": "integer"},
        "version": {"type": "integer"},
        "blockLength": {"type": "integer"},
    }
    required = ["templateId", "schemaId", "version", "blockLength"]

    def sbe_field_schema(fname: str, ftype: str) -> tuple[dict[str, Any], bool]:
        """Return (json_schema, is_required) for one SBE field."""
        if ftype in enums_by_name:
            return {"type": "integer", "enum": enums_by_name[ftype], "x-enum-name": ftype}, True
        if ftype in composites_by_name:
            if ftype == "indexNumber8":
                # Projected directly as exact decimal Node::Number in codec::kalshi_ws_sbe_v1
                return {"type": "number"}, True
            comp_el = composites_by_name[ftype]
            cprops: dict[str, Any] = {}
            creq: list[str] = []
            for cel in comp_el:
                ctag = cel.tag.split("}")[-1]
                cn = cel.attrib.get("name", "")
                if not cn:
                    continue
                if ctag == "ref":
                    cs, cr = sbe_field_schema(cn, cel.attrib.get("type", ""))
                    cprops[cn] = cs
                    if cr:
                        creq.append(cn)
                elif ctag == "type":
                    prim = cel.attrib.get("primitiveType", "")
                    is_opt = cel.attrib.get("presence", "required") == "optional"
                    if prim in ("uint8", "uint16", "uint32", "uint64"):
                        cprops[cn] = {"type": "integer"}
                    elif prim in ("int8", "int16", "int32", "int64"):
                        cprops[cn] = {"type": "number"}
                    else:
                        cprops[cn] = {"type": "string"}
                    if not is_opt:
                        creq.append(cn)
            if cprops:
                return {"type": "object", "properties": cprops, "required": creq}, True
            return {"type": "object", "_opaque": True}, True
        if ftype == "uuidBytes":
            return {"type": "string"}, True
        if ftype == "utf8Data":
            return {"type": "string"}, True
        if ftype in types_by_name:
            t_el = types_by_name[ftype]
            presence = t_el.attrib.get("presence", "required")
            is_opt = presence == "optional"
            prim = t_el.attrib.get("primitiveType", "")
            if prim in ("uint8", "uint16", "uint32", "uint64"):
                return {"type": "integer"}, not is_opt
            if prim in ("int8", "int16", "int32", "int64"):
                return {"type": "number"}, not is_opt
            if prim == "char":
                return {"type": "string"}, not is_opt
        # Primitive built-ins
        if ftype in ("uint8", "uint16", "uint32", "uint64"):
            return {"type": "integer"}, True
        if ftype in ("int8", "int16", "int32", "int64"):
            return {"type": "number"}, True
        return {"type": "string"}, True

    for child in target_msg:
        tag = child.tag.split("}")[-1]
        cname = child.attrib.get("name", "")
        if tag == "field":
            ftype = child.attrib.get("type", "")
            fschema, freq = sbe_field_schema(cname, ftype)
            # SBE OrderbookSnapshot omits marketId when marketIdPresent is false
            if cname == "marketId" and "marketIdPresent" in props:
                freq = False
            props[cname] = fschema
            if freq:
                required.append(cname)
        elif tag == "group":
            gprops: dict[str, Any] = {}
            greq: list[str] = []
            for gf in child:
                if gf.tag.split("}")[-1] == "field":
                    gfn = gf.attrib["name"]
                    gft = gf.attrib["type"]
                    gs, gr = sbe_field_schema(gfn, gft)
                    gprops[gfn] = gs
                    if gr:
                        greq.append(gfn)
            props[cname] = {
                "type": "array",
                "items": {"type": "object", "properties": gprops, "required": greq},
            }
            required.append(cname)
        elif tag == "data":
            props[cname] = {"type": "string"}
            required.append(cname)

    return {"type": "object", "properties": props, "required": required}


# --- Schema departure applicator (strictly audited, skipped in --mode pure) ----------------------


def apply_departures(schema: dict[str, Any], departures: list[dict[str, Any]]) -> dict[str, Any]:
    """Apply explicit audited schema-departure operations to a compiled JSON Schema AST."""
    root = copy.deepcopy(schema)

    def navigate(node: dict[str, Any], path: list[str]) -> dict[str, Any]:
        cur = node
        for seg in path:
            if seg == "*":
                if "items" in cur and isinstance(cur["items"], dict):
                    cur = cur["items"]
                elif "additionalProperties" in cur and isinstance(cur["additionalProperties"], dict):
                    cur = cur["additionalProperties"]
                else:
                    raise KeyError(f"cannot traverse '*' in {cur.keys()}")
            else:
                # A departure is of a place the schema states: a path through a member the
                # schema does not have is refused, never made.
                props = cur.get("properties")
                if not isinstance(props, dict) or seg not in props:
                    raise KeyError(f"a departure's path names {seg!r}, which the schema does not state")
                cur = props[seg]
        return cur

    for dep in departures:
        op = dep["op"]
        parent_path = dep.get("path", [])
        if op == "add_property":
            target = navigate(root, parent_path)
            target.setdefault("properties", {})[dep["key"]] = copy.deepcopy(dep["schema"])
            if dep.get("required", False):
                req = target.setdefault("required", [])
                if dep["key"] not in req:
                    req.append(dep["key"])
        elif op == "make_optional":
            target = navigate(root, parent_path)
            req = target.get("required") or []
            if dep["key"] in req:
                target["required"] = [k for k in req if k != dep["key"]]
        elif op == "make_required":
            target = navigate(root, parent_path)
            req = target.setdefault("required", [])
            if dep["key"] not in req:
                req.append(dep["key"])
        elif op == "make_nullable":
            target = navigate(root, parent_path)
            target["nullable"] = True
        elif op == "replace_schema":
            if not parent_path:
                root = copy.deepcopy(dep["schema"])
            else:
                parent = navigate(root, parent_path[:-1])
                last = parent_path[-1]
                if last == "*":
                    if "items" in parent:
                        parent["items"] = copy.deepcopy(dep["schema"])
                    elif "additionalProperties" in parent:
                        parent["additionalProperties"] = copy.deepcopy(dep["schema"])
                    else:
                        raise KeyError(f"replace_schema '*' target missing in {parent_path}")
                else:
                    parent.setdefault("properties", {})[last] = copy.deepcopy(dep["schema"])
        elif op == "add_enum_values":
            target = navigate(root, parent_path)
            enum_list = target.setdefault("enum", [])
            for v in dep["values"]:
                if v not in enum_list:
                    enum_list.append(v)
        elif op == "set_written_either":
            target = navigate(root, parent_path)
            target["_written_either"] = True
        elif op == "set_map":
            target = navigate(root, parent_path)
            target["type"] = "object"
            target.pop("properties", None)
            target.pop("required", None)
            target["additionalProperties"] = copy.deepcopy(dep["value_schema"])
        else:
            raise ValueError(f"unknown departure op {op!r}")
    return root


# --- Core JSON Schema AST -> `exact::description::Group` compiler --------------------------------


def make_sliced_datetime_shape(
    prefix: str,
    include_time: bool,
    has_offset: bool,
    has_zone: bool,
    label_gen: LabelAllocator,
) -> tuple[dict[str, Any], dict[str, str]]:
    """Build exact closed Shape::Object matching `codec::tree::slice_{rfc3339,iso_date,ibkr_datetime}_node`."""
    labels: dict[str, str] = {}

    def count_member(key: str, suffix: str, presence: str = "always") -> dict[str, Any]:
        lbl = label_gen.alloc(f"{prefix}_{suffix}")
        labels[suffix] = lbl
        return {
            "kind": "of",
            "key": key,
            "presence": presence,
            "shape": {
                "kind": "token",
                "read": {
                    "label": lbl,
                    "kind": "count",
                    "written": "text",
                    "exponents": {"kind": "none"},
                },
                "also": [],
                "unsaid": None,
            },
        }

    members = [
        count_member("year", "year"),
        count_member("month", "month"),
        count_member("day", "day"),
    ]
    if include_time:
        members.append(count_member("hour", "hour"))
        members.append(count_member("minute", "minute"))
        sec_lbl = label_gen.alloc(f"{prefix}_second")
        labels["second"] = sec_lbl
        members.append(
            {
                "kind": "of",
                "key": "second",
                "presence": "always",
                "shape": {
                    "kind": "token",
                    "read": {
                        "label": sec_lbl,
                        "kind": "number",
                        "written": "text",
                        "exponents": {"kind": "none"},
                        "scale": {"num": 1, "den": 1},
                        "measure": {
                            "kind": "stated",
                            "numerator": {"kind": "count"},
                            "denominator": None,
                        },
                    },
                    "also": [],
                    "unsaid": None,
                },
            }
        )
    if has_offset:
        dir_lbl = label_gen.alloc(f"{prefix}_offset_dir")
        labels["direction"] = dir_lbl
        members.append(
            {
                "kind": "of",
                "key": "offsetDirection",
                "presence": "always",
                "shape": {
                    "kind": "token",
                    "read": {
                        "label": dir_lbl,
                        "kind": "directionOf",
                        "table": [
                            {"token": {"kind": "text", "value": "Z"}, "symbol": "universal"},
                            {"token": {"kind": "text", "value": "z"}, "symbol": "universal"},
                            {"token": {"kind": "text", "value": "+"}, "symbol": "ahead"},
                            {"token": {"kind": "text", "value": "-"}, "symbol": "behind"},
                        ],
                    },
                    "also": [],
                    "unsaid": None,
                },
            }
        )
        members.append(count_member("offsetHours", "offset_hours", presence="mayBeLeftOut"))
        members.append(count_member("offsetMinutes", "offset_minutes", presence="mayBeLeftOut"))
    if has_zone:
        members.append(
            {
                "kind": "of",
                "key": "zone",
                "presence": "mayBeLeftOut",
                "shape": {"kind": "notHeld", "form": {"kind": "text"}},
            }
        )
    return {
        "kind": "object",
        "members": members,
        "additional": {"kind": "absent"},
    }, labels


class LabelAllocator:
    """The binding labels of one group. A label a meaning states is reserved before anything is
    named, claimed where its statement is compiled, and never renamed: a label stated twice in one
    group is refused. A label the compiler names itself (a closed enum's, a date-time's parts)
    avoids every label used or reserved."""

    def __init__(self, reserved: set[str] | None = None) -> None:
        self.used: set[str] = set()
        self.reserved: set[str] = set(reserved or ())
        self.claimed: set[str] = set()

    def claim(self, label: str) -> str:
        if label in self.claimed or label in self.used:
            raise ValueError(f"the label {label!r} is stated twice in one group")
        self.claimed.add(label)
        self.used.add(label)
        return label

    def alloc(self, base: str) -> str:
        clean = "".join(ch if (ch.isalnum() or ch == "_") else "_" for ch in base).strip("_")
        if not clean:
            clean = "b"
        taken = self.used | self.reserved
        if clean not in taken:
            self.used.add(clean)
            return clean
        i = 2
        while f"{clean}_{i}" in taken:
            i += 1
        out = f"{clean}_{i}"
        self.used.add(out)
        return out


def path_key(path: tuple[str, ...]) -> str:
    return ".".join(path)


def compile_group(
    schema: dict[str, Any],
    origin: str,
    additional_policy: dict[str, Any],
    telling_paths: set[tuple[str, ...]],
    telling_key_paths: set[tuple[str, ...]],
    sliced_dt_paths: dict[tuple[str, ...], str],
    meaning_fields: dict[str, dict[str, Any]],
    meaning_instants: dict[str, list[dict[str, Any]]],
    manifest: dict[str, dict[str, Any]],
    mode: str,
    cur_path: tuple[str, ...] = (),
    leading_map_key_label: str | None = None,
) -> dict[str, Any]:
    """Compile one JSON Schema node into a closed `exact::description::Group`."""
    lalloc = LabelAllocator(stated_labels(meaning_fields, cur_path) if mode == "full" else set())
    if leading_map_key_label is not None:
        lalloc.used.add(leading_map_key_label)
    dt_label_map: dict[str, dict[str, str]] = {}

    def compile_shape(sc: dict[str, Any], path: tuple[str, ...]) -> dict[str, Any]:
        pk = path_key(path)
        m_ov = meaning_fields.get(pk) if mode == "full" else None

        # 1. Telling discriminator path
        if path in telling_paths:
            return {"kind": "telling"}

        # 2. Meaning override: explicit NotHeld
        if m_ov is not None and m_ov.get("kind") == "notHeld":
            form = m_ov.get("form") or {"kind": "any"}
            out_nh: dict[str, Any] = {"kind": "notHeld", "form": copy.deepcopy(form)}
            if "why" in m_ov:
                out_nh["why"] = m_ov["why"]
            return out_nh

        # 3. Codec-sliced date/date-time object
        if path in sliced_dt_paths:
            dt_kind = sliced_dt_paths[path]
            prefix = (m_ov.get("labelPrefix") if m_ov else None) or (path[-1] if path else "dt")
            shape, lbls = make_sliced_datetime_shape(
                prefix=prefix,
                include_time=(dt_kind in ("rfc3339", "ibkr_datetime")),
                has_offset=(dt_kind == "rfc3339"),
                has_zone=(dt_kind == "ibkr_datetime"),
                label_gen=lalloc,
            )
            dt_label_map[pk] = lbls
            return shape

        # 4. Meaning override: explicit Token / Binding
        if m_ov is not None and m_ov.get("kind") == "token":
            read_b = copy.deepcopy(m_ov["read"])
            if read_b.get("label"):
                read_b["label"] = lalloc.claim(read_b["label"])
            else:
                read_b["label"] = lalloc.alloc(path[-1] if path else "val")
            also_list = []
            for ab in m_ov.get("also", []):
                ab2 = copy.deepcopy(ab)
                if ab2.get("label"):
                    ab2["label"] = lalloc.claim(ab2["label"])
                else:
                    ab2["label"] = lalloc.alloc(f"{read_b['label']}_also")
                also_list.append(ab2)
            unsaid = None
            if m_ov.get("unsaid") is not None:
                u = m_ov["unsaid"]
                unsaid = {
                    "tokens": u["tokens"],
                    "by": resolve_citation_spec(manifest, u["by"]),
                }
            return {"kind": "token", "read": read_b, "also": also_list, "unsaid": unsaid}

        # 5. Meaning override: explicit Map
        if m_ov is not None and m_ov.get("kind") == "map":
            val_schema = sc.get("additionalProperties")
            if not isinstance(val_schema, dict):
                val_schema = m_ov.get("valueSchema") or {"_opaque": True}
            key_b = copy.deepcopy(m_ov["key"])
            key_lbl = key_b.get("label") or f"{path[-1]}_key"
            key_b["label"] = key_lbl
            el_group = compile_group(
                val_schema,
                origin,
                additional_policy,
                telling_paths,
                telling_key_paths,
                sliced_dt_paths,
                meaning_fields,
                meaning_instants,
                manifest,
                mode,
                cur_path=path + ("*",),
                leading_map_key_label=key_lbl,
            )
            return {"kind": "map", "key": key_b, "element": el_group}

        # 6. Opaque / untyped / recursive schema nodes -> Shape::NotHeld { form: Any }
        if sc.get("_opaque_headers"):
            return {"kind": "notHeld", "form": {"kind": "any"}, "why": "HTTP transport response headers"}
        if sc.get("_closed") and sc.get("properties") == {}:
            # An object the schema closes with nothing in it: a request with no query.
            return {"kind": "object", "members": [], "additional": {"kind": "absent"}}
        if sc.get("_opaque") or sc.get("_recursive_opaque"):
            return {"kind": "notHeld", "form": {"kind": "any"}, "why": "untyped or recursive schema object"}
        if "_union_types" in sc:
            if path == ():
                raise ValueError(
                    f"root schema is an undiscriminated union {sc['_union_types']}; split via Telling"
                )
            return {
                "kind": "notHeld",
                "form": {"kind": "any"},
                "why": f"non-discriminated nested schema union ({sc.get('_union_count', '?')} branches: {sc['_union_types']})",
            }

        stype = sc.get("type")
        if isinstance(stype, list):
            non_null_t = [t for t in stype if t != "null"]
            stype = non_null_t[0] if len(non_null_t) == 1 else None

        # 7. Object or Map
        if stype == "object" or isinstance(sc.get("properties"), dict) or isinstance(sc.get("additionalProperties"), dict):
            props = sc.get("properties")
            if isinstance(props, dict) and len(props) > 0:
                req_set = set(sc.get("required") or [])
                members = []
                for k, prop_sc in props.items():
                    child_path = path + (k,)
                    cpk = path_key(child_path)
                    child_m = meaning_fields.get(cpk) if mode == "full" else None
                    # Check Part::ListOrNone
                    if child_m is not None and child_m.get("partKind") == "listOrNone":
                        item_sc = prop_sc.get("items") if isinstance(prop_sc, dict) else None
                        if not isinstance(item_sc, dict):
                            item_sc = {"_opaque": True}
                        el_group = compile_group(
                            item_sc,
                            origin,
                            additional_policy,
                            telling_paths,
                            telling_key_paths,
                            sliced_dt_paths,
                            meaning_fields,
                            meaning_instants,
                            manifest,
                            mode,
                            cur_path=child_path + ("*",),
                        )
                        members.append(
                            {
                                "kind": "listOrNone",
                                "key": k,
                                "element": el_group,
                                "by": resolve_citation_spec(manifest, child_m["by"]),
                            }
                        )
                        continue

                    # Part::Carries: a place of the root group that carries one of the act's own
                    # coordinates, which the desk does not write.
                    if isinstance(prop_sc, dict) and "_carries" in prop_sc:
                        if "*" in child_path:
                            raise ValueError(
                                f"{cpk}: a carried place is a member of the root group's objects only"
                            )
                        members.append(
                            {"kind": "carries", "key": k, "coordinate": copy.deepcopy(prop_sc["_carries"])}
                        )
                        continue
                    is_req = k in req_set
                    is_null = is_schema_nullable(prop_sc)
                    on_telling = any(
                        len(tp) >= len(child_path) and tp[: len(child_path)] == child_path
                        for tp in telling_paths
                    ) or any(
                        len(kp) >= len(child_path) and kp[: len(child_path)] == child_path
                        for kp in telling_key_paths
                    )
                    if child_m is not None and "presence" in child_m:
                        pres = child_m["presence"]
                    elif on_telling:
                        pres = "always"
                    elif is_req and not is_null:
                        pres = "always"
                    elif is_req and is_null:
                        pres = "mayBeNull"
                    elif (not is_req) and not is_null:
                        pres = "mayBeLeftOut"
                    else:
                        pres = "mayBeLeftOutOrNull"

                    members.append(
                        {
                            "kind": "of",
                            "key": k,
                            "presence": pres,
                            "shape": compile_shape(prop_sc, child_path),
                        }
                    )
                # HTTP exchange root & `request` wrapper are always strictly closed (`Additional::Absent`).
                # A request is closed by its operation (`_closed`): nothing it does not state is in
                # one.
                is_http_envelope = path == () and set(props.keys()) == {"request", "status", "headers", "body"}
                closed = is_http_envelope or bool(sc.get("_closed"))
                add_pol = object_additional(sc, closed, additional_policy, path_key(path))
                return {"kind": "object", "members": members, "additional": add_pol}

            add_props = sc.get("additionalProperties")
            if isinstance(add_props, dict):
                key_lbl = f"{path[-1] if path else 'entry'}_key"
                el_group = compile_group(
                    add_props,
                    origin,
                    additional_policy,
                    telling_paths,
                    telling_key_paths,
                    sliced_dt_paths,
                    meaning_fields,
                    meaning_instants,
                    manifest,
                    mode,
                    cur_path=path + ("*",),
                    leading_map_key_label=key_lbl,
                )
                return {
                    "kind": "map",
                    "key": {"label": key_lbl, "kind": "text"},
                    "element": el_group,
                }

            return {
                "kind": "notHeld",
                "form": {"kind": "any"},
                "why": "schema declares free-form object with no properties",
            }

        # 8. Array -> Tuple or List
        if stype == "array" or "items" in sc or "prefixItems" in sc:
            if isinstance(sc.get("prefixItems"), list):
                tparts = [
                    compile_shape(ps, path + (str(idx),))
                    for idx, ps in enumerate(sc["prefixItems"])
                ]
                return {"kind": "tuple", "parts": tparts}
            items = sc.get("items")
            if isinstance(items, list):
                tparts = [compile_shape(ps, path + (str(idx),)) for idx, ps in enumerate(items)]
                return {"kind": "tuple", "parts": tparts}
            if isinstance(items, dict):
                min_i = sc.get("minItems")
                max_i = sc.get("maxItems")
                if min_i is not None and max_i is not None and min_i == max_i and min_i > 0 and min_i <= 4:
                    # Check if meaning overlay addresses tuple positions ("0", "1", ...)
                    has_pos_meaning = any(
                        path_key(path + (str(i),)) in meaning_fields for i in range(min_i)
                    )
                    if has_pos_meaning:
                        tparts = [
                            compile_shape(items, path + (str(idx),)) for idx in range(min_i)
                        ]
                        return {"kind": "tuple", "parts": tparts}
                el_group = compile_group(
                    items,
                    origin,
                    additional_policy,
                    telling_paths,
                    telling_key_paths,
                    sliced_dt_paths,
                    meaning_fields,
                    meaning_instants,
                    manifest,
                    mode,
                    cur_path=path + ("*",),
                )
                return {"kind": "list", "element": el_group}
            return {
                "kind": "notHeld",
                "form": {"kind": "any"},
                "why": "schema declares array without items",
            }

        # 9. Closed enum -> KeyOf (plus automatic UNSPECIFIED detection in full mode if configured)
        if isinstance(sc.get("enum"), list) and len(sc["enum"]) > 0:
            enum_vals = sc["enum"]
            all_str = all(isinstance(v, str) for v in enum_vals)
            all_int = all(isinstance(v, int) and not isinstance(v, bool) for v in enum_vals)
            enum_reg = f"{origin}.{sc.get('x-enum-name') or (path[-1] if path else 'enum')}"
            lbl = lalloc.alloc(path[-1] if path else "enum")
            if all_str:
                table = [
                    {"token": {"kind": "text", "value": v}, "symbol": v}
                    for v in dict.fromkeys(enum_vals)
                ]
                return {
                    "kind": "token",
                    "read": {"label": lbl, "kind": "keyOf", "registry": enum_reg, "table": table},
                    "also": [],
                    "unsaid": None,
                }
            if all_int:
                table = [
                    {"token": {"kind": "number", "value": str(v)}, "symbol": str(v)}
                    for v in dict.fromkeys(enum_vals)
                ]
                return {
                    "kind": "token",
                    "read": {"label": lbl, "kind": "keyOf", "registry": enum_reg, "table": table},
                    "also": [],
                    "unsaid": None,
                }

        # 10. Typed unbound primitive leaves -> Shape::NotHeld { form } (f3658a8: zero invented measures!)
        if stype == "string":
            return {"kind": "notHeld", "form": {"kind": "text"}}
        if stype == "boolean":
            return {"kind": "notHeld", "form": {"kind": "flag"}}
        if stype == "integer":
            written = written_of(sc)
            return {
                "kind": "notHeld",
                "form": {
                    "kind": "numeral",
                    "written": written,
                    "exponents": {"kind": "none"},
                },
            }
        if stype == "number":
            written = written_of(sc)
            return {
                "kind": "notHeld",
                "form": {
                    "kind": "numeral",
                    "written": written,
                    "exponents": {"kind": "upTo", "greatest": 308},
                },
            }
        return {
            "kind": "notHeld",
            "form": {"kind": "any"},
            "why": "schema leaf has no declared type",
        }

    shape = compile_shape(schema, cur_path)

    # Assemble instants for this group
    instants: list[dict[str, Any]] = []
    if mode == "full":
        group_key = path_key(cur_path)
        for ispec in meaning_instants.get(group_key, []):
            made = copy.deepcopy(ispec["made"])
            # Shorthand: auto-wire sliced dateTime/date fields from dt_label_map
            if made.get("kind") == "slicedDateTime":
                dt_pk = made["path"]
                lbls = dt_label_map[dt_pk]
                if "direction" in lbls:
                    offset = {
                        "kind": "message",
                        "direction": lbls["direction"],
                        "hours": lbls["offset_hours"],
                        "minutes": lbls["offset_minutes"],
                    }
                else:
                    offset = copy.deepcopy(made["offset"])
                made = {
                    "kind": "dateTime",
                    "year": lbls["year"],
                    "month": lbls["month"],
                    "day": lbls["day"],
                    "hour": lbls["hour"],
                    "minute": lbls["minute"],
                    "second": lbls["second"],
                    "offset": offset,
                }
            elif made.get("kind") == "slicedDate":
                dt_pk = made["path"]
                lbls = dt_label_map[dt_pk]
                made = {
                    "kind": "date",
                    "year": lbls["year"],
                    "month": lbls["month"],
                    "day": lbls["day"],
                    "offset": copy.deepcopy(made["offset"]),
                }
            instants.append(
                {
                    "label": ispec["label"],
                    "clock": ispec["clock"],
                    "precision": ispec["precision"],
                    "made": made,
                }
            )

    return {"shape": shape, "instants": instants}


def written_of(sc: dict[str, Any]) -> str:
    """How a numeral is written: as text where it is a request's parameter (`_written`), as
    either where the venue's wire departs to text (`_written_either`), and as a number
    otherwise."""
    if sc.get("_written") == "text":
        return "text"
    if sc.get("_written_either"):
        return "either"
    return "number"


def is_schema_nullable(sc: Any) -> bool:
    if not isinstance(sc, dict):
        return False
    if sc.get("nullable") is True:
        return True
    t = sc.get("type")
    if isinstance(t, list) and "null" in t:
        return True
    return False


def resolve_citation_spec(manifest: dict[str, dict[str, Any]], cspec: dict[str, Any]) -> dict[str, Any]:
    """A citation in the catalog's one form (`{source, version, span}`, the form the catalog's
    reader parses): one written in it already, or a document's key with where in it: a span of
    bytes (`start`, `stop`); the span from the first byte of a text the document holds exactly once
    (`from`) through the last byte of the first occurrence after it of another (`through`), so a
    citation is located by its own words; or, with neither, the whole document."""
    if "source" in cspec and "version" in cspec and "span" in cspec:
        return copy.deepcopy(cspec)
    doc_key = cspec["doc_key"]
    if "from" in cspec:
        data = (SOURCES_DIR / manifest[doc_key]["file"]).read_bytes()
        opening = cspec["from"].encode("utf-8")
        start = data.find(opening)
        if start == -1 or data.find(opening, start + 1) != -1:
            raise ValueError(f"{doc_key}: {cspec['from']!r} occurs {data.count(opening)} times, not once")
        closing = cspec["through"].encode("utf-8")
        last = data.find(closing, start)
        if last == -1:
            raise ValueError(f"{doc_key}: {cspec['through']!r} does not occur after {cspec['from']!r}")
        return citation_for_doc(manifest, doc_key, start, last + len(closing))
    if "start" in cspec:
        return citation_for_doc(manifest, doc_key, cspec["start"], cspec["stop"])
    return citation_for_doc(manifest, doc_key)


def open_dialect(spec: dict[str, Any], store: SchemaStore) -> str | None:
    """The schema dialect a received row's source is written in, where that dialect states what an
    object admits beyond its stated members: an OpenAPI document's version line (3.0 or 3.1, by
    its major and minor numbers), an AsyncAPI document's, or a JSON Schema stated with no
    version. A source in no such dialect (a publisher's prose, a CSV header, an SBE layout, and
    every request the desk sends) has none."""
    kind = spec["source"]
    if kind == "asyncapi3":
        # What the desk sends is its own frame, closed; what it receives is read in the document's
        # dialect.
        if spec.get("direction") != "received":
            return None
        kind = "asyncapi"
    elif kind not in ("openapi", "asyncapi"):
        return None
    doc, _ = store.load_doc(spec["doc_key"])
    declared = doc.get(kind) if isinstance(doc, dict) else None
    if declared is None:
        if kind == "asyncapi":
            return "json schema"
        raise ValueError(f"{spec['doc_key']}: an OpenAPI document that states no version")
    major_minor = tuple(str(declared).split(".")[:2])
    dialects = {
        ("openapi", ("3", "0")): "openapi 3.0",
        ("openapi", ("3", "1")): "openapi 3.1",
        ("asyncapi", ("3", "0")): "asyncapi 3.0",
    }
    found = dialects.get((kind, major_minor))
    if found is None:
        raise ValueError(f"{spec['doc_key']}: {kind} {declared!r}, whose objects' openness no dialect here states")
    return found


def object_additional(sc: dict[str, Any], closed: bool, policy: dict[str, Any], where: str) -> dict[str, Any]:
    """What an object with stated members admits beyond them. One the desk's own forms close (a
    request, an exchange) admits nothing. Under a dialect (`policy` of kind `dialect`), the object's
    own `additionalProperties` decides: false admits nothing, and absent or true admits any other
    member, unread, by the dialect's statement that an object is open unless it says otherwise. A
    schema there types the others, which no description can read yet (it would read each other
    member by a group of its own), so such an object stays closed, which refuses what the publisher
    admits rather than admit what it refuses, and is named at compile (`typed` in the policy).
    Outside a dialect, the row's own policy."""
    if closed:
        return {"kind": "absent"}
    if policy["kind"] != "dialect":
        return copy.deepcopy(policy)
    extra = sc.get("additionalProperties", True)
    if extra is False:
        return {"kind": "absent"}
    if extra is True or extra == {}:
        return {"kind": "unread", "by": copy.deepcopy(policy["open"])}
    policy["typed"].append(where or "(root)")
    return {"kind": "absent"}


def resolve_telling_citations(manifest: dict[str, dict[str, Any]], telling: dict[str, Any]) -> dict[str, Any]:
    t = copy.deepcopy(telling)
    k = t["kind"]
    if k == "byToken":
        t.pop("others", None)
        t["kinds"] = [
            {"token": e["token"], "telling": resolve_telling_citations(manifest, e["telling"])}
            for e in t["kinds"]
        ]
    elif k == "byKey":
        t["kinds"] = [
            {"key": e["key"], "telling": resolve_telling_citations(manifest, e["telling"])}
            for e in t["kinds"]
        ]
    return t


def collect_telling_paths_by_row(
    channels: list[dict[str, Any]],
) -> tuple[dict[str, set[tuple[str, ...]]], dict[str, set[tuple[str, ...]]]]:
    """Compute dispatch paths (Shape::Telling) and own-key paths (Presence::Always) per row."""
    by_token: dict[str, set[tuple[str, ...]]] = {}
    by_key: dict[str, set[tuple[str, ...]]] = {}

    def walk(
        t: dict[str, Any],
        tok_paths: list[tuple[str, ...]],
        key_paths: list[tuple[str, ...]],
    ) -> None:
        k = t["kind"]
        if k == "row":
            by_token.setdefault(t["row"], set()).update(tok_paths)
            by_key.setdefault(t["row"], set()).update(key_paths)
        elif k == "byToken":
            seg_tuple = tuple(s["key"] if "key" in s else str(s["position"]) for s in t["path"])
            nxt = tok_paths + [seg_tuple]
            for e in t["kinds"]:
                walk(e["telling"], nxt, key_paths)
        elif k == "byStatus":
            status_path = tuple(s["key"] if "key" in s else str(s["position"]) for s in t["path"])
            for e in t["kinds"]:
                if "row" in e:
                    walk({"kind": "row", "row": e["row"]}, tok_paths + [status_path], key_paths)
        elif k == "byKey":
            base_tuple = tuple(s["key"] if "key" in s else str(s["position"]) for s in t["path"])
            for e in t["kinds"]:
                walk(e["telling"], tok_paths, key_paths + [base_tuple + (e["key"],)])

    for ch in channels:
        walk(ch["telling"], [], [])
    return by_token, by_key


DESK = {"registry": "party", "code": "desk"}


def rows_told(telling: dict[str, Any]) -> list[str]:
    """Every row a telling leads to, in order."""
    if telling["kind"] == "row":
        return [telling["row"]]
    if telling["kind"] == "byStatus":
        return list(dict.fromkeys(entry["row"] for entry in telling["kinds"] if "row" in entry))
    found: list[str] = []
    for entry in telling["kinds"]:
        for row in rows_told(entry["telling"]):
            if row not in found:
                found.append(row)
    return found


def sent_flow(origin: str, channel: str, grammar: str, telling: dict[str, Any]) -> dict[str, Any]:
    """A channel's sent flow: what the desk sends the origin on it, spoken by the desk."""
    return {
        "flow": {"kind": "sent", "origin": origin, "channel": channel},
        "party": copy.deepcopy(DESK),
        "grammar": grammar,
        "httpExchange": False,
        "telling": telling,
    }


def derived_http_sent(sources_cfg: dict[str, Any], store: SchemaStore) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """The sent flow of every HTTP channel, from the operation its exchange rows read: the
    request that operation states, as its document names it."""
    rows_by_id = {r["rowId"]: r for r in sources_cfg["rows"]}
    channels: list[dict[str, Any]] = []
    rows: dict[str, dict[str, Any]] = {}
    for ch in sources_cfg["channels"]:
        flow = ch["flow"]
        if flow["kind"] != "received" or not ch["httpExchange"]:
            continue
        told = rows_told(ch["telling"])
        operations: list[tuple[str, ...]] = []
        for row_id in told:
            sch = rows_by_id[row_id]["schema"]
            if sch["source"] == "openapi" and sch.get("wrap_http_exchange"):
                op: tuple[str, ...] = ("openapi", sch["doc_key"], sch["openapi_path"], sch["method"].lower())
            elif sch["source"] == "wire_schema" and sch.get("wrap_http_exchange"):
                op = ("wire", sch["wire_key"])
            else:
                raise ValueError(f"{row_id}: an exchange row whose request no document states")
            if op not in operations:
                operations.append(op)
        if len(operations) != 1:
            raise ValueError(f"{flow['channel']}: its exchange rows read {len(operations)} operations")
        (op,) = operations
        prefix = told[0].split(".")[0]
        if op[0] == "openapi":
            doc, _ = store.load_doc(op[1])
            operation_id = doc["paths"][op[2]][op[3]]["operationId"]
            row_id = f"{prefix}.request.{operation_id}"
            schema = {"source": "openapi_request", "doc_key": op[1], "openapi_path": op[2], "method": op[3]}
        else:
            row_id = f"{prefix}.request.{op[1]}"
            schema = {"source": "wire_request", "wire_key": op[1]}
        channels.append(sent_flow(flow["origin"], flow["channel"], ch["grammar"], {"kind": "row", "row": row_id}))
        if row_id in rows:
            rows[row_id]["channels"].append(flow["channel"])
        else:
            rows[row_id] = {
                "rowId": row_id,
                "origin": rows_by_id[told[0]]["origin"],
                "channels": [flow["channel"]],
                "schema": schema,
                "additional": {"kind": "absent"},
                "fixtures": [],
            }
    return channels, list(rows.values())


def const_at(schema: dict[str, Any], keys: list[str]) -> str:
    """The one value a message's schema states at a path of keys: a `const`, or an enum of one."""
    cur = schema
    for k in keys:
        cur = cur["properties"][k]
    if "const" in cur:
        return str(cur["const"])
    if isinstance(cur.get("enum"), list) and len(cur["enum"]) == 1:
        return str(cur["enum"][0])
    raise ValueError(f"a message states no one value at {keys}")


def values_at(schema: dict[str, Any], keys: list[str]) -> list[str]:
    """Each value a message's schema states at a path of keys: its `const`, or each of its enum's."""
    cur = schema
    for k in keys:
        cur = cur["properties"][k]
    if "const" in cur:
        return [str(cur["const"])]
    if isinstance(cur.get("enum"), list) and cur["enum"]:
        return [str(v) for v in cur["enum"]]
    raise ValueError(f"a message states no value at {keys}")


def generated_sent(sources_cfg: dict[str, Any], store: SchemaStore) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """The sent flows the sources' `sent` sections generate: from an AsyncAPI
    document's send messages, one row for each value the messages are told apart by (their
    variants merged), or from transcribed wire schemas, one row each."""
    channels: list[dict[str, Any]] = []
    rows: list[dict[str, Any]] = []
    for entry in sources_cfg.get("sent", []):
        prefix = entry["rowPrefix"]
        kinds: list[tuple[str | None, str, dict[str, Any], str, str | None]] = []
        selector = None
        if "asyncapi" in entry:
            spec = entry["asyncapi"]
            selector = spec.get("channelSelector")
            groups: dict[tuple[str | None, str | None], list[dict[str, str]]] = {}
            for dk in spec["documents"]:
                doc, _ = store.load_doc(dk)
                for m in doc.get("sendMessages") or []:
                    payload = store.expand_schema(m["jsonPayloadSchema"], doc)
                    # A message is of each kind its documents state at the telling place: one
                    # message whose place admits several values is a variant of each of them.
                    values: list[str | None] = values_at(payload, spec["tellBy"]) if spec["tellBy"] else [None]
                    selected = None
                    if selector is not None:
                        place = schema_at(payload, selector)
                        selected = place.get("const", place.get("default")) if isinstance(place, dict) else None
                        if not isinstance(selected, str) or not selected:
                            raise ValueError(f"{dk}: the message {m['id']} states no channel at {selector}")
                    for value in values:
                        groups.setdefault((value, selected), []).append({"doc_key": dk, "message_id": m["id"]})
            for (value, selected), messages in groups.items():
                name = value if value is not None else "message"
                row_id = f"{prefix}.{name}.{selected}" if selected is not None else f"{prefix}.{name}"
                kinds.append((value, row_id, {"source": "asyncapi_send", "messages": messages}, name, selected))
            tell_by = spec["tellBy"]
        else:
            tell_by = entry["wire"]["tellBy"]
            for wkey in entry["wire"]["keys"]:
                value = const_at(store.expand_schema(store.wire_schemas[wkey]["schema"], store.wire_schemas[wkey]), tell_by) if tell_by else None
                kinds.append(
                    (value, f"{prefix}.{wkey}", {"source": "wire_schema", "wire_key": wkey}, value if value is not None else wkey, None)
                )
        if tell_by:
            telling: dict[str, Any] = {
                "kind": "byToken",
                "path": [{"key": k} for k in tell_by],
                "kinds": [
                    {"token": {"kind": "text", "value": value}, "telling": {"kind": "row", "row": row_id}}
                    for value, row_id, _, _, _ in kinds
                ],
            }
            if selector is not None:
                commands: dict[str, list[dict[str, Any]]] = {}
                for value, row_id, _, _, selected in kinds:
                    if value is None or selected is None:
                        raise ValueError(f"{prefix}: a channel selector needs a command and a channel")
                    commands.setdefault(value, []).append({
                        "token": {"kind": "text", "value": selected},
                        "telling": {"kind": "row", "row": row_id},
                    })
                telling["kinds"] = [
                    {"token": {"kind": "text", "value": value}, "telling": {
                        "kind": "byToken", "path": [{"key": k} for k in selector], "kinds": variants,
                    }} for value, variants in commands.items()
                ]
        else:
            if len(kinds) != 1:
                raise ValueError(f"{prefix}: {len(kinds)} kinds of message told apart by nothing")
            telling = {"kind": "row", "row": kinds[0][1]}
        for channel in entry["channels"]:
            channels.append(sent_flow(entry["origin"], channel, entry["grammar"], copy.deepcopy(telling)))
        for _, row_id, schema, name, _ in kinds:
            rows.append(
                {
                    "rowId": row_id,
                    "origin": entry["origin"],
                    "channels": list(entry["channels"]),
                    "schema": schema,
                    "additional": {"kind": "absent"},
                    "fixtures": [],
                    # The step this kind of message is, as the entry states it by the kind's name.
                    "sent": {
                        "kind": name,
                        "steps": entry.get("steps", {}),
                        "states": entry.get("states", []),
                        "account": entry.get("account"),
                        "authenticated": entry.get("authenticated"),
                    },
                }
            )
    return channels, rows


def schema_at(schema: Any, steps: list[str]) -> Any:
    """The schema a message states at a path of steps: each key a property of an object, and each
    position (`0`, `1`, ...) or `*` an element of a list, a tuple's part where it states parts.
    None where the message states no such place."""
    cur = schema
    for step in steps:
        if not isinstance(cur, dict):
            return None
        props = cur.get("properties")
        if isinstance(props, dict) and step in props:
            cur = props[step]
        elif step == "*" and isinstance(cur.get("items"), dict):
            cur = cur["items"]
        elif step.isdigit() and isinstance(cur.get("prefixItems"), list) and int(step) < len(cur["prefixItems"]):
            cur = cur["prefixItems"][int(step)]
        elif step.isdigit() and isinstance(cur.get("items"), dict):
            cur = cur["items"]
        else:
            return None
    return cur


def path_values(schema: Any, steps: list[str]) -> list[str] | None:
    """The values a message admits at a path of steps (`schema_at`): its const, or each of its
    enum's, in order. None where it states no place there, or no values."""
    cur = schema_at(schema, steps)
    if not isinstance(cur, dict):
        return None
    if "const" in cur:
        return [str(cur["const"])]
    if isinstance(cur.get("enum"), list) and cur["enum"]:
        return [str(v) for v in cur["enum"]]
    return None


def text_at(schema: Any, steps: list[str]) -> bool:
    """Whether a message states a text at a path of steps: a string, or a string or null."""
    cur = schema_at(schema, steps)
    if not isinstance(cur, dict):
        return False
    stated = cur.get("type")
    return stated == "string" or (isinstance(stated, list) and "string" in stated)


def held_to(schema: dict[str, Any], steps: list[str], value: str) -> dict[str, Any]:
    """A message's schema cut to the messages whose place at a path of keys holds one told value: a
    scalar there admits that value alone, and a list told by its first element becomes a list of
    that one element, holding the value (the desk names one value where the place tells its row)."""
    root = copy.deepcopy(schema)
    if not steps or steps[0].isdigit():
        raise ValueError(f"a told path {steps} begins at no key of the message")
    holder: dict[str, Any] = root
    for at, step in enumerate(steps):
        last = at == len(steps) - 1
        props = holder.get("properties") if isinstance(holder, dict) else None
        if isinstance(props, dict) and step in props:
            if last:
                props[step] = dict({k: v for k, v in props[step].items() if k != "const"}, enum=[value])
                return root
            nxt = steps[at + 1]
            if nxt == "0" and at + 1 == len(steps) - 1 and isinstance(props[step].get("items"), dict):
                item = {k: v for k, v in props[step]["items"].items() if k != "const"}
                item["enum"] = [value]
                props[step] = {"type": "array", "prefixItems": [item], "minItems": 1, "maxItems": 1}
                return root
            holder = props[step]
        else:
            raise KeyError(f"a told path {steps} leads to no place of the message at {step!r}")
    raise ValueError(f"a told path {steps} holds no value")


def telling_segment(step: str) -> dict[str, Any]:
    """A step of a telling's path: a position where it is a numeral, a key otherwise."""
    return {"position": int(step)} if step.isdigit() else {"key": step}


def message_component(doc: Any, ref: str) -> str:
    """The component message an operation's reference names (`#/channels/<c>/messages/<m>`), which
    is itself a reference to `#/components/messages/<name>` or the message whole, by its key."""
    tokens = ref.split("/")
    if len(tokens) != 5 or tokens[0] != "#" or tokens[1] != "channels" or tokens[3] != "messages":
        raise ValueError(f"an operation names {ref!r}, which is no channel's message")
    held = doc["channels"][tokens[2]]["messages"][tokens[4]]
    target = held.get("$ref") if isinstance(held, dict) else None
    if target is None:
        return tokens[4]
    parts = target.split("/")
    if len(parts) != 4 or parts[:3] != ["#", "components", "messages"]:
        raise ValueError(f"{ref} names {target!r}, which is no component message")
    return parts[3]


ASYNCAPI_ENTRY = {
    "origin", "party", "grammar", "channel", "document", "accept", "rowPrefix", "received", "sent",
    "slicedDateTimes", "embeddedJson", "why",
}
ASYNCAPI_SENT = {"tell", "deeper", "carries", "steps", "states", "account", "authenticated", "alsoOn"}


def generated_asyncapis(
    sources_cfg: dict[str, Any], store: SchemaStore
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[str]]:
    """Every message each AsyncAPI 3.0 document states (the sources' `asyncapis`), on its channel,
    in both directions. An operation whose action is `send` is the server's to send, so its
    messages are what the desk receives; one whose action is `receive` is the server's to take, so
    its messages are what the desk sends.

    The desk's received messages are told apart by the values their payloads admit at the entry's
    received path, and its sent ones by those at the sent path, then, for a kind the entry splits
    deeper, by the values each variant admits at that kind's deeper path: one row for each value,
    the variants that admit it merged, and each place the row is told by held to its value. A sent
    row is a step of the kind it is, as the entry states the steps, and every member the entry says
    an act carries is carried there, cited. A date-time the grammar slices is sliced in a row
    exactly where its message states a text at that path.

    A message offered in a type the channel's grammar does not read (a control frame), or one that
    admits no value where its kind is told, is described by no row: each is returned by name, with
    why."""
    channels: list[dict[str, Any]] = []
    rows: list[dict[str, Any]] = []
    undescribed: list[str] = []
    for entry in sources_cfg.get("asyncapis", []):
        unread = sorted(set(entry) - ASYNCAPI_ENTRY)
        if unread:
            raise ValueError(f"an asyncapis entry with members no reader reads: {unread}")
        sent_spec = entry["sent"]
        unread = sorted(set(sent_spec) - ASYNCAPI_SENT)
        if unread:
            raise ValueError(f"an asyncapis entry's sent with members no reader reads: {unread}")
        dk = entry["document"]
        doc, _ = store.load_doc(dk)
        components = (doc.get("components") or {}).get("messages") or {}
        default_type = doc.get("defaultContentType")
        actions: dict[str, set[str]] = {}
        for op in (doc.get("operations") or {}).values():
            for ref in op.get("messages") or []:
                actions.setdefault(message_component(doc, ref["$ref"]), set()).add(op["action"])
        payloads: dict[str, Any] = {}
        received: dict[str, list[str]] = {}
        sent: dict[str, list[str]] = {}
        for name, acts in actions.items():
            message = components[name]
            content = message.get("contentType", default_type)
            if content not in entry["accept"]:
                undescribed.append(f"{dk} {name}: offered as {content}, which the channel's grammar does not read")
                continue
            payload = store.expand_schema(message["payload"], doc)
            payloads[name] = payload
            for action, side, groups in (("send", entry["received"], received), ("receive", sent_spec, sent)):
                if action not in acts:
                    continue
                values = path_values(payload, side["tell"])
                if values is None:
                    undescribed.append(f"{dk} {name}: admits no value at {'.'.join(side['tell'])}, where its kind is told")
                    continue
                for value in values:
                    held = groups.setdefault(value, [])
                    if name not in held:
                        held.append(name)
        prefix = entry["rowPrefix"]
        channel = entry["channel"]
        embedded = entry.get("embeddedJson", {})
        stray = sorted(set(embedded) - set(received))
        if stray:
            raise ValueError(f"{dk}: embedded JSON stated for kinds it sends none of: {stray}")
        kinds = []
        # A kind the document's messages share a type for, told apart one step deeper by the values
        # each admits at the entry's path for it (`received.deeper`), is one row for each value.
        received_deeper = entry["received"].get("deeper", {})
        stray = sorted(set(received_deeper) - set(received))
        if stray:
            raise ValueError(f"{dk}: told deeper for kinds it sends none of: {stray}")
        told: list[tuple[str, str, list[str], list[dict[str, Any]], list[str]]] = []
        for value, names in received.items():
            steps = received_deeper.get(value)
            if steps is None:
                told.append((value, f"{prefix}.{value}", names, [], []))
                continue
            split: dict[str, list[str]] = {}
            for name in names:
                inner_values = path_values(payloads[name], steps)
                if inner_values is None:
                    raise ValueError(f"{dk} {name}: admits no value at {'.'.join(steps)}, where {value} is told apart")
                for inner in inner_values:
                    split.setdefault(inner, []).append(name)
            for inner, held in split.items():
                told.append((value, f"{prefix}.{value}.{inner}", held, [{"path": steps, "value": inner}], steps))
        deeper_kinds: dict[str, list[dict[str, Any]]] = {}
        for value, row_id, names, restrict, steps in told:
            if len(names) > 1:
                print(f"merged: {row_id}: {', '.join(names)} (no component of theirs is held by the row)", file=sys.stderr)
            merged = merge_variants([payloads[n] for n in names])
            row: dict[str, Any] = {
                "rowId": row_id,
                "origin": entry["origin"],
                "channels": [channel],
                "schema": {
                    "source": "asyncapi3",
                    "doc_key": dk,
                    "messages": names,
                    "direction": "received",
                    "restrict": restrict,
                },
                "additional": {"kind": "absent"},
                "fixtures": [],
                # Where the entry states the places its grammar slices, those; and otherwise where
                # the payload's schema states a date-time format (None: derived).
                "slicedDateTimes": (
                    None
                    if entry.get("slicedDateTimes") is None
                    else {
                        spec["path"]: spec["grammar"]
                        for spec in entry["slicedDateTimes"]
                        if text_at(merged, step_path(spec["path"]))
                    }
                ),
                "operation": (f"{dk}#operations/{row_id[len(prefix) + 1:]}", "message"),
            }
            if value in embedded:
                row["embeddedJson"] = copy.deepcopy(embedded[value])
            rows.append(row)
            if not steps:
                kinds.append({"token": {"kind": "text", "value": value}, "telling": {"kind": "row", "row": row_id}})
                continue
            if value not in deeper_kinds:
                deeper_kinds[value] = []
                kinds.append(
                    {
                        "token": {"kind": "text", "value": value},
                        "telling": {"kind": "byToken", "path": [telling_segment(s) for s in steps], "kinds": deeper_kinds[value]},
                    }
                )
            deeper_kinds[value].append(
                {"token": {"kind": "text", "value": restrict[0]["value"]}, "telling": {"kind": "row", "row": row_id}}
            )
        channels.append(
            {
                "flow": {"kind": "received", "origin": entry["origin"], "channel": channel},
                "party": copy.deepcopy(entry["party"]),
                "grammar": entry["grammar"],
                "httpExchange": False,
                "telling": {"kind": "byToken", "path": [{"key": k} for k in entry["received"]["tell"]], "kinds": kinds},
            }
        )

        carries: dict[str, Any] = {}
        for key, carried in sent_spec.get("carries", {}).items():
            if not carried.get("by"):
                raise ValueError(f"{dk}: an act carries {key!r} on no passage")
            for spec in carried["by"]:
                resolve_citation_spec(store.manifest, spec)
            carries[key] = copy.deepcopy(carried["coordinate"])
        deeper = sent_spec.get("deeper", {})
        stray = sorted(set(deeper) - set(sent))
        if stray:
            raise ValueError(f"{dk}: told deeper for kinds it takes none of: {stray}")
        sent_channels = [channel] + list(sent_spec.get("alsoOn", []))

        def sent_row(row_id: str, kind: str, names: list[str], restrict: list[dict[str, Any]]) -> dict[str, Any]:
            return {
                "rowId": row_id,
                "origin": entry["origin"],
                "slicedDateTimes": None if entry.get("slicedDateTimes") is None else {},
                "operation": (f"{dk}#operations/{row_id[len(prefix) + 1:]}", "message"),
                "channels": list(sent_channels),
                "schema": {
                    "source": "asyncapi3",
                    "doc_key": dk,
                    "messages": names,
                    "direction": "sent",
                    "restrict": restrict,
                    "carries": copy.deepcopy(carries),
                },
                "additional": {"kind": "absent"},
                "fixtures": [],
                "sent": {
                    "kind": kind,
                    "steps": sent_spec["steps"],
                    "states": sent_spec["states"],
                    "account": sent_spec.get("account"),
                    "authenticated": sent_spec["authenticated"],
                },
            }

        sent_kinds = []
        for kind, names in sent.items():
            steps = deeper.get(kind)
            if steps is None:
                row_id = f"{prefix}.command.{kind}"
                rows.append(sent_row(row_id, kind, names, []))
                sent_kinds.append({"token": {"kind": "text", "value": kind}, "telling": {"kind": "row", "row": row_id}})
                continue
            split: dict[str, list[str]] = {}
            for name in names:
                values = path_values(payloads[name], steps)
                if values is None:
                    raise ValueError(f"{dk} {name}: admits no value at {'.'.join(steps)}, where {kind} is told apart")
                for value in values:
                    split.setdefault(value, []).append(name)
            inner = []
            for value, held in split.items():
                row_id = f"{prefix}.command.{kind}.{value}"
                rows.append(sent_row(row_id, kind, held, [{"path": steps, "value": value}]))
                inner.append({"token": {"kind": "text", "value": value}, "telling": {"kind": "row", "row": row_id}})
            sent_kinds.append(
                {
                    "token": {"kind": "text", "value": kind},
                    "telling": {"kind": "byToken", "path": [telling_segment(s) for s in steps], "kinds": inner},
                }
            )
        telling = {"kind": "byToken", "path": [{"key": k} for k in sent_spec["tell"]], "kinds": sent_kinds}
        for each in sent_channels:
            channels.append(sent_flow(entry["origin"], each, entry["grammar"], copy.deepcopy(telling)))
    return channels, rows, undescribed


METHODS = ("get", "put", "post", "delete", "patch", "head", "options", "trace")


def segments_of(path: str) -> list[str]:
    """The non-empty segments of a URL path, in order (RFC 3986 section 3.3)."""
    return [seg for seg in path.split("/") if seg != ""]


def server_places(doc: Any, doc_key: str, manifest: dict[str, dict[str, Any]]) -> list[tuple[str, list[str]]]:
    """Where a document's operations are sent: for each server it states (OpenAPI 3, section
    4.8.5), the host and the segments of its base path, a relative URL resolved against the
    document's own (RFC 3986 section 5.2)."""
    servers = doc.get("servers") or []
    if not servers:
        raise ValueError(f"{doc_key} states no server")
    places: list[tuple[str, list[str]]] = []
    for server in servers:
        url = urllib.parse.urlsplit(urllib.parse.urljoin(manifest[doc_key]["url"], server["url"]))
        if url.netloc == "":
            raise ValueError(f"{doc_key}: the server {server['url']!r} names no host")
        place = (url.netloc, segments_of(url.path))
        if place not in places:
            places.append(place)
    return places


def channel_name(host: str, base: list[str], path_tpl: str) -> str:
    """An HTTP channel's name: the host its requests go to, then the base path's segments and the
    operation's path template's, each after a `/`."""
    return host + "".join("/" + seg for seg in base + segments_of(path_tpl))


# The transport a URL scheme's units travel by, in codec::transport's own names.
TRANSPORT_OF_SCHEME = {
    "https": "HTTP/1.1 (RFC 9112), over TLS",
    "wss": "The WebSocket Protocol (RFC 6455), over TLS",
}

# The port a scheme names where a URL writes none (RFC 3986 section 3.2.3), by the passage that
# fixes it.
DEFAULT_PORTS: dict[str, tuple[int, dict[str, Any]]] = {
    "https": (
        443,
        {
            "doc_key": "ietf_rfc9110_http",
            "from": 'The origin server for an "https" URI is identified by the authority',
            "through": "for HTTP over TLS) is the default.",
        },
    ),
    "wss": (
        443,
        {
            "doc_key": "ietf_rfc6455_websocket",
            "from": 'The port component is OPTIONAL; the default for "ws" is port 80,',
            "through": 'while the default for "wss" is port 443.',
        },
    ),
}


def server_urls(doc: Any, doc_key: str, manifest: dict[str, dict[str, Any]]) -> list[tuple[tuple[str, tuple[str, ...]], str]]:
    """Each server a document states, by its place (host and base path's segments), with its URL
    resolved against the document's own (RFC 3986 section 5.2)."""
    out = []
    for server in doc.get("servers") or []:
        url = urllib.parse.urljoin(manifest[doc_key]["url"], server["url"])
        parts = urllib.parse.urlsplit(url)
        out.append(((parts.netloc, tuple(segments_of(parts.path))), url))
    return out


# The transports whose places a publisher states as a host and a port, with no URL, in
# codec::transport's own names, each by the protocol its units travel over: an API socket over
# TCP, and NTP's datagrams over UDP.
SOCKET_TRANSPORTS = {
    "TWS API socket": "tcp",
    "NTPv4 datagram (RFC 5905), over UDP": "udp",
}


def socket_server(manifest: dict[str, dict[str, Any]], spec: dict[str, Any]) -> dict[str, Any]:
    """A server its publisher states as a host and a port, with no URL (IBKR's gateway socket, an
    NTP server): a socket of its transport's protocol, its host and port both resting on `by`."""
    if spec.get("transport") not in SOCKET_TRANSPORTS:
        raise ValueError(f"{spec}: a server with no URL is a socket of {sorted(SOCKET_TRANSPORTS)}")
    if not spec.get("by"):
        raise ValueError(f"{spec}: a server that rests on no passage")
    cited = [resolve_citation_spec(manifest, each) for each in spec["by"]]
    return {
        "transport": spec["transport"],
        "scheme": SOCKET_TRANSPORTS[spec["transport"]],
        "host": spec["host"],
        "port": {"number": spec["port"], "by": copy.deepcopy(cited)},
        "basePath": "",
        "by": cited,
    }


def server_of(manifest: dict[str, dict[str, Any]], url: str, by: list[dict[str, Any]]) -> dict[str, Any]:
    """A server as its publisher writes its URL: the transport its scheme's units travel by, the
    scheme, the host, the port, the base path and the query the connection's target carries, each
    resting on its passages: the URL on `by`, and a port the URL does not write on the passage that
    fixes its scheme's default. A scheme no transport here carries is refused, by its URL."""
    parts = urllib.parse.urlsplit(url)
    if parts.scheme not in TRANSPORT_OF_SCHEME or not parts.hostname:
        raise ValueError(f"{url}: a server no transport the codec reads carries")
    if not by:
        raise ValueError(f"{url}: a server that rests on no passage")
    cited = [resolve_citation_spec(manifest, spec) for spec in by]
    if parts.port is not None:
        port = {"number": parts.port, "by": copy.deepcopy(cited)}
    else:
        number, spec = DEFAULT_PORTS[parts.scheme]
        port = {"number": number, "by": [resolve_citation_spec(manifest, spec)]}
    server = {
        "transport": TRANSPORT_OF_SCHEME[parts.scheme],
        "scheme": parts.scheme,
        "host": parts.hostname,
        "port": port,
        "basePath": "".join("/" + seg for seg in segments_of(parts.path)),
        "by": cited,
    }
    if parts.query:
        server["query"] = parts.query
    return server


def step_path(path: str) -> list[str]:
    """A path of keys written with `.` between them, `*` for each element of a list."""
    return path.split(".")


def schema_has_path(schema: Any, steps: list[str]) -> bool:
    """Whether a schema states a place at a path: each key a property of an object, each `*` the
    items of a list."""
    cur = schema
    for step in steps:
        if not isinstance(cur, dict):
            return False
        if step == "*":
            cur = cur.get("items")
        else:
            props = cur.get("properties")
            if not isinstance(props, dict) or step not in props:
                return False
            cur = props[step]
    return cur is not None


def without_prose(value: Any) -> Any:
    """A schema with its words for readers (`description`, `title`, `example`, `examples`) and the
    components it was resolved from taken out, so that two documents' statements of one operation
    are compared by what they admit."""
    if isinstance(value, dict):
        return {
            k: without_prose(v)
            for k, v in value.items()
            if k not in ("description", "title", "example", "examples", "_components")
        }
    if isinstance(value, list):
        return [without_prose(v) for v in value]
    return value


def generated_apis(
    sources_cfg: dict[str, Any], store: SchemaStore
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[str]]:
    """Every operation each API's documents state (the sources' `apis`), in both
    directions. A channel is one path template at one exchange instance: named by the first server
    a document states for it and the template, and served at every server of that instance the
    document states, each a place the same operations are served (OpenAPI 3, section 4.8.5). Its sent flow is the request each of its methods' operation
    states, told by method where it has several; its received flow is every response those
    operations document, told by the request's method and then by status. An operation two
    documents state at one place is generated once, from the first, and only where the two admit
    the same requests and the same replies.

    A response's body is read in the channel's grammar, in the media type of those the desk
    accepts (its Accept, RFC 9110 section 12.5.1) that the response offers. A response offered in
    none of them, or documented under a key that is no one status (`default`, `2XX`), which a
    telling of tokens cannot reach, is described by no row: each is returned by name with why.

    Where a publisher serves two documents that state one operation at one place differently,
    the venue's own replies decide which describes its wire: the API names the other as
    `superseded`, by the document that does, with that evidence. A superseded document is not
    generated, and every place and operation it states must be stated by its superseder.

    Where the venue serves an operation at a place its document does not state, the API names it
    `alsoServedAt`, that operation at that server alone, with the reply that shows it."""
    channels: list[dict[str, Any]] = []
    rows: dict[str, dict[str, Any]] = {}
    undescribed: list[str] = []
    for api in sources_cfg.get("apis", []):
        origin = api["origin"]
        grammar = api["grammar"]
        accept = api["accept"]
        # Where its rows slice date-times: where an entry still states the places, those; and
        # otherwise where each body's schema states a date-time format (None: derived).
        stated_sliced = api.get("slicedDateTimes")
        sliced = (
            None
            if stated_sliced is None
            else [(step_path(entry["path"]), entry["grammar"]) for entry in stated_sliced]
        )
        for superseded in api.get("superseded", []):
            old, new = superseded["document"], superseded["by"]
            if old in api["documents"] or new not in api["documents"]:
                raise ValueError(f"{old} is superseded by {new}: only the superseder is generated")
            old_doc, _ = store.load_doc(old)
            new_doc, _ = store.load_doc(new)
            new_places = server_places(new_doc, new, store.manifest)
            for place in server_places(old_doc, old, store.manifest):
                if place not in new_places:
                    raise ValueError(f"{old} states a server {place} that {new}, which supersedes it, does not")
            for path_tpl, item in old_doc["paths"].items():
                for method in METHODS:
                    if method in item and method not in (new_doc["paths"].get(path_tpl) or {}):
                        raise ValueError(
                            f"{old} states {method.upper()} {path_tpl}, which {new}, which supersedes it, does not"
                        )
        also: dict[tuple[str, str, str], list[tuple[str, list[str]]]] = {}
        for served in api.get("alsoServedAt", []):
            dk = served["document"]
            doc, _ = store.load_doc(dk)
            url = urllib.parse.urlsplit(served["server"])
            for method, path_tpl in served["operations"]:
                if method not in (doc["paths"].get(path_tpl) or {}):
                    raise ValueError(f"{dk} states no {method.upper()} {path_tpl} to be served elsewhere")
                also.setdefault((dk, method, path_tpl), []).append((url.netloc, segments_of(url.path)))
        # Each server the API's documents state, by its place, with its URL and the document that
        # states it first, which is its passage; and the hosts the publisher's own words make
        # another exchange instance (a demo, a sandbox), which are no server of this origin's.
        stated_at: dict[tuple[str, tuple[str, ...]], dict[str, Any]] = {}
        for dk in api["documents"]:
            doc, _ = store.load_doc(dk)
            for place, url in server_urls(doc, dk, store.manifest):
                stated_at.setdefault(place, {"url": url, "by": [{"doc_key": dk}]})
        elsewhere: set[str] = set()
        for other in api.get("otherInstances", []):
            for spec in other["by"]:
                resolve_citation_spec(store.manifest, spec)
            elsewhere.update(other["hosts"])
        server_spec: dict[str, list[dict[str, Any]]] = {}
        # (host, base path, template) -> the channel that place serves the template as
        served_as: dict[tuple[str, tuple[str, ...], str], str] = {}
        # channel -> method -> the operation stated there
        stated: dict[str, dict[str, dict[str, Any]]] = {}
        for dk in api["documents"]:
            doc, _ = store.load_doc(dk)
            places = server_places(doc, dk, store.manifest)
            for path_tpl, item in doc["paths"].items():
                for method in METHODS:
                    if method not in item:
                        continue
                    op = item[method]
                    where = f"{dk} {method.upper()} {path_tpl}"
                    request = store.request_of_operation(dk, path_tpl, method, True)
                    replies: dict[str, Any] = {}
                    for status, response in (op.get("responses") or {}).items():
                        code = str(status)
                        if not (code == "default" or re.fullmatch(r"[1-5]([0-9]{2}|XX)", code)):
                            undescribed.append(f"{where} {code}: invalid HTTP response selector")
                            continue
                        resp = store.parameter(doc, response)
                        content = resp.get("content") or {}
                        offered = [media for media in accept if media in content]
                        if content and not offered:
                            undescribed.append(f"{where} {code}: offered as {sorted(content)}, none the desk accepts")
                            replies[code] = None
                            continue
                        if len(offered) > 1:
                            raise ValueError(f"{where} {code}: offered as {offered}, more than one the desk accepts")
                        media = offered[0] if offered else None
                        body = None if media is None else store.expand_schema(content[media]["schema"], doc)
                        replies[code] = {"media": media, "body": body}
                    if not any(reply is not None for reply in replies.values()):
                        # The desk could send it and read nothing that answers it.
                        undescribed.append(f"{where}: no response described, so no request either")
                        continue
                    entry = {
                        "doc_key": dk,
                        "path": path_tpl,
                        "method": method,
                        "operation_id": op["operationId"],
                        "request": request,
                        "replies": replies,
                    }
                    # The places the document states, less the hosts the publisher's own words make
                    # another instance, are one instance's servers: one channel, named by the first,
                    # served at every one. A place the venue serves the operation at beyond its
                    # document is a channel of its own.
                    own = [p for p in places if urllib.parse.urlsplit("//" + p[0]).hostname not in elsewhere]
                    beyond = [
                        [p]
                        for p in also.get((dk, method, path_tpl), [])
                        if urllib.parse.urlsplit("//" + p[0]).hostname not in elsewhere
                    ]
                    for group in ([own] if own else []) + beyond:
                        name = channel_name(group[0][0], group[0][1], path_tpl)
                        specs = []
                        for host, base in group:
                            if (host, tuple(base)) not in stated_at:
                                raise ValueError(f"{where}: served at {host}, which no document of its API states")
                            claimed = served_as.setdefault((host, tuple(base), path_tpl), name)
                            if claimed != name:
                                raise ValueError(f"{where}: {host} serves it both as {claimed} and as {name}")
                            specs.append(stated_at[(host, tuple(base))])
                        if server_spec.setdefault(name, specs) != specs:
                            raise ValueError(f"{where}: another operation of {name} is served at other places")
                        by_method = stated.setdefault(name, {})
                        first = by_method.get(method)
                        if first is None:
                            by_method[method] = entry
                        elif first is not entry:
                            same = without_prose(first["request"]) == without_prose(entry["request"]) and {
                                c: without_prose(r) for c, r in first["replies"].items()
                            } == {c: without_prose(r) for c, r in entry["replies"].items()}
                            if not same:
                                raise ValueError(
                                    f"{where}: {first['doc_key']} states the same operation at the same "
                                    "place, and the two admit different messages"
                                )
        for name, by_method in stated.items():
            sent_kinds = []
            received_kinds = []
            for method, entry in by_method.items():
                dk, op_id = entry["doc_key"], entry["operation_id"]
                request_row = f"{dk}.{op_id}.request"
                if request_row not in rows:
                    rows[request_row] = {
                        "rowId": request_row,
                        "origin": origin,
                        "channels": [],
                        "schema": {"source": "openapi_request", "doc_key": dk, "openapi_path": entry["path"], "method": method},
                        "additional": {"kind": "absent"},
                        "fixtures": [],
                        "apiAccount": api.get("account"),
                        "apiUncredentialed": api.get("uncredentialed", {}),
                        "slicedDateTimes": None if sliced is None else {},
                        "operation": (f"{dk}#operations/{op_id}", "request"),
                    }
                rows[request_row]["channels"].append(name)
                sent_kinds.append({"token": {"kind": "text", "value": method.upper()}, "telling": {"kind": "row", "row": request_row}})
                status_kinds = []
                for code, reply in entry["replies"].items():
                    if reply is None:
                        # This status is declared, so it shadows a class or default even when
                        # the response is in a representation the desk cannot read.
                        status_kinds.append({"status": code})
                        continue
                    reply_row = f"{dk}.{op_id}.{code}"
                    if reply_row not in rows:
                        sliced_here: dict[str, str] | None = None if sliced is None else {}
                        if reply["body"] is not None and sliced is not None:
                            for steps, dt_grammar in sliced:
                                if schema_has_path(reply["body"], steps):
                                    sliced_here[".".join(["body"] + steps)] = dt_grammar
                        rows[reply_row] = {
                            "rowId": reply_row,
                            "origin": origin,
                            "channels": [],
                            "schema": {
                                "source": "openapi",
                                "doc_key": dk,
                                "openapi_path": entry["path"],
                                "method": method,
                                "status": code,
                                "wrap_http_exchange": True,
                                "media_type": reply["media"],
                            },
                            "additional": {"kind": "absent"},
                            "fixtures": [],
                            "slicedDateTimes": sliced_here,
                            "operation": (f"{dk}#operations/{op_id}", code),
                        }
                    rows[reply_row]["channels"].append(name)
                    status_kinds.append({"status": code, "row": reply_row})
                received_kinds.append(
                    {
                        "token": {"kind": "text", "value": method.upper()},
                        "telling": {"kind": "byStatus", "path": [{"key": "status"}], "kinds": status_kinds},
                    }
                )
            if len(by_method) == 1:
                sent_telling = sent_kinds[0]["telling"]
                received_telling = received_kinds[0]["telling"]
            else:
                sent_telling = {"kind": "byToken", "path": [{"key": "method"}], "kinds": sent_kinds}
                received_telling = {
                    "kind": "byToken",
                    "path": [{"key": "request"}, {"key": "method"}],
                    "kinds": received_kinds,
                }
            channels.append(
                {
                    "flow": {"kind": "received", "origin": origin, "channel": name},
                    "party": copy.deepcopy(api["party"]),
                    "grammar": grammar,
                    "httpExchange": True,
                    "telling": received_telling,
                    "servers": server_spec[name],
                }
            )
            sent = sent_flow(origin, name, grammar, sent_telling)
            sent["servers"] = server_spec[name]
            channels.append(sent)
    return channels, list(rows.values()), undescribed


# The methods RFC 9110 section 9.2.1 defines to be safe. A request by one asks nothing of its origin
# but information, which the operation's own document states it returns.
SAFE_METHODS = ("GET", "HEAD", "OPTIONS", "TRACE")

# An origin's request and reply: one state, answered, which is terminal.
ANSWERED = [{"code": "answered", "terminal": True}]


def code_of(registry: str, code: str) -> dict[str, str]:
    return {"registry": registry, "code": code}


def security_alternatives(doc: Any, op: dict[str, Any]) -> list[dict[str, Any]]:
    """An operation's security requirement (OpenAPI 3, section 4.8.10): the operation's, or else the
    document's, as its alternatives."""
    return op["security"] if "security" in op else doc.get("security") or []


def requires_key(doc: Any, op: dict[str, Any], uncredentialed: dict[str, Any]) -> bool:
    """Whether an operation is made only under a key: every alternative of its security requirement
    names a scheme that takes a credential. An empty alternative makes the key optional, and no
    requirement makes it none; so does an alternative each of whose schemes the origin's own text
    says no credential it issues satisfies (`uncredentialed`, each with the passage that says so)."""
    alternatives = security_alternatives(doc, op)
    return bool(alternatives) and all(
        any(name not in uncredentialed for name in alternative) for alternative in alternatives
    )


def path_template(segments: list[dict[str, Any]]) -> str:
    """A transcribed request's path as a template: each literal segment, and `{name}` for each
    parameter."""
    return "/" + "/".join(seg["literal"] if "literal" in seg else "{" + seg["param"] + "}" for seg in segments)


def requests_and_terms(
    sources_cfg: dict[str, Any],
    store: SchemaStore,
    manifest: dict[str, dict[str, Any]],
    sent_rows: set[str],
    passages_by_row: dict[str, list[dict[str, Any]]],
    with_meaning: bool,
) -> tuple[dict[str, dict[str, Any]], dict[str, Any], list[str]]:
    """What each sent row's frames ask of their origin (the row's `request`), the protocols their
    steps are of, and the schedules that close what those steps are charged.

    A protocol is the lifecycle of one kind of interest at an origin, named by the origin and the
    kind: `<origin> request`, an origin's request and reply, for what opens no interest, and
    `<origin> subscription` for a stream's subscriptions. A protocol is stated by the passages that
    state its steps, and cites each of them once. A step's code is a name within its
    protocol, so its registry is the protocol's code. An HTTP operation by a safe method is a step
    of its origin's request protocol, named by its operationId, or by its method and path template
    where its document names none, and it informs: the document that states it is its passage. A
    stream command is the step its entry in `sent` states for its kind. An operation that acts
    (orders, cancels, transfers) has no request until the protocol of its interest is stated.

    A schedule (`schedules`) names an origin's protocols whose steps are charged exactly their pay
    terms, with the passages that make it the whole of what the origin charges for them. There are
    no pay terms yet: no step stated so far is a fee event its schedule names. Returned with the
    requests and the terms: each sent row that asks nothing stated, and each protocol no schedule
    closes, by name, with why."""
    protocols: dict[str, dict[str, Any]] = {}
    requests: dict[str, dict[str, Any]] = {}
    notes: list[str] = []

    def protocol(origin: str, kind: str, states: list[dict[str, Any]]) -> tuple[str, dict[str, Any]]:
        name = f"{origin} {kind}"
        found = protocols.setdefault(name, {"states": [], "steps": {}})
        for state in states:
            held = [s for s in found["states"] if s["code"] == state["code"]]
            if not held:
                found["states"].append(copy.deepcopy(state))
            elif held[0] != state:
                raise ValueError(f"{name}: its state {state['code']!r} is stated twice, differently")
        return name, found

    # The operations that perform a step of a protocol the sources state whole, each by the row of
    # its request, with the slots that name what the step acts on.
    performed: dict[str, tuple[str, str, dict[str, Any]]] = {}
    for stated in sources_cfg.get("protocols", []):
        name = f"{stated['origin']} {stated['kind']}"
        for written in stated["steps"]:
            for operation in written.get("operations", []):
                unread = sorted(set(operation) - {"row", "request"})
                if unread:
                    raise ValueError(f"{name}: an operation stated with members no reader reads: {unread}")
                if operation["row"] in performed:
                    raise ValueError(f"{operation['row']}: performs two steps")
                performed[operation["row"]] = (name, written["step"], operation["request"])
    unsent = sorted(set(performed) - sent_rows)
    if unsent:
        raise ValueError(f"a step is performed by rows the desk sends on no channel: {unsent}")

    for rspec in sources_cfg["rows"]:
        rid = rspec["rowId"]
        if rid not in sent_rows:
            continue
        sch = rspec["schema"]
        account = None
        # Whether the frames must be authenticated, as the operation's own terms state it, with the
        # passages that state it where they are not the step's own document.
        stated_by: list[dict[str, Any]] = []
        if "sent" in rspec:
            sent = rspec["sent"]
            spec = sent["steps"].get(sent["kind"])
            if spec is None:
                notes.append(f"not actable: {rid}: no step is stated for its kind {sent['kind']!r}")
                continue
            kind = spec["protocol"]
            states = ANSWERED if kind == "request" else sent["states"]
            step, before, after = spec.get("step", sent["kind"]), spec["from"], spec["to"]
            account = sent["account"]
            if sent["authenticated"] is None:
                notes.append(f"not actable: {rid}: its pages state nothing of whether its frames are authenticated")
                continue
            authenticated = sent["authenticated"]["value"]
            stated_by = sent["authenticated"]["by"]
        elif sch["source"] == "openapi_request":
            doc, _ = store.load_doc(sch["doc_key"])
            op = doc["paths"][sch["openapi_path"]][sch["method"].lower()]
            if sch["method"].upper() not in SAFE_METHODS:
                if rid not in performed:
                    notes.append(f"not actable: {rid}: {sch['method'].upper()} acts, and no protocol of its interest is stated")
                    continue
                # The operation performs a step of a protocol stated whole: its request names the
                # protocol and the step, and what the step acts on, by the slots stated for it.
                if not with_meaning:
                    # What the step acts on is read by the row's meaning, which a catalog of the
                    # publishers' schemas alone does not hold.
                    notes.append(f"not actable: {rid}: what its step acts on is read by meaning")
                    continue
                name, step_code, slots = performed[rid]
                unread = sorted(set(slots) - {"account", "listing", "interest", "side", "fields", "terms"})
                if unread:
                    raise ValueError(f"{rid}: request slots no reader reads: {unread}")
                requests[rid] = {
                    "protocol": code_of("protocol", name),
                    "step": code_of(name, step_code),
                    "account": copy.deepcopy(slots.get("account")),
                    "authenticated": requires_key(doc, op, rspec.get("apiUncredentialed", {})),
                    "listing": copy.deepcopy(slots.get("listing")),
                    "interest": copy.deepcopy(slots.get("interest")),
                    "side": copy.deepcopy(slots.get("side")),
                    "fields": copy.deepcopy(slots.get("fields", [])),
                    "terms": copy.deepcopy(slots.get("terms", [])),
                }
                continue
            kind, states, step, before, after = "request", ANSWERED, op["operationId"], None, "answered"
            uncredentialed = rspec.get("apiUncredentialed", {})
            authenticated = requires_key(doc, op, uncredentialed)
            named = {name for alternative in security_alternatives(doc, op) for name in alternative}
            stated_by = [uncredentialed[name] for name in sorted(named) if name in uncredentialed]
            if rspec.get("apiAccount") is not None and authenticated:
                account = rspec["apiAccount"]
        elif sch["source"] == "wire_request":
            req = store.wire_schemas[sch["wire_key"]]["request"]
            method = req["method"].upper()
            if method not in SAFE_METHODS:
                notes.append(f"not actable: {rid}: {method} acts, and no protocol of its interest is stated")
                continue
            kind, states, step = "request", ANSWERED, f"{method} {path_template(req['segments'])}"
            before, after = None, "answered"
            if req.get("authenticated") is None:
                notes.append(f"not actable: {rid}: its page states nothing of whether its requests are authenticated")
                continue
            authenticated = req["authenticated"]["value"]
            stated_by = req["authenticated"]["by"]
        else:
            raise ValueError(f"{rid}: a sent row of source {sch['source']!r}")
        name, found = protocol(rspec["origin"], kind, states)
        passages = list(passages_by_row[rid])
        for spec in stated_by:
            cited = resolve_citation_spec(manifest, spec)
            if cited not in passages:
                passages.append(cited)
        held = found["steps"].get(step)
        leaves = [] if before is None else [before]
        if held is None:
            found["steps"][step] = {
                "step": code_of(name, step),
                "from": leaves,
                "to": [after],
                "effect": {"kind": "informs"},
                "passages": copy.deepcopy(passages),
            }
        elif (held["from"], held["to"]) != (leaves, [after]):
            raise ValueError(f"{name}: the step {step!r} is stated twice, between different states")
        else:
            held["passages"].extend(p for p in passages if p not in held["passages"])
        requests[rid] = {
            "protocol": code_of("protocol", name),
            "step": code_of(name, step),
            "account": copy.deepcopy(account),
            "authenticated": authenticated,
            "listing": None,
            "interest": None,
            "side": None,
            "fields": [],
            "terms": [],
        }

    # Protocols the sources state whole: an interest's lifecycle at its origin, as a state machine
    # whose steps the client asks (acts) or the origin takes on its own (moves), each cited.
    for stated in sources_cfg.get("protocols", []):
        unread = sorted(set(stated) - {"origin", "kind", "why", "states", "steps", "by"})
        if unread:
            raise ValueError(f"a protocol stated with members no reader reads: {unread}")
        name = f"{stated['origin']} {stated['kind']}"
        if name in protocols:
            raise ValueError(f"{name}: stated whole, and also derived from the rows that send its steps")
        if not stated.get("by"):
            raise ValueError(f"{name}: a protocol stated whole cites the passages that state its states")
        steps: dict[str, Any] = {}
        for written in stated["steps"]:
            unread = sorted(set(written) - {"step", "from", "to", "effect", "why", "by", "operations"})
            if unread:
                raise ValueError(f"{name}: a step stated with members no reader reads: {unread}")
            if written["effect"] not in ("informs", "acts", "moves"):
                raise ValueError(f"{name}: {written['step']}: a step informs, acts or moves, not {written['effect']!r}")
            if written["step"] in steps:
                raise ValueError(f"{name}: the step {written['step']!r} is stated twice")
            if not written.get("by"):
                raise ValueError(f"{name}: the step {written['step']!r} cites no passage")
            steps[written["step"]] = {
                "step": code_of(name, written["step"]),
                "from": list(written["from"]),
                "to": list(written["to"]),
                "effect": {"kind": written["effect"]},
                "passages": [resolve_citation_spec(manifest, spec) for spec in written["by"]],
            }
        protocols[name] = {
            "states": [{"code": s["code"], "terminal": s["terminal"]} for s in stated["states"]],
            "steps": steps,
            "statedBy": [resolve_citation_spec(manifest, spec) for spec in stated["by"]],
        }

    for name, found in protocols.items():
        codes = {s["code"] for s in found["states"]}
        terminal = {s["code"] for s in found["states"] if s["terminal"]}
        for step in found["steps"].values():
            code = step["step"]["code"]
            if any(state not in codes for state in step["from"] + step["to"]):
                raise ValueError(f"{name}: the step {code!r} is between states it does not state")
            if len(set(step["from"])) != len(step["from"]) or len(set(step["to"])) != len(step["to"]):
                raise ValueError(f"{name}: the step {code!r} names one state twice among those it leaves or reaches")
            if not step["to"]:
                raise ValueError(f"{name}: the step {code!r} reaches no state")
            if any(state in terminal for state in step["from"]):
                raise ValueError(f"{name}: the step {code!r} leaves a terminal state")

    schedules: list[dict[str, Any]] = []
    closed: set[tuple[str, bool]] = set()
    access_modes = {"all": (False, True), "public": (False,), "account": (True,)}
    for schedule in sources_cfg.get("schedules", []):
        access = schedule["access"]
        if access not in access_modes:
            raise ValueError(f"{schedule['origin']}: no charge scope {access!r}")
        codes = []
        for kind in schedule["protocols"]:
            name = f"{schedule['origin']} {kind}"
            if name not in protocols:
                raise ValueError(f"a schedule of {name!r}, which has no step")
            under_access = {(name, keyed) for keyed in access_modes[access]}
            if closed & under_access:
                raise ValueError(f"{name!r} is closed by two schedules for the same access")
            closed.update(under_access)
            codes.append(code_of("protocol", name))
        schedules.append(
            {"access": access, "protocols": codes, "passages": [resolve_citation_spec(manifest, p) for p in schedule["passages"]]}
        )
    for name in protocols:
        if (name, False) not in closed and (name, True) not in closed:
            notes.append(f"unadmitted: {name}: no schedule closes what its steps are charged")

    def stated_by(found: dict[str, Any]) -> list[dict[str, Any]]:
        cited: list[dict[str, Any]] = copy.deepcopy(found.get("statedBy", []))
        for step in found["steps"].values():
            for passage in step["passages"]:
                if passage not in cited:
                    cited.append(copy.deepcopy(passage))
        return cited

    # Charges on fills: each a protocol's fills in one liquidity role, in force for the listings
    # whose terms name its branch (`when`: each a term and the code it names, none for every
    # listing) and reading the listing's numbers it names (`reads`), charged an amount over the
    # fill's quantity (input 0), its price (input 1) and each number read (inputs 2, 3, ...), cited.
    # `when` and `reads` are stated on every charge, empty where there are none: nothing here
    # supplies them.
    fill_pay: list[dict[str, Any]] = []
    for charge in sources_cfg.get("fillPay", []):
        unread = sorted(
            set(charge)
            - {"origin", "kind", "role", "asset", "when", "reads", "amount", "why", "by"}
        )
        if unread:
            raise ValueError(f"a charge on fills stated with members no reader reads: {unread}")
        name = f"{charge['origin']} {charge['kind']}"
        if name not in protocols:
            raise ValueError(f"a charge on the fills of {name!r}, which is no protocol")
        for member in ("when", "reads"):
            if member not in charge:
                raise ValueError(
                    f"{name}: a charge on {charge['role']} fills states no `{member}` (empty where none)"
                )
        if not charge.get("by"):
            raise ValueError(f"{name}: a charge on {charge['role']} fills cites no passage")
        fill_pay.append(
            {
                "protocol": code_of("protocol", name),
                "role": code_of("role", charge["role"]),
                "asset": code_of("asset", charge["asset"]),
                "when": [
                    {"term": code_of("term", held["term"]), "is": copy.deepcopy(held["is"])}
                    for held in charge["when"]
                ],
                "reads": [code_of("term", read) for read in charge["reads"]],
                "amount": copy.deepcopy(charge["amount"]),
                "passages": [resolve_citation_spec(manifest, spec) for spec in charge["by"]],
            }
        )

    # What an interest carries from one fill to the next: a protocol's fold over its interests'
    # fills, the amounts it carries by name, each fill's charge and each amount's next value, over
    # the fill's trade charge (input 0), its revenue (input 1), the account's balance grid (input 2),
    # the interest's amounts carried into it (inputs 3, 4, ...) and then those its price carries
    # (`perPrice`, each price the interest fills at carrying its own, with `nextPerPrice`), cited.
    folds: list[dict[str, Any]] = []
    # A fold states its cap, or null where its venue states none: an expression over the interest's
    # cumulative trade charge (input 0) the terms hold its charges to, its charge then the uncapped
    # rule.
    fold_members = {
        "origin", "kind", "asset", "state", "perPrice", "cap", "charge", "next", "nextPerPrice",
        "why", "by",
    }
    for fold in sources_cfg.get("folds", []):
        unread = sorted(set(fold) - fold_members)
        if unread:
            raise ValueError(f"a fold stated with members no reader reads: {unread}")
        name = f"{fold['origin']} {fold['kind']}"
        if name not in protocols:
            raise ValueError(f"a fold of the fills of {name!r}, which is no protocol")
        if len(fold["next"]) != len(fold["state"]):
            raise ValueError(f"{name}: a fold's next values are not one for each amount it carries")
        if "perPrice" not in fold or "nextPerPrice" not in fold:
            raise ValueError(f"{name}: a fold states no perPrice and nextPerPrice")
        if "cap" not in fold:
            raise ValueError(f"{name}: a fold states no cap, or null where its venue states none")
        if len(fold["nextPerPrice"]) != len(fold["perPrice"]):
            raise ValueError(
                f"{name}: a fold's next values at a price are not one for each amount a price carries"
            )
        if not fold.get("by"):
            raise ValueError(f"{name}: a fold cites no passage")
        folds.append(
            {
                "protocol": code_of("protocol", name),
                "asset": code_of("asset", fold["asset"]),
                "state": [code_of("term", amount) for amount in fold["state"]],
                "perPrice": [code_of("term", amount) for amount in fold["perPrice"]],
                "cap": copy.deepcopy(fold["cap"]),
                "charge": copy.deepcopy(fold["charge"]),
                "next": copy.deepcopy(fold["next"]),
                "nextPerPrice": copy.deepcopy(fold["nextPerPrice"]),
                "passages": [resolve_citation_spec(manifest, spec) for spec in fold["by"]],
            }
        )

    # What fills draw on buying power: a protocol's fills on one side of the listing's book, opening
    # a position or closing one, an amount over the fill's quantity (input 0) and price (input 1) in
    # the pool's asset, cited. Buying power by the venue's own collateral rule, not cash: a venue
    # that holds margin against a short takes the margin and gives back the proceeds.
    draws: list[dict[str, Any]] = []
    for draw in sources_cfg.get("draws", []):
        unread = sorted(
            set(draw)
            - {"origin", "kind", "side", "opens", "asset", "projection", "amount", "why", "by"}
        )
        if unread:
            raise ValueError(f"a draw on buying power stated with members no reader reads: {unread}")
        name = f"{draw['origin']} {draw['kind']}"
        if name not in protocols:
            raise ValueError(f"a draw on the fills of {name!r}, which is no protocol")
        if draw["side"] not in ("buy", "sell"):
            raise ValueError(f"{name}: a draw's side is buy or sell, not {draw['side']!r}")
        if not isinstance(draw["opens"], bool):
            raise ValueError(f"{name}: a draw says whether its fills open a position, true or false")
        if not draw.get("by"):
            raise ValueError(f"{name}: a draw of {draw['side']} fills cites no passage")
        draws.append(
            {
                "protocol": code_of("protocol", name),
                "side": draw["side"],
                "opens": draw["opens"],
                "asset": code_of("asset", draw["asset"]),
                "projection": code_of("quantity", draw["projection"]),
                "amount": copy.deepcopy(draw["amount"]),
                "passages": [resolve_citation_spec(manifest, spec) for spec in draw["by"]],
            }
        )

    # The least quantity an order protocol's interests fill in, every fill a whole number of it:
    # one quantum on every listing (`quantum`, a positive rational), or the quantum each listing's
    # own terms state under a term (`listingTerm`, the term's code in the registry of terms), as
    # the protocol states it; and the precision an account's balance in an asset is held to under
    # the agreement a protocol is of, the balance a whole number of it after every fill, a positive
    # rational. Each is cited.
    least_fills: list[dict[str, Any]] = []
    for least in sources_cfg.get("leastFills", []):
        unread = sorted(set(least) - {"origin", "kind", "quantum", "listingTerm", "why", "by"})
        if unread:
            raise ValueError(f"a least fill stated with members no reader reads: {unread}")
        name = f"{least['origin']} {least['kind']}"
        if name not in protocols:
            raise ValueError(f"a least fill of the interests of {name!r}, which is no protocol")
        if ("quantum" in least) == ("listingTerm" in least):
            raise ValueError(f"{name}: a least fill states a quantum or a listing's term, exactly one")
        if not least.get("by"):
            raise ValueError(f"{name}: a least fill cites no passage")
        if "quantum" in least:
            stated_least = {
                "kind": "quantum",
                "quantum": positive_ratio(least["quantum"], f"{name}: a least fill"),
            }
        else:
            stated_least = {"kind": "listingTerm", "term": code_of("term", least["listingTerm"])}
        least_fills.append(
            {
                "protocol": code_of("protocol", name),
                "least": stated_least,
                "passages": [resolve_citation_spec(manifest, spec) for spec in least["by"]],
            }
        )
    balance_precisions: list[dict[str, Any]] = []
    for precision in sources_cfg.get("balancePrecisions", []):
        unread = sorted(set(precision) - {"origin", "kind", "asset", "quantum", "why", "by"})
        if unread:
            raise ValueError(f"a balance precision stated with members no reader reads: {unread}")
        name = f"{precision['origin']} {precision['kind']}"
        if name not in protocols:
            raise ValueError(f"a balance precision under the agreement of {name!r}, which is no protocol")
        if not precision.get("by"):
            raise ValueError(f"{name}: a balance precision in {precision['asset']} cites no passage")
        balance_precisions.append(
            {
                "protocol": code_of("protocol", name),
                "asset": code_of("asset", precision["asset"]),
                "quantum": positive_ratio(precision["quantum"], f"{name}: a balance precision"),
                "passages": [resolve_citation_spec(manifest, spec) for spec in precision["by"]],
            }
        )

    # What order a protocol's step opens: the step's named numbers that are the order's quantity and
    # its limit price, by their quantity names, cited. With the draws, the charges on fills, the
    # protocol's least fill and the balance's precision, that bounds the most an order can take
    # however it fills. Refused: a step its protocol does not state, a step no operation performs,
    # and a quantity or a limit that no request of the step states among its fields.
    orders: list[dict[str, Any]] = []
    for order in sources_cfg.get("orders", []):
        unread = sorted(set(order) - {"origin", "kind", "step", "quantity", "limit", "filled", "why", "by"})
        if unread:
            raise ValueError(f"an order statement with members no reader reads: {unread}")
        name = f"{order['origin']} {order['kind']}"
        if name not in protocols:
            raise ValueError(f"an order opened by a step of {name!r}, which is no protocol")
        if order["step"] not in protocols[name]["steps"]:
            raise ValueError(f"{name}: an order opened by step {order['step']!r}, which it lacks")
        requests_of_step = [
            request
            for of_protocol, of_step, request in performed.values()
            if of_protocol == name and of_step == order["step"]
        ]
        if not requests_of_step:
            raise ValueError(f"{name}: an order opened by step {order['step']!r}, which no operation performs")
        for named in (order["quantity"], order["limit"]):
            for request in requests_of_step:
                stated = {
                    field["quantity"]["code"]["code"]
                    for field in request.get("fields", [])
                    if field["quantity"].get("kind") == "stated"
                    and field["quantity"]["code"]["registry"] == "quantity"
                }
                if named not in stated:
                    raise ValueError(
                        f"{name}: the order of step {order['step']!r} names {named!r}, which a "
                        "request of the step does not state among its fields"
                    )
        if not order.get("by"):
            raise ValueError(f"{name}: an order statement cites no passage")
        orders.append(
            {
                "protocol": code_of("protocol", name),
                "step": code_of(name, order["step"]),
                "quantity": code_of("quantity", order["quantity"]),
                "limit": code_of("quantity", order["limit"]),
                # The named number of the venue's statement of where the order stands that is the
                # quantity filled so far, by its quantity name.
                "filled": code_of("quantity", order["filled"]),
                "passages": [resolve_citation_spec(manifest, spec) for spec in order["by"]],
            }
        )

    # Whose statement of a term stands where two agreements a listing is under both state it, as
    # the venue states it: the term, in the registry of terms; the registry of the agreements whose
    # statement stands (`over`) and of those whose statement yields (`under`); cited. Without one,
    # a term two agreements state differently is in force for none of their listings.
    precedences: list[dict[str, Any]] = []
    for precedence in sources_cfg.get("precedences", []):
        unread = sorted(set(precedence) - {"origin", "term", "over", "under", "why", "by"})
        if unread:
            raise ValueError(f"a precedence stated with members no reader reads: {unread}")
        what = f"{precedence['origin']}: {precedence['over']!r} over {precedence['under']!r} for {precedence['term']!r}"
        if not precedence.get("by"):
            raise ValueError(f"{what}: a precedence cites no passage")
        precedences.append(
            {
                "term": code_of("term", precedence["term"]),
                "over": precedence["over"],
                "under": precedence["under"],
                "passages": [resolve_citation_spec(manifest, spec) for spec in precedence["by"]],
            }
        )

    # What a unit held from a fill on one side of a listing's book is paid when the venue settles
    # the listing: the provision the venue's power fixes the listing's payout under, by the registry
    # of its source (`source`) and the issuer's locator for it (`locator`); the listing's numbers it
    # reads, each a term's name in the registry of terms (`reads`); and what a unit is paid, an
    # expression over the value fixed (input 0) and each number read (inputs 1, 2, ...), cited.
    # Kalshi fixes what a contract's YES side is paid, which a buy holds; a sale holds NO.
    payouts: list[dict[str, Any]] = []
    for payout in sources_cfg.get("payouts", []):
        unread = sorted(
            set(payout) - {"origin", "kind", "side", "source", "locator", "reads", "paid", "why", "by"}
        )
        if unread:
            raise ValueError(f"a payout stated with members no reader reads: {unread}")
        name = f"{payout['origin']} {payout['kind']}"
        if name not in protocols:
            raise ValueError(f"a payout to the fills of {name!r}, which is no protocol")
        if payout["side"] not in ("buy", "sell"):
            raise ValueError(f"{name}: a payout's side is buy or sell, not {payout['side']!r}")
        if not payout.get("by"):
            raise ValueError(f"{name}: a payout to {payout['side']} fills cites no passage")
        payouts.append(
            {
                "protocol": code_of("protocol", name),
                "side": payout["side"],
                "source": payout["source"],
                "locator": payout["locator"],
                "reads": [code_of("term", read) for read in payout["reads"]],
                "paid": copy.deepcopy(payout["paid"]),
                "passages": [resolve_citation_spec(manifest, spec) for spec in payout["by"]],
            }
        )

    # The values a term a charge's conditions name can hold, as the venue states them: the term, in
    # the registry of terms; each value, a code of the registry stated; cited. Where every term a
    # protocol's charges in one role are conditioned on has its values stated, the charges must hold
    # each assignment of them exactly once, which exact::terms checks.
    term_values: list[dict[str, Any]] = []
    for stated in sources_cfg.get("termValues", []):
        unread = sorted(set(stated) - {"origin", "term", "registry", "values", "why", "by"})
        if unread:
            raise ValueError(f"a term's values stated with members no reader reads: {unread}")
        what = f"{stated['origin']}: the values of {stated['term']!r}"
        if not stated.get("by"):
            raise ValueError(f"{what} cite no passage")
        if not stated.get("values"):
            raise ValueError(f"{what} state no value")
        term_values.append(
            {
                "term": code_of("term", stated["term"]),
                "values": [code_of(stated["registry"], value) for value in stated["values"]],
                "passages": [resolve_citation_spec(manifest, spec) for spec in stated["by"]],
            }
        )

    terms = {
        "protocols": [
            {
                "protocol": code_of("protocol", name),
                "states": found["states"],
                "steps": list(found["steps"].values()),
                "passages": stated_by(found),
            }
            for name, found in protocols.items()
        ],
        "pay": [],
        "fillPay": fill_pay,
        "draws": draws,
        "folds": folds,
        "leastFills": least_fills,
        "balancePrecisions": balance_precisions,
        "orders": orders,
        "precedences": precedences,
        "payouts": payouts,
        "termValues": term_values,
        "schedules": schedules,
    }
    return requests, terms, notes


def positive_ratio(value: Any, what: str) -> dict[str, str]:
    """A positive rational as the catalog writes one, `{num, den}`, each a whole number more than
    zero in decimal digits; anything else is refused, by what it is of."""
    if not isinstance(value, dict) or set(value) != {"num", "den"}:
        raise ValueError(f"{what}: a quantum is {{num, den}}, not {value!r}")
    for part in ("num", "den"):
        digits = value[part]
        if not isinstance(digits, str) or not digits.isdigit() or int(digits) == 0:
            raise ValueError(f"{what}: a quantum's {part} is a whole number more than zero, not {digits!r}")
    return {"num": value["num"], "den": value["den"]}


def licensed_outputs(
    manifest: dict[str, dict[str, Any]], row_id: str, outputs: list[dict[str, Any]]
) -> list[dict[str, Any]]:
    """A row's outputs as its meaning states them, each with the passages that license it (`by`)
    resolved into the catalog's one citation form, each from a spec of its document and place, and
    so the passages that say how its stream states the later changes of what it states whole
    (`changes`), where it says. An output that cites nothing is refused, by its row and place, and
    so is a statement of how a stream states later changes that cites nothing: a meaning that rests
    on no passage is no meaning."""
    licensed = []
    for at, output in enumerate(outputs):
        if not output.get("by"):
            raise ValueError(f"{row_id}: outputs[{at}] cites no passage that licenses it (`by`)")
        out = copy.deepcopy(output)
        # Why an output is stated is for its reader, in the sources; the catalog holds what it says.
        out.pop("why", None)
        out["by"] = [resolve_citation_spec(manifest, spec) for spec in out["by"]]
        changes = out.get("changes")
        if changes is not None:
            if not changes.get("by"):
                raise ValueError(
                    f"{row_id}: outputs[{at}].changes cites no passage that says how its stream "
                    "states later changes (`by`)"
                )
            changes["by"] = [resolve_citation_spec(manifest, spec) for spec in changes["by"]]
        licensed.append(out)
    return licensed


class Remembered(dict):
    """A row's meaning by place, which remembers each place a compile read it at: meaning stated at
    a place the row's shape does not have is never read, and is refused by name."""

    def __init__(self, held: dict[str, Any]) -> None:
        super().__init__(held)
        self.read: set[str] = set()

    def get(self, key: Any, default: Any = None) -> Any:
        if key in self:
            self.read.add(key)
        return super().get(key, default)


# The kinds of a document's components a meaning is stated for, each a directory of
# `rows/meaning/<doc_key>/`, and the directory of what an operation states inline.
COMPONENT_KINDS = ("schemas", "parameters", "messages")
MEANING_MEMBERS = {"fields", "instants", "outputs", "why"}


def load_meaning(
    meaning_dir: pathlib.Path, manifest: dict[str, dict[str, Any]]
) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    """The meaning stated in `meaning_dir`, in three kinds:

    - each component's, from `<doc_key>/<kind>/<Name>.json` (kind schemas, parameters or messages),
      by the component's identity `<doc_key>#/components/<kind>/<Name>`, its places relative to
      the component;
    - each operation's own, of what it states inline, from `<doc_key>/operations/<name>.json`, by
      `<doc_key>#operations/<name>`, one section per row of it (`request`, a status, or `message`),
      its places relative to the row;
    - a row's whole, from a flat `<rowId>.json`, until its venue's meaning is stated by component.

    Each holds `fields`, `instants` and `outputs` (and a `why`). Anything else is refused, as is a
    directory for no archived document, so nothing meant is passed over unread."""
    rows: dict[str, dict[str, Any]] = {}
    components: dict[str, dict[str, Any]] = {}
    operations: dict[str, dict[str, Any]] = {}
    for path in sorted(meaning_dir.iterdir()):
        if path.is_dir():
            if path.name not in manifest:
                raise ValueError(f"{path}: meaning for {path.name!r}, which is no archived document")
            for kind_dir in sorted(path.iterdir()):
                if not kind_dir.is_dir() or kind_dir.name not in COMPONENT_KINDS + ("operations",):
                    raise ValueError(f"{kind_dir}: a document's meaning is in {COMPONENT_KINDS + ('operations',)}")
                for held_path in sorted(kind_dir.iterdir()):
                    if not held_path.is_file() or held_path.suffix != ".json":
                        raise ValueError(f"{held_path}: meaning is stated in <Name>.json files")
                    held = json.loads(held_path.read_text(encoding="utf-8"))
                    if kind_dir.name == "operations":
                        for section, stated in held.items():
                            if section == "why":
                                continue
                            unread = sorted(set(stated) - MEANING_MEMBERS)
                            if unread:
                                raise ValueError(f"{held_path}: {section}: {unread} are no members of a meaning")
                        operations[f"{path.name}#operations/{held_path.stem}"] = held
                    else:
                        unread = sorted(set(held) - MEANING_MEMBERS)
                        if unread:
                            raise ValueError(f"{held_path}: {unread} are no members of a component's meaning")
                        components[f"{path.name}#/components/{kind_dir.name}/{held_path.stem}"] = held
            continue
        if not path.is_file() or path.suffix != ".json":
            raise ValueError(f"{path}: the meaning directory holds documents' directories and <rowId>.json files")
        held = json.loads(path.read_text(encoding="utf-8"))
        unread = sorted(set(held) - {"fields", "instants", "outputs"})
        if unread:
            raise ValueError(f"{path}: {unread} are no members of a row's meaning")
        rows[path.stem] = held
    return rows, components, operations


def split_path(path: str) -> tuple[str, ...]:
    """A place written with `.` between its steps, `""` for the root."""
    return tuple(path.split(".")) if path else ()


def group_of(place: tuple[str, ...]) -> tuple[str, ...]:
    """The group a place is in: the element group of the innermost list or map it is in or is
    (its path to the last `*`), the root's otherwise."""
    for at in range(len(place), 0, -1):
        if place[at - 1] == "*":
            return place[:at]
    return ()


def stated_labels(meaning_fields: dict[str, Any], group: tuple[str, ...]) -> set[str]:
    """Every label a meaning states for a reading in one group, each once: a label stated twice in
    one group is refused."""
    labels: set[str] = set()
    for key, statement in dict.items(meaning_fields):
        if group_of(split_path(key)) != group or not isinstance(statement, dict) or statement.get("kind") != "token":
            continue
        for read in [statement.get("read") or {}] + list(statement.get("also") or []):
            label = read.get("label")
            if label:
                if label in labels:
                    raise ValueError(f"the label {label!r} is stated twice in the group at {path_key(group) or '(root)'}")
                labels.add(label)
    return labels


def occurrences(schema: Any, place: tuple[str, ...] = ()) -> list[tuple[str, tuple[str, ...]]]:
    """Each component a row's schema holds, at each place it holds it, in order."""
    found: list[tuple[str, tuple[str, ...]]] = []
    if not isinstance(schema, dict):
        return found
    for component in schema.get("_components", []):
        found.append((component, place))
    for key, value in (schema.get("properties") or {}).items():
        found += occurrences(value, place + (key,))
    items = schema.get("items")
    if isinstance(items, dict):
        found += occurrences(items, place + ("*",))
    elif isinstance(items, list):
        for index, value in enumerate(items):
            found += occurrences(value, place + (str(index),))
    for index, value in enumerate(schema.get("prefixItems") or []):
        found += occurrences(value, place + (str(index),))
    if isinstance(schema.get("additionalProperties"), dict):
        found += occurrences(schema["additionalProperties"], place + ("*",))
    return found


def string_places(schema: Any, place: tuple[str, ...] = ()) -> dict[tuple[str, ...], str]:
    """Each place a row's schema states a string (or a string or null), with the format it states
    there, `""` for none."""
    out: dict[tuple[str, ...], str] = {}
    if not isinstance(schema, dict):
        return out
    stated = schema.get("type")
    if stated == "string" or (isinstance(stated, list) and "string" in stated):
        out[place] = schema.get("format") or ""
    for key, value in (schema.get("properties") or {}).items():
        out.update(string_places(value, place + (key,)))
    items = schema.get("items")
    if isinstance(items, dict):
        out.update(string_places(items, place + ("*",)))
    elif isinstance(items, list):
        for index, value in enumerate(items):
            out.update(string_places(value, place + (str(index),)))
    for index, value in enumerate(schema.get("prefixItems") or []):
        out.update(string_places(value, place + (str(index),)))
    if isinstance(schema.get("additionalProperties"), dict):
        out.update(string_places(schema["additionalProperties"], place + ("*",)))
    return out


def list_chain(group: dict[str, Any], target: tuple[str, ...]) -> list[int] | None:
    """The chain of lists from a row's root group to the group at `target` (a group path from the
    row's root), each the list's index among its group's lists, counted as exact counts them: a
    List, a Map and a ListOrNone each one list, depth first in member order, a tuple's parts
    descended. None where no group is at `target`."""

    def walk(shape: dict[str, Any], place: tuple[str, ...], count: list[int], chain: list[int]) -> list[int] | None:
        kind = shape.get("kind")
        if kind == "object":
            for member in shape.get("members", []):
                if member.get("kind") == "of":
                    found = walk(member["shape"], place + (member["key"],), count, chain)
                elif member.get("kind") == "listOrNone":
                    index = count[0]
                    count[0] += 1
                    found = enter(member["element"], place + (member["key"], "*"), chain + [index])
                else:
                    found = None
                if found is not None:
                    return found
            return None
        if kind == "tuple":
            for index, part in enumerate(shape.get("parts", [])):
                found = walk(part, place + (str(index),), count, chain)
                if found is not None:
                    return found
            return None
        if kind in ("list", "map"):
            index = count[0]
            count[0] += 1
            return enter(shape["element"], place + ("*",), chain + [index])
        return None

    def enter(held: dict[str, Any], place: tuple[str, ...], chain: list[int]) -> list[int] | None:
        if place == target:
            return chain
        if target[: len(place)] != place:
            return None
        return walk(held["shape"], place, [0], chain)

    return enter(group, (), [])


def layered(leaf: dict[str, Any], outer: dict[str, Any]) -> dict[str, Any]:
    """Two statements of one place, one from the component that is the place (the leaf, which
    states the reading's form) and one from a component that holds it (which states what differs
    there): the holder's members over the leaf's, and of a reading of the same kind its read keys
    over the leaf's. A reading of another kind takes the leaf's place whole."""
    merged = dict(leaf)
    merged.update({k: v for k, v in outer.items() if k != "read"})
    # A leaf that states only a form (`layer`) is completed by the statement that holds it.
    if not outer.get("layer"):
        merged.pop("layer", None)
    if "read" in outer:
        leaf_read = leaf.get("read") or {}
        outer_read = outer["read"]
        if leaf_read.get("kind") in (None, outer_read.get("kind")) or "kind" not in outer_read:
            merged["read"] = {**leaf_read, **outer_read}
        else:
            merged["read"] = copy.deepcopy(outer_read)
    return merged


def component_group(occurrence: tuple[str, ...], relative: str, where: str) -> tuple[str, ...]:
    """The group a component's meaning names (`""`, the group it sits in; else a group path from its
    root, ending at a list's or a map's elements) at one place it occurs."""
    if relative == "":
        return group_of(occurrence)
    steps = split_path(relative)
    if steps[-1] != "*":
        raise ValueError(f"{where}: {relative!r} is no group (a group path ends at `*`)")
    return occurrence + steps


def meaning_of_row(
    row_id: str,
    schema: Any,
    operation: tuple[str, str] | None,
    components: dict[str, dict[str, Any]],
    operations: dict[str, dict[str, Any]],
    legacy: dict[str, Any] | None,
) -> tuple[dict[str, Any], list[str], list[str]]:
    """A row's meaning, from every component its schema holds at every place it holds it, the
    operation's own section for the row, and a row's whole file where one is still stated.
    Component places are placed under each occurrence; where two statements reach one place, the
    one from the component that is the place is the leaf and the one that holds it is laid over it
    (`layered`), the operation's own over both; two statements from one depth that differ are
    refused. An output names its group by `at`, which the row's compiled shape resolves to its
    scope. Returned with the components the row holds and those of them meaning is stated for."""
    fields: dict[str, tuple[dict[str, Any], int, str]] = {}
    instants: dict[str, list[dict[str, Any]]] = {}
    outputs: list[dict[str, Any]] = []

    def put(place: tuple[str, ...], statement: dict[str, Any], depth: int, source: str) -> None:
        key = path_key(place)
        held = fields.get(key)
        if held is None:
            fields[key] = (copy.deepcopy(statement), depth, source)
            return
        stated, stated_depth, stated_source = held
        if stated_depth == depth:
            if stated == statement:
                return
            raise ValueError(f"{row_id}: {key or '(root)'} is stated differently by {stated_source} and {source}")
        leaf, outer = (stated, statement) if stated_depth > depth else (statement, stated)
        fields[key] = (layered(leaf, outer), min(depth, stated_depth), f"{stated_source} and {source}")

    def placed_instants(group: tuple[str, ...], specs: list[dict[str, Any]], base: tuple[str, ...]) -> None:
        for spec in specs:
            held = copy.deepcopy(spec)
            made = held.get("made", {})
            if made.get("kind") in ("slicedDateTime", "slicedDate"):
                made["path"] = path_key(base + split_path(made["path"]))
            instants.setdefault(path_key(group), []).append(held)

    def placed_output(output: dict[str, Any], group: tuple[str, ...], source: str) -> None:
        if "scope" in output:
            raise ValueError(f"{source}: an output names its group by `at`, not by a scope's positions")
        held = copy.deepcopy(output)
        held.pop("at", None)
        held["_at"] = group
        held["_source"] = source
        outputs.append(held)

    held_components: list[str] = []
    meant: list[str] = []
    for component, place in occurrences(schema):
        if component not in held_components:
            held_components.append(component)
        stated = components.get(component)
        if stated is None:
            continue
        if component not in meant:
            meant.append(component)
        depth = len(place)
        for relative, statement in stated.get("fields", {}).items():
            put(place + split_path(relative), statement, depth, component)
        for relative, specs in stated.get("instants", {}).items():
            placed_instants(component_group(place, relative, component), specs, place)
        for output in stated.get("outputs", []):
            placed_output(output, component_group(place, output.get("at", ""), component), component)
    if operation is not None:
        name, section = operation
        own = (operations.get(name) or {}).get(section)
        if own is not None:
            source = f"{name} {section}"
            for relative, statement in own.get("fields", {}).items():
                put(split_path(relative), statement, -1, source)
            for relative, specs in own.get("instants", {}).items():
                placed_instants(split_path(relative), specs, ())
            for output in own.get("outputs", []):
                at = split_path(output.get("at", ""))
                if at and at[-1] != "*":
                    raise ValueError(f"{source}: {output['at']!r} is no group (a group path ends at `*`)")
                placed_output(output, at, source)
    # A form no statement completed (`layer`) states nothing alone: its place is not read.
    meaning = {
        "fields": {key: statement for key, (statement, _, _) in fields.items() if not statement.get("layer")},
        "instants": instants,
        "outputs": outputs,
    }
    if legacy is not None:
        if fields or instants or outputs:
            raise ValueError(f"{row_id}: meaning stated both by its components or operation and by a row file")
        meaning = copy.deepcopy(legacy)
    return meaning, held_components, meant


# The date-time grammars a schema's string formats name (OpenAPI 3 section 4.4, JSON Schema
# Validation section 7.3.1: RFC 3339's date-time and full-date), as the compiler and codec name them.
DATE_FORMATS = {"date-time": "rfc3339", "date": "iso_date"}
# The same grammars as the catalog states them for codec.
CATALOG_DATE_FORMS = {"rfc3339": "rfc3339", "iso_date": "isoDate", "ibkr_datetime": "ibkrDateTime"}


def unit_roots(rspec: dict[str, Any]) -> list[tuple[str, ...]]:
    """Where the units a row's grammar's reader reads sit in the row's tree: an HTTP exchange's
    response body and its request's body (`codec::framing` reads both in the channel's grammar), a
    request's body, and a message's root otherwise."""
    schema = rspec["schema"]
    if schema.get("wrap_http_exchange"):
        return [("body",), ("request", "body")]
    if schema["source"] in ("openapi_request", "wire_request"):
        return [("body",)]
    return [()]


def date_time_places(
    rows: list[dict[str, Any]],
    raw_by_row: dict[str, Any],
    row_grammars: dict[str, set[str]],
) -> tuple[dict[str, dict[tuple[str, ...], str]], dict[str, dict[tuple[str, ...], str]]]:
    """Where each grammar's reader slices a date-time, and so where each row describes one sliced.

    A row whose source derives its places (`slicedDateTimes` null) slices where its schema states a
    string in a date-time format. Its grammar's places are every such row's, each relative to the
    unit its reader reads (an HTTP exchange's response and request bodies, a request's body, a
    message), since the reader slices a unit before any row is told for it: the catalog states them
    for codec. A place sliced in one grammar two ways, or stated a plain string by a row of a
    grammar that slices it there, is refused, since the reader would slice what the row reads as
    text; and each such row describes as sliced every place of its grammars at which its schema
    states a string. A row whose source still states its places (a list in its entry or its row)
    slices exactly those, by its reader's own table, and a grammar is read one way or the other,
    never both."""
    by_grammar: dict[str, dict[tuple[str, ...], str]] = {}
    stated_in: set[str] = set()
    strings: dict[str, dict[tuple[str, ...], str]] = {}
    sliced: dict[str, dict[tuple[str, ...], str]] = {}
    for rspec in rows:
        rid = rspec["rowId"]
        places = string_places(raw_by_row[rid])
        strings[rid] = places
        if not ("slicedDateTimes" in rspec and rspec["slicedDateTimes"] is None):
            sliced[rid] = {split_path(path): form for path, form in (rspec.get("slicedDateTimes") or {}).items()}
            stated_in.update(row_grammars.get(rid, set()))
            continue
        own = {place: DATE_FORMATS[fmt] for place, fmt in places.items() if fmt in DATE_FORMATS}
        roots = unit_roots(rspec)
        for grammar in sorted(row_grammars.get(rid, set())):
            held = by_grammar.setdefault(grammar, {})
            for place, form in own.items():
                inside = [root for root in roots if place[: len(root)] == root]
                if not inside:
                    raise ValueError(f"{rid}: a date-time at {path_key(place)}, outside every unit {grammar} reads")
                relative = place[len(inside[0]):]
                if held.setdefault(relative, form) != form:
                    raise ValueError(f"{grammar}: {path_key(relative)} is sliced as {held[relative]} and as {form}")
    mixed = sorted(stated_in & set(by_grammar))
    if mixed:
        raise ValueError(f"grammars read both by stated date-time places and by formats: {mixed}")
    conflicts: list[str] = []
    for rspec in rows:
        rid = rspec["rowId"]
        if rid in sliced:
            continue
        mine: dict[tuple[str, ...], str] = {}
        for grammar in sorted(row_grammars.get(rid, set())):
            for relative, form in by_grammar.get(grammar, {}).items():
                for root in unit_roots(rspec):
                    place = root + relative
                    fmt = strings[rid].get(place)
                    if fmt is None:
                        continue
                    if fmt not in DATE_FORMATS:
                        conflicts.append(
                            f"{rid}: {path_key(place)} is a string of format {fmt or 'none'}, which {grammar} slices as {form}"
                        )
                        continue
                    mine[place] = form
        sliced[rid] = mine
    if conflicts:
        raise ValueError("a grammar slices a date-time where a row reads a plain string:\n  " + "\n  ".join(conflicts))
    return by_grammar, sliced


def grammar_entries(by_grammar: dict[str, dict[tuple[str, ...], str]]) -> list[dict[str, Any]]:
    """Each grammar's date-time places as the catalog states them for codec: each place a path of
    steps from the unit's root (`*` each element of a list), and its form."""
    entries = []
    for grammar in sorted(by_grammar):
        places = by_grammar[grammar]
        if not places:
            continue
        entries.append(
            {
                "grammar": grammar,
                "dateTimes": [
                    {"path": list(place), "form": CATALOG_DATE_FORMS[places[place]]}
                    for place in sorted(places)
                ],
            }
        )
    return entries


def table_list_places(shape: dict[str, Any], path: str = "") -> list[str]:
    """The dotted place of every list in a message's shape whose elements are table values (a
    token read by keyOf): the lists a desk's act could fill with one or several of them."""
    places: list[str] = []
    kind = shape.get("kind")
    if kind == "object":
        for member in shape.get("members", []):
            key = member["key"]
            places += table_list_places(member.get("shape", {}), f"{path}.{key}" if path else key)
    elif kind == "tuple":
        for index, part in enumerate(shape.get("parts", [])):
            places += table_list_places(part, f"{path}.{index}")
    elif kind == "list":
        element = shape.get("element", {}).get("shape", {})
        if element.get("kind") == "token" and element.get("read", {}).get("kind") == "keyOf":
            places.append(path)
        places += table_list_places(element, f"{path}.*")
    return places


def list_places(shape: dict[str, Any], path: str = "") -> list[str]:
    """The dotted place of every list in a message's shape, whatever its elements are."""
    places: list[str] = []
    kind = shape.get("kind")
    if kind == "object":
        for member in shape.get("members", []):
            key = member["key"]
            places += list_places(member.get("shape", {}), f"{path}.{key}" if path else key)
    elif kind == "tuple":
        for index, part in enumerate(shape.get("parts", [])):
            places += list_places(part, f"{path}.{index}")
    elif kind == "list":
        places.append(path)
        places += list_places(shape.get("element", {}).get("shape", {}), f"{path}.*")
    return places


def stated_asking(
    sources_cfg: dict[str, Any],
    manifest: dict[str, Any],
    requests: dict[str, Any],
    row_objs: dict[str, dict[str, Any]],
) -> dict[str, list[dict[str, Any]]]:
    """How the elements of a list in a row the desk sends are asked, as the sources state it:
    `apart` (each a request or subscription of its own at the venue) or `together` (the whole
    list one request), each citing its passages. A statement may stand at any list the row sends,
    and a list of table values must have one: a list in an HTTP query is asked together, by the
    query's being part of one request's target, and any other such list with no statement is
    refused by name, as is a statement at no list."""
    stated = sources_cfg.get("asked", {})
    unknown = sorted(set(stated) - set(requests))
    if unknown:
        raise ValueError(f"how a list is asked is stated for no row the desk sends: {', '.join(unknown)}")
    in_query = sources_cfg["queryListsAsked"]
    query_by = [resolve_citation_spec(manifest, spec) for spec in in_query["by"]]
    asked_rows: dict[str, list[dict[str, Any]]] = {}
    for rid in sorted(requests):
        shape = row_objs[rid]["group"]["shape"]
        tables = table_list_places(shape)
        lists = list_places(shape)
        entries = {entry["place"]: entry for entry in stated.get(rid, [])}
        stray = sorted(set(entries) - set(lists))
        if stray:
            raise ValueError(f"{rid}: how a list is asked is stated at {stray}, which hold no list")
        asked: list[dict[str, Any]] = []
        for place in lists:
            if place not in entries and place not in tables:
                continue
            entry = entries.get(place)
            if entry is not None:
                unread = sorted(set(entry) - {"place", "elements", "why", "by"})
                if unread:
                    raise ValueError(f"{rid}: {place}: members no reader reads: {unread}")
                if entry["elements"] not in ("apart", "together"):
                    raise ValueError(f"{rid}: {place}: elements are asked apart or together, not {entry['elements']!r}")
                if not entry.get("by"):
                    raise ValueError(f"{rid}: {place}: how its elements are asked cites no passage")
                asked.append(
                    {
                        "place": place,
                        "elements": entry["elements"],
                        "by": [resolve_citation_spec(manifest, spec) for spec in entry["by"]],
                    }
                )
            elif place.split(".")[0] == "query":
                asked.append({"place": place, "elements": "together", "by": copy.deepcopy(query_by)})
            else:
                raise ValueError(
                    f"{rid}: the list at {place} holds table values and states no way its elements are asked (apart or together)"
                )
        if asked:
            asked_rows[rid] = asked
    return asked_rows


# The kinds of place a request's value is taken for, as the sources state them; each kind joins
# once its reader exists (a selector of a registry's key, a universe token, a time bound, a value
# from a prior reply of another kind than a cursor).
TAKES_KINDS = ("cursor", "offset")
# How a list paged by a cursor states its end: by the returned cursor being empty, being absent,
# or either.
TAKES_ENDS = ("empty", "absent", "emptyOrAbsent")


def shape_member_at(shape: dict[str, Any], keys: list[str]) -> dict[str, Any] | None:
    """The member a row's shape holds at a path of keys, each step a member of an object; none
    where a step names no member."""
    member = None
    for key in keys:
        if shape.get("kind") != "object":
            return None
        member = next(
            (m for m in shape.get("members", []) if m.get("kind") == "of" and m.get("key") == key),
            None,
        )
        if member is None:
            return None
        shape = member["shape"]
    return member


def stated_offset(
    rid: str,
    place: str,
    keys: list[str],
    member: dict[str, Any] | None,
    entry: dict[str, Any],
    manifest: dict[str, Any],
    requests: dict[str, Any],
    row_objs: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """An offset's entry, compiled: refused where its place is not always there holding one value
    its table states (a query member is a list of one part), where its reply row is no reply on
    the request's channel or holds no list at the place named, where its first request is not
    the stated value or its list ends otherwise than at a page that holds none, and where it
    cites nothing."""
    if member is None or member.get("presence") != "always":
        raise ValueError(f"{rid}: {place}: an offset's place is always asked, its first value stated")
    shape = member["shape"]
    if shape.get("kind") == "tuple" and len(shape.get("parts", [])) == 1:
        shape = shape["parts"][0]
    table = (shape.get("read") or {}).get("table", []) if shape.get("kind") == "token" else []
    if len(table) != 1:
        raise ValueError(f"{rid}: {place}: an offset's first value is the one value its table states")
    if entry["first"] != "stated":
        raise ValueError(f"{rid}: {place}: an offset's first request asks its stated value, not {entry['first']!r}")
    source = entry["from"]
    unread = sorted(set(source) - {"row", "list"})
    if unread:
        raise ValueError(f"{rid}: {place}: its source has members no reader reads: {unread}")
    reply = source["row"]
    if reply not in row_objs or reply in requests:
        raise ValueError(f"{rid}: {place}: {reply!r} is no reply row")
    if not set(row_objs[reply]["channels"]) & set(row_objs[rid]["channels"]):
        raise ValueError(f"{rid}: {place}: {reply!r} is on none of the request's channels")
    list_keys = source["list"].split(".")
    held = shape_member_at(row_objs[reply]["group"]["shape"], list_keys)
    if held is None or held["shape"].get("kind") != "list":
        raise ValueError(f"{rid}: {place}: {reply!r} holds no list at {source['list']}")
    if entry["ends"] != "emptyPage":
        raise ValueError(f"{rid}: {place}: a list paged by an offset ends at a page that holds none, not {entry['ends']!r}")
    if not entry.get("by"):
        raise ValueError(f"{rid}: {place}: where its value comes from cites no passage")
    return {
        "path": [{"key": key} for key in keys],
        "kind": "offset",
        "from": {"row": reply, "list": [{"key": key} for key in list_keys]},
        "first": "stated",
        "ends": {"kind": "emptyPage"},
        "by": [resolve_citation_spec(manifest, spec) for spec in entry["by"]],
    }


def stated_takes(
    sources_cfg: dict[str, Any],
    manifest: dict[str, Any],
    requests: dict[str, Any],
    row_objs: dict[str, dict[str, Any]],
) -> dict[str, list[dict[str, Any]]]:
    """Where the values of each request row's members come from, as the sources state it, a list
    per row with one entry per place. A cursor (`kind: cursor`) is left out of the first request
    (`first: leftOut`), takes each later request's value from a place of the previous reply (`from`:
    a reply row on the request's own channel and a place its shape holds), and ends the list as
    the venue says (`ends`: `empty`, `absent`, `emptyOrAbsent`, or `{place, is}`, a flag of the
    reply). Each entry cites its passages. Refused: a row the desk does not send, a place its shape
    does not hold as a member that may be left out, two entries at one place, a kind with no
    reader, a reply row that is not on the request's channel or is a request, a reply place its
    shape does not hold, and an entry that cites nothing. An offset (`kind: offset`), the count of
    the list's items a request skips, is asked by the first request as the one value its table
    states (`first: stated`), none skipped; each later request asks the offset before plus the
    items the previous reply held in its list (`from`: a reply row on the request's own channel,
    and the place of the list its shape holds); and the list ends only at a reply whose list
    holds none (`ends: emptyPage`), since a short page says nothing where the venue states no most
    it returns. Refused besides: an offset's place that is not always there with one stated value,
    and a reply place that holds no list. Each place is compiled as the path of keys the row's
    shape resolves."""
    stated = sources_cfg.get("takes", {})
    unknown = sorted(set(stated) - set(requests))
    if unknown:
        raise ValueError(f"where values come from is stated for no row the desk sends: {', '.join(unknown)}")
    takes_rows: dict[str, list[dict[str, Any]]] = {}
    for rid in sorted(stated):
        entries = stated[rid]
        if not isinstance(entries, list) or not entries:
            raise ValueError(f"{rid}: where its values come from is a list of entries, one per place")
        seen: set[str] = set()
        compiled: list[dict[str, Any]] = []
        for entry in entries:
            unread = sorted(set(entry) - {"place", "kind", "from", "first", "ends", "why", "by"})
            if unread:
                raise ValueError(f"{rid}: members no reader reads: {unread}")
            place = entry["place"]
            if place in seen:
                raise ValueError(f"{rid}: two entries state where the value at {place} comes from")
            seen.add(place)
            if entry["kind"] not in TAKES_KINDS:
                raise ValueError(f"{rid}: {place}: no reader takes a value of kind {entry['kind']!r}")
            keys = place.split(".")
            member = shape_member_at(row_objs[rid]["group"]["shape"], keys)
            if entry["kind"] == "offset":
                compiled.append(stated_offset(rid, place, keys, member, entry, manifest, requests, row_objs))
                continue
            if member is None or member.get("presence") != "mayBeLeftOut":
                raise ValueError(f"{rid}: {place} is no member of its shape that may be left out")
            source = entry["from"]
            unread = sorted(set(source) - {"row", "place"})
            if unread:
                raise ValueError(f"{rid}: {place}: its source has members no reader reads: {unread}")
            reply = source["row"]
            if reply not in row_objs or reply in requests:
                raise ValueError(f"{rid}: {place}: {reply!r} is no reply row")
            if not set(row_objs[reply]["channels"]) & set(row_objs[rid]["channels"]):
                raise ValueError(f"{rid}: {place}: {reply!r} is on none of the request's channels")
            reply_keys = source["place"].split(".")
            if shape_member_at(row_objs[reply]["group"]["shape"], reply_keys) is None:
                raise ValueError(f"{rid}: {place}: {reply!r} holds no member at {source['place']}")
            if entry["first"] != "leftOut":
                raise ValueError(f"{rid}: {place}: a cursor's first request leaves it out, not {entry['first']!r}")
            ends = entry["ends"]
            if isinstance(ends, str):
                if ends not in TAKES_ENDS:
                    raise ValueError(f"{rid}: {place}: a list ends {TAKES_ENDS} or by a flag, not {ends!r}")
                compiled_ends: dict[str, Any] = {"kind": ends}
            else:
                unread = sorted(set(ends) - {"place", "is"})
                if unread:
                    raise ValueError(f"{rid}: {place}: its end has members no reader reads: {unread}")
                flag_keys = ends["place"].split(".")
                if shape_member_at(row_objs[reply]["group"]["shape"], flag_keys) is None:
                    raise ValueError(f"{rid}: {place}: {reply!r} holds no flag at {ends['place']}")
                if not isinstance(ends["is"], bool):
                    raise ValueError(f"{rid}: {place}: a flag that ends a list holds true or false, not {ends['is']!r}")
                compiled_ends = {
                    "kind": "flag",
                    "path": [{"key": key} for key in flag_keys],
                    "is": ends["is"],
                }
            if not entry.get("by"):
                raise ValueError(f"{rid}: {place}: where its value comes from cites no passage")
            compiled.append(
                {
                    "path": [{"key": key} for key in keys],
                    "kind": entry["kind"],
                    "from": {"row": reply, "path": [{"key": key} for key in reply_keys]},
                    "first": "leftOut",
                    "ends": compiled_ends,
                    "by": [resolve_citation_spec(manifest, spec) for spec in entry["by"]],
                }
            )
        takes_rows[rid] = compiled
    return takes_rows


def compile_catalog(
    mode: str,
    sources_dir: pathlib.Path,
    wire_schemas_path: pathlib.Path,
    departures_path: pathlib.Path | None,
    meaning_dir: pathlib.Path | None,
) -> dict[str, Any]:
    manifest = load_manifest()
    sources_cfg, asked_by = load_sources(sources_dir)
    wire_schemas = json.loads(wire_schemas_path.read_text(encoding="utf-8"))
    departures_by_row: dict[str, list[dict[str, Any]]] = {}
    departures_by_component: dict[str, list[dict[str, Any]]] = {}
    if mode == "full" and departures_path is not None and departures_path.exists():
        departures = json.loads(departures_path.read_text(encoding="utf-8"))
        departures_by_row = departures.get("rows", {})
        departures_by_component = departures.get("components", {})
    meaning_by_row: dict[str, dict[str, Any]] = {}
    component_meaning: dict[str, dict[str, Any]] = {}
    operation_meaning: dict[str, dict[str, Any]] = {}
    if mode == "full" and meaning_dir is not None and meaning_dir.exists():
        meaning_by_row, component_meaning, operation_meaning = load_meaning(meaning_dir, manifest)

    store = SchemaStore(manifest, wire_schemas)
    http_channels, http_rows = derived_http_sent(sources_cfg, store)
    stream_channels, stream_rows = generated_sent(sources_cfg, store)
    api_channels, api_rows, undescribed = generated_apis(sources_cfg, store)
    async_channels, async_rows, async_undescribed = generated_asyncapis(sources_cfg, store)
    for line in undescribed + async_undescribed:
        print(f"undescribed: {line}", file=sys.stderr)
    sources_cfg = dict(sources_cfg)
    sources_cfg["channels"] = (
        list(sources_cfg["channels"]) + http_channels + stream_channels + api_channels + async_channels
    )
    sources_cfg["rows"] = list(sources_cfg["rows"]) + http_rows + stream_rows + api_rows + async_rows
    # Where each channel is served, as its publisher writes it: a generated channel's server comes
    # with it, and a channel stated by hand has its servers in `channelServers`, by origin and
    # name. Both flows of a channel are served at the same places. A channel no document places
    # is served nowhere the catalog states, and no stream opens on it.
    servers_by_channel: dict[tuple[str, str], list[dict[str, Any]]] = {}
    for ch in sources_cfg["channels"]:
        if "servers" in ch:
            key = (ch["flow"]["origin"], ch["flow"]["channel"])
            if servers_by_channel.setdefault(key, ch["servers"]) != ch["servers"]:
                raise ValueError(f"{key}: its two flows are served at different places")
    named = {(ch["flow"]["origin"], ch["flow"]["channel"]) for ch in sources_cfg["channels"]}
    for joined, specs in sources_cfg.get("channelServers", {}).items():
        origin_of, _, channel_of = joined.partition("|")
        if (origin_of, channel_of) not in named:
            raise ValueError(f"channelServers: {joined!r} names no channel")
        if (origin_of, channel_of) in servers_by_channel:
            raise ValueError(f"channelServers: {joined!r} is placed twice")
        servers_by_channel[(origin_of, channel_of)] = specs
    channels_out = []
    for ch in sources_cfg["channels"]:
        flow = copy.deepcopy(ch["flow"])
        party = copy.deepcopy(ch["party"])
        specs = servers_by_channel.get((flow["origin"], flow["channel"]), [])
        # An HTTP channel is named by the first server it is served at and a path, and every server
        # of it is at that one's base path: the places of one exchange instance.
        urls = [urllib.parse.urlsplit(spec["url"]) for spec in specs if "url" in spec]
        if ch["httpExchange"] and urls:
            place = urls[0].netloc + "".join("/" + seg for seg in segments_of(urls[0].path))
            if not (flow["channel"] == place or flow["channel"].startswith(place + "/")):
                raise ValueError(f"{flow['channel']}: its name is not its first server {urls[0].geturl()} and a path")
            for parts in urls[1:]:
                if segments_of(parts.path) != segments_of(urls[0].path):
                    raise ValueError(
                        f"{flow['channel']}: served at {parts.geturl()}, at another base path than {urls[0].geturl()}"
                    )
        channels_out.append(
            {
                "flow": flow,
                "party": party,
                # The grammar the channel's units are written in: which of the codec's readers
                # makes their tree. Stated here, once, and looked up by the channel's whole name.
                "grammar": ch["grammar"],
                "httpExchange": ch["httpExchange"],
                "telling": resolve_telling_citations(manifest, ch["telling"]),
                "servers": [
                    server_of(manifest, spec["url"], spec["by"]) if "url" in spec else socket_server(manifest, spec)
                    for spec in specs
                ],
            }
        )

    telling_paths_by_row, telling_keys_by_row = collect_telling_paths_by_row(channels_out)
    # The grammars each row is read in: those of the flows that tell it.
    row_grammars: dict[str, set[str]] = {}
    for ch in channels_out:
        for told in rows_told(ch["telling"]):
            row_grammars.setdefault(told, set()).add(ch["grammar"])

    # Each row's schema whole, before any is compiled: where a grammar slices a date-time is a
    # statement about every row read in it.
    raw_by_row: dict[str, Any] = {}
    source_by_row: dict[str, tuple[str, tuple[int, int]]] = {}
    components_with_departures: set[str] = set()
    for rspec in sources_cfg["rows"]:
        rid = rspec["rowId"]
        raw_schema, schema_dk, schema_span = store.extract_source_schema(rspec["schema"])
        # Codec-projected embedded JSON fields (structural projection of wire string sub-grammars,
        # applied in both pure and full modes).
        if rspec.get("embeddedJson"):
            emb_ops = [
                {"op": "replace_schema", "path": p.split("."), "schema": sc}
                for p, sc in rspec["embeddedJson"].items()
            ]
            raw_schema = apply_departures(raw_schema, emb_ops)
        corrections = []
        if departures_by_component:
            for component, place in occurrences(raw_schema):
                if component in departures_by_component:
                    components_with_departures.add(component)
                    corrections.extend(
                        {**change, "path": [*place, *change.get("path", [])]}
                        for change in departures_by_component[component]
                    )
        corrections.extend(departures_by_row.get(rid, []))
        if corrections:
            raw_schema = apply_departures(raw_schema, corrections)
        raw_by_row[rid] = raw_schema
        source_by_row[rid] = (schema_dk, schema_span)
    if uncovered_departures := sorted(departures_by_component.keys() - components_with_departures):
        raise ValueError(f"schema departures name no compiled component: {uncovered_departures}")
    grammar_places, sliced_by_row = date_time_places(sources_cfg["rows"], raw_by_row, row_grammars)

    rows_out = []
    passages_by_row: dict[str, list[dict[str, Any]]] = {}
    row_objs: dict[str, dict[str, Any]] = {}
    # Each component a row holds, with the rows that hold it, and those meaning is stated for.
    held_by: dict[str, list[str]] = {}
    meant_components: set[str] = set()
    legacy_read: list[str] = []
    for rspec in sources_cfg["rows"]:
        rid = rspec["rowId"]
        origin = rspec["origin"]
        raw_schema = raw_by_row[rid]
        schema_dk, schema_span = source_by_row[rid]

        # What an object admits beyond its stated members: by the source's dialect where it has one
        # (each object's own `additionalProperties`, open unless it says otherwise), and otherwise
        # by the row (closed, or a stated unread with its passage).
        dialect = open_dialect(rspec["schema"], store)
        add_spec = rspec.get("additional", {"kind": "absent"})
        if dialect is not None:
            add_policy = {
                "kind": "dialect",
                "open": resolve_citation_spec(manifest, sources_cfg["dialects"][dialect]),
                "typed": [],
            }
        elif add_spec["kind"] == "unread":
            add_policy = {"kind": "unread", "by": resolve_citation_spec(manifest, add_spec["by"])}
        else:
            add_policy = {"kind": "absent"}

        sliced_dt = sliced_by_row[rid]
        rm: dict[str, Any] = {}
        if mode == "full":
            operation = rspec.get("operation")
            rm, held, meant = meaning_of_row(
                rid,
                raw_schema,
                tuple(operation) if operation is not None else None,
                component_meaning,
                operation_meaning,
                meaning_by_row.get(rid),
            )
            for component in held:
                held_by.setdefault(component, []).append(rid)
            meant_components.update(meant)
            if rid in meaning_by_row:
                legacy_read.append(rid)
        fields_read = Remembered(rm.get("fields", {}))
        instants_read = Remembered(rm.get("instants", {}))
        try:
            group = compile_group(
                schema=raw_schema,
                origin=origin,
                additional_policy=add_policy,
                telling_paths=telling_paths_by_row.get(rid, set()),
                telling_key_paths=telling_keys_by_row.get(rid, set()),
                sliced_dt_paths=sliced_dt,
                meaning_fields=fields_read,
                meaning_instants=instants_read,
                manifest=manifest,
                mode=mode,
            )
        except ValueError as error:
            raise ValueError(f"{rid}: {error}") from error
        if mode == "full":
            unplaced = sorted(set(fields_read) - fields_read.read) + sorted(set(instants_read) - instants_read.read)
            if unplaced:
                raise ValueError(f"{rid}: meaning stated at {unplaced}, places its row's shape does not have")
        for where in add_policy.get("typed", []):
            print(f"typed extras, closed: {rid}: {where}", file=sys.stderr)
        # An output a component or an operation states names its group by path: its scope is the
        # chain of lists to that group in this row's compiled shape.
        row_outputs = []
        for output in rm.get("outputs", []):
            if "_at" in output:
                output = dict(output)
                at = output.pop("_at")
                source = output.pop("_source")
                chain = list_chain(group, at)
                if chain is None:
                    raise ValueError(f"{rid}: {source}: an output at {path_key(at) or '(root)'}, which is no group of the row")
                output = {"scope": chain, **output}
            row_outputs.append(output)

        if rspec.get("passages"):
            passages = [resolve_citation_spec(manifest, p) for p in rspec["passages"]]
        else:
            passages = [citation_for_doc(manifest, schema_dk, schema_span[0], schema_span[1])]
        passages_by_row[rid] = passages

        row_obj: dict[str, Any] = {
            "rowId": {"registry": "semarb.rows", "code": rid},
            "origin": origin,
            "channels": rspec["channels"],
            "schemaSource": {
                "kind": rspec["schema"]["source"],
                "docKey": schema_dk,
            },
            "passages": passages,
            "fixtures": rspec["fixtures"],
            "group": group,
            "outputs": licensed_outputs(manifest, rid, row_outputs) if mode == "full" else [],
        }
        rows_out.append(row_obj)
        row_objs[rid] = row_obj
    unmeant = sorted(set(meaning_by_row) - set(row_objs))
    if unmeant:
        raise ValueError(f"meaning stated for no row: {', '.join(unmeant)}")
    if mode == "full":
        stray = sorted(set(component_meaning) - set(held_by))
        if stray:
            raise ValueError(f"meaning stated for components no row holds: {', '.join(stray)}")
        operated = {tuple(r["operation"]) for r in sources_cfg["rows"] if r.get("operation") is not None}
        stray = sorted(
            f"{name} {section}"
            for name, held in operation_meaning.items()
            for section in held
            if section != "why" and (name, section) not in operated
        )
        if stray:
            raise ValueError(f"meaning stated for rows no operation has: {', '.join(stray)}")
        # The work, by name: every component a row holds that no meaning is stated for, with how
        # many rows hold it; and each row still meant by a row file of its own.
        for component in sorted(set(held_by) - meant_components):
            print(f"uncovered: {component}: {len(held_by[component])} rows", file=sys.stderr)
        for rid in legacy_read:
            print(f"row meaning, not yet by component: {rid}", file=sys.stderr)
    for row_id, origin in asked_by.items():
        if row_id in row_objs and row_objs[row_id]["origin"] != origin:
            raise ValueError(f"how {row_id} asks its lists is stated in {origin}'s sources, not its own")

    sent_rows = {
        row for ch in channels_out if ch["flow"]["kind"] == "sent" for row in rows_told(ch["telling"])
    }
    requests, terms, notes = requests_and_terms(
        sources_cfg, store, manifest, sent_rows, passages_by_row, mode == "full"
    )
    for line in notes:
        print(line, file=sys.stderr)
    for rid, request in requests.items():
        row_objs[rid]["request"] = request
    for rid, asked in stated_asking(sources_cfg, manifest, requests, row_objs).items():
        row_objs[rid]["asked"] = asked
    for rid, takes in stated_takes(sources_cfg, manifest, requests, row_objs).items():
        row_objs[rid]["takes"] = takes

    return {
        "schema": "semarb.establishes.v6",
        "schemaVersion": 6,
        "compilerMode": mode,
        "leanModules": [
            "SemArb.World.Statement",
            "SemArb.World.Query",
            "Exact.Description",
            "Exact.Row",
            "Exact.Fit",
            "Exact.Establish",
            "Exact.Evidence",
        ],
        "channels": channels_out,
        # Where each grammar's reader slices a date-time, as its rows' schemas state the formats.
        "grammars": grammar_entries(grammar_places),
        "rows": rows_out,
        "writers": [
            {
                "kind": writer["kind"],
                "registry": writer["registry"],
                "party": copy.deepcopy(writer["party"]),
                "by": [resolve_citation_spec(manifest, spec) for spec in writer["by"]],
            }
            for writer in sources_cfg.get("writers", [])
        ],
        "terms": terms,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Compile primary issuer schemas into a v6 catalog")
    ap.add_argument("--mode", choices=["pure", "full"], required=True)
    ap.add_argument("--sources", type=pathlib.Path, default=ROWS_DIR / "sources")
    ap.add_argument("--wire-schemas", type=pathlib.Path, default=ROWS_DIR / "wire_schemas.json")
    ap.add_argument("--departures", type=pathlib.Path, default=ROWS_DIR / "schema_departures.json")
    ap.add_argument("--meaning", type=pathlib.Path, default=ROWS_DIR / "meaning")
    ap.add_argument("--out", type=pathlib.Path, required=True)
    args = ap.parse_args()

    out = compile_catalog(
        mode=args.mode,
        sources_dir=args.sources,
        wire_schemas_path=args.wire_schemas,
        departures_path=args.departures,
        meaning_dir=args.meaning,
    )
    args.out.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    by_src: dict[str, int] = {}
    for r in out["rows"]:
        k = r["schemaSource"]["kind"]
        by_src[k] = by_src.get(k, 0) + 1
    print(
        f"COMPILED ({args.mode}): channels={len(out['channels'])} rows={len(out['rows'])} "
        f"by_schema_source={by_src} -> {args.out}"
    )


if __name__ == "__main__":
    main()
