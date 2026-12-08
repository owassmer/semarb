//! Canonical JSON reader from `rows/establishes.json` (`schemaVersion: 6`) directly into
//! Lean-accepted [`exact::description`] types and validated [`exact::evidence::Descriptions`].
//!
//! Uses [`crate::tree::parse_json_node`] (one exact tree parser, zero floats, duplicate-key
//! refusal, zero regex). Every binding in JSON carries a semantic `label` that this reader
//! resolves to its exact typed place (`KeyAt`, `NumberAt`, `CountAt`, `DirectionAt`, etc.)
//! following the canonical traversal order at the head of [`exact::description`], then hands
//! `(channels, descriptions)` directly to [`exact::evidence::in_force`] — the single canonical
//! verifier of row compilation, flow distinctness, and telling-to-shape coherence.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use exact::amount::{Rounding, ScalarExpr};
use exact::decimal::{read as read_decimal, Exponents};
use exact::description::{
    Additional, AssetFrom, BasisAt, BasisSlot, Binding, Choice, Citation, Code, CodeSlot,
    Condition, CountAt, CountSlot, Description, DigestAt, Direction, DirectionAt, ExerciseTemplate,
    FlagAt, FlagSlot, Form, Group, Instant, InstantAt, IssuerTemplate, KeeperTemplate, Key, KeyAt,
    LegSlots, Legs, LevelSlots, Levels, Made, Measure, NameSlot, NamedSlot, NumberAt, NumberSlot,
    OffsetFrom, Output, ParamSlot, Part, PartiesTemplate, Place, Presence, ProvisionSlot,
    ReportTemplate, Shape, SideAt, SideSlot, StatedDimension, TargetSlot, Telling, Template,
    TextAt, TextSlot, Token, Told, ToldByKey, UnitSlot, Unsaid, ValueSlot, VenueTemplate,
    VersionSlot, Written,
};
use exact::evidence::{establishes, in_force, Arrived, Channel, Descriptions, Establishes, Flow};
use exact::history::{FixBasis, Side};
use exact::instant::{Offset, Precision};
use exact::num::{Mag, PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::schema::{ByteSpan, Digest};
use exact::text::Text;
use exact::tree::{held_under, Held, Member, Node, Segment};

use crate::tree::parse_json_node;

/// Failure reading, resolving, or compiling a v6 `establishes.json` description.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DescriptionError {
    pub path: String,
    pub detail: String,
}

impl DescriptionError {
    fn new(path: impl Into<String>, detail: impl Into<String>) -> Self {
        Self {
            path: path.into(),
            detail: detail.into(),
        }
    }
}

impl fmt::Display for DescriptionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "description error at {}: {}", self.path, self.detail)
    }
}

impl std::error::Error for DescriptionError {}

/// Value type of one binding in a group, corresponding 1-for-1 to the typed vectors in
/// [`exact::fit::Values`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingType {
    Key,
    Number,
    Count,
    Text,
    Flag,
    Side,
    Basis,
    Direction,
    Digest,
}

/// Resolved binding location within its own group.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GroupBindingSlot {
    pub kind: BindingType,
    pub at: usize,
}

/// Resolved label map for one group (its own bindings, instants, and child list/map groups).
#[derive(Debug, Clone)]
pub struct GroupLabels {
    pub bindings: BTreeMap<String, GroupBindingSlot>,
    pub instants: BTreeMap<String, usize>,
    pub lists: Vec<GroupLabels>,
}

/// Metadata for one channel loaded from `rows/establishes.json`.
#[derive(Debug, Clone)]
pub struct ChannelMeta {
    pub flow_kind: String,
    pub origin: Option<String>,
    pub channel: String,
    pub party_registry: String,
    pub party_code: String,
    pub http_exchange: bool,
}

/// Metadata for one row loaded from `rows/establishes.json`.
#[derive(Debug, Clone)]
pub struct RowMeta {
    pub row_id: String,
    pub origin: String,
    pub channels: Vec<String>,
    pub fixtures: Vec<String>,
    pub labels: GroupLabels,
}

/// Full validated catalog of channel tellings and rows backed by [`exact::evidence::Descriptions`].
pub struct LoadedCatalog {
    pub channels: Vec<ChannelMeta>,
    pub rows: Vec<RowMeta>,
    row_index_by_id: BTreeMap<String, usize>,
    descriptions: Descriptions,
}

impl LoadedCatalog {
    /// Parse `rows/establishes.json` (`schemaVersion: 6`) bytes, resolve every semantic binding
    /// label to its typed place, verify reachability, and validate the whole catalog through
    /// [`exact::evidence::in_force`].
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, DescriptionError> {
        let root = parse_json_node(bytes)
            .map_err(|err| DescriptionError::new("$", format!("invalid JSON: {err}")))?;
        let root_m = expect_object(&root, "$")?;

        let version = req_u64(root_m, "schemaVersion", "$")?;
        if version != 6 {
            return Err(DescriptionError::new(
                "$.schemaVersion",
                format!("expected schemaVersion 6, got {version}"),
            ));
        }

        let rows_arr = req_array(root_m, "rows", "$")?;
        let mut row_index_by_id = BTreeMap::new();
        let mut rows = Vec::with_capacity(rows_arr.len());
        let mut descriptions = Vec::with_capacity(rows_arr.len());

        for (idx, row_node) in rows_arr.iter().enumerate() {
            let rp = format!("$.rows[{idx}]");
            let rm = expect_object(row_node, &rp)?;
            let row_id = parse_code_string(req_member(rm, "rowId", &rp)?, &format!("{rp}.rowId"))?;
            let origin = req_str(rm, "origin", &rp)?.to_owned();
            let ch_arr = req_array(rm, "channels", &rp)?;
            let mut ch_list = Vec::with_capacity(ch_arr.len());
            for (ci, ch_node) in ch_arr.iter().enumerate() {
                ch_list.push(expect_str(ch_node, &format!("{rp}.channels[{ci}]"))?.to_owned());
            }
            let fx_arr = req_array(rm, "fixtures", &rp)?;
            let mut fx_list = Vec::with_capacity(fx_arr.len());
            for (fi, fx_node) in fx_arr.iter().enumerate() {
                fx_list.push(expect_str(fx_node, &format!("{rp}.fixtures[{fi}]"))?.to_owned());
            }
            let group_node = req_member(rm, "group", &rp)?;
            let (message, labels) = parse_group(group_node, None, &[], &format!("{rp}.group"))?;
            let outputs = match opt_member(rm, "outputs", &rp)? {
                Some(on) => parse_outputs(on, &labels, &format!("{rp}.outputs"))?,
                None => Vec::new(),
            };
            if row_index_by_id.insert(row_id.clone(), idx).is_some() {
                return Err(DescriptionError::new(
                    &rp,
                    format!("duplicate rowId `{row_id}`"),
                ));
            }
            descriptions.push(Description { message, outputs });
            rows.push(RowMeta {
                row_id,
                origin,
                channels: ch_list,
                fixtures: fx_list,
                labels,
            });
        }

        let channels_arr = req_array(root_m, "channels", "$")?;
        let mut channel_metas = Vec::with_capacity(channels_arr.len());
        let mut exact_channels = Vec::with_capacity(channels_arr.len());
        let mut reachable_rows: BTreeSet<usize> = BTreeSet::new();

        for (idx, ch_node) in channels_arr.iter().enumerate() {
            let cp = format!("$.channels[{idx}]");
            let cm = expect_object(ch_node, &cp)?;
            let (flow, flow_kind, origin, channel_str) =
                parse_flow(req_member(cm, "flow", &cp)?, &format!("{cp}.flow"))?;
            let party_node = req_member(cm, "party", &cp)?;
            let party = parse_code(party_node, &format!("{cp}.party"))?;
            let party_registry = String::from_utf8_lossy(party.registry.bytes()).into_owned();
            let party_code = String::from_utf8_lossy(party.code.bytes()).into_owned();
            let http_exchange = req_bool(cm, "httpExchange", &cp)?;
            let telling_node = req_member(cm, "telling", &cp)?;
            let telling =
                parse_telling(telling_node, &row_index_by_id, &format!("{cp}.telling"))?;
            collect_telling_rows(&telling, &mut reachable_rows);
            exact_channels.push(Channel {
                flow,
                party,
                telling,
            });
            channel_metas.push(ChannelMeta {
                flow_kind,
                origin,
                channel: channel_str,
                party_registry,
                party_code,
                http_exchange,
            });
        }

        for (idx, row) in rows.iter().enumerate() {
            if !reachable_rows.contains(&idx) {
                return Err(DescriptionError::new(
                    format!("$.rows[{idx}]"),
                    format!(
                        "row `{}` is unreachable from every channel telling",
                        row.row_id
                    ),
                ));
            }
        }

        let Some(in_force_desc) = in_force(exact_channels, descriptions) else {
            return Err(DescriptionError::new(
                "$",
                "exact::evidence::in_force rejected catalog (row compilation, duplicate flow/token/key, or telling-shape coherence failed)",
            ));
        };

        Ok(Self {
            channels: channel_metas,
            rows,
            row_index_by_id,
            descriptions: in_force_desc,
        })
    }

    /// Borrow the validated [`exact::evidence::Descriptions`].
    pub fn descriptions(&self) -> &Descriptions {
        &self.descriptions
    }

    /// Consume this loader and return the validated [`exact::evidence::Descriptions`].
    pub fn into_descriptions(self) -> Descriptions {
        self.descriptions
    }

    /// Evaluate an [`Arrived`] record via [`exact::evidence::establishes`].
    pub fn establishes(&self, arrived: &Arrived) -> Establishes {
        establishes(&self.descriptions, arrived)
    }

    /// Look up the compiled row index for a row ID code.
    pub fn row_index(&self, row_id: &str) -> Option<usize> {
        self.row_index_by_id.get(row_id).copied()
    }

    /// Look up the row ID code for a compiled row index.
    pub fn row_id(&self, index: usize) -> Option<&str> {
        self.rows.get(index).map(|r| r.row_id.as_str())
    }

    /// Look up metadata for a `Received` channel by `(origin, channel)`.
    pub fn received_channel(&self, origin: &str, channel: &str) -> Option<&ChannelMeta> {
        self.channels.iter().find(|c| {
            c.flow_kind == "received" && c.origin.as_deref() == Some(origin) && c.channel == channel
        })
    }
}

// --- Group scope counting & label resolution -----------------------------------------------------

#[derive(Default)]
struct ScopeBuilder {
    keys: usize,
    numbers: usize,
    counts: usize,
    texts: usize,
    flags: usize,
    sides: usize,
    bases: usize,
    directions: usize,
    digests: usize,
    bindings: BTreeMap<String, GroupBindingSlot>,
}

impl ScopeBuilder {
    fn add_binding(
        &mut self,
        label: &str,
        kind: BindingType,
        path: &str,
    ) -> Result<(), DescriptionError> {
        if label.is_empty() {
            return Err(DescriptionError::new(path, "binding label must be non-empty"));
        }
        let slot_counter = match kind {
            BindingType::Key => &mut self.keys,
            BindingType::Number => &mut self.numbers,
            BindingType::Count => &mut self.counts,
            BindingType::Text => &mut self.texts,
            BindingType::Flag => &mut self.flags,
            BindingType::Side => &mut self.sides,
            BindingType::Basis => &mut self.bases,
            BindingType::Direction => &mut self.directions,
            BindingType::Digest => &mut self.digests,
        };
        let at = *slot_counter;
        *slot_counter += 1;
        if self
            .bindings
            .insert(label.to_owned(), GroupBindingSlot { kind, at })
            .is_some()
        {
            return Err(DescriptionError::new(
                path,
                format!("duplicate binding label `{label}` in same group"),
            ));
        }
        Ok(())
    }
}

fn binding_node_type<'a>(node: &'a Node, path: &str) -> Result<(&'a str, BindingType), DescriptionError> {
    let m = expect_object(node, path)?;
    let label = req_str(m, "label", path)?;
    let ty = match req_str(m, "kind", path)? {
        "key" | "keyOf" => BindingType::Key,
        "number" => BindingType::Number,
        "count" | "countOf" => BindingType::Count,
        "text" => BindingType::Text,
        "flag" | "flagOf" => BindingType::Flag,
        "sideOf" => BindingType::Side,
        "basisOf" => BindingType::Basis,
        "directionOf" => BindingType::Direction,
        "digest" => BindingType::Digest,
        other => {
            return Err(DescriptionError::new(
                format!("{path}.kind"),
                format!("unknown binding kind {other:?}"),
            ));
        }
    };
    Ok((label, ty))
}

fn collect_shape_bindings(
    node: &Node,
    scope: &mut ScopeBuilder,
    path: &str,
) -> Result<(), DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "object" => {
            let mem_arr = req_array(m, "members", path)?;
            for (i, pn) in mem_arr.iter().enumerate() {
                let pp = format!("{path}.members[{i}]");
                let pm = expect_object(pn, &pp)?;
                match req_str(pm, "kind", &pp)? {
                    "of" => {
                        collect_shape_bindings(
                            req_member(pm, "shape", &pp)?,
                            scope,
                            &format!("{pp}.shape"),
                        )?;
                    }
                    "listOrNone" => {
                        // A ListOrNone introduces its own inner group; it adds no bindings here.
                    }
                    other => {
                        return Err(DescriptionError::new(
                            format!("{pp}.kind"),
                            format!("unknown part kind {other:?}"),
                        ));
                    }
                }
            }
            Ok(())
        }
        "tuple" => {
            let parts_arr = req_array(m, "parts", path)?;
            for (i, sn) in parts_arr.iter().enumerate() {
                collect_shape_bindings(sn, scope, &format!("{path}.parts[{i}]"))?;
            }
            Ok(())
        }
        "token" => {
            let read_node = req_member(m, "read", path)?;
            let (label, ty) = binding_node_type(read_node, &format!("{path}.read"))?;
            scope.add_binding(label, ty, &format!("{path}.read"))?;
            if let Some(also_node) = opt_member(m, "also", path)? {
                let also_arr = expect_array(also_node, &format!("{path}.also"))?;
                for (i, bn) in also_arr.iter().enumerate() {
                    let bp = format!("{path}.also[{i}]");
                    let (alabel, aty) = binding_node_type(bn, &bp)?;
                    scope.add_binding(alabel, aty, &bp)?;
                }
            }
            Ok(())
        }
        "list" | "map" | "telling" | "notHeld" => Ok(()),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown shape kind {other:?}"),
        )),
    }
}

fn resolve_label(
    env: &[BTreeMap<String, GroupBindingSlot>],
    label: &str,
    expected: BindingType,
    path: &str,
) -> Result<(usize, usize), DescriptionError> {
    for (out, scope) in env.iter().rev().enumerate() {
        if let Some(&slot) = scope.get(label) {
            if slot.kind != expected {
                return Err(DescriptionError::new(
                    path,
                    format!(
                        "binding `{label}` has type {:?}, expected {:?}",
                        slot.kind, expected
                    ),
                ));
            }
            return Ok((out, slot.at));
        }
    }
    Err(DescriptionError::new(
        path,
        format!("unbound label `{label}` in current or enclosing group"),
    ))
}

// --- Telling reachability check (coherence itself lives in `exact::evidence::in_force`) ----------

fn collect_telling_rows(telling: &Telling, out: &mut BTreeSet<usize>) {
    match telling {
        Telling::Row { row } => {
            out.insert(*row);
        }
        Telling::ByToken { kinds, .. } => {
            for k in kinds {
                collect_telling_rows(&k.telling, out);
            }
        }
        Telling::ByKey { kinds, .. } => {
            for k in kinds {
                collect_telling_rows(&k.telling, out);
            }
        }
    }
}

// --- Node accessors (strict duplicate-key checking via exact::tree::held_under) ------------------

fn expect_object<'a>(node: &'a Node, path: &str) -> Result<&'a [Member], DescriptionError> {
    match node {
        Node::Object { members } => Ok(members.as_slice()),
        Node::Array { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => Err(DescriptionError::new(path, "expected JSON object")),
    }
}

fn expect_array<'a>(node: &'a Node, path: &str) -> Result<&'a [Node], DescriptionError> {
    match node {
        Node::Array { items } => Ok(items.as_slice()),
        Node::Object { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => Err(DescriptionError::new(path, "expected JSON array")),
    }
}

fn expect_str<'a>(node: &'a Node, path: &str) -> Result<&'a str, DescriptionError> {
    match node {
        Node::Text { bytes } => std::str::from_utf8(bytes.bytes())
            .map_err(|_| DescriptionError::new(path, "invalid UTF-8 text")),
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => Err(DescriptionError::new(path, "expected JSON string")),
    }
}

fn expect_bool(node: &Node, path: &str) -> Result<bool, DescriptionError> {
    match node {
        Node::Flag { value } => Ok(*value),
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Null => Err(DescriptionError::new(path, "expected JSON boolean")),
    }
}

fn expect_u64(node: &Node, path: &str) -> Result<u64, DescriptionError> {
    match node {
        Node::Number { bytes } => {
            let s = std::str::from_utf8(bytes.bytes())
                .map_err(|_| DescriptionError::new(path, "invalid UTF-8 number"))?;
            s.parse::<u64>()
                .map_err(|_| DescriptionError::new(path, format!("expected u64, got {s:?}")))
        }
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Text { .. }
        | Node::Flag { .. }
        | Node::Null => Err(DescriptionError::new(path, "expected JSON integer")),
    }
}

fn expect_usize(node: &Node, path: &str) -> Result<usize, DescriptionError> {
    let v = expect_u64(node, path)?;
    usize::try_from(v)
        .map_err(|_| DescriptionError::new(path, format!("integer {v} exceeds usize")))
}

fn opt_member<'a>(
    members: &'a [Member],
    key: &str,
    path: &str,
) -> Result<Option<&'a Node>, DescriptionError> {
    match held_under(members, key.as_bytes()) {
        Held::Never => Ok(None),
        Held::Once { value } => Ok(Some(value)),
        Held::Twice => Err(DescriptionError::new(
            format!("{path}.{key}"),
            "duplicate object key",
        )),
    }
}

fn req_member<'a>(
    members: &'a [Member],
    key: &str,
    path: &str,
) -> Result<&'a Node, DescriptionError> {
    match opt_member(members, key, path)? {
        Some(v) => Ok(v),
        None => Err(DescriptionError::new(
            format!("{path}.{key}"),
            "missing required key",
        )),
    }
}

fn req_str<'a>(members: &'a [Member], key: &str, path: &str) -> Result<&'a str, DescriptionError> {
    expect_str(req_member(members, key, path)?, &format!("{path}.{key}"))
}

fn req_bool(members: &[Member], key: &str, path: &str) -> Result<bool, DescriptionError> {
    expect_bool(req_member(members, key, path)?, &format!("{path}.{key}"))
}

fn req_array<'a>(
    members: &'a [Member],
    key: &str,
    path: &str,
) -> Result<&'a [Node], DescriptionError> {
    expect_array(req_member(members, key, path)?, &format!("{path}.{key}"))
}

fn req_u64(members: &[Member], key: &str, path: &str) -> Result<u64, DescriptionError> {
    expect_u64(req_member(members, key, path)?, &format!("{path}.{key}"))
}

fn req_usize(members: &[Member], key: &str, path: &str) -> Result<usize, DescriptionError> {
    expect_usize(req_member(members, key, path)?, &format!("{path}.{key}"))
}

// --- Primitive parsers (Code, Digest, Mag, PosMag, PosQ, Q, Citation, Token, Segment) ------------

fn parse_code(node: &Node, path: &str) -> Result<Code, DescriptionError> {
    let m = expect_object(node, path)?;
    let reg = req_str(m, "registry", path)?;
    let code = req_str(m, "code", path)?;
    Ok(Code {
        registry: Text::from_bytes(reg.as_bytes()),
        code: Text::from_bytes(code.as_bytes()),
    })
}

fn parse_code_string(node: &Node, path: &str) -> Result<String, DescriptionError> {
    let m = expect_object(node, path)?;
    let _reg = req_str(m, "registry", path)?;
    Ok(req_str(m, "code", path)?.to_owned())
}

fn parse_hex_digest(hex_str: &str, path: &str) -> Result<Digest, DescriptionError> {
    let raw = hex_str.as_bytes();
    if raw.len() != 64 {
        return Err(DescriptionError::new(
            path,
            format!("expected 64-hex SHA-256 digest, got {} bytes", raw.len()),
        ));
    }
    let mut out = [0u8; 32];
    for idx in 0..32 {
        let hi = hex_nibble(raw[idx * 2])
            .ok_or_else(|| DescriptionError::new(path, "invalid hex digit in digest"))?;
        let lo = hex_nibble(raw[idx * 2 + 1])
            .ok_or_else(|| DescriptionError::new(path, "invalid hex digit in digest"))?;
        out[idx] = (hi << 4) | lo;
    }
    Digest::from_bytes(&out).ok_or_else(|| DescriptionError::new(path, "digest length mismatch"))
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn parse_mag_decimal_bytes(bytes: &[u8], path: &str) -> Result<Mag, DescriptionError> {
    if bytes.is_empty() {
        return Err(DescriptionError::new(path, "empty natural number"));
    }
    let ten = Mag::from_u64(10);
    let mut acc = Mag::zero();
    for &b in bytes {
        if !b.is_ascii_digit() {
            return Err(DescriptionError::new(
                path,
                "non-digit in arbitrary-precision natural number",
            ));
        }
        let d = Mag::from_u64(u64::from(b - b'0'));
        acc = acc.mul(&ten).add(&d);
    }
    Ok(acc)
}

fn parse_mag_node(node: &Node, path: &str) -> Result<Mag, DescriptionError> {
    match node {
        Node::Number { bytes } | Node::Text { bytes } => {
            parse_mag_decimal_bytes(bytes.bytes(), path)
        }
        Node::Object { .. } | Node::Array { .. } | Node::Flag { .. } | Node::Null => {
            Err(DescriptionError::new(path, "expected natural number"))
        }
    }
}

fn parse_pos_mag_node(node: &Node, path: &str) -> Result<PosMag, DescriptionError> {
    let mag = parse_mag_node(node, path)?;
    PosMag::from_mag(mag).ok_or_else(|| DescriptionError::new(path, "expected positive integer"))
}

fn parse_pos_q(node: &Node, path: &str) -> Result<PosQ, DescriptionError> {
    let m = expect_object(node, path)?;
    let num = parse_pos_mag_node(req_member(m, "num", path)?, &format!("{path}.num"))?;
    let den = parse_pos_mag_node(req_member(m, "den", path)?, &format!("{path}.den"))?;
    Ok(PosQ::of(num, den))
}

/// Exact decimal numeral with no exponent, matching [`exact::fit`]'s `Token::Number` rule.
fn parse_token_number(s: &str, path: &str) -> Result<Q, DescriptionError> {
    read_decimal(s.as_bytes(), Exponents::None)
        .ok_or_else(|| DescriptionError::new(path, format!("invalid exact decimal {s:?}")))
}

fn parse_citation(node: &Node, path: &str) -> Result<Citation, DescriptionError> {
    let m = expect_object(node, path)?;
    let source = parse_code(req_member(m, "source", path)?, &format!("{path}.source"))?;
    let version = parse_hex_digest(req_str(m, "version", path)?, &format!("{path}.version"))?;
    let span_m = expect_object(req_member(m, "span", path)?, &format!("{path}.span"))?;
    let start = parse_mag_node(
        req_member(span_m, "start", &format!("{path}.span"))?,
        &format!("{path}.span.start"),
    )?;
    let stop = parse_mag_node(
        req_member(span_m, "stop", &format!("{path}.span"))?,
        &format!("{path}.span.stop"),
    )?;
    let span = ByteSpan::of(start, stop)
        .ok_or_else(|| DescriptionError::new(format!("{path}.span"), "span start > stop"))?;
    Ok(Citation {
        source,
        version,
        span,
    })
}

fn parse_segment(node: &Node, path: &str) -> Result<Segment, DescriptionError> {
    let m = expect_object(node, path)?;
    if let Some(k) = opt_member(m, "key", path)? {
        let s = expect_str(k, &format!("{path}.key"))?;
        return Ok(Segment::Key {
            name: Text::from_bytes(s.as_bytes()),
        });
    }
    if let Some(p) = opt_member(m, "position", path)? {
        let idx = expect_usize(p, &format!("{path}.position"))?;
        return Ok(Segment::Position { position: idx });
    }
    Err(DescriptionError::new(
        path,
        "segment must hold `key` or `position`",
    ))
}

fn parse_path(nodes: &[Node], path: &str) -> Result<Vec<Segment>, DescriptionError> {
    let mut out = Vec::with_capacity(nodes.len());
    for (i, n) in nodes.iter().enumerate() {
        out.push(parse_segment(n, &format!("{path}[{i}]"))?);
    }
    Ok(out)
}

fn parse_token(node: &Node, path: &str) -> Result<Token, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "text" => {
            let s = req_str(m, "value", path)?;
            Ok(Token::Text {
                bytes: Text::from_bytes(s.as_bytes()),
            })
        }
        "number" => {
            let vnode = req_member(m, "value", path)?;
            let raw = match vnode {
                Node::Text { bytes } | Node::Number { bytes } => std::str::from_utf8(bytes.bytes())
                    .map_err(|_| DescriptionError::new(path, "invalid UTF-8 token number"))?,
                Node::Object { .. } | Node::Array { .. } | Node::Flag { .. } | Node::Null => {
                    return Err(DescriptionError::new(
                        format!("{path}.value"),
                        "expected decimal string or number",
                    ));
                }
            };
            Ok(Token::Number {
                value: parse_token_number(raw, &format!("{path}.value"))?,
            })
        }
        "flag" => {
            let b = expect_bool(req_member(m, "value", path)?, &format!("{path}.value"))?;
            Ok(Token::Flag { value: b })
        }
        "null" => Ok(Token::Null),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown token kind {other:?}"),
        )),
    }
}

// --- Flow & Telling parsers ----------------------------------------------------------------------

fn parse_flow(
    node: &Node,
    path: &str,
) -> Result<(Flow, String, Option<String>, String), DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "received" => {
            let origin = req_str(m, "origin", path)?.to_owned();
            let channel = req_str(m, "channel", path)?.to_owned();
            Ok((
                Flow::Received {
                    origin: Text::from_bytes(origin.as_bytes()),
                    channel: Text::from_bytes(channel.as_bytes()),
                },
                "received".to_owned(),
                Some(origin),
                channel,
            ))
        }
        "sent" => {
            let origin = req_str(m, "origin", path)?.to_owned();
            let channel = req_str(m, "channel", path)?.to_owned();
            Ok((
                Flow::Sent {
                    origin: Text::from_bytes(origin.as_bytes()),
                    channel: Text::from_bytes(channel.as_bytes()),
                },
                "sent".to_owned(),
                Some(origin),
                channel,
            ))
        }
        "stated" => {
            let channel = req_str(m, "channel", path)?.to_owned();
            Ok((
                Flow::Stated {
                    channel: Text::from_bytes(channel.as_bytes()),
                },
                "stated".to_owned(),
                None,
                channel,
            ))
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown flow kind {other:?}"),
        )),
    }
}

fn parse_telling(
    node: &Node,
    row_index_by_id: &BTreeMap<String, usize>,
    path: &str,
) -> Result<Telling, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "row" => {
            let row_label = req_str(m, "row", path)?;
            let Some(&idx) = row_index_by_id.get(row_label) else {
                return Err(DescriptionError::new(
                    format!("{path}.row"),
                    format!("unknown row reference `{row_label}`"),
                ));
            };
            Ok(Telling::Row { row: idx })
        }
        "byToken" => {
            if opt_member(m, "others", path)?.is_some() {
                return Err(DescriptionError::new(
                    format!("{path}.others"),
                    "`others` is retired: unknown message kinds are NotAsDescribed at the channel",
                ));
            }
            let segs = parse_path(req_array(m, "path", path)?, &format!("{path}.path"))?;
            let kinds_arr = req_array(m, "kinds", path)?;
            let mut kinds = Vec::with_capacity(kinds_arr.len());
            for (i, kn) in kinds_arr.iter().enumerate() {
                let kp = format!("{path}.kinds[{i}]");
                let km = expect_object(kn, &kp)?;
                let token = parse_token(req_member(km, "token", &kp)?, &format!("{kp}.token"))?;
                let telling = parse_telling(
                    req_member(km, "telling", &kp)?,
                    row_index_by_id,
                    &format!("{kp}.telling"),
                )?;
                kinds.push(Told { token, telling });
            }
            Ok(Telling::ByToken { path: segs, kinds })
        }
        "byKey" => {
            let segs = parse_path(req_array(m, "path", path)?, &format!("{path}.path"))?;
            let kinds_arr = req_array(m, "kinds", path)?;
            let mut kinds = Vec::with_capacity(kinds_arr.len());
            for (i, kn) in kinds_arr.iter().enumerate() {
                let kp = format!("{path}.kinds[{i}]");
                let km = expect_object(kn, &kp)?;
                let key = req_str(km, "key", &kp)?;
                let telling = parse_telling(
                    req_member(km, "telling", &kp)?,
                    row_index_by_id,
                    &format!("{kp}.telling"),
                )?;
                kinds.push(ToldByKey {
                    key: Text::from_bytes(key.as_bytes()),
                    telling,
                });
            }
            Ok(Telling::ByKey { path: segs, kinds })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown telling kind {other:?}"),
        )),
    }
}

// --- Group / Shape / Binding / Instant parsers ---------------------------------------------------

fn parse_group(
    node: &Node,
    leading_map_key: Option<(&Node, &str)>,
    around: &[BTreeMap<String, GroupBindingSlot>],
    path: &str,
) -> Result<(Group, GroupLabels), DescriptionError> {
    let m = expect_object(node, path)?;
    let shape_node = req_member(m, "shape", path)?;

    // Pass 1: collect every binding of this group in exact `exact::row::compile` order
    // (a map member's key binding comes first, before the element shape's own bindings).
    let mut scope_builder = ScopeBuilder::default();
    if let Some((key_node, key_path)) = leading_map_key {
        let (klabel, kty) = binding_node_type(key_node, key_path)?;
        scope_builder.add_binding(klabel, kty, key_path)?;
    }
    collect_shape_bindings(shape_node, &mut scope_builder, &format!("{path}.shape"))?;

    let mut env: Vec<BTreeMap<String, GroupBindingSlot>> = Vec::with_capacity(around.len() + 1);
    env.extend_from_slice(around);
    env.push(scope_builder.bindings.clone());

    // Pass 2: parse shape (resolving any AssetFrom::Key labels) and nested groups.
    let mut child_lists = Vec::new();
    let shape = parse_shape(shape_node, &env, &mut child_lists, &format!("{path}.shape"))?;

    let instants_arr = req_array(m, "instants", path)?;
    let mut instants = Vec::with_capacity(instants_arr.len());
    let mut instant_labels = BTreeMap::new();
    for (i, in_node) in instants_arr.iter().enumerate() {
        let ip = format!("{path}.instants[{i}]");
        let (label, inst) = parse_instant(in_node, &env, &ip)?;
        if instant_labels.insert(label.clone(), i).is_some() {
            return Err(DescriptionError::new(
                &ip,
                format!("duplicate instant label `{label}` in same group"),
            ));
        }
        instants.push(inst);
    }

    Ok((
        Group { shape, instants },
        GroupLabels {
            bindings: scope_builder.bindings,
            instants: instant_labels,
            lists: child_lists,
        },
    ))
}

fn parse_presence(s: &str, path: &str) -> Result<Presence, DescriptionError> {
    match s {
        "always" => Ok(Presence::Always),
        "mayBeLeftOut" => Ok(Presence::MayBeLeftOut),
        "mayBeNull" => Ok(Presence::MayBeNull),
        "mayBeLeftOutOrNull" => Ok(Presence::MayBeLeftOutOrNull),
        other => Err(DescriptionError::new(
            path,
            format!("unknown presence {other:?}"),
        )),
    }
}

fn parse_additional(node: &Node, path: &str) -> Result<Additional, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "absent" => Ok(Additional::Absent),
        "unread" => Ok(Additional::Unread {
            by: parse_citation(req_member(m, "by", path)?, &format!("{path}.by"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown additional kind {other:?}"),
        )),
    }
}

fn parse_part(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    child_lists: &mut Vec<GroupLabels>,
    path: &str,
) -> Result<Part, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "of" => {
            let key = req_str(m, "key", path)?;
            let presence =
                parse_presence(req_str(m, "presence", path)?, &format!("{path}.presence"))?;
            let shape = parse_shape(
                req_member(m, "shape", path)?,
                env,
                child_lists,
                &format!("{path}.shape"),
            )?;
            Ok(Part::Of {
                key: Text::from_bytes(key.as_bytes()),
                presence,
                shape,
            })
        }
        "listOrNone" => {
            let key = req_str(m, "key", path)?;
            let (element, el_labels) = parse_group(
                req_member(m, "element", path)?,
                None,
                env,
                &format!("{path}.element"),
            )?;
            child_lists.push(el_labels);
            let by = parse_citation(req_member(m, "by", path)?, &format!("{path}.by"))?;
            Ok(Part::ListOrNone {
                key: Text::from_bytes(key.as_bytes()),
                element,
                by,
            })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown part kind {other:?}"),
        )),
    }
}

fn parse_unsaid(node: &Node, path: &str) -> Result<Unsaid, DescriptionError> {
    let m = expect_object(node, path)?;
    let toks = req_array(m, "tokens", path)?;
    let mut tokens = Vec::with_capacity(toks.len());
    for (i, tn) in toks.iter().enumerate() {
        tokens.push(parse_token(tn, &format!("{path}.tokens[{i}]"))?);
    }
    let by = parse_citation(req_member(m, "by", path)?, &format!("{path}.by"))?;
    Ok(Unsaid { tokens, by })
}

fn parse_shape(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    child_lists: &mut Vec<GroupLabels>,
    path: &str,
) -> Result<Shape, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "object" => {
            let mem_arr = req_array(m, "members", path)?;
            let mut members = Vec::with_capacity(mem_arr.len());
            for (i, pn) in mem_arr.iter().enumerate() {
                members.push(parse_part(
                    pn,
                    env,
                    child_lists,
                    &format!("{path}.members[{i}]"),
                )?);
            }
            let additional = parse_additional(
                req_member(m, "additional", path)?,
                &format!("{path}.additional"),
            )?;
            Ok(Shape::Object {
                members,
                additional,
            })
        }
        "list" => {
            let (element, el_labels) = parse_group(
                req_member(m, "element", path)?,
                None,
                env,
                &format!("{path}.element"),
            )?;
            child_lists.push(el_labels);
            Ok(Shape::List {
                element: Box::new(element),
            })
        }
        "tuple" => {
            let parts_arr = req_array(m, "parts", path)?;
            let mut parts = Vec::with_capacity(parts_arr.len());
            for (i, sn) in parts_arr.iter().enumerate() {
                parts.push(parse_shape(
                    sn,
                    env,
                    child_lists,
                    &format!("{path}.parts[{i}]"),
                )?);
            }
            Ok(Shape::Tuple { parts })
        }
        "token" => {
            let read = parse_binding(req_member(m, "read", path)?, env, &format!("{path}.read"))?;
            let also_arr = match opt_member(m, "also", path)? {
                Some(n) => expect_array(n, &format!("{path}.also"))?,
                None => &[],
            };
            let mut also = Vec::with_capacity(also_arr.len());
            for (i, bn) in also_arr.iter().enumerate() {
                also.push(parse_binding(bn, env, &format!("{path}.also[{i}]"))?);
            }
            let unsaid = match opt_member(m, "unsaid", path)? {
                Some(Node::Null) | None => Opt::None,
                Some(un) => Opt::Some {
                    value: parse_unsaid(un, &format!("{path}.unsaid"))?,
                },
            };
            Ok(Shape::Token { read, also, unsaid })
        }
        "map" => {
            let key_node = req_member(m, "key", path)?;
            let key_path = format!("{path}.key");
            let key = parse_binding(key_node, env, &key_path)?;
            let (element, el_labels) = parse_group(
                req_member(m, "element", path)?,
                Some((key_node, &key_path)),
                env,
                &format!("{path}.element"),
            )?;
            child_lists.push(el_labels);
            Ok(Shape::Map {
                key,
                element: Box::new(element),
            })
        }
        "telling" => Ok(Shape::Telling),
        "notHeld" => {
            let form = parse_form(req_member(m, "form", path)?, &format!("{path}.form"))?;
            if matches!(form, Form::Any) {
                let why = req_str(m, "why", path)?;
                if why.trim().is_empty() {
                    return Err(DescriptionError::new(
                        format!("{path}.why"),
                        "notHeld(any) requires a non-empty `why` explanation",
                    ));
                }
            }
            Ok(Shape::NotHeld { form })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown shape kind {other:?}"),
        )),
    }
}

fn parse_form(node: &Node, path: &str) -> Result<Form, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "any" => Ok(Form::Any),
        "text" => Ok(Form::Text),
        "flag" => Ok(Form::Flag),
        "numeral" => Ok(Form::Numeral {
            written: parse_written(req_str(m, "written", path)?, &format!("{path}.written"))?,
            exponents: parse_exponents(
                req_member(m, "exponents", path)?,
                &format!("{path}.exponents"),
            )?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown notHeld form {other:?}"),
        )),
    }
}

fn parse_written(s: &str, path: &str) -> Result<Written, DescriptionError> {
    match s {
        "number" => Ok(Written::Number),
        "text" => Ok(Written::Text),
        "either" => Ok(Written::Either),
        other => Err(DescriptionError::new(
            path,
            format!("unknown written mode {other:?}"),
        )),
    }
}

fn parse_exponents(node: &Node, path: &str) -> Result<Exponents, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "none" => Ok(Exponents::None),
        "upTo" => {
            let greatest = req_usize(m, "greatest", path)?;
            Ok(Exponents::UpTo { greatest })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown exponents kind {other:?}"),
        )),
    }
}

fn parse_asset_from(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    path: &str,
) -> Result<AssetFrom, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "stated" => Ok(AssetFrom::Stated {
            asset: parse_code(req_member(m, "asset", path)?, &format!("{path}.asset"))?,
        }),
        "key" => {
            let label = req_str(m, "key", path)?;
            let (out, at) = resolve_label(env, label, BindingType::Key, &format!("{path}.key"))?;
            Ok(AssetFrom::Key {
                key: KeyAt { out, at },
            })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown AssetFrom kind {other:?}"),
        )),
    }
}

fn parse_stated_dimension(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    path: &str,
) -> Result<StatedDimension, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "asset" => Ok(StatedDimension::Asset {
            asset: parse_asset_from(
                req_member(m, "asset", path)?,
                env,
                &format!("{path}.asset"),
            )?,
        }),
        "nanoseconds" => Ok(StatedDimension::Nanoseconds),
        "ratio" => Ok(StatedDimension::Ratio),
        "probability" => Ok(StatedDimension::Probability),
        "count" => Ok(StatedDimension::Count),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown StatedDimension kind {other:?}"),
        )),
    }
}

fn parse_measure(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    path: &str,
) -> Result<Measure, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "subjectPrice" => Ok(Measure::SubjectPrice),
        "subjectQuantity" => Ok(Measure::SubjectQuantity),
        "stepField" => Ok(Measure::StepField {
            field: parse_code(req_member(m, "field", path)?, &format!("{path}.field"))?,
        }),
        "subjectParameter" => Ok(Measure::SubjectParameter {
            parameter: parse_code(
                req_member(m, "parameter", path)?,
                &format!("{path}.parameter"),
            )?,
        }),
        "priceOf" => Ok(Measure::PriceOf {
            instrument: parse_asset_from(
                req_member(m, "instrument", path)?,
                env,
                &format!("{path}.instrument"),
            )?,
        }),
        "stated" => {
            let numerator = parse_stated_dimension(
                req_member(m, "numerator", path)?,
                env,
                &format!("{path}.numerator"),
            )?;
            let denominator = match opt_member(m, "denominator", path)? {
                Some(Node::Null) | None => Opt::None,
                Some(dn) => Opt::Some {
                    value: parse_stated_dimension(dn, env, &format!("{path}.denominator"))?,
                },
            };
            Ok(Measure::Stated {
                numerator,
                denominator,
            })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown Measure kind {other:?}"),
        )),
    }
}

fn parse_binding(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    path: &str,
) -> Result<Binding, DescriptionError> {
    let m = expect_object(node, path)?;
    let _label = req_str(m, "label", path)?;
    match req_str(m, "kind", path)? {
        "key" => {
            let registry = req_str(m, "registry", path)?;
            let written = parse_written(req_str(m, "written", path)?, &format!("{path}.written"))?;
            Ok(Binding::Key {
                registry: Text::from_bytes(registry.as_bytes()),
                written,
            })
        }
        "number" => {
            let written = parse_written(req_str(m, "written", path)?, &format!("{path}.written"))?;
            let exponents = parse_exponents(
                req_member(m, "exponents", path)?,
                &format!("{path}.exponents"),
            )?;
            let scale = parse_pos_q(req_member(m, "scale", path)?, &format!("{path}.scale"))?;
            let measure =
                parse_measure(req_member(m, "measure", path)?, env, &format!("{path}.measure"))?;
            Ok(Binding::Number {
                written,
                exponents,
                scale,
                measure,
            })
        }
        "count" => {
            let written = parse_written(req_str(m, "written", path)?, &format!("{path}.written"))?;
            let exponents = parse_exponents(
                req_member(m, "exponents", path)?,
                &format!("{path}.exponents"),
            )?;
            Ok(Binding::Count { written, exponents })
        }
        "text" => Ok(Binding::Text),
        "flag" => Ok(Binding::Flag),
        "digest" => Ok(Binding::Digest),
        "keyOf" => {
            let registry = req_str(m, "registry", path)?;
            let table_arr = req_array(m, "table", path)?;
            let mut table = Vec::with_capacity(table_arr.len());
            for (i, cn) in table_arr.iter().enumerate() {
                let cp = format!("{path}.table[{i}]");
                let cm = expect_object(cn, &cp)?;
                let token = parse_token(req_member(cm, "token", &cp)?, &format!("{cp}.token"))?;
                let sym = req_str(cm, "symbol", &cp)?;
                table.push(Choice {
                    token,
                    symbol: Text::from_bytes(sym.as_bytes()),
                });
            }
            Ok(Binding::KeyOf {
                registry: Text::from_bytes(registry.as_bytes()),
                table,
            })
        }
        "countOf" => {
            let table_arr = req_array(m, "table", path)?;
            let mut table = Vec::with_capacity(table_arr.len());
            for (i, cn) in table_arr.iter().enumerate() {
                let cp = format!("{path}.table[{i}]");
                let cm = expect_object(cn, &cp)?;
                let token = parse_token(req_member(cm, "token", &cp)?, &format!("{cp}.token"))?;
                let sym = parse_mag_node(req_member(cm, "symbol", &cp)?, &format!("{cp}.symbol"))?;
                table.push(Choice { token, symbol: sym });
            }
            Ok(Binding::CountOf { table })
        }
        "flagOf" => {
            let table_arr = req_array(m, "table", path)?;
            let mut table = Vec::with_capacity(table_arr.len());
            for (i, cn) in table_arr.iter().enumerate() {
                let cp = format!("{path}.table[{i}]");
                let cm = expect_object(cn, &cp)?;
                let token = parse_token(req_member(cm, "token", &cp)?, &format!("{cp}.token"))?;
                let sym = expect_bool(req_member(cm, "symbol", &cp)?, &format!("{cp}.symbol"))?;
                table.push(Choice { token, symbol: sym });
            }
            Ok(Binding::FlagOf { table })
        }
        "sideOf" => {
            let table_arr = req_array(m, "table", path)?;
            let mut table = Vec::with_capacity(table_arr.len());
            for (i, cn) in table_arr.iter().enumerate() {
                let cp = format!("{path}.table[{i}]");
                let cm = expect_object(cn, &cp)?;
                let token = parse_token(req_member(cm, "token", &cp)?, &format!("{cp}.token"))?;
                let sym = match req_str(cm, "symbol", &cp)? {
                    "buy" => Side::Buy,
                    "sell" => Side::Sell,
                    other => {
                        return Err(DescriptionError::new(
                            format!("{cp}.symbol"),
                            format!("unknown Side {other:?}"),
                        ));
                    }
                };
                table.push(Choice { token, symbol: sym });
            }
            Ok(Binding::SideOf { table })
        }
        "basisOf" => {
            let table_arr = req_array(m, "table", path)?;
            let mut table = Vec::with_capacity(table_arr.len());
            for (i, cn) in table_arr.iter().enumerate() {
                let cp = format!("{path}.table[{i}]");
                let cm = expect_object(cn, &cp)?;
                let token = parse_token(req_member(cm, "token", &cp)?, &format!("{cp}.token"))?;
                let sym = match req_str(cm, "symbol", &cp)? {
                    "nominal" => FixBasis::Nominal,
                    "fallback" => FixBasis::Fallback,
                    "review" => FixBasis::Review,
                    other => {
                        return Err(DescriptionError::new(
                            format!("{cp}.symbol"),
                            format!("unknown FixBasis {other:?}"),
                        ));
                    }
                };
                table.push(Choice { token, symbol: sym });
            }
            Ok(Binding::BasisOf { table })
        }
        "directionOf" => {
            let table_arr = req_array(m, "table", path)?;
            let mut table = Vec::with_capacity(table_arr.len());
            for (i, cn) in table_arr.iter().enumerate() {
                let cp = format!("{path}.table[{i}]");
                let cm = expect_object(cn, &cp)?;
                let token = parse_token(req_member(cm, "token", &cp)?, &format!("{cp}.token"))?;
                let sym = match req_str(cm, "symbol", &cp)? {
                    "universal" => Direction::Universal,
                    "ahead" => Direction::Ahead,
                    "behind" => Direction::Behind,
                    other => {
                        return Err(DescriptionError::new(
                            format!("{cp}.symbol"),
                            format!("unknown Direction {other:?}"),
                        ));
                    }
                };
                table.push(Choice { token, symbol: sym });
            }
            Ok(Binding::DirectionOf { table })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown binding kind {other:?}"),
        )),
    }
}

fn parse_precision(node: &Node, path: &str) -> Result<Precision, DescriptionError> {
    let m = expect_object(node, path)?;
    let step_ns = parse_pos_mag_node(req_member(m, "stepNs", path)?, &format!("{path}.stepNs"))?;
    Ok(Precision::of(step_ns))
}

fn parse_offset(node: &Node, path: &str) -> Result<Offset, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "universal" => Ok(Offset::Universal),
        "ahead" => Ok(Offset::Ahead {
            hours: parse_mag_node(req_member(m, "hours", path)?, &format!("{path}.hours"))?,
            minutes: parse_mag_node(req_member(m, "minutes", path)?, &format!("{path}.minutes"))?,
        }),
        "behind" => Ok(Offset::Behind {
            hours: parse_mag_node(req_member(m, "hours", path)?, &format!("{path}.hours"))?,
            minutes: parse_mag_node(req_member(m, "minutes", path)?, &format!("{path}.minutes"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown Offset kind {other:?}"),
        )),
    }
}

fn parse_offset_from(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    path: &str,
) -> Result<OffsetFrom, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "stated" => Ok(OffsetFrom::Stated {
            offset: parse_offset(req_member(m, "offset", path)?, &format!("{path}.offset"))?,
        }),
        "message" => {
            let dir_label = req_str(m, "direction", path)?;
            let hrs_label = req_str(m, "hours", path)?;
            let min_label = req_str(m, "minutes", path)?;
            let (do_, da) = resolve_label(
                env,
                dir_label,
                BindingType::Direction,
                &format!("{path}.direction"),
            )?;
            let (ho, ha) =
                resolve_label(env, hrs_label, BindingType::Count, &format!("{path}.hours"))?;
            let (mo, ma) = resolve_label(
                env,
                min_label,
                BindingType::Count,
                &format!("{path}.minutes"),
            )?;
            Ok(OffsetFrom::Message {
                direction: DirectionAt { out: do_, at: da },
                hours: CountAt { out: ho, at: ha },
                minutes: CountAt { out: mo, at: ma },
            })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown OffsetFrom kind {other:?}"),
        )),
    }
}

fn parse_instant(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    path: &str,
) -> Result<(String, Instant), DescriptionError> {
    let m = expect_object(node, path)?;
    let label = req_str(m, "label", path)?.to_owned();
    if label.is_empty() {
        return Err(DescriptionError::new(
            format!("{path}.label"),
            "instant label must be non-empty",
        ));
    }
    let clock = parse_code(req_member(m, "clock", path)?, &format!("{path}.clock"))?;
    let precision = parse_precision(
        req_member(m, "precision", path)?,
        &format!("{path}.precision"),
    )?;
    let made_m = expect_object(req_member(m, "made", path)?, &format!("{path}.made"))?;
    let mp = format!("{path}.made");
    let made = match req_str(made_m, "kind", &mp)? {
        "count" => {
            let clabel = req_str(made_m, "count", &mp)?;
            let (out, at) =
                resolve_label(env, clabel, BindingType::Number, &format!("{mp}.count"))?;
            let step = parse_precision(req_member(made_m, "step", &mp)?, &format!("{mp}.step"))?;
            Made::Count {
                count: NumberAt { out, at },
                step,
            }
        }
        "date" => {
            let (yo, ya) = resolve_label(
                env,
                req_str(made_m, "year", &mp)?,
                BindingType::Count,
                &format!("{mp}.year"),
            )?;
            let (mo, ma) = resolve_label(
                env,
                req_str(made_m, "month", &mp)?,
                BindingType::Count,
                &format!("{mp}.month"),
            )?;
            let (do_, da) = resolve_label(
                env,
                req_str(made_m, "day", &mp)?,
                BindingType::Count,
                &format!("{mp}.day"),
            )?;
            let offset =
                parse_offset_from(req_member(made_m, "offset", &mp)?, env, &format!("{mp}.offset"))?;
            Made::Date {
                year: CountAt { out: yo, at: ya },
                month: CountAt { out: mo, at: ma },
                day: CountAt { out: do_, at: da },
                offset,
            }
        }
        "dateTime" => {
            let (yo, ya) = resolve_label(
                env,
                req_str(made_m, "year", &mp)?,
                BindingType::Count,
                &format!("{mp}.year"),
            )?;
            let (mo, ma) = resolve_label(
                env,
                req_str(made_m, "month", &mp)?,
                BindingType::Count,
                &format!("{mp}.month"),
            )?;
            let (do_, da) = resolve_label(
                env,
                req_str(made_m, "day", &mp)?,
                BindingType::Count,
                &format!("{mp}.day"),
            )?;
            let (ho, ha) = resolve_label(
                env,
                req_str(made_m, "hour", &mp)?,
                BindingType::Count,
                &format!("{mp}.hour"),
            )?;
            let (mio, mia) = resolve_label(
                env,
                req_str(made_m, "minute", &mp)?,
                BindingType::Count,
                &format!("{mp}.minute"),
            )?;
            let (so, sa) = resolve_label(
                env,
                req_str(made_m, "second", &mp)?,
                BindingType::Number,
                &format!("{mp}.second"),
            )?;
            let offset =
                parse_offset_from(req_member(made_m, "offset", &mp)?, env, &format!("{mp}.offset"))?;
            Made::DateTime {
                year: CountAt { out: yo, at: ya },
                month: CountAt { out: mo, at: ma },
                day: CountAt { out: do_, at: da },
                hour: CountAt { out: ho, at: ha },
                minute: CountAt { out: mio, at: mia },
                second: NumberAt { out: so, at: sa },
                offset,
            }
        }
        other => {
            return Err(DescriptionError::new(
                format!("{mp}.kind"),
                format!("unknown Made kind {other:?}"),
            ));
        }
    };
    Ok((
        label,
        Instant {
            clock,
            precision,
            made,
        },
    ))
}

// --- Output / Slot / Condition / ScalarExpr parsers (exact::description @ 82aa0af) ---------------

fn resolve_instant_label(
    env: &[&GroupLabels],
    label: &str,
    path: &str,
) -> Result<InstantAt, DescriptionError> {
    for (out, grp) in env.iter().rev().enumerate() {
        if let Some(&at) = grp.instants.get(label) {
            return Ok(InstantAt { out, at });
        }
    }
    Err(DescriptionError::new(
        path,
        format!("unbound instant label `{label}` in scope chain"),
    ))
}

fn resolve_typed_in_scope(
    env: &[&GroupLabels],
    label: &str,
    expected: BindingType,
    path: &str,
) -> Result<(usize, usize), DescriptionError> {
    for (out, grp) in env.iter().rev().enumerate() {
        if let Some(&slot) = grp.bindings.get(label) {
            if slot.kind != expected {
                return Err(DescriptionError::new(
                    path,
                    format!(
                        "binding `{label}` has type {:?}, expected {:?}",
                        slot.kind, expected
                    ),
                ));
            }
            return Ok((out, slot.at));
        }
    }
    Err(DescriptionError::new(
        path,
        format!("unbound binding label `{label}` in scope chain"),
    ))
}

fn resolve_any_place(
    env: &[&GroupLabels],
    label: &str,
    path: &str,
) -> Result<Place, DescriptionError> {
    for (out, grp) in env.iter().rev().enumerate() {
        if let Some(&slot) = grp.bindings.get(label) {
            return Ok(match slot.kind {
                BindingType::Key => Place::Key {
                    at: KeyAt { out, at: slot.at },
                },
                BindingType::Number => Place::Number {
                    at: NumberAt { out, at: slot.at },
                },
                BindingType::Count => Place::Count {
                    at: CountAt { out, at: slot.at },
                },
                BindingType::Text => Place::Text {
                    at: TextAt { out, at: slot.at },
                },
                BindingType::Flag => Place::Flag {
                    at: FlagAt { out, at: slot.at },
                },
                BindingType::Side => Place::Side {
                    at: SideAt { out, at: slot.at },
                },
                BindingType::Basis => Place::Basis {
                    at: BasisAt { out, at: slot.at },
                },
                BindingType::Direction => Place::Direction {
                    at: DirectionAt { out, at: slot.at },
                },
                BindingType::Digest => Place::Digest {
                    at: DigestAt { out, at: slot.at },
                },
            });
        }
        if let Some(&at) = grp.instants.get(label) {
            return Ok(Place::Instant {
                at: InstantAt { out, at },
            });
        }
    }
    Err(DescriptionError::new(
        path,
        format!("unbound place label `{label}` in scope chain"),
    ))
}

fn parse_outputs(
    node: &Node,
    root_labels: &GroupLabels,
    path: &str,
) -> Result<Vec<Output>, DescriptionError> {
    let arr = expect_array(node, path)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, on) in arr.iter().enumerate() {
        out.push(parse_output(on, root_labels, &format!("{path}[{i}]"))?);
    }
    Ok(out)
}

fn parse_output(
    node: &Node,
    root_labels: &GroupLabels,
    path: &str,
) -> Result<Output, DescriptionError> {
    let m = expect_object(node, path)?;
    let scope_arr = req_array(m, "scope", path)?;
    let mut scope = Vec::with_capacity(scope_arr.len());
    let mut env: Vec<&GroupLabels> = vec![root_labels];
    let mut cur = root_labels;
    for (i, sn) in scope_arr.iter().enumerate() {
        let list_idx = expect_usize(sn, &format!("{path}.scope[{i}]"))?;
        let Some(next) = cur.lists.get(list_idx) else {
            return Err(DescriptionError::new(
                format!("{path}.scope[{i}]"),
                format!(
                    "list index {list_idx} out of range ({} lists in group)",
                    cur.lists.len()
                ),
            ));
        };
        scope.push(list_idx);
        env.push(next);
        cur = next;
    }

    let condition = parse_condition(
        req_member(m, "condition", path)?,
        &env,
        &format!("{path}.condition"),
    )?;
    let key = parse_key(req_member(m, "key", path)?, &env, &format!("{path}.key"))?;
    let valid = match opt_member(m, "valid", path)? {
        Some(Node::Null) | None => Opt::None,
        Some(vn) => {
            let label = expect_str(vn, &format!("{path}.valid"))?;
            Opt::Some {
                value: resolve_instant_label(&env, label, &format!("{path}.valid"))?,
            }
        }
    };
    let written = parse_template(
        req_member(m, "written", path)?,
        &env,
        cur,
        &format!("{path}.written"),
    )?;
    Ok(Output {
        scope,
        condition,
        key,
        valid,
        written,
    })
}

fn parse_condition(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<Condition, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "always" => Ok(Condition::Always),
        "said" => {
            let label = req_str(m, "place", path)?;
            Ok(Condition::Said {
                place: resolve_any_place(env, label, &format!("{path}.place"))?,
            })
        }
        "notSaid" => {
            let label = req_str(m, "place", path)?;
            Ok(Condition::NotSaid {
                place: resolve_any_place(env, label, &format!("{path}.place"))?,
            })
        }
        "isSide" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "side", path)?,
                BindingType::Side,
                &format!("{path}.side"),
            )?;
            let is = parse_side_str(req_str(m, "is", path)?, &format!("{path}.is"))?;
            Ok(Condition::IsSide {
                side: SideAt { out, at },
                is,
            })
        }
        "isFlag" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "flag", path)?,
                BindingType::Flag,
                &format!("{path}.flag"),
            )?;
            let is = req_bool(m, "is", path)?;
            Ok(Condition::IsFlag {
                flag: FlagAt { out, at },
                is,
            })
        }
        "isBasis" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "basis", path)?,
                BindingType::Basis,
                &format!("{path}.basis"),
            )?;
            let is = parse_basis_str(req_str(m, "is", path)?, &format!("{path}.is"))?;
            Ok(Condition::IsBasis {
                basis: BasisAt { out, at },
                is,
            })
        }
        "isDirection" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "direction", path)?,
                BindingType::Direction,
                &format!("{path}.direction"),
            )?;
            let is = parse_direction_str(req_str(m, "is", path)?, &format!("{path}.is"))?;
            Ok(Condition::IsDirection {
                direction: DirectionAt { out, at },
                is,
            })
        }
        "isCount" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "count", path)?,
                BindingType::Count,
                &format!("{path}.count"),
            )?;
            let is = parse_mag_node(req_member(m, "is", path)?, &format!("{path}.is"))?;
            Ok(Condition::IsCount {
                count: CountAt { out, at },
                is,
            })
        }
        "isCode" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "key", path)?,
                BindingType::Key,
                &format!("{path}.key"),
            )?;
            let is = req_str(m, "is", path)?;
            Ok(Condition::IsCode {
                key: KeyAt { out, at },
                is: Text::from_bytes(is.as_bytes()),
            })
        }
        "both" => Ok(Condition::Both {
            left: Box::new(parse_condition(
                req_member(m, "left", path)?,
                env,
                &format!("{path}.left"),
            )?),
            right: Box::new(parse_condition(
                req_member(m, "right", path)?,
                env,
                &format!("{path}.right"),
            )?),
        }),
        "either" => Ok(Condition::Either {
            left: Box::new(parse_condition(
                req_member(m, "left", path)?,
                env,
                &format!("{path}.left"),
            )?),
            right: Box::new(parse_condition(
                req_member(m, "right", path)?,
                env,
                &format!("{path}.right"),
            )?),
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown Condition kind {other:?}"),
        )),
    }
}

fn parse_side_str(s: &str, path: &str) -> Result<Side, DescriptionError> {
    match s {
        "buy" => Ok(Side::Buy),
        "sell" => Ok(Side::Sell),
        other => Err(DescriptionError::new(path, format!("unknown Side {other:?}"))),
    }
}

fn parse_basis_str(s: &str, path: &str) -> Result<FixBasis, DescriptionError> {
    match s {
        "nominal" => Ok(FixBasis::Nominal),
        "fallback" => Ok(FixBasis::Fallback),
        "review" => Ok(FixBasis::Review),
        other => Err(DescriptionError::new(
            path,
            format!("unknown FixBasis {other:?}"),
        )),
    }
}

fn parse_direction_str(s: &str, path: &str) -> Result<Direction, DescriptionError> {
    match s {
        "universal" => Ok(Direction::Universal),
        "ahead" => Ok(Direction::Ahead),
        "behind" => Ok(Direction::Behind),
        other => Err(DescriptionError::new(
            path,
            format!("unknown Direction {other:?}"),
        )),
    }
}

fn parse_key(node: &Node, env: &[&GroupLabels], path: &str) -> Result<Key, DescriptionError> {
    let m = expect_object(node, path)?;
    let registry = Text::from_bytes(req_str(m, "registry", path)?.as_bytes());
    let (fo, fa) = resolve_typed_in_scope(
        env,
        req_str(m, "first", path)?,
        BindingType::Key,
        &format!("{path}.first"),
    )?;
    let more_arr = match opt_member(m, "more", path)? {
        Some(n) => expect_array(n, &format!("{path}.more"))?,
        None => &[],
    };
    let mut more = Vec::with_capacity(more_arr.len());
    for (i, mn) in more_arr.iter().enumerate() {
        let lbl = expect_str(mn, &format!("{path}.more[{i}]"))?;
        let (mo, ma) =
            resolve_typed_in_scope(env, lbl, BindingType::Key, &format!("{path}.more[{i}]"))?;
        more.push(KeyAt { out: mo, at: ma });
    }
    let at = match opt_member(m, "at", path)? {
        Some(Node::Null) | None => Opt::None,
        Some(an) => Opt::Some {
            value: resolve_instant_label(
                env,
                expect_str(an, &format!("{path}.at"))?,
                &format!("{path}.at"),
            )?,
        },
    };
    let seq = match opt_member(m, "seq", path)? {
        Some(Node::Null) | None => Opt::None,
        Some(sn) => {
            let (so, sa) = resolve_typed_in_scope(
                env,
                expect_str(sn, &format!("{path}.seq"))?,
                BindingType::Count,
                &format!("{path}.seq"),
            )?;
            Opt::Some {
                value: CountAt { out: so, at: sa },
            }
        }
    };
    Ok(Key {
        registry,
        first: KeyAt { out: fo, at: fa },
        more,
        at,
        seq,
    })
}

fn parse_name_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<NameSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "at" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "key", path)?,
                BindingType::Key,
                &format!("{path}.key"),
            )?;
            Ok(NameSlot::At {
                key: KeyAt { out, at },
            })
        }
        "stated" => Ok(NameSlot::Stated {
            code: parse_code(req_member(m, "code", path)?, &format!("{path}.code"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown NameSlot kind {other:?}"),
        )),
    }
}

fn parse_code_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<CodeSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "at" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "key", path)?,
                BindingType::Key,
                &format!("{path}.key"),
            )?;
            Ok(CodeSlot::At {
                key: KeyAt { out, at },
            })
        }
        "stated" => Ok(CodeSlot::Stated {
            code: parse_code(req_member(m, "code", path)?, &format!("{path}.code"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown CodeSlot kind {other:?}"),
        )),
    }
}

fn parse_side_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<SideSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "at" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "side", path)?,
                BindingType::Side,
                &format!("{path}.side"),
            )?;
            Ok(SideSlot::At {
                side: SideAt { out, at },
            })
        }
        "stated" => Ok(SideSlot::Stated {
            side: parse_side_str(req_str(m, "side", path)?, &format!("{path}.side"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown SideSlot kind {other:?}"),
        )),
    }
}

fn parse_count_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<CountSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "at" => {
            let (out, at) = resolve_typed_in_scope(
                env,
                req_str(m, "count", path)?,
                BindingType::Count,
                &format!("{path}.count"),
            )?;
            Ok(CountSlot::At {
                count: CountAt { out, at },
            })
        }
        "stated" => Ok(CountSlot::Stated {
            count: parse_mag_node(req_member(m, "count", path)?, &format!("{path}.count"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown CountSlot kind {other:?}"),
        )),
    }
}

fn parse_rounding_str(s: &str, path: &str) -> Result<Rounding, DescriptionError> {
    match s {
        "down" => Ok(Rounding::Down),
        "up" => Ok(Rounding::Up),
        "halfUp" => Ok(Rounding::HalfUp),
        "halfEven" => Ok(Rounding::HalfEven),
        other => Err(DescriptionError::new(
            path,
            format!("unknown Rounding {other:?}"),
        )),
    }
}

fn parse_scalar_expr(
    node: &Node,
    env: &[&GroupLabels],
    inputs: &mut Vec<NumberAt>,
    path: &str,
) -> Result<ScalarExpr<usize>, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "const" => {
            let vnode = req_member(m, "value", path)?;
            let raw = match vnode {
                Node::Text { bytes } | Node::Number { bytes } => std::str::from_utf8(bytes.bytes())
                    .map_err(|_| DescriptionError::new(path, "invalid UTF-8 scalar const"))?,
                Node::Object { .. } | Node::Array { .. } | Node::Flag { .. } | Node::Null => {
                    return Err(DescriptionError::new(
                        format!("{path}.value"),
                        "expected decimal string or number",
                    ));
                }
            };
            Ok(ScalarExpr::Const {
                value: parse_token_number(raw, &format!("{path}.value"))?,
            })
        }
        "input" => {
            let label = req_str(m, "binding", path)?;
            let (out, at) = resolve_typed_in_scope(
                env,
                label,
                BindingType::Number,
                &format!("{path}.binding"),
            )?;
            let idx = inputs.len();
            inputs.push(NumberAt { out, at });
            Ok(ScalarExpr::Input { name: idx })
        }
        "add" => Ok(ScalarExpr::Add {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                env,
                inputs,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                env,
                inputs,
                &format!("{path}.b"),
            )?),
        }),
        "mul" => Ok(ScalarExpr::Mul {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                env,
                inputs,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                env,
                inputs,
                &format!("{path}.b"),
            )?),
        }),
        "neg" => Ok(ScalarExpr::Neg {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                env,
                inputs,
                &format!("{path}.a"),
            )?),
        }),
        "divOr" => Ok(ScalarExpr::DivOr {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                env,
                inputs,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                env,
                inputs,
                &format!("{path}.b"),
            )?),
            otherwise: Box::new(parse_scalar_expr(
                req_member(m, "otherwise", path)?,
                env,
                inputs,
                &format!("{path}.otherwise"),
            )?),
        }),
        "least" => Ok(ScalarExpr::Least {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                env,
                inputs,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                env,
                inputs,
                &format!("{path}.b"),
            )?),
        }),
        "greatest" => Ok(ScalarExpr::Greatest {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                env,
                inputs,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                env,
                inputs,
                &format!("{path}.b"),
            )?),
        }),
        "ifLe" => Ok(ScalarExpr::IfLe {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                env,
                inputs,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                env,
                inputs,
                &format!("{path}.b"),
            )?),
            when_le: Box::new(parse_scalar_expr(
                req_member(m, "whenLe", path)?,
                env,
                inputs,
                &format!("{path}.whenLe"),
            )?),
            otherwise: Box::new(parse_scalar_expr(
                req_member(m, "otherwise", path)?,
                env,
                inputs,
                &format!("{path}.otherwise"),
            )?),
        }),
        "round" => Ok(ScalarExpr::Round {
            mode: parse_rounding_str(req_str(m, "mode", path)?, &format!("{path}.mode"))?,
            quantum: parse_pos_q(req_member(m, "quantum", path)?, &format!("{path}.quantum"))?,
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                env,
                inputs,
                &format!("{path}.a"),
            )?),
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown ScalarExpr kind {other:?}"),
        )),
    }
}

fn parse_number_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<NumberSlot, DescriptionError> {
    let mut inputs = Vec::new();
    let expr = parse_scalar_expr(node, env, &mut inputs, path)?;
    Ok(NumberSlot { inputs, expr })
}

fn parse_levels(
    node: &Node,
    env: &[&GroupLabels],
    cur: &GroupLabels,
    path: &str,
) -> Result<Levels, DescriptionError> {
    let m = expect_object(node, path)?;
    let list = req_usize(m, "list", path)?;
    let Some(el_labels) = cur.lists.get(list) else {
        return Err(DescriptionError::new(
            format!("{path}.list"),
            format!("list index {list} out of range"),
        ));
    };
    let mut inner_env: Vec<&GroupLabels> = Vec::with_capacity(env.len() + 1);
    inner_env.extend_from_slice(env);
    inner_env.push(el_labels);
    let when = parse_condition(
        req_member(m, "when", path)?,
        &inner_env,
        &format!("{path}.when"),
    )?;
    let each_m = expect_object(req_member(m, "each", path)?, &format!("{path}.each"))?;
    let price = parse_number_slot(
        req_member(each_m, "price", &format!("{path}.each"))?,
        &inner_env,
        &format!("{path}.each.price"),
    )?;
    let qty = parse_number_slot(
        req_member(each_m, "qty", &format!("{path}.each"))?,
        &inner_env,
        &format!("{path}.each.qty"),
    )?;
    Ok(Levels {
        list,
        when,
        each: LevelSlots { price, qty },
    })
}

fn parse_legs(
    node: &Node,
    env: &[&GroupLabels],
    cur: &GroupLabels,
    path: &str,
) -> Result<Legs, DescriptionError> {
    let m = expect_object(node, path)?;
    let list = req_usize(m, "list", path)?;
    let Some(el_labels) = cur.lists.get(list) else {
        return Err(DescriptionError::new(
            format!("{path}.list"),
            format!("list index {list} out of range"),
        ));
    };
    let mut inner_env: Vec<&GroupLabels> = Vec::with_capacity(env.len() + 1);
    inner_env.extend_from_slice(env);
    inner_env.push(el_labels);
    let each_m = expect_object(req_member(m, "each", path)?, &format!("{path}.each"))?;
    let instrument = parse_name_slot(
        req_member(each_m, "instrument", &format!("{path}.each"))?,
        &inner_env,
        &format!("{path}.each.instrument"),
    )?;
    let signed_qty = parse_number_slot(
        req_member(each_m, "signedQty", &format!("{path}.each"))?,
        &inner_env,
        &format!("{path}.each.signedQty"),
    )?;
    let price = match opt_member(each_m, "price", &format!("{path}.each"))? {
        Some(Node::Null) | None => Opt::None,
        Some(pn) => Opt::Some {
            value: parse_number_slot(pn, &inner_env, &format!("{path}.each.price"))?,
        },
    };
    Ok(Legs {
        list,
        each: LegSlots {
            instrument,
            signed_qty,
            price,
        },
    })
}

// --- Remaining slot parsers + single table-driven template parser (mirrors exact/src/table.rs) ---

fn parse_flag_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<FlagSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "at" => {
            let label = req_str(m, "flag", path)?;
            let (out, at) = resolve_typed_in_scope(env, label, BindingType::Flag, path)?;
            Ok(FlagSlot::At {
                flag: FlagAt { out, at },
            })
        }
        "stated" => Ok(FlagSlot::Stated {
            flag: req_bool(m, "flag", path)?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown FlagSlot kind {other:?}"),
        )),
    }
}

fn parse_basis_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<BasisSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "at" => {
            let label = req_str(m, "basis", path)?;
            let (out, at) = resolve_typed_in_scope(env, label, BindingType::Basis, path)?;
            Ok(BasisSlot::At {
                basis: BasisAt { out, at },
            })
        }
        "stated" => Ok(BasisSlot::Stated {
            basis: parse_basis_str(req_str(m, "basis", path)?, &format!("{path}.basis"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown BasisSlot kind {other:?}"),
        )),
    }
}

fn parse_text_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<TextSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "at" => {
            let label = req_str(m, "at", path)?;
            let (out, at) = resolve_typed_in_scope(env, label, BindingType::Text, path)?;
            Ok(TextSlot::At {
                at: TextAt { out, at },
            })
        }
        "stated" => Ok(TextSlot::Stated {
            stated: Text::from_bytes(req_str(m, "stated", path)?.as_bytes()),
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown TextSlot kind {other:?}"),
        )),
    }
}

fn parse_unit_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<UnitSlot, DescriptionError> {
    let scope_maps: Vec<BTreeMap<String, GroupBindingSlot>> =
        env.iter().map(|g| g.bindings.clone()).collect();
    let m = expect_object(node, path)?;
    let numerator = parse_stated_dimension(
        req_member(m, "numerator", path)?,
        &scope_maps,
        &format!("{path}.numerator"),
    )?;
    let denominator = match opt_member(m, "denominator", path)? {
        Some(Node::Null) | None => Opt::None,
        Some(dn) => Opt::Some {
            value: parse_stated_dimension(dn, &scope_maps, &format!("{path}.denominator"))?,
        },
    };
    Ok(UnitSlot {
        numerator,
        denominator,
    })
}

fn parse_provision_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<ProvisionSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    Ok(ProvisionSlot {
        source: parse_name_slot(
            req_member(m, "source", path)?,
            env,
            &format!("{path}.source"),
        )?,
        locator: parse_text_slot(
            req_member(m, "locator", path)?,
            env,
            &format!("{path}.locator"),
        )?,
    })
}

fn parse_target_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<TargetSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "balance" => Ok(TargetSlot::Balance),
        "encumbrance" => Ok(TargetSlot::Encumbrance {
            purpose: parse_provision_slot(
                req_member(m, "purpose", path)?,
                env,
                &format!("{path}.purpose"),
            )?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown TargetSlot kind {other:?}"),
        )),
    }
}

fn parse_version_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<VersionSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    let source = parse_name_slot(
        req_member(m, "source", path)?,
        env,
        &format!("{path}.source"),
    )?;
    let dlabel = req_str(m, "digest", path)?;
    let (out, at) =
        resolve_typed_in_scope(env, dlabel, BindingType::Digest, &format!("{path}.digest"))?;
    Ok(VersionSlot {
        source,
        digest: DigestAt { out, at },
    })
}

fn parse_named_slots(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<Vec<NamedSlot>, DescriptionError> {
    let arr = expect_array(node, path)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let ip = format!("{path}[{i}]");
        let im = expect_object(item, &ip)?;
        out.push(NamedSlot {
            quantity: parse_name_slot(
                req_member(im, "quantity", &ip)?,
                env,
                &format!("{ip}.quantity"),
            )?,
            value: parse_number_slot(req_member(im, "value", &ip)?, env, &format!("{ip}.value"))?,
        });
    }
    Ok(out)
}

fn parse_value_slot(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<ValueSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "number" => Ok(ValueSlot::Number {
            value: parse_number_slot(req_member(m, "value", path)?, env, &format!("{path}.value"))?,
        }),
        "instant" => {
            let lbl = req_str(m, "at", path)?;
            Ok(ValueSlot::Instant {
                at: resolve_instant_label(env, lbl, &format!("{path}.at"))?,
            })
        }
        "asset" => Ok(ValueSlot::Asset {
            asset: parse_name_slot(req_member(m, "asset", path)?, env, &format!("{path}.asset"))?,
        }),
        "quantity" => Ok(ValueSlot::Quantity {
            quantity: parse_name_slot(
                req_member(m, "quantity", path)?,
                env,
                &format!("{path}.quantity"),
            )?,
        }),
        "flag" => Ok(ValueSlot::Flag {
            flag: parse_flag_slot(req_member(m, "flag", path)?, env, &format!("{path}.flag"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown ValueSlot kind {other:?}"),
        )),
    }
}

fn parse_param_slots(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<Vec<ParamSlot>, DescriptionError> {
    let arr = expect_array(node, path)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let ip = format!("{path}[{i}]");
        let im = expect_object(item, &ip)?;
        out.push(ParamSlot {
            quantity: parse_name_slot(
                req_member(im, "quantity", &ip)?,
                env,
                &format!("{ip}.quantity"),
            )?,
            value: parse_value_slot(req_member(im, "value", &ip)?, env, &format!("{ip}.value"))?,
        });
    }
    Ok(out)
}

fn parse_opt_slot<T, F>(
    members: &[Member],
    key: &str,
    path: &str,
    f: F,
) -> Result<Opt<T>, DescriptionError>
where
    F: FnOnce(&Node, &str) -> Result<T, DescriptionError>,
{
    match opt_member(members, key, path)? {
        Some(Node::Null) | None => Ok(Opt::None),
        Some(n) => Ok(Opt::Some {
            value: f(n, &format!("{path}.{key}"))?,
        }),
    }
}

macro_rules! parse_slot_field {
    (name, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_name_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (opt_name, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $jkey, $path, |n, p| parse_name_slot(n, $env, p))?
    };
    (code, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_code_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (opt_code, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $jkey, $path, |n, p| parse_code_slot(n, $env, p))?
    };
    (number, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_number_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (opt_number, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $jkey, $path, |n, p| parse_number_slot(n, $env, p))?
    };
    (side, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_side_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (flag, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_flag_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (opt_flag, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $jkey, $path, |n, p| parse_flag_slot(n, $env, p))?
    };
    (basis, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_basis_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (count, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_count_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (text, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_text_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (opt_text, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $jkey, $path, |n, p| parse_text_slot(n, $env, p))?
    };
    (instant, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        resolve_instant_label(
            $env,
            req_str($m, $jkey, $path)?,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (opt_instant, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $jkey, $path, |n, p| {
            resolve_instant_label($env, expect_str(n, p)?, p)
        })?
    };
    (unit, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_unit_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (provision, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_provision_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (target, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_target_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (version, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_version_slot(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (levels, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_levels(
            req_member($m, $jkey, $path)?,
            $env,
            $cur,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (opt_legs, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $jkey, $path, |n, p| parse_legs(n, $env, $cur, p))?
    };
    (named, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_named_slots(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
    (params, $m:ident, $jkey:literal, $env:ident, $cur:ident, $path:ident) => {
        parse_param_slots(
            req_member($m, $jkey, $path)?,
            $env,
            &format!("{}.{}", $path, $jkey),
        )?
    };
}

macro_rules! parse_table {
    (
        $fn_name:ident => $enum_ty:ident;
        $(
            $jkind:literal => $variant:ident { $( $jkey:literal => $field:ident : $skind:ident ),* $(,)? }
        );* $(;)?
    ) => {
        #[allow(unused_variables)]
        fn $fn_name(
            node: &Node,
            env: &[&GroupLabels],
            cur: &GroupLabels,
            path: &str,
        ) -> Result<$enum_ty, DescriptionError> {
            let m = expect_object(node, path)?;
            match req_str(m, "kind", path)? {
                $(
                    $jkind => Ok($enum_ty::$variant {
                        $( $field: parse_slot_field!($skind, m, $jkey, env, cur, path) ),*
                    }),
                )*
                other => Err(DescriptionError::new(
                    format!("{path}.kind"),
                    format!("unknown {} kind {other:?}", stringify!($enum_ty)),
                )),
            }
        }
    };
}

parse_table! {
    parse_venue_template => VenueTemplate;
    "bookSnapshot" => BookSnapshot { "protocol" => protocol: name, "bids" => bids: levels, "asks" => asks: levels };
    "levelNow" => LevelNow { "protocol" => protocol: name, "side" => side: side, "price" => price: number, "qty" => qty: number };
    "levelChange" => LevelChange { "protocol" => protocol: name, "side" => side: side, "price" => price: number, "by" => by: number };
    "rowInserted" => RowInserted { "protocol" => protocol: name, "side" => side: side, "position" => position: count, "price" => price: number, "qty" => qty: number };
    "rowUpdated" => RowUpdated { "protocol" => protocol: name, "side" => side: side, "position" => position: count, "price" => price: number, "qty" => qty: number };
    "rowDeleted" => RowDeleted { "protocol" => protocol: name, "side" => side: side, "position" => position: count };
    "trade" => Trade { "protocol" => protocol: name, "tradeId" => trade_id: code, "aggressorSide" => aggressor_side: side, "price" => price: number, "qty" => qty: number, "legs" => legs: opt_legs };
    "fill" => Fill { "interest" => interest: name, "account" => account: name, "liquidityRole" => liquidity_role: opt_name, "tradeId" => trade_id: code, "price" => price: number, "qty" => qty: number, "deliveredLegs" => delivered_legs: opt_legs, "spawnedInterest" => spawned_interest: opt_name };
    "interestStep" => InterestStep { "interest" => interest: name, "protocol" => protocol: name, "step" => step: name, "account" => account: opt_name, "fields" => fields: named, "deadline" => deadline: opt_instant, "causingAct" => causing_act: opt_code, "spawnedInterest" => spawned_interest: opt_name };
    "refusal" => Refusal { "causingAct" => causing_act: code, "code" => code: text, "reason" => reason: text };
    "listingTerms" => ListingTerms { "params" => params: params, "tradingState" => trading_state: opt_name };
    "attestation" => Attestation { "projection" => projection: name, "value" => value: number };
}

parse_table! {
    parse_report_template => ReportTemplate;
    "number" => Number { "value" => value: number, "inUnit" => in_unit: unit, "revises" => revises: opt_code };
    "code" => Code { "code" => code: code, "revises" => revises: opt_code };
    "instant" => Instant { "at" => at: instant, "revises" => revises: opt_code };
}

parse_table! {
    parse_exercise_template => ExerciseTemplate;
    "fix" => Fix { "value" => value: number, "inUnit" => in_unit: unit, "basis" => basis: basis, "preliminary" => preliminary: opt_flag, "revises" => revises: opt_code, "resultLabel" => result_label: opt_text };
    "halt" => Halt { "halted" => halted: flag };
    "bust" => Bust { "tradeId" => trade_id: code, "reason" => reason: text };
    "amend" => Amend { "updatedParams" => updated_params: params };
    "terminate" => Terminate { "effectiveAt" => effective_at: instant };
}

parse_table! {
    parse_keeper_template => KeeperTemplate;
    "posting" => Posting { "term" => term: provision, "cause" => cause: code, "asset" => asset: name, "target" => target: target, "posted" => posted: number, "resultingBalance" => resulting_balance: opt_number };
    "attestation" => Attestation { "projection" => projection: name, "asset" => asset: name, "valuationBasis" => valuation_basis: name, "value" => value: number, "inUnit" => in_unit: unit, "prospectiveAct" => prospective_act: opt_code };
}

parse_table! {
    parse_issuer_template => IssuerTemplate;
    "versionIssued" => VersionIssued { "version" => version: version, "effectiveAt" => effective_at: instant };
    "withdrawn" => Withdrawn { "version" => version: version, "effectiveAt" => effective_at: instant };
}

parse_table! {
    parse_parties_template => PartiesTemplate;
    "roleAssigned" => RoleAssigned { "role" => role: name, "party" => party: name, "effectiveAt" => effective_at: instant };
    "ended" => Ended { "effectiveAt" => effective_at: instant };
}

fn parse_template(
    node: &Node,
    env: &[&GroupLabels],
    cur: &GroupLabels,
    path: &str,
) -> Result<Template, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "publisher" => Ok(Template::Publisher {
            party: parse_name_slot(req_member(m, "party", path)?, env, &format!("{path}.party"))?,
            quantity: parse_name_slot(
                req_member(m, "quantity", path)?,
                env,
                &format!("{path}.quantity"),
            )?,
            entry: parse_report_template(
                req_member(m, "entry", path)?,
                env,
                cur,
                &format!("{path}.entry"),
            )?,
        }),
        "power" => Ok(Template::Power {
            agreement: parse_name_slot(
                req_member(m, "agreement", path)?,
                env,
                &format!("{path}.agreement"),
            )?,
            provision: parse_provision_slot(
                req_member(m, "provision", path)?,
                env,
                &format!("{path}.provision"),
            )?,
            entry: parse_exercise_template(
                req_member(m, "entry", path)?,
                env,
                cur,
                &format!("{path}.entry"),
            )?,
        }),
        "venue" => Ok(Template::Venue {
            listing: parse_name_slot(
                req_member(m, "listing", path)?,
                env,
                &format!("{path}.listing"),
            )?,
            entry: parse_venue_template(
                req_member(m, "entry", path)?,
                env,
                cur,
                &format!("{path}.entry"),
            )?,
        }),
        "keeper" => Ok(Template::Keeper {
            account: parse_name_slot(
                req_member(m, "account", path)?,
                env,
                &format!("{path}.account"),
            )?,
            entry: parse_keeper_template(
                req_member(m, "entry", path)?,
                env,
                cur,
                &format!("{path}.entry"),
            )?,
        }),
        "issuer" => Ok(Template::Issuer {
            source: parse_name_slot(
                req_member(m, "source", path)?,
                env,
                &format!("{path}.source"),
            )?,
            entry: parse_issuer_template(
                req_member(m, "entry", path)?,
                env,
                cur,
                &format!("{path}.entry"),
            )?,
        }),
        "parties" => Ok(Template::Parties {
            agreement: parse_name_slot(
                req_member(m, "agreement", path)?,
                env,
                &format!("{path}.agreement"),
            )?,
            entry: parse_parties_template(
                req_member(m, "entry", path)?,
                env,
                cur,
                &format!("{path}.entry"),
            )?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown Template kind {other:?}"),
        )),
    }
}
