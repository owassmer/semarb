//! Canonical JSON reader from a compiled catalog (`schemaVersion: 6`, such as
//! `rows/compiled/pure.json`) directly into
//! Lean-accepted [`exact::description`] types and validated [`exact::evidence::Descriptions`].
//!
//! Uses [`crate::tree::parse_json_node`] (one exact tree parser, zero floats, duplicate-key
//! refusal, zero regex). Every binding in JSON carries a semantic `label` that this reader
//! resolves to its exact typed place (`KeyAt`, `NumberAt`, `CountAt`, `DirectionAt`, etc.)
//! following the canonical traversal order at the head of [`exact::description`], then hands
//! `(channels, descriptions)` directly to [`exact::evidence::in_force`] — the single canonical
//! verifier of row compilation, flow distinctness, and telling-to-shape coherence.
//!
//! A sent row's `request` (what its frames ask of their origin: one step of one protocol, its
//! slots read from the root group) and the catalog's `terms` (each origin's protocols and pay
//! terms) are read here too; the terms are made the terms in force by [`exact::terms::in_force`],
//! and a catalog that states none has none.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use exact::amount::{Rounding, ScalarExpr};
use exact::decimal::{read as read_decimal, Exponents};
use exact::description::{
    Additional, BasisAt, BasisSlot, Binding, Changes, Choice, Citation, Code, CodeSlot, Condition,
    Coordinate, CountAt, CountSlot, Description, DigestAt, Direction, DirectionAt,
    ExerciseTemplate, ExtentSlot, FlagAt, FlagSlot, Form, Group, HttpStatus, Instant, InstantAt,
    InstantForm, IssuerTemplate, KeeperTemplate, Key, KeyAt, KeyForm, KeyPart, LegSlots, Legs,
    LevelSlots, Levels, Made, Measure, NamePart, NameSlot, NamedSlot, NumberAt, NumberSlot,
    OffsetFrom, Output, ParamSlot, Part, PartiesTemplate, Place, Presence, ProvisionSlot,
    ReportTemplate, Request, SequenceSlot, Shape, SideAt, SideSlot, StatedDimension, TargetSlot,
    Telling, Template, TextAt, TextSlot, Token, Told, ToldByKey, ToldByStatus, UnitSlot, Unsaid,
    ValueSlot, VenueTemplate, VersionSlot, Written,
};
use exact::evidence::{
    establishes, in_force, Arrived, Channel, Descriptions, Establishes, Flow, ListEnds, PagedBy,
    PagedRow, Pages,
};
use exact::history::{BookExtent, FixBasis, Side};
use exact::instant::{Offset, Precision};
use exact::num::{Mag, PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::schema::{ByteSpan, Digest};
use exact::terms::{
    BalancePrecisionWritten, DrawWritten, Fault, FillPayWritten, FoldWritten, LeastFill,
    LeastFillWritten, OrderWritten, PayWritten, PayoutWritten, PrecedenceWritten, ProtocolWritten,
    Rule, ScheduleWritten, StateWritten, StepEffect, StepWritten, TermIs, TermValuesWritten, Terms,
};
use exact::text::Text;
use exact::tree::{held_under, Held, Member, Node, Segment};
use exact::view::{LogKind, Writers, Writes};

use crate::tree::parse_json_node;

/// Failure reading, resolving, or compiling a description of a v6 catalog.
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

/// Metadata for one channel of a loaded catalog.
#[derive(Debug, Clone)]
pub struct ChannelMeta {
    pub flow_kind: String,
    pub origin: Option<String>,
    pub channel: String,
    pub party_registry: String,
    pub party_code: String,
    /// The grammar the channel's units are written in, as the description states it: the
    /// name of the codec's reader that makes their tree ([`crate::project_grammar_node`]), with
    /// the places that reader slices a date-time at, as the catalog states them.
    pub grammar: crate::Grammar,
    pub http_exchange: bool,
    /// Where the channel is served, as its publisher's documents state it: every place of one
    /// exchange instance that serves it. None where no document places it, and then no stream
    /// opens on it.
    pub servers: Vec<Server>,
}

/// A place a channel is served: the transport its units travel by, in [`crate::transport`]'s
/// own names; the URL's scheme, host, port and base path as the publisher writes them; the query
/// the connection's target carries, where it carries one; and the passages each fact rests on:
/// the server on the document that states it, and a port the URL does not write on the passage
/// that fixes its scheme's default.
#[derive(Clone)]
pub struct Server {
    pub transport: String,
    pub scheme: String,
    pub host: String,
    pub port: u16,
    pub port_by: Vec<Citation>,
    pub base_path: String,
    pub query: Option<String>,
    pub by: Vec<Citation>,
}

impl std::fmt::Debug for Server {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}://{}:{}{} ({}; {} passages, port by {})",
            self.scheme,
            self.host,
            self.port,
            self.base_path,
            self.transport,
            self.by.len(),
            self.port_by.len()
        )
    }
}

/// Metadata for one row of a loaded catalog.
#[derive(Debug, Clone)]
pub struct RowMeta {
    pub row_id: String,
    pub origin: String,
    pub channels: Vec<String>,
    pub fixtures: Vec<String>,
    pub labels: GroupLabels,
    /// How the elements of each list of table values in the message are asked, where the row is
    /// one the desk sends: none for a row the desk receives.
    pub asked: Vec<AskedPlace>,
    /// Where the values of the message's places come from, where the row is one the desk sends
    /// and the catalog states it: none for a row the desk receives.
    pub takes: Vec<Takes>,
}

/// A place of a message the desk sends whose value comes from somewhere the catalog states.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Takes {
    /// The place, as the path of keys the row's shape resolves.
    pub path: Vec<String>,
    /// Where its value comes from.
    pub from: TakesFrom,
}

/// Where the value at a place of a sent message comes from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TakesFrom {
    /// A cursor: left out of the first request of a list, and each later request's taken from
    /// the previous reply, of row `row` at the path of keys `path`; the list ends as `ends`
    /// says.
    Cursor {
        row: String,
        path: Vec<String>,
        ends: Ends,
    },
    /// An offset, the count of the list's items a request skips: the first request asks the one
    /// value its table states, none skipped, and each later one the offset before and the items
    /// the previous reply, of row `row`, held in its list at the path of keys `list`; the list
    /// ends at a reply whose list holds none.
    Offset { row: String, list: Vec<String> },
}

/// How a list paged by a cursor states its end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ends {
    /// The returned cursor is empty.
    Empty,
    /// The reply returns no cursor.
    Absent,
    /// The returned cursor is empty, or the reply returns none.
    EmptyOrAbsent,
    /// A flag of the reply, at the path of keys `path`, holds `is`.
    Flag { path: Vec<String>, is: bool },
}

/// How the elements of a list in a message the desk sends are asked at the venue.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Asked {
    /// Each element is a request or a subscription of its own at the venue, so asking each one
    /// alone opens no more of them than asking all at once.
    Apart,
    /// The whole list is one request at the venue.
    Together,
}

/// A list of table values in a sent row, by its dotted place, and how its elements are asked.
#[derive(Debug, Clone)]
pub struct AskedPlace {
    pub place: String,
    pub elements: Asked,
}

/// Full validated catalog of channel tellings and rows backed by [`exact::evidence::Descriptions`].
pub struct LoadedCatalog {
    pub channels: Vec<ChannelMeta>,
    pub rows: Vec<RowMeta>,
    row_index_by_id: BTreeMap<String, usize>,
    descriptions: Descriptions,
    /// Who writes each log, as the catalog states it: no writer where it states none.
    writers: Writers,
    /// The terms in force the catalog states: none where it states none.
    terms: Terms,
}

impl LoadedCatalog {
    /// Parse a compiled catalog's (`schemaVersion: 6`) bytes, resolve every semantic binding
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
            let request = match opt_member(rm, "request", &rp)? {
                Some(Node::Null) | None => Opt::None,
                Some(qn) => Opt::Some {
                    value: parse_request(qn, &labels, &format!("{rp}.request"))?,
                },
            };
            let asked = match opt_member(rm, "asked", &rp)? {
                Some(Node::Null) | None => Vec::new(),
                Some(an) => parse_asked(an, &format!("{rp}.asked"))?,
            };
            let takes = match opt_member(rm, "takes", &rp)? {
                Some(Node::Null) | None => Vec::new(),
                Some(tn) => parse_takes(tn, &format!("{rp}.takes"))?,
            };
            if row_index_by_id.insert(row_id.clone(), idx).is_some() {
                return Err(DescriptionError::new(
                    &rp,
                    format!("duplicate rowId `{row_id}`"),
                ));
            }
            descriptions.push(Description {
                message,
                outputs,
                request,
            });
            rows.push(RowMeta {
                row_id,
                origin,
                channels: ch_list,
                fixtures: fx_list,
                labels,
                asked,
                takes,
            });
        }

        let mut date_times = parse_grammars(req_array(root_m, "grammars", "$")?)?;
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
            let name = req_str(cm, "grammar", &cp)?;
            let grammar = match date_times.get(name) {
                Some(places) => crate::Grammar::new(name, places.clone()),
                None => crate::Grammar::named(name),
            };
            let http_exchange = req_bool(cm, "httpExchange", &cp)?;
            let servers = parse_servers(req_array(cm, "servers", &cp)?, &format!("{cp}.servers"))?;
            let telling_node = req_member(cm, "telling", &cp)?;
            let telling = parse_telling(telling_node, &row_index_by_id, &format!("{cp}.telling"))?;
            collect_telling_rows(&telling, &mut reachable_rows);
            exact_channels.push(Channel {
                flow,
                party,
                telling,
                answers: http_exchange,
            });
            channel_metas.push(ChannelMeta {
                flow_kind,
                origin,
                channel: channel_str,
                party_registry,
                party_code,
                grammar,
                http_exchange,
                servers,
            });
        }

        // Every grammar the catalog states date-time places for is a channel's.
        for meta in &channel_metas {
            date_times.remove(meta.grammar.name());
        }
        if let Some(stray) = date_times.keys().next() {
            return Err(DescriptionError::new(
                "$.grammars",
                format!("date-time places stated for {stray}, the grammar of no channel"),
            ));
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
        // Each reply row of a list a request pages by a cursor, with where its exchange holds the
        // cursor its request asked (under the exchange's `request`, at the request's own place)
        // and the cursor it returns.
        let mut paged: Vec<PagedRow> = Vec::new();
        for row in &rows {
            for takes in &row.takes {
                let reply = match &takes.from {
                    TakesFrom::Cursor { row, .. } | TakesFrom::Offset { row, .. } => row,
                };
                let Some(at) = row_index_by_id.get(reply) else {
                    return Err(DescriptionError::new(
                        format!("$.rows[{}].takes", row.row_id),
                        format!("its cursor is taken from {reply}, which is no row"),
                    ));
                };
                let Some(asked_by) = row_index_by_id.get(&row.row_id) else {
                    return Err(DescriptionError::new(
                        format!("$.rows[{}].takes", row.row_id),
                        "the request row that takes a cursor is no row",
                    ));
                };
                let texts = |keys: &[String]| -> Vec<Text> {
                    keys.iter()
                        .map(|key| Text::from_bytes(key.as_bytes()))
                        .collect()
                };
                let mut asked = vec![Text::from_bytes(b"request")];
                asked.extend(texts(&takes.path));
                let by = match &takes.from {
                    TakesFrom::Cursor { path, ends, .. } => PagedBy::Cursor {
                        returned: texts(path),
                        ends: match ends {
                            Ends::Empty => ListEnds::Empty,
                            Ends::Absent => ListEnds::Absent,
                            Ends::EmptyOrAbsent => ListEnds::EmptyOrAbsent,
                            Ends::Flag { path, is } => ListEnds::Flag {
                                path: texts(path),
                                is: *is,
                            },
                        },
                    },
                    TakesFrom::Offset { list, .. } => PagedBy::Offset { list: texts(list) },
                };
                paged.push(PagedRow {
                    row: *at,
                    asked_by: *asked_by,
                    pages: Pages { asked, by },
                });
            }
        }
        let Some(in_force_desc) = in_force_desc.with_pages(paged) else {
            return Err(DescriptionError::new(
                "$",
                "a reply row's list is paged by two requests' cursors",
            ));
        };

        let terms = match opt_member(root_m, "terms", "$")? {
            Some(Node::Null) | None => Terms::none(),
            Some(tn) => parse_terms(tn, "$.terms")?,
        };

        let writers = match opt_member(root_m, "writers", "$")? {
            Some(Node::Null) | None => no_writers()?,
            Some(wn) => parse_writers(wn, "$.writers")?,
        };

        Ok(Self {
            channels: channel_metas,
            rows,
            row_index_by_id,
            descriptions: in_force_desc,
            writers,
            terms,
        })
    }

    /// How the elements of the list at `place` (its dotted path) in row `row_id`'s message are
    /// asked, where the catalog states it: apart, each a request or subscription of its own at the
    /// venue, or together, the whole list one request.
    pub fn asked(&self, row_id: &str, place: &str) -> Option<Asked> {
        let row = self.rows.get(*self.row_index_by_id.get(row_id)?)?;
        row.asked
            .iter()
            .find(|stated| stated.place == place)
            .map(|stated| stated.elements)
    }

    /// Where the values of row `row_id`'s places come from, as the catalog states it: none for a
    /// row it states nothing of, or does not hold.
    pub fn takes(&self, row_id: &str) -> &[Takes] {
        match self
            .row_index_by_id
            .get(row_id)
            .and_then(|at| self.rows.get(*at))
        {
            Some(row) => &row.takes,
            None => &[],
        }
    }

    /// Borrow the validated [`exact::evidence::Descriptions`].
    pub fn descriptions(&self) -> &Descriptions {
        &self.descriptions
    }

    /// The terms in force the catalog states: its protocols and its pay terms.
    pub fn terms(&self) -> &Terms {
        &self.terms
    }

    /// Who writes each log, as the catalog states it.
    pub fn writers(&self) -> &Writers {
        &self.writers
    }

    /// Consume this loader and return what a view is made under: the validated descriptions,
    /// who writes each log, and the terms in force.
    pub fn into_view_parts(self) -> (Descriptions, Writers, Terms) {
        (self.descriptions, self.writers, self.terms)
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

    /// The description of what the desk sends an origin on a channel: its acts.
    pub fn sent_channel(&self, origin: &str, channel: &str) -> Option<&ChannelMeta> {
        self.channels.iter().find(|c| {
            c.flow_kind == "sent" && c.origin.as_deref() == Some(origin) && c.channel == channel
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
            return Err(DescriptionError::new(
                path,
                "binding label must be non-empty",
            ));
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

    /// A carried place, which takes its place among the group's bindings of its type as
    /// `exact::row::compile` counts them, and has no label, since nothing of the row reads it:
    /// the record, the sequence and the departure are counts, the identity a digest, and a
    /// credential's token is no binding.
    fn add_carried(&mut self, coordinate: Coordinate) {
        match coordinate {
            Coordinate::Record | Coordinate::Sequence | Coordinate::Departure { form: _ } => {
                self.counts += 1
            }
            Coordinate::Identity { form: _ } => self.digests += 1,
            Coordinate::Credential => {}
        }
    }
}

fn binding_node_type<'a>(
    node: &'a Node,
    path: &str,
) -> Result<(&'a str, BindingType), DescriptionError> {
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
                    "carries" => {
                        let coordinate = parse_coordinate(
                            req_member(pm, "coordinate", &pp)?,
                            &format!("{pp}.coordinate"),
                        )?;
                        scope.add_carried(coordinate);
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
        Telling::ByStatus { kinds, .. } => {
            for k in kinds {
                if let Opt::Some { value } = &k.row {
                    out.insert(*value);
                }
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

/// The date-time places a catalog states for each grammar's reader (`grammars`): each a path of
/// steps from a unit's root (a key, or `*` for each element of a list) and the date-time grammar
/// of its text, by the grammar's name. A grammar stated twice, an empty path, and a form no
/// slicer reads are refused.
fn parse_grammars(
    entries: &[Node],
) -> Result<BTreeMap<String, Vec<crate::tree::DateTimePlace>>, DescriptionError> {
    use crate::tree::{DateTimeGrammar, PlaceStep};
    let mut out = BTreeMap::new();
    for (index, entry) in entries.iter().enumerate() {
        let ep = format!("$.grammars[{index}]");
        let em = expect_object(entry, &ep)?;
        let name = req_str(em, "grammar", &ep)?;
        let mut places = Vec::new();
        for (at, place) in req_array(em, "dateTimes", &ep)?.iter().enumerate() {
            let pp = format!("{ep}.dateTimes[{at}]");
            let pm = expect_object(place, &pp)?;
            let mut steps = Vec::new();
            for (si, step) in req_array(pm, "path", &pp)?.iter().enumerate() {
                let text = expect_str(step, &format!("{pp}.path[{si}]"))?;
                steps.push(if text == "*" {
                    PlaceStep::EachElement
                } else {
                    PlaceStep::Key(text.as_bytes().to_vec())
                });
            }
            if steps.is_empty() {
                return Err(DescriptionError::new(&pp, "a date-time place with no path"));
            }
            let form = match req_str(pm, "form", &pp)? {
                "rfc3339" => DateTimeGrammar::Rfc3339,
                "isoDate" => DateTimeGrammar::IsoDate,
                "ibkrDateTime" => DateTimeGrammar::IbkrDateTime,
                other => {
                    return Err(DescriptionError::new(
                        format!("{pp}.form"),
                        format!("no slicer reads a date-time of form {other}"),
                    ));
                }
            };
            places.push((steps, form));
        }
        if out.insert(name.to_owned(), places).is_some() {
            return Err(DescriptionError::new(
                &ep,
                format!("the date-time places of {name} are stated twice"),
            ));
        }
    }
    Ok(out)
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
    let span = parse_span(req_member(m, "span", path)?, &format!("{path}.span"))?;
    Ok(Citation {
        source,
        version,
        span,
    })
}

fn parse_span(node: &Node, path: &str) -> Result<ByteSpan, DescriptionError> {
    let m = expect_object(node, path)?;
    let start = parse_mag_node(req_member(m, "start", path)?, &format!("{path}.start"))?;
    let stop = parse_mag_node(req_member(m, "stop", path)?, &format!("{path}.stop"))?;
    ByteSpan::of(start, stop).ok_or_else(|| DescriptionError::new(path, "span start > stop"))
}

/// Citations a fact rests on, of which there must be some: a fact that rests on no passage is no
/// fact.
fn cited(nodes: &[Node], path: &str) -> Result<Vec<Citation>, DescriptionError> {
    if nodes.is_empty() {
        return Err(DescriptionError::new(path, "cites no passage"));
    }
    parse_citations(nodes, path)
}

/// The transports the codec reads, by their own names.
fn is_transport(name: &str) -> bool {
    [
        crate::transport::http1::TRANSPORT,
        crate::transport::ws::TRANSPORT,
        crate::transport::tws::TRANSPORT,
        crate::transport::ftp::TRANSPORT,
        crate::transport::ntp::TRANSPORT,
    ]
    .contains(&name)
}

fn parse_servers(nodes: &[Node], path: &str) -> Result<Vec<Server>, DescriptionError> {
    let mut out = Vec::with_capacity(nodes.len());
    for (i, node) in nodes.iter().enumerate() {
        let sp = format!("{path}[{i}]");
        let m = expect_object(node, &sp)?;
        let transport = req_str(m, "transport", &sp)?.to_owned();
        if !is_transport(&transport) {
            return Err(DescriptionError::new(
                format!("{sp}.transport"),
                format!("{transport:?} is no transport the codec reads"),
            ));
        }
        let pp = format!("{sp}.port");
        let pm = expect_object(req_member(m, "port", &sp)?, &pp)?;
        let number = req_u64(pm, "number", &pp)?;
        let port = u16::try_from(number).map_err(|_| {
            DescriptionError::new(format!("{pp}.number"), format!("{number} is no port"))
        })?;
        let query = match opt_member(m, "query", &sp)? {
            Some(node) => Some(expect_str(node, &format!("{sp}.query"))?.to_owned()),
            None => None,
        };
        out.push(Server {
            transport,
            scheme: req_str(m, "scheme", &sp)?.to_owned(),
            host: req_str(m, "host", &sp)?.to_owned(),
            port,
            port_by: cited(req_array(pm, "by", &pp)?, &format!("{pp}.by"))?,
            base_path: req_str(m, "basePath", &sp)?.to_owned(),
            query,
            by: cited(req_array(m, "by", &sp)?, &format!("{sp}.by"))?,
        });
    }
    Ok(out)
}

/// How the elements of each list of table values in a sent row are asked: each entry a place,
/// `apart` or `together`, and the passages that state it, at least one.
fn parse_asked(node: &Node, path: &str) -> Result<Vec<AskedPlace>, DescriptionError> {
    let arr = expect_array(node, path)?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, an) in arr.iter().enumerate() {
        let ap = format!("{path}[{i}]");
        let am = expect_object(an, &ap)?;
        let place = req_str(am, "place", &ap)?.to_owned();
        let elements = match req_str(am, "elements", &ap)? {
            "apart" => Asked::Apart,
            "together" => Asked::Together,
            other => {
                return Err(DescriptionError::new(
                    format!("{ap}.elements"),
                    format!("a list's elements are asked apart or together, not {other:?}"),
                ));
            }
        };
        let by = req_array(am, "by", &ap)?;
        if by.is_empty() {
            return Err(DescriptionError::new(
                format!("{ap}.by"),
                "how a list's elements are asked cites the passage that states it",
            ));
        }
        parse_citations(by, &format!("{ap}.by"))?;
        out.push(AskedPlace { place, elements });
    }
    Ok(out)
}

/// A path of keys as a catalog writes it, `[{key}, ...]`: a place in a message reached by
/// members' keys alone.
fn parse_key_path(node: &Node, path: &str) -> Result<Vec<String>, DescriptionError> {
    let steps = expect_array(node, path)?;
    if steps.is_empty() {
        return Err(DescriptionError::new(
            path,
            "a place is a path of at least one key",
        ));
    }
    let mut keys = Vec::with_capacity(steps.len());
    for (i, step) in steps.iter().enumerate() {
        let sp = format!("{path}[{i}]");
        let sm = expect_object(step, &sp)?;
        keys.push(req_str(sm, "key", &sp)?.to_owned());
    }
    Ok(keys)
}

/// Where the values of a sent row's places come from: each entry a place, its kind, where its
/// value is taken, how the list it pages ends, and the passages that state it, at least one; no
/// two entries at one place.
fn parse_takes(node: &Node, path: &str) -> Result<Vec<Takes>, DescriptionError> {
    let arr = expect_array(node, path)?;
    let mut out: Vec<Takes> = Vec::with_capacity(arr.len());
    for (i, tn) in arr.iter().enumerate() {
        let tp = format!("{path}[{i}]");
        let tm = expect_object(tn, &tp)?;
        let place = parse_key_path(req_member(tm, "path", &tp)?, &format!("{tp}.path"))?;
        if out.iter().any(|stated| stated.path == place) {
            return Err(DescriptionError::new(
                &tp,
                "two entries state where the value at one place comes from",
            ));
        }
        let kind = req_str(tm, "kind", &tp)?;
        let first = req_str(tm, "first", &tp)?;
        let source = req_member(tm, "from", &tp)?;
        let sm = expect_object(source, &format!("{tp}.from"))?;
        let row = req_str(sm, "row", &format!("{tp}.from"))?.to_owned();
        let em = expect_object(req_member(tm, "ends", &tp)?, &format!("{tp}.ends"))?;
        let end = req_str(em, "kind", &format!("{tp}.ends"))?;
        if kind == "offset" {
            if first != "stated" {
                return Err(DescriptionError::new(
                    format!("{tp}.first"),
                    format!(
                        "an offset's first request asks the value its table states, not {first:?}"
                    ),
                ));
            }
            if end != "emptyPage" {
                return Err(DescriptionError::new(
                    format!("{tp}.ends.kind"),
                    format!(
                        "a list paged by an offset ends at a page that holds none, not {end:?}"
                    ),
                ));
            }
            let list = parse_key_path(
                req_member(sm, "list", &format!("{tp}.from"))?,
                &format!("{tp}.from.list"),
            )?;
            let by = req_array(tm, "by", &tp)?;
            if by.is_empty() {
                return Err(DescriptionError::new(
                    format!("{tp}.by"),
                    "where a value comes from cites the passage that states it",
                ));
            }
            parse_citations(by, &format!("{tp}.by"))?;
            out.push(Takes {
                path: place,
                from: TakesFrom::Offset { row, list },
            });
            continue;
        }
        if first != "leftOut" {
            return Err(DescriptionError::new(
                format!("{tp}.first"),
                format!("a cursor's first request leaves it out, not {first:?}"),
            ));
        }
        let from_path = parse_key_path(
            req_member(sm, "path", &format!("{tp}.from"))?,
            &format!("{tp}.from.path"),
        )?;
        let ends = match end {
            "empty" => Ends::Empty,
            "absent" => Ends::Absent,
            "emptyOrAbsent" => Ends::EmptyOrAbsent,
            "flag" => Ends::Flag {
                path: parse_key_path(
                    req_member(em, "path", &format!("{tp}.ends"))?,
                    &format!("{tp}.ends.path"),
                )?,
                is: match req_member(em, "is", &format!("{tp}.ends"))? {
                    Node::Flag { value } => *value,
                    Node::Object { .. }
                    | Node::Array { .. }
                    | Node::Text { .. }
                    | Node::Number { .. }
                    | Node::Null => {
                        return Err(DescriptionError::new(
                            format!("{tp}.ends.is"),
                            "a flag that ends a list holds true or false",
                        ));
                    }
                },
            },
            other => {
                return Err(DescriptionError::new(
                    format!("{tp}.ends.kind"),
                    format!("a list ends empty, absent, emptyOrAbsent or by a flag, not {other:?}"),
                ));
            }
        };
        let from = match kind {
            "cursor" => TakesFrom::Cursor {
                row,
                path: from_path,
                ends,
            },
            other => {
                return Err(DescriptionError::new(
                    format!("{tp}.kind"),
                    format!("no reader takes a value of kind {other:?}"),
                ));
            }
        };
        let by = req_array(tm, "by", &tp)?;
        if by.is_empty() {
            return Err(DescriptionError::new(
                format!("{tp}.by"),
                "where a value comes from cites the passage that states it",
            ));
        }
        parse_citations(by, &format!("{tp}.by"))?;
        out.push(Takes { path: place, from });
    }
    Ok(out)
}

fn parse_citations(nodes: &[Node], path: &str) -> Result<Vec<Citation>, DescriptionError> {
    let mut out = Vec::with_capacity(nodes.len());
    for (i, node) in nodes.iter().enumerate() {
        out.push(parse_citation(node, &format!("{path}[{i}]"))?);
    }
    Ok(out)
}

/// The writers of a catalog that states none: no log's writer is established by a statement.
fn no_writers() -> Result<Writers, DescriptionError> {
    exact::view::writers(Vec::new())
        .ok_or_else(|| DescriptionError::new("$.writers", "no statement is a table of writers"))
}

/// Who writes each log, as the catalog states it: one statement to a kind of log and a registry,
/// each citing the passages that make its party the writer.
fn parse_writers(node: &Node, path: &str) -> Result<Writers, DescriptionError> {
    let arr = expect_array(node, path)?;
    let mut stated: Vec<Writes> = Vec::with_capacity(arr.len());
    for (i, wn) in arr.iter().enumerate() {
        let wp = format!("{path}[{i}]");
        let m = expect_object(wn, &wp)?;
        let kind_text = req_str(m, "kind", &wp)?;
        let kind = match kind_text {
            "power" => LogKind::Power,
            "venue" => LogKind::Venue,
            "rail" => LogKind::Rail,
            "keeper" => LogKind::Keeper,
            "issuer" => LogKind::Issuer,
            "parties" => LogKind::Parties,
            other => {
                return Err(DescriptionError::new(
                    format!("{wp}.kind"),
                    format!("unknown kind of log {other:?}"),
                ));
            }
        };
        let registry = req_str(m, "registry", &wp)?;
        let party = parse_code(req_member(m, "party", &wp)?, &format!("{wp}.party"))?;
        let by = parse_citations(req_array(m, "by", &wp)?, &format!("{wp}.by"))?;
        if by.is_empty() {
            return Err(DescriptionError::new(
                format!("{wp}.by"),
                format!("the {kind_text} of registry `{registry}` cites no passage"),
            ));
        }
        if let Some(j) = stated
            .iter()
            .position(|s| s.kind == kind && s.registry.is(registry.as_bytes()))
        {
            return Err(DescriptionError::new(
                &wp,
                format!(
                    "the {kind_text} of registry `{registry}` is stated twice, first at {path}[{j}]"
                ),
            ));
        }
        stated.push(Writes {
            kind,
            registry: Text::from_bytes(registry.as_bytes()),
            party,
            by,
        });
    }
    exact::view::writers(stated).ok_or_else(|| {
        DescriptionError::new(
            path,
            "exact::view::writers refused statements in which no fault was found",
        )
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
        "byStatus" => {
            let segs = parse_path(req_array(m, "path", path)?, &format!("{path}.path"))?;
            let kinds_arr = req_array(m, "kinds", path)?;
            let mut kinds = Vec::with_capacity(kinds_arr.len());
            for (i, entry) in kinds_arr.iter().enumerate() {
                let kp = format!("{path}.kinds[{i}]");
                let km = expect_object(entry, &kp)?;
                let declared = req_str(km, "status", &kp)?;
                let status = match declared.as_bytes() {
                    b"default" => HttpStatus::Default,
                    [digit @ b'1'..=b'5', b'X', b'X'] => HttpStatus::Class {
                        digit: u16::from(*digit - b'0'),
                    },
                    [b'1'..=b'5', b'0'..=b'9', b'0'..=b'9'] => HttpStatus::Code {
                        code: declared.parse().map_err(|_| {
                            DescriptionError::new(format!("{kp}.status"), "invalid HTTP status")
                        })?,
                    },
                    _ => {
                        return Err(DescriptionError::new(
                            format!("{kp}.status"),
                            "expected an HTTP status, class or default",
                        ));
                    }
                };
                let row = match opt_member(km, "row", &kp)? {
                    None => Opt::None,
                    Some(node) => {
                        let rp = format!("{kp}.row");
                        let id = expect_str(node, &rp)?;
                        let index = row_index_by_id.get(id).ok_or_else(|| {
                            DescriptionError::new(rp, format!("unknown row reference `{id}`"))
                        })?;
                        Opt::Some { value: *index }
                    }
                };
                kinds.push(ToldByStatus { status, row });
            }
            Ok(Telling::ByStatus { path: segs, kinds })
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

    // Pass 2: parse shape (resolving the key labels its measures name) and nested groups.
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
        "carries" => {
            let key = req_str(m, "key", path)?;
            let coordinate = parse_coordinate(
                req_member(m, "coordinate", path)?,
                &format!("{path}.coordinate"),
            )?;
            Ok(Part::Carries {
                key: Text::from_bytes(key.as_bytes()),
                coordinate,
            })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown part kind {other:?}"),
        )),
    }
}

/// Which of the act's own coordinates a carried place carries.
fn parse_coordinate(node: &Node, path: &str) -> Result<Coordinate, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "record" => Ok(Coordinate::Record),
        "identity" => Ok(Coordinate::Identity {
            form: parse_key_form(req_member(m, "form", path)?, &format!("{path}.form"))?,
        }),
        "credential" => Ok(Coordinate::Credential),
        "sequence" => Ok(Coordinate::Sequence),
        "departure" => Ok(Coordinate::Departure {
            form: parse_instant_form(req_member(m, "form", path)?, &format!("{path}.form"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown coordinate kind {other:?}"),
        )),
    }
}

/// How a protocol writes an instant, where a carried place holds one.
fn parse_instant_form(node: &Node, path: &str) -> Result<InstantForm, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "ntp64" => Ok(InstantForm::Ntp64),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown instant form {other:?}"),
        )),
    }
}

fn parse_key_form(node: &Node, path: &str) -> Result<KeyForm, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "lowerHex" => Ok(KeyForm::LowerHex),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown key form {other:?}"),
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

/// The name a measure or a stated dimension gives an asset, an instrument or a quantity by: a
/// code the row states, or a key of the binding's own group or of one around it. The JSON is
/// a name slot's (`{"kind":"at","key":LABEL}` or `{"kind":"stated","code":{...}}`), since
/// `exact::row::compile` holds a slot and a measure that name one thing to name it one way.
fn parse_measure_name(
    node: &Node,
    env: &[BTreeMap<String, GroupBindingSlot>],
    path: &str,
) -> Result<NameSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "stated" => Ok(NameSlot::Stated {
            code: parse_code(req_member(m, "code", path)?, &format!("{path}.code"))?,
        }),
        "at" => {
            let label = req_str(m, "key", path)?;
            let (out, at) = resolve_label(env, label, BindingType::Key, &format!("{path}.key"))?;
            Ok(NameSlot::At {
                key: KeyAt { out, at },
            })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown name kind {other:?}"),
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
            asset: parse_measure_name(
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
        "subjectNamed" => Ok(Measure::SubjectNamed {
            quantity: parse_measure_name(
                req_member(m, "quantity", path)?,
                env,
                &format!("{path}.quantity"),
            )?,
        }),
        "priceOf" => Ok(Measure::PriceOf {
            instrument: parse_measure_name(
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
            let measure = parse_measure(
                req_member(m, "measure", path)?,
                env,
                &format!("{path}.measure"),
            )?;
            let unbound_text = match opt_member(m, "unboundText", path)? {
                Some(node) => expect_bool(node, &format!("{path}.unboundText"))?,
                None => false,
            };
            if unbound_text && !matches!(written, Written::Text) {
                return Err(DescriptionError::new(
                    path,
                    "only a text field can leave other text unbound",
                ));
            }
            Ok(Binding::Number {
                written,
                exponents,
                scale,
                measure,
                unbound_text,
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
            let offset = parse_offset_from(
                req_member(made_m, "offset", &mp)?,
                env,
                &format!("{mp}.offset"),
            )?;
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
            let offset = parse_offset_from(
                req_member(made_m, "offset", &mp)?,
                env,
                &format!("{mp}.offset"),
            )?;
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
    let by = parse_citations(req_array(m, "by", path)?, &format!("{path}.by"))?;
    if by.is_empty() {
        return Err(DescriptionError::new(
            format!("{path}.by"),
            "the output cites no passage",
        ));
    }
    let sequence = match opt_member(m, "sequence", path)? {
        Some(Node::Null) | None => Opt::None,
        Some(sn) => Opt::Some {
            value: parse_sequence(sn, &env, &format!("{path}.sequence"))?,
        },
    };
    let changes = match opt_member(m, "changes", path)? {
        Some(Node::Null) | None => Opt::None,
        Some(cn) => Opt::Some {
            value: parse_changes(cn, &format!("{path}.changes"))?,
        },
    };
    Ok(Output {
        scope,
        condition,
        key,
        valid,
        written,
        sequence,
        changes,
        by,
    })
}

/// How the stream delivering an output states the later changes of what it states whole, as the
/// venue states it: `{"kind": "every", "by": [...]}`, each change sent as it happens, or
/// `{"kind": "conflated", "step": {"stepNs": N}, "by": [...]}`, the changes within each step of the
/// venue's schedule combined and sent at its end; each citing at least one passage, and nothing
/// else read there.
fn parse_changes(node: &Node, path: &str) -> Result<Changes, DescriptionError> {
    let m = expect_object(node, path)?;
    let kind = req_str(m, "kind", path)?;
    let allowed: &[&[u8]] = match kind {
        "every" => &[b"kind", b"by"],
        "conflated" => &[b"kind", b"step", b"by"],
        other => {
            return Err(DescriptionError::new(
                format!("{path}.kind"),
                format!("a stream states later changes every one or conflated, not {other}"),
            ));
        }
    };
    for member in m {
        let key = member.key.bytes();
        if !allowed.contains(&key) {
            return Err(DescriptionError::new(
                format!("{path}.{}", String::from_utf8_lossy(key)),
                "how a stream states later changes holds its kind, its step where conflated, and \
                 the passages that say so, and nothing else",
            ));
        }
    }
    let by = parse_citations(req_array(m, "by", path)?, &format!("{path}.by"))?;
    if by.is_empty() {
        return Err(DescriptionError::new(
            format!("{path}.by"),
            "how a stream states later changes cites no passage",
        ));
    }
    match kind {
        "every" => Ok(Changes::Every { by }),
        _ => Ok(Changes::Conflated {
            step: parse_precision(req_member(m, "step", path)?, &format!("{path}.step"))?,
            by,
        }),
    }
}

/// Where a frame states its place among its writer's deliveries: `subscription`, the label of the
/// count naming the subscription it is delivered on, and `number`, the label of the count its
/// writer numbers it by, each where the frame states it and one at least. Nothing else is read
/// there.
fn parse_sequence(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<SequenceSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    for member in m {
        let key = member.key.bytes();
        if key != b"number" && key != b"subscription" {
            return Err(DescriptionError::new(
                format!("{path}.{}", String::from_utf8_lossy(key)),
                "a sequence holds its number and its subscription and nothing else",
            ));
        }
    }
    let number = optional_count(env, m, "number", path)?;
    let subscription = optional_count(env, m, "subscription", path)?;
    if matches!(number, Opt::None) && matches!(subscription, Opt::None) {
        return Err(DescriptionError::new(
            path.to_owned(),
            "a frame's place among deliveries states its subscription, its number, or both",
        ));
    }
    Ok(SequenceSlot {
        subscription,
        number,
    })
}

/// The place of a count a member names by its label, where the member is there.
fn optional_count(
    env: &[&GroupLabels],
    m: &[exact::tree::Member],
    name: &str,
    path: &str,
) -> Result<Opt<CountAt>, DescriptionError> {
    match opt_member(m, name, path)? {
        Some(Node::Null) | None => Ok(Opt::None),
        Some(node) => {
            let (out, at) = resolve_typed_in_scope(
                env,
                expect_str(node, &format!("{path}.{name}"))?,
                BindingType::Count,
                &format!("{path}.{name}"),
            )?;
            Ok(Opt::Some {
                value: CountAt { out, at },
            })
        }
    }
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
        other => Err(DescriptionError::new(
            path,
            format!("unknown Side {other:?}"),
        )),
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
        more.push(parse_key_part(mn, env, &format!("{path}.more[{i}]"))?);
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

/// A key's part after its first: a key binding's label, its bytes as the frame writes them; or
/// `{"kind": "number", "value": EXPR}`, a number's value over the number bindings in scope, so
/// that one value is one part however it is written.
fn parse_key_part(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<KeyPart, DescriptionError> {
    if let Node::Text { .. } = node {
        let label = expect_str(node, path)?;
        let (out, at) = resolve_typed_in_scope(env, label, BindingType::Key, path)?;
        return Ok(KeyPart::At {
            key: KeyAt { out, at },
        });
    }
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "number" => Ok(KeyPart::Number {
            slot: parse_number_slot(req_member(m, "value", path)?, env, &format!("{path}.value"))?,
        }),
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("a key's part is a key binding's label or a number, not {other:?}"),
        )),
    }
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
        "credential" => Ok(NameSlot::Credential {
            registry: Text::from_bytes(req_str(m, "registry", path)?.as_bytes()),
        }),
        "parts" => {
            let parts_arr = req_array(m, "parts", path)?;
            if parts_arr.is_empty() {
                return Err(DescriptionError::new(
                    format!("{path}.parts"),
                    "a name made of parts has at least one",
                ));
            }
            let mut parts = Vec::with_capacity(parts_arr.len());
            for (i, part) in parts_arr.iter().enumerate() {
                let pp = format!("{path}.parts[{i}]");
                let part = match parse_name_slot(part, env, &pp)? {
                    NameSlot::At { key } => NamePart::At { key },
                    NameSlot::Stated { code } => NamePart::Stated { code },
                    NameSlot::Credential { registry } => NamePart::Credential { registry },
                    NameSlot::Parts { .. } => {
                        return Err(DescriptionError::new(
                            pp,
                            "a part of a name is not itself made of parts",
                        ));
                    }
                };
                parts.push(part);
            }
            Ok(NameSlot::Parts {
                registry: Text::from_bytes(req_str(m, "registry", path)?.as_bytes()),
                parts,
            })
        }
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

/// How an expression names its inputs: what reads an input's node and gives the input's place, a
/// number slot's by a binding's label, a pay term's by its place among the term's inputs.
type NamesInputs<'a> = dyn FnMut(&[Member], &str) -> Result<usize, DescriptionError> + 'a;

/// An expression, each of its inputs named as `input` reads the input's node.
fn parse_scalar_expr(
    node: &Node,
    input: &mut NamesInputs<'_>,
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
        "input" => Ok(ScalarExpr::Input {
            name: input(m, path)?,
        }),
        "add" => Ok(ScalarExpr::Add {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                input,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                input,
                &format!("{path}.b"),
            )?),
        }),
        "mul" => Ok(ScalarExpr::Mul {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                input,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                input,
                &format!("{path}.b"),
            )?),
        }),
        "neg" => Ok(ScalarExpr::Neg {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                input,
                &format!("{path}.a"),
            )?),
        }),
        "divOr" => Ok(ScalarExpr::DivOr {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                input,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                input,
                &format!("{path}.b"),
            )?),
            otherwise: Box::new(parse_scalar_expr(
                req_member(m, "otherwise", path)?,
                input,
                &format!("{path}.otherwise"),
            )?),
        }),
        "least" => Ok(ScalarExpr::Least {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                input,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                input,
                &format!("{path}.b"),
            )?),
        }),
        "greatest" => Ok(ScalarExpr::Greatest {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                input,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                input,
                &format!("{path}.b"),
            )?),
        }),
        "ifLe" => Ok(ScalarExpr::IfLe {
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                input,
                &format!("{path}.a"),
            )?),
            b: Box::new(parse_scalar_expr(
                req_member(m, "b", path)?,
                input,
                &format!("{path}.b"),
            )?),
            when_le: Box::new(parse_scalar_expr(
                req_member(m, "whenLe", path)?,
                input,
                &format!("{path}.whenLe"),
            )?),
            otherwise: Box::new(parse_scalar_expr(
                req_member(m, "otherwise", path)?,
                input,
                &format!("{path}.otherwise"),
            )?),
        }),
        "round" => Ok(ScalarExpr::Round {
            mode: parse_rounding_str(req_str(m, "mode", path)?, &format!("{path}.mode"))?,
            quantum: parse_pos_q(req_member(m, "quantum", path)?, &format!("{path}.quantum"))?,
            a: Box::new(parse_scalar_expr(
                req_member(m, "a", path)?,
                input,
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
    let expr = parse_scalar_expr(
        node,
        &mut |m: &[Member], at: &str| {
            let label = req_str(m, "binding", at)?;
            let (out, place) =
                resolve_typed_in_scope(env, label, BindingType::Number, &format!("{at}.binding"))?;
            inputs.push(NumberAt { out, at: place });
            Ok(inputs.len() - 1)
        },
        path,
    )?;
    Ok(NumberSlot { inputs, expr })
}

/// A side's levels: `{"list": N, "when": C, "each": {"price", "qty"}}`, the elements of the
/// group's list N at which C holds; or `{"when": C, "one": {"price", "qty"}}`, the side's best
/// level alone, read from the output's own group.
fn parse_levels(
    node: &Node,
    env: &[&GroupLabels],
    cur: &GroupLabels,
    path: &str,
) -> Result<Levels, DescriptionError> {
    let m = expect_object(node, path)?;
    let listed = opt_member(m, "list", path)?.is_some();
    let one = opt_member(m, "one", path)?;
    match (listed, one) {
        (true, None) => parse_listed_levels(m, env, cur, path),
        (false, Some(one)) => {
            // The output's own group is the last of `env`, so its places are read as they are.
            let when = parse_condition(req_member(m, "when", path)?, env, &format!("{path}.when"))?;
            let level = parse_level_slots(one, env, &format!("{path}.one"))?;
            Ok(Levels::One { when, level })
        }
        (true, Some(_)) | (false, None) => Err(DescriptionError::new(
            path,
            "a side's levels are read from a list (`list` and `each`) or as its best level alone \
             (`one`), one of the two",
        )),
    }
}

/// A level's price and quantity: `{"price": EXPR, "qty": EXPR}`.
fn parse_level_slots(
    node: &Node,
    env: &[&GroupLabels],
    path: &str,
) -> Result<LevelSlots, DescriptionError> {
    let m = expect_object(node, path)?;
    let price = parse_number_slot(req_member(m, "price", path)?, env, &format!("{path}.price"))?;
    let qty = parse_number_slot(req_member(m, "qty", path)?, env, &format!("{path}.qty"))?;
    Ok(LevelSlots { price, qty })
}

fn parse_listed_levels(
    m: &[Member],
    env: &[&GroupLabels],
    cur: &GroupLabels,
    path: &str,
) -> Result<Levels, DescriptionError> {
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
    let each = parse_level_slots(
        req_member(m, "each", path)?,
        &inner_env,
        &format!("{path}.each"),
    )?;
    Ok(Levels::List { list, when, each })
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

/// How far a book's statement reaches on each side, as a row states it from the venue's document:
/// `{"kind": "stated", "extent": "whole" | "top"}`.
fn parse_extent_slot(
    node: &Node,
    _env: &[&GroupLabels],
    path: &str,
) -> Result<ExtentSlot, DescriptionError> {
    let m = expect_object(node, path)?;
    match req_str(m, "kind", path)? {
        "stated" => {
            let extent = match req_str(m, "extent", path)? {
                "whole" => BookExtent::Whole,
                "top" => BookExtent::Top,
                other => {
                    return Err(DescriptionError::new(
                        format!("{path}.extent"),
                        format!("unknown extent {other:?}: a book's side is whole or top"),
                    ));
                }
            };
            Ok(ExtentSlot::Stated { extent })
        }
        other => Err(DescriptionError::new(
            format!("{path}.kind"),
            format!("unknown ExtentSlot kind {other:?}"),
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
        "agreement" => Ok(ValueSlot::Agreement {
            agreement: parse_name_slot(
                req_member(m, "agreement", path)?,
                env,
                &format!("{path}.agreement"),
            )?,
        }),
        "source" => Ok(ValueSlot::Source {
            source: parse_name_slot(
                req_member(m, "source", path)?,
                env,
                &format!("{path}.source"),
            )?,
        }),
        "inline" => Ok(ValueSlot::Inline {
            source: parse_name_slot(
                req_member(m, "source", path)?,
                env,
                &format!("{path}.source"),
            )?,
            text: parse_text_slot(req_member(m, "text", path)?, env, &format!("{path}.text"))?,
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

// The templates are read from `exact`'s own tables (`exact::venue_entries!` and the rest, in
// `rust/exact/src/table.rs`). Each table hands its lines to the macro named, so this reader is
// one more thing generated from them: a line added there is a variant read here, and a kind of
// slot added there stops this file compiling at the arm it lacks. Nothing here lists an entry.
//
// The JSON names a variant by its name with a lower first letter (`BookSnapshot` is
// `"bookSnapshot"`) and a slot by its name in camel case (`trade_id` is `"tradeId"`).

/// A table's variant as the rows JSON names it.
fn lower_first(name: &str) -> String {
    let mut rest = name.chars();
    match rest.next() {
        Some(first) => first.to_lowercase().chain(rest).collect(),
        None => String::new(),
    }
}

/// A slot's name as the rows JSON keys it.
fn camel(snake: &str) -> String {
    let mut out = String::with_capacity(snake.len());
    let mut raise = false;
    for letter in snake.chars() {
        if letter == '_' {
            raise = true;
        } else if raise {
            out.extend(letter.to_uppercase());
            raise = false;
        } else {
            out.push(letter);
        }
    }
    out
}

/// An entry's template, read from the rows JSON.
trait ReadTemplate: Sized {
    fn read(
        node: &Node,
        env: &[&GroupLabels],
        cur: &GroupLabels,
        path: &str,
    ) -> Result<Self, DescriptionError>;
}

/// What reads a slot of each kind the tables name. A number's kind says what its part of the
/// entry takes, which `exact::row::compile` holds the row to; whatever the kind, what is
/// written is a number slot.
macro_rules! slot_read {
    (@req $read:ident, $m:ident, $key:ident, $env:ident, $path:ident) => {
        $read(
            req_member($m, $key, $path)?,
            $env,
            &format!("{}.{}", $path, $key),
        )?
    };
    (@opt $read:ident, $m:ident, $key:ident, $env:ident, $path:ident) => {
        parse_opt_slot($m, $key, $path, |n, p| $read(n, $env, p))?
    };
    (name ( $of:ident ), $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_name_slot, $m, $key, $env, $path)
    };
    (opt_agreement, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_name_slot, $m, $key, $env, $path)
    };
    (opt_interest, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_name_slot, $m, $key, $env, $path)
    };
    (opt_role, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_name_slot, $m, $key, $env, $path)
    };
    (opt_state, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_name_slot, $m, $key, $env, $path)
    };
    (code, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_code_slot, $m, $key, $env, $path)
    };
    (opt_code, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_code_slot, $m, $key, $env, $path)
    };
    (price, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_number_slot, $m, $key, $env, $path)
    };
    (qty, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_number_slot, $m, $key, $env, $path)
    };
    (amount ( $of:ident ), $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_number_slot, $m, $key, $env, $path)
    };
    (opt_amount ( $of:ident ), $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_number_slot, $m, $key, $env, $path)
    };
    (valued ( $of:ident ), $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_number_slot, $m, $key, $env, $path)
    };
    (quantified ( $of:ident ), $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_number_slot, $m, $key, $env, $path)
    };
    (side, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_side_slot, $m, $key, $env, $path)
    };
    (flag, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_flag_slot, $m, $key, $env, $path)
    };
    (opt_flag, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_flag_slot, $m, $key, $env, $path)
    };
    (basis, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_basis_slot, $m, $key, $env, $path)
    };
    (opt_basis, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_basis_slot, $m, $key, $env, $path)
    };
    (count, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_count_slot, $m, $key, $env, $path)
    };
    (text, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_text_slot, $m, $key, $env, $path)
    };
    (opt_text, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@opt parse_text_slot, $m, $key, $env, $path)
    };
    (instant, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        resolve_instant_label(
            $env,
            req_str($m, $key, $path)?,
            &format!("{}.{}", $path, $key),
        )?
    };
    (opt_instant, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $key, $path, |n, p| {
            resolve_instant_label($env, expect_str(n, p)?, p)
        })?
    };
    (unit, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_unit_slot, $m, $key, $env, $path)
    };
    (provision, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_provision_slot, $m, $key, $env, $path)
    };
    (target, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_target_slot, $m, $key, $env, $path)
    };
    (version, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_version_slot, $m, $key, $env, $path)
    };
    (levels, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        parse_levels(
            req_member($m, $key, $path)?,
            $env,
            $cur,
            &format!("{}.{}", $path, $key),
        )?
    };
    (opt_legs, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        parse_opt_slot($m, $key, $path, |n, p| parse_legs(n, $env, $cur, p))?
    };
    (named, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_named_slots, $m, $key, $env, $path)
    };
    (params, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_param_slots, $m, $key, $env, $path)
    };
    (extent, $m:ident, $key:ident, $env:ident, $cur:ident, $path:ident) => {
        slot_read!(@req parse_extent_slot, $m, $key, $env, $path)
    };
}

/// A table's reader: the variant the JSON names, each of its slots read by its kind. The
/// entry a line builds is `exact`'s to build and is not read here.
macro_rules! reader_of {
    (
        $template:ident => $entry:ident, $placed:ident, $built:ident, $measured:ident;
        $( $variant:ident { $( $field:ident : $kind:ident $( ( $arg:ident ) )? ),* }
            => $done:expr ; )*
    ) => {
        impl ReadTemplate for $template {
            // One signature for every table: a table none of whose slots is a list does not
            // read the labels of the output's own group.
            #[allow(unused_variables)]
            fn read(
                node: &Node,
                env: &[&GroupLabels],
                cur: &GroupLabels,
                path: &str,
            ) -> Result<Self, DescriptionError> {
                let m = expect_object(node, path)?;
                let kind = req_str(m, "kind", path)?;
                $(
                    if kind == lower_first(stringify!($variant)) {
                        return Ok($template::$variant {
                            $( $field: {
                                let key = camel(stringify!($field));
                                let key = key.as_str();
                                slot_read!($kind $( ( $arg ) )?, m, key, env, cur, path)
                            } ),*
                        });
                    }
                )*
                Err(DescriptionError::new(
                    format!("{path}.kind"),
                    format!("unknown {} kind {kind:?}", stringify!($template)),
                ))
            }
        }
    };
}

exact::venue_entries!(reader_of);
exact::report_entries!(reader_of);
exact::exercise_entries!(reader_of);
exact::keeper_entries!(reader_of);
exact::issuer_entries!(reader_of);
exact::parties_entries!(reader_of);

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
            entry: ReportTemplate::read(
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
            entry: ExerciseTemplate::read(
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
            entry: VenueTemplate::read(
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
            entry: KeeperTemplate::read(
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
            entry: IssuerTemplate::read(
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
            entry: PartiesTemplate::read(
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

// --- What a sent row's frames ask, and the terms they are judged under ---------------------------

/// What a sent row's frames ask of their origin: one step of one protocol, every slot read from
/// the root group, since a frame asks one step.
fn parse_request(node: &Node, root: &GroupLabels, path: &str) -> Result<Request, DescriptionError> {
    let m = expect_object(node, path)?;
    let env: [&GroupLabels; 1] = [root];
    let name = |key: &str| parse_opt_slot(m, key, path, |n, p| parse_name_slot(n, &env, p));
    Ok(Request {
        protocol: parse_code(
            req_member(m, "protocol", path)?,
            &format!("{path}.protocol"),
        )?,
        step: parse_code(req_member(m, "step", path)?, &format!("{path}.step"))?,
        authenticated: req_bool(m, "authenticated", path)?,
        interest: name("interest")?,
        account: name("account")?,
        listing: name("listing")?,
        side: parse_opt_slot(m, "side", path, |n, p| parse_side_slot(n, &env, p))?,
        fields: parse_named_slots(
            req_member(m, "fields", path)?,
            &env,
            &format!("{path}.fields"),
        )?,
        terms: parse_param_slots(
            req_member(m, "terms", path)?,
            &env,
            &format!("{path}.terms"),
        )?,
    })
}

/// The catalog's terms: its protocols and its pay terms, made the terms in force.
fn parse_terms(node: &Node, path: &str) -> Result<Terms, DescriptionError> {
    let m = expect_object(node, path)?;
    let protocols_arr = req_array(m, "protocols", path)?;
    let mut protocols = Vec::with_capacity(protocols_arr.len());
    for (i, protocol) in protocols_arr.iter().enumerate() {
        protocols.push(parse_protocol(protocol, &format!("{path}.protocols[{i}]"))?);
    }
    let schedules_arr = req_array(m, "schedules", path)?;
    let mut schedules = Vec::with_capacity(schedules_arr.len());
    for (i, schedule) in schedules_arr.iter().enumerate() {
        schedules.push(parse_schedule(schedule, &format!("{path}.schedules[{i}]"))?);
    }
    let pay_arr = req_array(m, "pay", path)?;
    let mut pay = Vec::with_capacity(pay_arr.len());
    for (i, term) in pay_arr.iter().enumerate() {
        pay.push(parse_pay(term, &format!("{path}.pay[{i}]"))?);
    }
    let fill_pay_arr = req_array(m, "fillPay", path)?;
    let mut fill_pay = Vec::with_capacity(fill_pay_arr.len());
    for (i, term) in fill_pay_arr.iter().enumerate() {
        fill_pay.push(parse_fill_pay(term, &format!("{path}.fillPay[{i}]"))?);
    }
    let draws_arr = req_array(m, "draws", path)?;
    let mut draws = Vec::with_capacity(draws_arr.len());
    for (i, term) in draws_arr.iter().enumerate() {
        draws.push(parse_draw(term, &format!("{path}.draws[{i}]"))?);
    }
    let folds_arr = req_array(m, "folds", path)?;
    let mut folds = Vec::with_capacity(folds_arr.len());
    for (i, term) in folds_arr.iter().enumerate() {
        folds.push(parse_fold(term, &format!("{path}.folds[{i}]"))?);
    }
    let least_fills_arr = req_array(m, "leastFills", path)?;
    let mut least_fills = Vec::with_capacity(least_fills_arr.len());
    for (i, term) in least_fills_arr.iter().enumerate() {
        least_fills.push(parse_least_fill(term, &format!("{path}.leastFills[{i}]"))?);
    }
    let precisions_arr = req_array(m, "balancePrecisions", path)?;
    let mut balance_precisions = Vec::with_capacity(precisions_arr.len());
    for (i, term) in precisions_arr.iter().enumerate() {
        balance_precisions.push(parse_balance_precision(
            term,
            &format!("{path}.balancePrecisions[{i}]"),
        )?);
    }
    let orders_arr = req_array(m, "orders", path)?;
    let mut orders = Vec::with_capacity(orders_arr.len());
    for (i, term) in orders_arr.iter().enumerate() {
        orders.push(parse_order(term, &format!("{path}.orders[{i}]"))?);
    }
    let precedences_arr = req_array(m, "precedences", path)?;
    let mut precedences = Vec::with_capacity(precedences_arr.len());
    for (i, term) in precedences_arr.iter().enumerate() {
        precedences.push(parse_precedence(term, &format!("{path}.precedences[{i}]"))?);
    }
    let payouts_arr = req_array(m, "payouts", path)?;
    let mut payouts = Vec::with_capacity(payouts_arr.len());
    for (i, term) in payouts_arr.iter().enumerate() {
        payouts.push(parse_payout(term, &format!("{path}.payouts[{i}]"))?);
    }
    let term_values_arr = req_array(m, "termValues", path)?;
    let mut term_values = Vec::with_capacity(term_values_arr.len());
    for (i, term) in term_values_arr.iter().enumerate() {
        term_values.push(parse_term_values(term, &format!("{path}.termValues[{i}]"))?);
    }
    let fault = exact::terms::first_fault(&protocols, &schedules, &pay, &fill_pay)
        .or_else(|| exact::terms::first_draw_fault(&protocols, &draws))
        .or_else(|| exact::terms::first_fold_fault(&protocols, &folds))
        .or_else(|| exact::terms::first_least_fill_fault(&protocols, &least_fills))
        .or_else(|| exact::terms::first_balance_precision_fault(&protocols, &balance_precisions))
        .or_else(|| exact::terms::first_order_fault(&protocols, &orders))
        .or_else(|| exact::terms::first_precedence_fault(&precedences))
        .or_else(|| exact::terms::first_payout_fault(&protocols, &payouts))
        .or_else(|| exact::terms::first_term_values_fault(&fill_pay, &term_values));
    if let Some(fault) = fault {
        let written = TermsWritten {
            protocols: &protocols,
            schedules: &schedules,
            pay: &pay,
            fill_pay: &fill_pay,
            draws: &draws,
            folds: &folds,
            least_fills: &least_fills,
            balance_precisions: &balance_precisions,
            orders: &orders,
            precedences: &precedences,
            payouts: &payouts,
            term_values: &term_values,
        };
        return Err(terms_fault(path, fault, &written));
    }
    exact::terms::in_force(protocols, schedules, pay, fill_pay)
        .and_then(|terms| terms.with_draws(draws))
        .and_then(|terms| terms.with_folds(folds))
        .and_then(|terms| terms.with_least_fills(least_fills))
        .and_then(|terms| terms.with_balance_precisions(balance_precisions))
        .and_then(|terms| terms.with_orders(orders))
        .and_then(|terms| terms.with_precedences(precedences))
        .and_then(|terms| terms.with_payouts(payouts))
        .and_then(|terms| terms.with_term_values(term_values))
        .ok_or_else(|| {
            DescriptionError::new(
                path,
                "exact::terms refused terms in which none of its first faults found a fault",
            )
        })
}

/// The least quantity an interest of a protocol fills in: the protocol; what every fill of its
/// interests is a whole number of, `{"kind": "quantum", "quantum"}` (a positive rational on every
/// listing) or `{"kind": "listingTerm", "term"}` (the positive number each listing's terms state
/// under that term); and the passages that state it.
fn parse_least_fill(node: &Node, path: &str) -> Result<LeastFillWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let least_path = format!("{path}.least");
    let least_m = expect_object(req_member(m, "least", path)?, &least_path)?;
    let least = match req_str(least_m, "kind", &least_path)? {
        "quantum" => LeastFill::Quantum {
            quantum: parse_pos_q(
                req_member(least_m, "quantum", &least_path)?,
                &format!("{least_path}.quantum"),
            )?,
        },
        "listingTerm" => LeastFill::ListingTerm {
            term: parse_code(
                req_member(least_m, "term", &least_path)?,
                &format!("{least_path}.term"),
            )?,
        },
        other => {
            return Err(DescriptionError::new(
                format!("{least_path}.kind"),
                format!("a least fill is a quantum or a listing's term, not {other:?}"),
            ));
        }
    };
    Ok(LeastFillWritten {
        protocol: parse_code(
            req_member(m, "protocol", path)?,
            &format!("{path}.protocol"),
        )?,
        least,
        passages: parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?,
    })
}

/// Whose statement of a term stands between two agreements a listing is under: the term, the
/// registry of the agreements whose statement stands (`over`) and of those whose statement yields
/// (`under`), and the passages that state it.
/// The values a term a charge's conditions name can hold, as the venue states them: the term,
/// each code it can name, and the passages that state them.
fn parse_term_values(node: &Node, path: &str) -> Result<TermValuesWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let values_arr = req_array(m, "values", path)?;
    let mut values = Vec::with_capacity(values_arr.len());
    for (i, value) in values_arr.iter().enumerate() {
        values.push(parse_code(value, &format!("{path}.values[{i}]"))?);
    }
    Ok(TermValuesWritten {
        term: parse_code(req_member(m, "term", path)?, &format!("{path}.term"))?,
        values,
        passages: parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?,
    })
}

fn parse_precedence(node: &Node, path: &str) -> Result<PrecedenceWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    Ok(PrecedenceWritten {
        term: parse_code(req_member(m, "term", path)?, &format!("{path}.term"))?,
        over: Text::from_bytes(req_str(m, "over", path)?.as_bytes()),
        under: Text::from_bytes(req_str(m, "under", path)?.as_bytes()),
        passages: parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?,
    })
}

/// What a unit held from a fill on one side of a listing's book is paid when the venue settles
/// the listing: the order protocol; the side, `buy` or `sell`; the provision the venue's power
/// fixes the listing's payout under, by its source's registry (`source`) and the issuer's locator
/// for it (`locator`); the listing's numbers it reads, by name (`reads`); what a unit is paid
/// (`paid`), an expression over the value fixed (input 0) and each number read (inputs 1, 2, …);
/// and the passages that state it.
fn parse_payout(node: &Node, path: &str) -> Result<PayoutWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let protocol = parse_code(
        req_member(m, "protocol", path)?,
        &format!("{path}.protocol"),
    )?;
    let side = match req_str(m, "side", path)? {
        "buy" => Side::Buy,
        "sell" => Side::Sell,
        other => {
            return Err(DescriptionError::new(
                format!("{path}.side"),
                format!("a side is buy or sell, not {other:?}"),
            ));
        }
    };
    let reads_arr = req_array(m, "reads", path)?;
    let mut reads = Vec::with_capacity(reads_arr.len());
    for (i, name) in reads_arr.iter().enumerate() {
        reads.push(parse_code(name, &format!("{path}.reads[{i}]"))?);
    }
    let paid = parse_scalar_expr(
        req_member(m, "paid", path)?,
        &mut |at_m: &[Member], at: &str| req_usize(at_m, "input", at),
        &format!("{path}.paid"),
    )?;
    Ok(PayoutWritten {
        protocol,
        side,
        source: Text::from_bytes(req_str(m, "source", path)?.as_bytes()),
        locator: Text::from_bytes(req_str(m, "locator", path)?.as_bytes()),
        reads,
        paid,
        passages: parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?,
    })
}

/// The precision an account's balance in an asset is held to under the agreement a protocol is of:
/// the protocol, the asset, the quantum, a positive rational the balance is a whole number of
/// after every fill, and the passages that state it.
fn parse_balance_precision(
    node: &Node,
    path: &str,
) -> Result<BalancePrecisionWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    Ok(BalancePrecisionWritten {
        protocol: parse_code(
            req_member(m, "protocol", path)?,
            &format!("{path}.protocol"),
        )?,
        asset: parse_code(req_member(m, "asset", path)?, &format!("{path}.asset"))?,
        quantum: parse_pos_q(req_member(m, "quantum", path)?, &format!("{path}.quantum"))?,
        passages: parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?,
    })
}

/// An order a step opens: its protocol and step, the step's named numbers that are the order's
/// quantity and its limit price, and the passages that state it.
fn parse_order(node: &Node, path: &str) -> Result<OrderWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let protocol = parse_code(
        req_member(m, "protocol", path)?,
        &format!("{path}.protocol"),
    )?;
    let step = parse_code(req_member(m, "step", path)?, &format!("{path}.step"))?;
    let quantity = parse_code(
        req_member(m, "quantity", path)?,
        &format!("{path}.quantity"),
    )?;
    let limit = parse_code(req_member(m, "limit", path)?, &format!("{path}.limit"))?;
    let filled = parse_code(req_member(m, "filled", path)?, &format!("{path}.filled"))?;
    let passages = parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?;
    Ok(OrderWritten {
        protocol,
        step,
        quantity,
        limit,
        filled,
        passages,
    })
}

/// What an interest carries from one fill to the next: the protocol of its interests, the asset of
/// its charges, the amounts it carries by name, the charge on a fill and each amount's next value,
/// expressions over the fill's trade charge (input 0), its revenue (input 1), the account's balance
/// grid (input 2) and the amounts carried into it (inputs 3, 4, …), and the passages that state
/// it.
fn parse_fold(node: &Node, path: &str) -> Result<FoldWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let protocol = parse_code(
        req_member(m, "protocol", path)?,
        &format!("{path}.protocol"),
    )?;
    let asset = parse_code(req_member(m, "asset", path)?, &format!("{path}.asset"))?;
    let state_arr = req_array(m, "state", path)?;
    let mut state = Vec::with_capacity(state_arr.len());
    for (i, amount) in state_arr.iter().enumerate() {
        state.push(parse_code(amount, &format!("{path}.state[{i}]"))?);
    }
    let per_price_arr = req_array(m, "perPrice", path)?;
    let mut per_price = Vec::with_capacity(per_price_arr.len());
    for (i, amount) in per_price_arr.iter().enumerate() {
        per_price.push(parse_code(amount, &format!("{path}.perPrice[{i}]"))?);
    }
    let cap = match req_member(m, "cap", path)? {
        Node::Null => Opt::None,
        node @ (Node::Object { .. }
        | Node::Array { .. }
        | Node::Text { .. }
        | Node::Number { .. }
        | Node::Flag { .. }) => Opt::Some {
            value: parse_scalar_expr(
                node,
                &mut |at_m: &[Member], at: &str| req_usize(at_m, "input", at),
                &format!("{path}.cap"),
            )?,
        },
    };
    let charge = parse_scalar_expr(
        req_member(m, "charge", path)?,
        &mut |at_m: &[Member], at: &str| req_usize(at_m, "input", at),
        &format!("{path}.charge"),
    )?;
    let next_arr = req_array(m, "next", path)?;
    let mut next = Vec::with_capacity(next_arr.len());
    for (i, expr) in next_arr.iter().enumerate() {
        next.push(parse_scalar_expr(
            expr,
            &mut |at_m: &[Member], at: &str| req_usize(at_m, "input", at),
            &format!("{path}.next[{i}]"),
        )?);
    }
    let next_per_price_arr = req_array(m, "nextPerPrice", path)?;
    let mut next_per_price = Vec::with_capacity(next_per_price_arr.len());
    for (i, expr) in next_per_price_arr.iter().enumerate() {
        next_per_price.push(parse_scalar_expr(
            expr,
            &mut |at_m: &[Member], at: &str| req_usize(at_m, "input", at),
            &format!("{path}.nextPerPrice[{i}]"),
        )?);
    }
    let passages = parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?;
    Ok(FoldWritten {
        protocol,
        asset,
        state,
        per_price,
        cap,
        charge,
        next,
        next_per_price,
        passages,
    })
}

/// The catalog's terms as written, for naming the first that breaks a rule.
struct TermsWritten<'a> {
    protocols: &'a [ProtocolWritten],
    schedules: &'a [ScheduleWritten],
    pay: &'a [PayWritten],
    fill_pay: &'a [FillPayWritten],
    draws: &'a [DrawWritten],
    folds: &'a [FoldWritten],
    least_fills: &'a [LeastFillWritten],
    balance_precisions: &'a [BalancePrecisionWritten],
    orders: &'a [OrderWritten],
    precedences: &'a [PrecedenceWritten],
    payouts: &'a [PayoutWritten],
    term_values: &'a [TermValuesWritten],
}

/// What a fill draws on buying power: the protocol of its order, the side of its listing's book,
/// whether it opens a position or closes one, the asset of the pool's buying power, the projection
/// of the keeper's attestation that states it, and the draw, an expression over the fill's quantity
/// (input 0) and price (input 1).
fn parse_draw(node: &Node, path: &str) -> Result<DrawWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let protocol = parse_code(
        req_member(m, "protocol", path)?,
        &format!("{path}.protocol"),
    )?;
    let side = match req_str(m, "side", path)? {
        "buy" => Side::Buy,
        "sell" => Side::Sell,
        other => {
            return Err(DescriptionError::new(
                format!("{path}.side"),
                format!("a side is buy or sell, not {other:?}"),
            ));
        }
    };
    let opens = req_bool(m, "opens", path)?;
    let asset = parse_code(req_member(m, "asset", path)?, &format!("{path}.asset"))?;
    let projection = parse_code(
        req_member(m, "projection", path)?,
        &format!("{path}.projection"),
    )?;
    let amount = parse_scalar_expr(
        req_member(m, "amount", path)?,
        &mut |at_m: &[Member], at: &str| req_usize(at_m, "input", at),
        &format!("{path}.amount"),
    )?;
    let passages = parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?;
    Ok(DrawWritten {
        protocol,
        side,
        opens,
        asset,
        projection,
        amount,
        passages,
    })
}

/// The error for the first term of the catalog's terms that breaks a rule, as
/// `exact::terms::first_fault` finds it: its path, its name, and the rule it breaks.
fn terms_fault(path: &str, fault: Fault, written: &TermsWritten) -> DescriptionError {
    let TermsWritten {
        protocols,
        schedules,
        pay,
        fill_pay,
        draws,
        folds,
        least_fills,
        balance_precisions,
        orders,
        precedences,
        payouts,
        term_values,
    } = written;
    let named = |code: &Code| String::from_utf8_lossy(code.code.bytes()).into_owned();
    let (at, term, rule) = match fault {
        Fault::Protocol { at, rule } => (
            format!("{path}.protocols[{at}]"),
            format!("protocol `{}`", named(&protocols[at].protocol)),
            rule,
        ),
        Fault::State { protocol, at, rule } => (
            format!("{path}.protocols[{protocol}].states[{at}]"),
            format!(
                "state `{}` of protocol `{}`",
                String::from_utf8_lossy(protocols[protocol].states[at].code.bytes()),
                named(&protocols[protocol].protocol)
            ),
            rule,
        ),
        Fault::Step { protocol, at, rule } => (
            format!("{path}.protocols[{protocol}].steps[{at}]"),
            format!(
                "step `{}` of protocol `{}`",
                named(&protocols[protocol].steps[at].step),
                named(&protocols[protocol].protocol)
            ),
            rule,
        ),
        Fault::Schedule { at, rule } => (
            format!("{path}.schedules[{at}]"),
            format!("schedule {at}"),
            rule,
        ),
        Fault::Covered { schedule, at, rule } => (
            format!("{path}.schedules[{schedule}].protocols[{at}]"),
            format!(
                "protocol `{}` of schedule {schedule}",
                named(&schedules[schedule].protocols[at])
            ),
            rule,
        ),
        Fault::Pay { at, rule } => (
            format!("{path}.pay[{at}]"),
            format!(
                "pay term on step `{}` of protocol `{}`",
                named(&pay[at].step),
                named(&pay[at].protocol)
            ),
            rule,
        ),
        Fault::FillPay { at, rule } => (
            format!("{path}.fillPay[{at}]"),
            format!(
                "charge on the {} fills of protocol `{}`",
                named(&fill_pay[at].role),
                named(&fill_pay[at].protocol)
            ),
            rule,
        ),
        Fault::Draw { at, rule } => (
            format!("{path}.draws[{at}]"),
            format!(
                "draw of the {} fills that {} of protocol `{}`",
                match draws[at].side {
                    Side::Buy => "buy",
                    Side::Sell => "sell",
                },
                if draws[at].opens { "open" } else { "close" },
                named(&draws[at].protocol)
            ),
            rule,
        ),
        Fault::Fold { at, rule } => (
            format!("{path}.folds[{at}]"),
            format!(
                "fold of the fills of protocol `{}`",
                named(&folds[at].protocol)
            ),
            rule,
        ),
        Fault::LeastFill { at, rule } => (
            format!("{path}.leastFills[{at}]"),
            format!(
                "least fill of protocol `{}`",
                named(&least_fills[at].protocol)
            ),
            rule,
        ),
        Fault::BalancePrecision { at, rule } => (
            format!("{path}.balancePrecisions[{at}]"),
            format!(
                "{} balance precision of protocol `{}`",
                named(&balance_precisions[at].asset),
                named(&balance_precisions[at].protocol)
            ),
            rule,
        ),
        Fault::Order { at, rule } => (
            format!("{path}.orders[{at}]"),
            format!(
                "order opened by step `{}` of protocol `{}`",
                named(&orders[at].step),
                named(&orders[at].protocol)
            ),
            rule,
        ),
        Fault::Precedence { at, rule } => (
            format!("{path}.precedences[{at}]"),
            format!(
                "precedence of `{}` over `{}` for term `{}`",
                String::from_utf8_lossy(precedences[at].over.bytes()),
                String::from_utf8_lossy(precedences[at].under.bytes()),
                named(&precedences[at].term)
            ),
            rule,
        ),
        Fault::Payout { at, rule } => (
            format!("{path}.payouts[{at}]"),
            format!(
                "payout to a unit {} under protocol `{}`",
                match payouts[at].side {
                    Side::Buy => "bought",
                    Side::Sell => "sold",
                },
                named(&payouts[at].protocol)
            ),
            rule,
        ),
        Fault::TermValues { at, rule } => (
            format!("{path}.termValues[{at}]"),
            format!("values of term `{}`", named(&term_values[at].term)),
            rule,
        ),
    };
    DescriptionError::new(at, format!("{term} {}", breaks(rule)))
}

/// What a term that breaks a rule of `exact::terms::first_fault` does.
fn breaks(rule: Rule) -> &'static str {
    match rule {
        Rule::SaidTwice => "is said twice",
        Rule::Uncited => "cites no passage",
        Rule::NotItsProtocolsState => "leaves or reaches a state its protocol does not state",
        Rule::NotInItsRegistry => "has a code outside its protocol's registry",
        Rule::NoSuchProtocol => "is no protocol the terms state",
        Rule::CoveredTwice => "is covered more than once, by two schedules or twice by one",
        Rule::NoSuchStep => "is on no step the terms state",
        Rule::PastItsInputs => "reads past the inputs it names",
        Rule::StateTwiceInAStep => "names one state twice among those it leaves or reaches",
        Rule::ReachesNoState => "reaches no state",
        Rule::LeavesATerminalState => "leaves a terminal state",
        Rule::NotOnePerAmount => "has next values that are not one for each amount it carries",
        Rule::BothWays => {
            "puts an agreement over its own kind, or over one another precedence of its term puts \
             over it"
        }
        Rule::Uncovered => {
            "leaves an assignment of its terms' stated values that no charge of its protocol and \
             role holds, or states no value"
        }
        Rule::NotAStatedValue => "names a code its term's stated values do not hold",
    }
}

/// Which accesses the publisher's fee schedule governs.
pub fn charge_scope(written: &[u8]) -> Option<exact::terms::ChargeScope> {
    use exact::terms::ChargeScope;
    match written {
        b"all" => Some(ChargeScope::All),
        b"public" => Some(ChargeScope::Public),
        b"account" => Some(ChargeScope::Account),
        _ => None,
    }
}

/// A schedule: the protocols whose pay terms it makes the whole of what the origin charges for
/// their steps, under one agreement, and the passages that make it so.
fn parse_schedule(node: &Node, path: &str) -> Result<ScheduleWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let access_at = format!("{path}.access");
    let access = req_str(m, "access", path)?;
    let access = charge_scope(access.as_bytes()).ok_or_else(|| {
        DescriptionError::new(&access_at, "a charge scope is all, public or account")
    })?;
    let protocols_arr = req_array(m, "protocols", path)?;
    let mut protocols = Vec::with_capacity(protocols_arr.len());
    for (i, protocol) in protocols_arr.iter().enumerate() {
        protocols.push(parse_code(protocol, &format!("{path}.protocols[{i}]"))?);
    }
    let passages = parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?;
    Ok(ScheduleWritten {
        access,
        protocols,
        passages,
    })
}

fn parse_protocol(node: &Node, path: &str) -> Result<ProtocolWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let protocol = parse_code(
        req_member(m, "protocol", path)?,
        &format!("{path}.protocol"),
    )?;
    let states_arr = req_array(m, "states", path)?;
    let mut states = Vec::with_capacity(states_arr.len());
    for (i, state) in states_arr.iter().enumerate() {
        let sp = format!("{path}.states[{i}]");
        let sm = expect_object(state, &sp)?;
        states.push(StateWritten {
            code: Text::from_bytes(req_str(sm, "code", &sp)?.as_bytes()),
            terminal: req_bool(sm, "terminal", &sp)?,
        });
    }
    let steps_arr = req_array(m, "steps", path)?;
    let mut steps = Vec::with_capacity(steps_arr.len());
    for (i, step) in steps_arr.iter().enumerate() {
        steps.push(parse_step(step, &format!("{path}.steps[{i}]"))?);
    }
    let passages = parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?;
    Ok(ProtocolWritten {
        protocol,
        states,
        steps,
        passages,
    })
}

/// The states a step leaves or reaches, each a code of its protocol's.
fn parse_states_of_step(nodes: &[Node], path: &str) -> Result<Vec<Text>, DescriptionError> {
    let mut states = Vec::with_capacity(nodes.len());
    for (i, node) in nodes.iter().enumerate() {
        states.push(Text::from_bytes(
            expect_str(node, &format!("{path}[{i}]"))?.as_bytes(),
        ));
    }
    Ok(states)
}

/// One step of a protocol: the states it may leave (none for a step that opens an interest), the
/// states it may reach, and what it is: information, a change the client asks, or a change the
/// origin makes on its own.
fn parse_step(node: &Node, path: &str) -> Result<StepWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let step = parse_code(req_member(m, "step", path)?, &format!("{path}.step"))?;
    let from = parse_states_of_step(req_array(m, "from", path)?, &format!("{path}.from"))?;
    let to = parse_states_of_step(req_array(m, "to", path)?, &format!("{path}.to"))?;
    let effect_path = format!("{path}.effect");
    let effect_m = expect_object(req_member(m, "effect", path)?, &effect_path)?;
    let effect = match req_str(effect_m, "kind", &effect_path)? {
        "informs" => StepEffect::Informs,
        "acts" => StepEffect::Acts,
        "moves" => StepEffect::Moves,
        other => {
            return Err(DescriptionError::new(
                format!("{effect_path}.kind"),
                format!("unknown step effect {other:?}"),
            ));
        }
    };
    let passages = parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?;
    Ok(StepWritten {
        step,
        from,
        to,
        effect,
        passages,
    })
}

/// A charge on fills: the protocol whose interests' fills it charges, the liquidity role it
/// charges, the asset it is paid in, the terms of the listing it is in force under (each a term
/// and the code it names), the listing's numbers it reads by name, and its amount, an expression
/// over the fill's quantity (input 0), price (input 1) and each number read (inputs 2, 3, …).
fn parse_fill_pay(node: &Node, path: &str) -> Result<FillPayWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let protocol = parse_code(
        req_member(m, "protocol", path)?,
        &format!("{path}.protocol"),
    )?;
    let role = parse_code(req_member(m, "role", path)?, &format!("{path}.role"))?;
    let asset = parse_code(req_member(m, "asset", path)?, &format!("{path}.asset"))?;
    let when_arr = req_array(m, "when", path)?;
    let mut when = Vec::with_capacity(when_arr.len());
    for (i, item) in when_arr.iter().enumerate() {
        let at = format!("{path}.when[{i}]");
        let im = expect_object(item, &at)?;
        when.push(TermIs {
            term: parse_code(req_member(im, "term", &at)?, &format!("{at}.term"))?,
            is: parse_code(req_member(im, "is", &at)?, &format!("{at}.is"))?,
        });
    }
    let reads_arr = req_array(m, "reads", path)?;
    let mut reads = Vec::with_capacity(reads_arr.len());
    for (i, name) in reads_arr.iter().enumerate() {
        reads.push(parse_code(name, &format!("{path}.reads[{i}]"))?);
    }
    let amount = parse_scalar_expr(
        req_member(m, "amount", path)?,
        &mut |at_m: &[Member], at: &str| req_usize(at_m, "input", at),
        &format!("{path}.amount"),
    )?;
    let passages = parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?;
    Ok(FillPayWritten {
        protocol,
        role,
        asset,
        when,
        reads,
        amount,
        passages,
    })
}

/// A pay term: the step whose cause it is on, the asset it is paid in, and its amount, an
/// expression over the quantities it names as its inputs, each read by its place among them.
fn parse_pay(node: &Node, path: &str) -> Result<PayWritten, DescriptionError> {
    let m = expect_object(node, path)?;
    let cause_path = format!("{path}.cause");
    let cause = expect_object(req_member(m, "cause", path)?, &cause_path)?;
    let protocol = parse_code(
        req_member(cause, "protocol", &cause_path)?,
        &format!("{cause_path}.protocol"),
    )?;
    let step = parse_code(
        req_member(cause, "step", &cause_path)?,
        &format!("{cause_path}.step"),
    )?;
    let asset = parse_code(req_member(m, "asset", path)?, &format!("{path}.asset"))?;
    let amount_path = format!("{path}.amount");
    let amount_m = expect_object(req_member(m, "amount", path)?, &amount_path)?;
    let inputs_arr = req_array(amount_m, "inputs", &amount_path)?;
    let mut inputs = Vec::with_capacity(inputs_arr.len());
    for (i, input) in inputs_arr.iter().enumerate() {
        inputs.push(parse_code(input, &format!("{amount_path}.inputs[{i}]"))?);
    }
    let amount = parse_scalar_expr(
        req_member(amount_m, "expr", &amount_path)?,
        &mut |at_m: &[Member], at: &str| req_usize(at_m, "input", at),
        &format!("{amount_path}.expr"),
    )?;
    let passages = parse_citations(req_array(m, "passages", path)?, &format!("{path}.passages"))?;
    Ok(PayWritten {
        protocol,
        step,
        asset,
        inputs,
        amount,
        passages,
    })
}

#[cfg(test)]
mod tests {
    //! The reader's own claims, where no catalog in the tree reaches them.

    use super::{parse_group, parse_takes, parse_terms, BindingType, GroupBindingSlot, TakesFrom};
    use crate::tree::parse_json_node;

    /// An offset is taken as its statement says: the first request asks the value its table
    /// states, each later one the offset past the items the reply's list held, and the list ends at
    /// a page that holds none. An offset stated to be left out of the first request, or to end
    /// otherwise, is refused.
    #[test]
    fn an_offset_is_taken_past_the_items_of_the_reply_before() {
        let cited = r#"[{"source": {"registry": "sources", "code": "a venue's API"},
            "version": "0303030303030303030303030303030303030303030303030303030303030303",
            "span": {"start": 0, "stop": 10}}]"#;
        let takes = |first: &str, ends: &str| {
            let written = format!(
                r#"[{{"path": [{{"key": "query"}}, {{"key": "offset"}}], "kind": "offset",
                    "from": {{"row": "markets.200", "list": [{{"key": "body"}}, {{"key": "markets"}}]}},
                    "first": "{first}", "ends": {{"kind": "{ends}"}}, "by": {cited}}}]"#
            );
            parse_takes(&parse_json_node(written.as_bytes()).unwrap(), "$.takes")
        };
        let read = takes("stated", "emptyPage").expect("an offset as its statement says");
        assert_eq!(read.len(), 1);
        assert_eq!(read[0].path, vec!["query".to_owned(), "offset".to_owned()]);
        assert_eq!(
            read[0].from,
            TakesFrom::Offset {
                row: "markets.200".to_owned(),
                list: vec!["body".to_owned(), "markets".to_owned()],
            }
        );
        assert!(
            takes("leftOut", "emptyPage").is_err(),
            "an offset's first is stated"
        );
        assert!(
            takes("stated", "empty").is_err(),
            "a list paged by an offset ends at a page of none"
        );
    }

    /// Terms that are no set are refused at the first term that breaks a rule, named by its path
    /// in the catalog and its own name, with the rule: a protocol that cites no passage, and in a
    /// protocol that cites one, its step that cites none. Cited throughout, they are in force.
    #[test]
    fn terms_that_are_no_set_are_refused_at_their_first_fault() {
        let cited = r#"[{"source": {"registry": "sources", "code": "a venue's API"},
            "version": "0303030303030303030303030303030303030303030303030303030303030303",
            "span": {"start": 0, "stop": 10}}]"#;
        let step = |passages: &str| {
            format!(
                r#"{{"step": {{"registry": "a venue request", "code": "GetBalances"}},
                    "from": [], "to": ["answered"], "effect": {{"kind": "informs"}}, "passages": {passages}}}"#
            )
        };
        let terms = |protocol_passages: &str, step_passages: &str| {
            let written = format!(
                r#"{{"protocols": [{{"protocol": {{"registry": "protocol", "code": "a venue request"}},
                    "states": [{{"code": "answered", "terminal": true}}],
                    "steps": [{}], "passages": {protocol_passages}}}],
                  "schedules": [], "pay": [], "fillPay": [], "draws": [], "folds": [],
                  "leastFills": [], "balancePrecisions": [], "orders": [],
                  "precedences": [], "payouts": [], "termValues": []}}"#,
                step(step_passages)
            );
            let node = parse_json_node(written.as_bytes()).expect("the terms are JSON");
            parse_terms(&node, "$.terms")
        };
        let refusal = |protocol_passages: &str, step_passages: &str| match terms(
            protocol_passages,
            step_passages,
        ) {
            Err(refused) => refused,
            Ok(_) => panic!("the terms are refused"),
        };
        let refused = refusal("[]", "[]");
        assert_eq!(refused.path, "$.terms.protocols[0]");
        assert_eq!(
            refused.detail,
            "protocol `a venue request` cites no passage"
        );
        let refused = refusal(cited, "[]");
        assert_eq!(refused.path, "$.terms.protocols[0].steps[0]");
        assert_eq!(
            refused.detail,
            "step `GetBalances` of protocol `a venue request` cites no passage"
        );
        assert!(terms(cited, cited).is_ok());
    }

    /// A carried place takes its place among its group's bindings of its type, as
    /// `exact::row::compile` counts it: a count after a carried record is the group's second
    /// count, and a credential's token takes no place.
    #[test]
    fn a_carried_place_takes_its_place_among_the_bindings() {
        let group = parse_json_node(
            br#"{"shape": {"kind": "object", "members": [
                {"kind": "carries", "key": "record", "coordinate": {"kind": "record"}},
                {"kind": "carries", "key": "jwt", "coordinate": {"kind": "credential"}},
                {"kind": "of", "key": "n", "presence": "always", "shape": {"kind": "token",
                    "read": {"label": "n", "kind": "count", "written": "number",
                        "exponents": {"kind": "none"}},
                    "also": [], "unsaid": null}}
            ], "additional": {"kind": "absent"}}, "instants": []}"#,
        )
        .expect("the group is JSON");
        let (_, labels) = parse_group(&group, None, &[], "$").expect("the group is read");
        assert_eq!(
            labels.bindings["n"],
            GroupBindingSlot {
                kind: BindingType::Count,
                at: 1,
            }
        );
    }
}
