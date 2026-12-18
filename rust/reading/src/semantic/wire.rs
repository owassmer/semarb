//! System One's lowering on the catalog socket: the bytes `view::custody::CatalogReply::Lowered`
//! and `Changes` carry, in `view::encoding`'s form, with the digest of that form ([`form`]), so a
//! reader built on another form refuses them by name instead of misreading them. And the log a
//! catalog answers `FactorsSince` from ([`ChangeLog`]): a client holding the lowering at one cut
//! is brought to the catalog's by the clauses that changed since, as
//! [`LoweredJointRelation::replace`] takes them.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use exact::schema::ParamValue;
use view::custody::{CatalogReply, SemanticCursor};
use view::encoding::{decode_all, malformed, Encoded, Form, Forms, Input, Malformed};
use view::terms::{Fixing, Operator, PublishedSeries};
use view::{encoded_choice, encoded_record};

use std::cell::RefCell;

use crate::formula::{Clock, Difference, Flow, FlowKey, Graph, Program, Requirement};
use crate::semantic::egraph::{
    Allowed, ClaimKey, ClauseId, CoordSpan, CredalAlternative, JointFactor, LoweredClaim,
    LoweredJointRelation, LoweredReading, LoweredWall, NormativeOutcome, Unlowered, WallAuthority,
};
use crate::semantic::graph::ByteSpan;
use crate::semantic::depends::Depends;
use crate::semantic::live::{DecisionCensus, SystemOne};
use crate::semantic::observed::{ReadFixing, TickWatch};

encoded_record!(ClaimKey { registry, code });
encoded_choice!(Clock {
    0 => Scheduled(f0),
    1 => Event(f0),
});
encoded_record!(FlowKey { obligation, asset, observation, due });
encoded_record!(Requirement { obligation, when, evidence });
encoded_record!(Flow { key, when, amount, evidence });
encoded_record!(Graph { requirements, flows });
encoded_record!(Difference { history, left, right });
encoded_choice!(WallAuthority {
    0 => VenueEnforced { source },
    1 => Compiled { compiler, evidence },
    2 => Inferred { reader_version, kind, pairs, disagreements },
});
encoded_choice!(NormativeOutcome {
    0 => Cash(f0),
    1 => Void,
    2 => Review,
    3 => Undefined,
});
encoded_choice!(Allowed {
    0 => Rows(f0),
    1 => Function { program },
});
encoded_record!(CredalAlternative { label, weight, program });
encoded_choice!(LoweredReading {
    0 => Collapsed { program },
    1 => Competing { alternatives, witness },
});
encoded_record!(LoweredClaim {
    claim,
    clause,
    edge,
    construction,
    basis,
    observation,
    fixed,
    slots,
    programs,
    reading,
    observation_term,
    depends,
});
encoded_record!(Depends { family, pool, construction, ancestors, sources, tick_zero, ambiguous });
encoded_record!(JointFactor { declared_by, claims, observation, allowed, authorities });
encoded_record!(LoweredWall { clause, edge, coords, predicate, authority });
encoded_choice!(Unlowered {
    0 => WordObservation,
    1 => ForeignInput(f0),
    2 => UnwrittenSlot(f0),
    3 => NotPiecewise(f0),
    4 => OneOutcome,
});

thread_local! {
    /// The programs of the lowering being read: a use of a program names its digest, which
    /// resolves only against the table the same bytes gave.
    static TABLE: RefCell<Option<BTreeMap<[u8; 32], Program>>> = const { RefCell::new(None) };
}

/// A lowering's program table, held while the rest of its bytes are read, and the table held
/// before it given back after.
struct Holding(Option<BTreeMap<[u8; 32], Program>>);

impl Holding {
    fn hold(table: BTreeMap<[u8; 32], Program>) -> Self {
        Self(TABLE.with(|t| t.borrow_mut().replace(table)))
    }
}

impl Drop for Holding {
    fn drop(&mut self) {
        let before = self.0.take();
        TABLE.with(|t| *t.borrow_mut() = before);
    }
}

thread_local! {
    /// While a System One root is written: every program a use names, so the root states each
    /// once, ahead of the uses ([`super::root`]).
    static COLLECTED: RefCell<Option<BTreeMap<[u8; 32], Program>>> = const { RefCell::new(None) };
}

/// What `write` returns, with every program it wrote a use of, by digest.
pub(super) fn collecting_programs<T>(write: impl FnOnce() -> T) -> (T, BTreeMap<[u8; 32], Program>) {
    let before = COLLECTED.with(|c| c.borrow_mut().replace(BTreeMap::new()));
    let written = write();
    let collected = COLLECTED.with(|c| std::mem::replace(&mut *c.borrow_mut(), before));
    let programs = collected.expect("collecting_programs holds the map it installed");
    (written, programs)
}

/// What `read` returns, every use of a program it reads resolved against `table`.
pub(super) fn holding_programs<T>(table: BTreeMap<[u8; 32], Program>, read: impl FnOnce() -> T) -> T {
    let _holding = Holding::hold(table);
    read()
}

/// A use of a program: its digest, read back as the program its lowering's table holds under
/// it. A digest the table lacks is refused, and so is a program read outside a lowering.
impl Encoded for Program {
    fn encode(&self, out: &mut Vec<u8>) {
        COLLECTED.with(|c| {
            if let Some(collected) = c.borrow_mut().as_mut() {
                collected.entry(*self.id()).or_insert_with(|| self.clone());
            }
        });
        self.id().encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let id = <[u8; 32]>::decode(input)?;
        match TABLE.with(|t| t.borrow().as_ref().and_then(|t| t.get(&id).cloned())) {
            Some(program) => Ok(program),
            None => malformed("Program"),
        }
    }
    fn form(form: &mut Form) {
        form.record(std::any::type_name::<Self>(), vec![("id", <[u8; 32]>::form)]);
    }
}

/// A lowering: first every program it names, once, as its digest and its graph, in the order
/// of their digests; then its lists, each use of a program written as its digest. Read back, a
/// table entry whose graph does not hash to its digest, one the lists never name, and a use
/// naming a digest the table lacks are each refused.
impl Encoded for LoweredJointRelation {
    fn encode(&self, out: &mut Vec<u8>) {
        let table: Vec<([u8; 32], Graph)> = self
            .programs()
            .into_iter()
            .map(|(id, program)| (id, program.graph().clone()))
            .collect();
        table.encode(out);
        self.coordinate_classes.encode(out);
        self.claims.encode(out);
        self.factors.encode(out);
        self.credal_factors.encode(out);
        self.walls.encode(out);
        self.credal_walls.encode(out);
        self.normative_programs.encode(out);
        self.unlowered.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let mut table = BTreeMap::new();
        for (id, graph) in Vec::<([u8; 32], Graph)>::decode(input)? {
            let program = Program::new(graph);
            if *program.id() != id || table.insert(id, program).is_some() {
                return malformed("a lowering's program table");
            }
        }
        let held: BTreeSet<[u8; 32]> = table.keys().copied().collect();
        let relation = {
            let _holding = Holding::hold(table);
            LoweredJointRelation {
                coordinate_classes: Encoded::decode(input)?,
                claims: Encoded::decode(input)?,
                factors: Encoded::decode(input)?,
                credal_factors: Encoded::decode(input)?,
                walls: Encoded::decode(input)?,
                credal_walls: Encoded::decode(input)?,
                normative_programs: Encoded::decode(input)?,
                unlowered: Encoded::decode(input)?,
            }
        };
        if relation.programs().into_keys().collect::<BTreeSet<_>>() != held {
            return malformed("a lowering's program table");
        }
        Ok(relation)
    }
    fn form(form: &mut Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![
                ("programs", Vec::<([u8; 32], Graph)>::form),
                ("coordinate_classes", BTreeMap::<CoordSpan, BTreeSet<CoordSpan>>::form),
                ("claims", Vec::<LoweredClaim>::form),
                ("factors", Vec::<JointFactor>::form),
                ("credal_factors", Vec::<JointFactor>::form),
                ("walls", Vec::<LoweredWall>::form),
                ("credal_walls", Vec::<LoweredWall>::form),
                ("normative_programs", Vec::<(ClauseId, String, Program)>::form),
                ("unlowered", Vec::<(CoordSpan, Unlowered)>::form),
            ],
        );
    }
}

/// A span's bytes, read back through [`ByteSpan::new`]: an empty or inverted span is refused.
impl Encoded for ByteSpan {
    fn encode(&self, out: &mut Vec<u8>) {
        self.start.encode(out);
        self.end.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let start = usize::decode(input)?;
        let end = usize::decode(input)?;
        match ByteSpan::new(start, end) {
            Ok(span) => Ok(span),
            Err(_) => malformed("ByteSpan"),
        }
    }
    fn form(form: &mut Form) {
        form.record(std::any::type_name::<Self>(), vec![("start", usize::form), ("end", usize::form)]);
    }
}

/// A coordinate's span, read back through [`CoordSpan::new`]: a span of no layer is refused.
impl Encoded for CoordSpan {
    fn encode(&self, out: &mut Vec<u8>) {
        // Exactly the bytes the text encodes to as a String, so the wire is unchanged.
        String::from(&self.layer).encode(out);
        self.bytes.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let layer = String::decode(input)?;
        let bytes = ByteSpan::decode(input)?;
        match CoordSpan::new(layer, bytes) {
            Ok(span) => Ok(span),
            Err(_) => malformed("CoordSpan"),
        }
    }
    fn form(form: &mut Form) {
        form.record(std::any::type_name::<Self>(), vec![("layer", String::form), ("bytes", ByteSpan::form)]);
    }
}

/// A clause's span, read back through [`ClauseId::new`]: a clause of no layer is refused.
impl Encoded for ClauseId {
    fn encode(&self, out: &mut Vec<u8>) {
        // Exactly the bytes the text encodes to as a String, so the wire is unchanged.
        String::from(&self.layer).encode(out);
        self.bytes.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let layer = String::decode(input)?;
        let bytes = ByteSpan::decode(input)?;
        match ClauseId::new(layer, bytes) {
            Ok(clause) => Ok(clause),
            Err(_) => malformed("ClauseId"),
        }
    }
    fn form(form: &mut Form) {
        form.record(std::any::type_name::<Self>(), vec![("layer", String::form), ("bytes", ByteSpan::form)]);
    }
}

/// An operator of a fixing: its name and its parameters.
type OperatorWire = ((Vec<u8>, Vec<u8>), BTreeMap<(Vec<u8>, Vec<u8>), ParamValue>);

/// A listing's fixing and what establishes it: the series, each operator by its name and
/// parameters, and the basis.
impl Encoded for ReadFixing {
    fn encode(&self, out: &mut Vec<u8>) {
        self.fixing.series.encode(out);
        let operators: Vec<OperatorWire> = self
            .fixing
            .operators
            .iter()
            .map(|o| (o.op.clone(), o.params.clone()))
            .collect();
        operators.encode(out);
        self.basis.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        let series = PublishedSeries::decode(input)?;
        let operators = Vec::<OperatorWire>::decode(input)?
            .into_iter()
            .map(|(op, params)| Operator { op, params })
            .collect();
        let basis = Option::<WallAuthority>::decode(input)?;
        Ok(ReadFixing {
            fixing: Fixing { series, operators },
            basis,
        })
    }
    fn form(form: &mut Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![
                ("series", PublishedSeries::form),
                ("operators", Vec::<OperatorWire>::form),
                ("basis", Option::<WallAuthority>::form),
            ],
        );
    }
}

encoded_record!(TickWatch { known, waits, lagging, endpoints, constructions, mentioned });
encoded_record!(DecisionCensus {
    origin_cut, evict_ended, listings, unread, determinations, trials, untried, constructions,
    explained_constructions, unexplained_constructions, readings,
    without_program, unexplained, refuted_kinds, tick_frontier, watch
});

pub fn census_bytes(census: &DecisionCensus) -> Vec<u8> {
    let mut bytes = Vec::new();
    census.encode(&mut bytes);
    bytes
}

fn census_of(bytes: &[u8]) -> Result<DecisionCensus, String> {
    decode_all(bytes).map_err(|why| format!("semantic decision census: {why}"))
}

/// The forms a lowering and a change scope are written in: the catalog's `Lowered.relation` and
/// `Changes.replaced` are a [`LoweredJointRelation`], `Changes.removed` a set of [`ClauseId`].
pub fn forms() -> Forms {
    Forms::of(&[LoweredJointRelation::form, BTreeSet::<ClauseId>::form, DecisionCensus::form])
}

/// The digest of [`forms`]: what the catalog states as `form` beside the bytes.
pub fn form() -> [u8; 32] {
    forms().identity()
}

/// A lowering's bytes.
pub fn relation_bytes(relation: &LoweredJointRelation) -> Vec<u8> {
    let mut out = Vec::new();
    relation.encode(&mut out);
    out
}

/// A lowering read back from bytes written in `stated`'s form: refused by name unless that is
/// this build's form.
pub fn relation_of(bytes: &[u8], stated: &[u8; 32]) -> Result<LoweredJointRelation, String> {
    same_form(stated)?;
    decode_all(bytes).map_err(|why| format!("a lowering's bytes: {why}"))
}

/// A change scope's bytes: the clauses whose entries a holder drops before taking `replaced`.
pub fn scope_bytes(scope: &BTreeSet<ClauseId>) -> Vec<u8> {
    let mut out = Vec::new();
    scope.encode(&mut out);
    out
}

/// A change scope read back from bytes written in `stated`'s form.
pub fn scope_of(bytes: &[u8], stated: &[u8; 32]) -> Result<BTreeSet<ClauseId>, String> {
    same_form(stated)?;
    decode_all(bytes).map_err(|why| format!("a change scope's bytes: {why}"))
}

fn same_form(stated: &[u8; 32]) -> Result<(), String> {
    if *stated == form() {
        Ok(())
    } else {
        Err("a lowering written in another form than this build's".into())
    }
}

/// Digest the exact encoded rows and their source boundaries, with separate
/// domains for complete snapshots, projections and replacements.
pub fn publication_digest(
    from: Option<&SemanticCursor>,
    to: &SemanticCursor,
    complete: bool,
    schema: &[u8; 32],
    census: &[u8],
    removed: &[u8],
    relation: &[u8],
) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut header = Vec::new();
    from.copied().encode(&mut header);
    to.encode(&mut header);
    complete.encode(&mut header);
    let mut hash = Sha256::new();
    hash.update(b"semarb/semantic/1");
    hash.update(header);
    hash.update(schema);
    hash.update(u64::try_from(census.len()).expect("a length").to_le_bytes());
    hash.update(census);
    hash.update(u64::try_from(removed.len()).expect("a length").to_le_bytes());
    hash.update(removed);
    hash.update(relation);
    hash.finalize().into()
}

/// An indexed valuation projection paired with the verified evidence prefix.
pub struct Subscriber {
    cursor: SemanticCursor,
    census: DecisionCensus,
    publication: super::publication::Publication,
    /// The clauses every change taken since the last [`Subscriber::take_changed`] replaced;
    /// none after a whole snapshot, which replaced everything.
    changed: Option<BTreeSet<ClauseId>>,
}

impl Subscriber {
    pub fn cursor(&self) -> SemanticCursor {
        self.cursor
    }

    pub fn decision_census(&self) -> &DecisionCensus {
        &self.census
    }

    pub fn publication(&self) -> &super::publication::Publication {
        &self.publication
    }

    pub fn attach(
        reply: &CatalogReply,
        epoch: [u8; 32],
        next: u64,
        chain: [u8; 32],
    ) -> Result<Self, String> {
        let CatalogReply::Lowered { cursor, complete: true, digest, form, census, relation } = reply else {
            return Err("expected complete semantic snapshot".into());
        };
        if next == 0 || (cursor.epoch, cursor.next, cursor.chain) != (epoch, next, chain)
            || publication_digest(None, cursor, true, form, census, &[], relation) != *digest
        {
            return Err("semantic snapshot disagrees with evidence or digest".into());
        }
        Ok(Self {
            cursor: *cursor,
            census: census_of(census)?,
            publication: super::publication::Publication::attach(next, cursor.revision, relation_of(relation, form)?)?,
            changed: None,
        })
    }

    /// The clauses the changes taken since the last call replaced, for a holder that mirrors
    /// this publication; none where a whole snapshot replaced everything since.
    pub fn take_changed(&mut self) -> Option<BTreeSet<ClauseId>> {
        self.changed.replace(BTreeSet::new())
    }

    pub fn advance(
        &mut self,
        reply: &CatalogReply,
        next: u64,
        chain: [u8; 32],
    ) -> Result<(), String> {
        let CatalogReply::Changes { from, to, digest, form, census, removed, replaced } = reply else {
            return Err("expected semantic change".into());
        };
        if *from != self.cursor || to.epoch != from.epoch || to.next != next || to.chain != chain
            || (from.next == next && from.chain != chain)
            || publication_digest(Some(from), to, false, form, census, removed, replaced) != *digest
        {
            return Err("semantic continuation disagrees with evidence or digest".into());
        }
        let scope = scope_of(removed, form)?;
        let census = census_of(census)?;
        if next == from.next && census != self.census {
            return Err("conflicting census at the same receipt".into());
        }
        self.publication.advance(from.next, next, to.revision, &scope, relation_of(replaced, form)?)?;
        if let Some(changed) = &mut self.changed {
            changed.extend(scope);
        }
        self.census = census;
        self.cursor = *to;
        Ok(())
    }
}

/// What a catalog answers `FactorsSince` from: the scope of each take of System One's changes,
/// with the cut it was taken at, as many as it keeps. A client at a cut the log still reaches
/// gets the union of every scope taken after it, which [`LoweredJointRelation::replace`] brings
/// to the catalog's cut once lowered. A client at a cut before the log's horizon gets none, and
/// so the whole lowering.
pub struct ChangeLog {
    takes: VecDeque<(u64, BTreeSet<ClauseId>)>,
    horizon: u64,
    keep: usize,
}

impl ChangeLog {
    /// A log beginning at `cut`, the cut its whole lowering was taken at, keeping `keep` takes.
    pub fn new(cut: u64, keep: usize) -> Result<Self, String> {
        if keep == 0 {
            return Err("a change log that keeps no take".into());
        }
        Ok(Self {
            takes: VecDeque::new(),
            horizon: cut,
            keep,
        })
    }

    /// The scope taken at `cut`. Cuts only increase; the oldest take beyond `keep` leaves, and
    /// the horizon moves to its cut.
    pub fn record(&mut self, cut: u64, scope: BTreeSet<ClauseId>) -> Result<(), String> {
        let last = self.takes.back().map(|(c, _)| *c);
        if cut < self.horizon || last.is_some_and(|last| cut <= last) {
            return Err("a take at a cut the log is already past".into());
        }
        self.takes.push_back((cut, scope));
        while self.takes.len() > self.keep {
            if let Some((cut, _)) = self.takes.pop_front() {
                self.horizon = cut;
            }
        }
        Ok(())
    }

    /// Take System One's changes at `cut` into the catalog's own relation (`kept`, which
    /// [`SystemOne::lowered`] gave at the log's start) and record their scope. A claim's counts
    /// and fixing are stated beside the graph ([`SystemOne::state_current`]) and move without a
    /// clause changing, as settlements and ticks arrive. So the scope recorded is widened by the
    /// clauses of every claim, and of every factor, whose stated values moved, and a client
    /// that replaces what the scope names holds what the catalog holds.
    pub fn take(
        &mut self,
        one: &mut SystemOne,
        kept: &mut LoweredJointRelation,
        cut: u64,
    ) -> Result<(), String> {
        let scope = Self::update(one, kept)?;
        self.record(cut, scope)
    }

    /// Apply a change once whether the reader serves a bounded history or
    /// indexes each clause by its latest revision for the entire tape.
    pub fn update(
        one: &mut SystemOne,
        kept: &mut LoweredJointRelation,
    ) -> Result<BTreeSet<ClauseId>, String> {
        let (scope, changed) = one.take_changed()?;
        if !scope.is_empty() {
            kept.replace(&scope, changed);
        }
        Ok(scope)
    }

    /// Every clause changed after `cut`, where the log reaches back that far; none where `cut`
    /// is before its horizon.
    pub fn since(&self, cut: u64) -> Option<BTreeSet<ClauseId>> {
        if cut < self.horizon {
            return None;
        }
        let mut scope = BTreeSet::new();
        for (taken, clauses) in &self.takes {
            if *taken > cut {
                scope.extend(clauses.iter().cloned());
            }
        }
        Some(scope)
    }
}
