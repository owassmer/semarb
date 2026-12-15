//! System One's lowering on the catalog socket: the bytes `view::custody::CatalogReply::Lowered`
//! and `Changes` carry, in `view::encoding`'s form, with the digest of that form ([`form`]), so a
//! reader built on another form refuses them by name instead of misreading them. And the log a
//! catalog answers `FactorsSince` from ([`ChangeLog`]): a client holding the lowering at one cut
//! is brought to the catalog's by the clauses that changed since, as
//! [`LoweredJointRelation::replace`] takes them.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use exact::schema::ParamValue;
use view::encoding::{decode_all, malformed, Encoded, Form, Forms, Input, Malformed};
use view::terms::{Fixing, Operator, PublishedSeries};
use view::{encoded_choice, encoded_record};

use crate::formula::{Clock, Difference, Flow, FlowKey, Graph, Requirement};
use crate::semantic::egraph::{
    Allowed, ClaimKey, ClauseId, CoordSpan, CredalAlternative, JointFactor, LoweredClaim,
    LoweredJointRelation, LoweredReading, LoweredWall, NormativeOutcome, Unlowered, WallAuthority,
};
use crate::semantic::graph::ByteSpan;
use crate::semantic::live::SystemOne;
use crate::semantic::observed::ReadFixing;

/// What the fold states on a claim beside the graph: its basis, counts included, and its fixing.
type Stated = (Option<WallAuthority>, Option<(Fixing, Option<WallAuthority>)>);

fn stated(claim: &LoweredClaim) -> Stated {
    (
        claim.basis.clone(),
        claim
            .observation_term
            .as_ref()
            .map(|t| (t.fixing.clone(), t.basis.clone())),
    )
}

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
});
encoded_record!(JointFactor { declared_by, claims, observation, allowed, authorities });
encoded_record!(LoweredWall { clause, edge, coords, predicate, authority });
encoded_choice!(Unlowered {
    0 => WordObservation,
    1 => ForeignInput(f0),
    2 => UnwrittenSlot(f0),
    3 => NotPiecewise(f0),
    4 => OneOutcome,
});
encoded_record!(LoweredJointRelation {
    coordinate_classes,
    claims,
    factors,
    credal_factors,
    walls,
    credal_walls,
    normative_programs,
    unlowered,
});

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
        self.layer.encode(out);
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
        self.layer.encode(out);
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

/// The forms a lowering and a change scope are written in: the catalog's `Lowered.relation` and
/// `Changes.replaced` are a [`LoweredJointRelation`], `Changes.removed` a set of [`ClauseId`].
pub fn forms() -> Forms {
    Forms::of(&[LoweredJointRelation::form, BTreeSet::<ClauseId>::form])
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
        let (mut scope, changed) = one.take_changed()?;
        kept.replace(&scope, changed);
        let claims_before: BTreeMap<ClaimKey, Stated> =
            kept.claims.iter().map(|c| (c.claim.clone(), stated(c))).collect();
        let factors_before: Vec<Vec<WallAuthority>> = kept
            .factors
            .iter()
            .chain(&kept.credal_factors)
            .map(|f| f.authorities.clone())
            .collect();
        one.state_current(kept);
        let clause_of: BTreeMap<&ClaimKey, &ClauseId> =
            kept.claims.iter().map(|c| (&c.claim, &c.clause)).collect();
        for claim in &kept.claims {
            if claims_before.get(&claim.claim) != Some(&stated(claim)) {
                scope.insert(claim.clause.clone());
            }
        }
        for (factor, before) in kept.factors.iter().chain(&kept.credal_factors).zip(&factors_before) {
            if factor.authorities != *before {
                match &factor.declared_by {
                    Some(clause) => {
                        scope.insert(clause.clone());
                    }
                    None => {
                        for claim in &factor.claims {
                            if let Some(clause) = clause_of.get(claim) {
                                scope.insert((*clause).clone());
                            }
                        }
                    }
                }
            }
        }
        self.record(cut, scope)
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
