//! The credal e-graph in a root's bytes (`super::super::root`). What a root leaves out is the
//! memo of rows each set of claims lowered to, keyed by the clause revisions it was found at:
//! empty, the next lowering searches every set again and finds the same rows.

use super::*;
use view::{encoded_choice, encoded_record};

encoded_record!(CredalEGraph { clause_work, factor_work, clauses, touching, venue, joined, revisions, revision, changed_clauses, changed_spans, changed_seeds, tracking; derived lowered_rows });
encoded_record!(Work { visited, invalidated, recomputed, unchanged, reused });
encoded_record!(CoordClasses { node, span, parent, size, least, next, unified, readers, free });
encoded_record!(HyperEdge { id, stratum, kind });
encoded_choice!(HyperEdgeKind {
    0 => CoordinateUnify { left, right, authority },
    1 => FactualObservation { coord, value },
    2 => SemanticWall { coords, predicate, authority },
    3 => NormativeBranch { coords, overrides, program },
    4 => NormativeReading { claim, construction, basis, coords, alternatives },
    5 => ResolutionFactor { claims, allowed, authority },
});
encoded_choice!(Fact {
    0 => Stated,
    1 => Written(f0),
    2 => Less(f0),
});

encoded_choice!(Stratum {
    0 => FactualRecord,
    1 => CorpusDeclaration,
    2 => DefinitionalEquality,
    3 => NormativeConsequence,
    4 => QueryHypothesis,
});
