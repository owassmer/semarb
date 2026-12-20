//! The credal e-graph in a root's bytes (`super::super::root`). What a root leaves out is the
//! memo of rows each set of claims lowered to, keyed by the clause revisions it was found at:
//! empty, the next lowering searches every set again and finds the same rows.

use super::*;
use view::{encoded_choice, encoded_record};

encoded_record!(CredalEGraph { clause_work, factor_work, clauses, touching, venue, joined, revisions, revision, changed_clauses, changed_spans, changed_seeds, tracking; derived lowered_rows });

impl CredalEGraph {
    pub(in crate::semantic) fn encode_stream(
        &self,
        out: &mut crate::semantic::root::RootSink<'_>,
    ) -> std::io::Result<()> {
        out.put(&self.clause_work)?;
        out.put(&self.factor_work)?;
        out.put_btree_map(&self.clauses)?;
        out.put_btree_map(&self.touching)?;
        out.put(&self.venue)?;
        out.put(&self.joined)?;
        out.put_btree_map(&self.revisions)?;
        out.put(&self.revision)?;
        out.put_btree_set(&self.changed_clauses)?;
        out.put_btree_set(&self.changed_spans)?;
        out.put_btree_set(&self.changed_seeds)?;
        out.put(&self.tracking)
    }
}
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
    6 => FactualWord { coord, word },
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
