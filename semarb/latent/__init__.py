"""Learned primal-dual proposers, basis routers, universal latent world-model & both-sides controller.

Includes both Wave 2B exact-certificate proposers (`RecurrentBracketProposer`,
`LearnedRefinementSelector`, `LearnedBasisRouter`) and Stage 2 universal category-agnostic
cross-venue/cross-asset/external-rulebook discovery + both-sides `VoI_C` controller
(`UniversalLatentWorldModel`, `ATMSDecisionCache`, `UniversalBothSidesController`).
"""

from .cardinality_clash import (
    CardinalityEventSpec,
    HypersimplexFTAPResult,
    compile_cross_venue_clash_packet,
    compile_opra_anchored_packet,
    infer_legal_cardinality_k,
    is_event_cardinality_certified,
    solve_hypersimplex_ftap,
)
from .controller import (
    ActionLegSpec,
    BothSidesDecision,
    ControllerCycleSummary,
    DecisionActionKind,
    UniversalBothSidesController,
)
from .datasets import (
    BracketInstance,
    RefinementInstance,
    generate_clash_bracket_dataset,
    generate_refinement_dataset,
)
from .proposer import (
    BracketProposalResult,
    ProposerTrainingMetrics,
    RecurrentBracketProposer,
)
from .refiner import (
    LearnedRefinementSelector,
    RefinementSelectorMetrics,
)
from .router import (
    LearnedBasisRouter,
    RouterStatistics,
)
from .world_model import (
    ATMSDecisionCache,
    CachedCertificateEntry,
    CrossAssetOPRALink,
    CrossVenueClashCandidate,
    ExternalSignalLink,
    LatentDiscoveryReport,
    LatentEntityEncoder,
    UniversalLatentWorldModel,
)

__all__ = [
    "ATMSDecisionCache",
    "ActionLegSpec",
    "BothSidesDecision",
    "BracketInstance",
    "BracketProposalResult",
    "CachedCertificateEntry",
    "CardinalityEventSpec",
    "ControllerCycleSummary",
    "CrossAssetOPRALink",
    "CrossVenueClashCandidate",
    "DecisionActionKind",
    "ExternalSignalLink",
    "HypersimplexFTAPResult",
    "LatentDiscoveryReport",
    "LatentEntityEncoder",
    "LearnedBasisRouter",
    "LearnedRefinementSelector",
    "ProposerTrainingMetrics",
    "RecurrentBracketProposer",
    "RefinementInstance",
    "RefinementSelectorMetrics",
    "RouterStatistics",
    "UniversalBothSidesController",
    "UniversalLatentWorldModel",
    "compile_cross_venue_clash_packet",
    "compile_opra_anchored_packet",
    "generate_clash_bracket_dataset",
    "generate_refinement_dataset",
    "infer_legal_cardinality_k",
    "is_event_cardinality_certified",
    "solve_hypersimplex_ftap",
]
