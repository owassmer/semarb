"""Wave 2B learned primal-dual proposers, structural-refinement selectors, and basis routers.

Every learned module emits proposals that are rationalized and independently verified
by Wave 1/2A exact rational certificates (``verify_primal_dual_bracket``,
``verify_pricing_bound``, ``verify_certificate``). Learned predictions accelerate
discovery, pruning, structural refinement, and basis routing without ever weakening
exact rational soundness.
"""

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

__all__ = [
    "BracketInstance",
    "RefinementInstance",
    "generate_clash_bracket_dataset",
    "generate_refinement_dataset",
    "BracketProposalResult",
    "ProposerTrainingMetrics",
    "RecurrentBracketProposer",
    "LearnedRefinementSelector",
    "RefinementSelectorMetrics",
    "LearnedBasisRouter",
    "RouterStatistics",
]
