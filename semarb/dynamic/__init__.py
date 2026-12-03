"""Wave 3A Dynamic Filtration Arbitrage, Dated Calendar Funding, Combinatorial Market Making,
Sequential Legging, and Capital-Velocity Allocation.
"""

from .combinatorial_mm import (
    AllocationDecision,
    CapitalVelocityAllocator,
    CombinatorialMarketMaker,
    ExistingPosition,
    LeggingExecutionResult,
    LeggingPlan,
    OpportunityProposal,
    SequentialLegger,
    ShadowQuote,
)
from .dated_filtration import (
    CollateralMode,
    DatedArbitrageCertificate,
    DatedClashMarket,
    DatedInstrument,
    DynamicFiltrationCertificate,
    FactCollapseFiltration,
    FiltrationNode,
    VenueKind,
    solve_dated_clash,
    solve_dynamic_filtration,
    verify_dated_certificate,
    verify_dynamic_certificate,
)

__all__ = [
    "VenueKind",
    "CollateralMode",
    "DatedInstrument",
    "DatedClashMarket",
    "DatedArbitrageCertificate",
    "FiltrationNode",
    "FactCollapseFiltration",
    "DynamicFiltrationCertificate",
    "solve_dated_clash",
    "verify_dated_certificate",
    "solve_dynamic_filtration",
    "verify_dynamic_certificate",
    "ShadowQuote",
    "CombinatorialMarketMaker",
    "LeggingPlan",
    "LeggingExecutionResult",
    "SequentialLegger",
    "ExistingPosition",
    "OpportunityProposal",
    "AllocationDecision",
    "CapitalVelocityAllocator",
]
