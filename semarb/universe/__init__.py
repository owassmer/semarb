"""Stage 1 Universal Multi-Category, Multi-Asset & External-Rulebook Ingestion (`semarb.universe`).

Strictly read-only ingestion + zero-proxy `s1_seam` compilation + SQLite shadow tape benchmark
spanning ALL Polymarket US & Kalshi categories, 94 PMUS official CFTC product-terms PDFs, live
PMUS customer RFQs, US OPRA model-free digital surfaces, SEC EDGAR filings, FRED macro/Treasury
series, NOAA/NWS weather stations, and PM_INTL non-executable clarifications.
"""

from semarb.universe.ingestor import UniversalMarketIngestor, UniverseStateTracker
from semarb.universe.models import (
    CatalogCoverageCertificate,
    ExternalSignalRecord,
    KALSHI_EMPIRICAL_FEES,
    LiveRFQLeg,
    LiveRFQObservation,
    OPRACrossAssetSnapshot,
    OPRADigitalBound,
    PMUS_EMPIRICAL_FEES,
    PM_INTL_NON_EXEC_FEES,
    PublicRFQTradePrint,
    RulebookDocument,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    VenueFeeSchedule,
    is_event_cardinality_certified,
    sha256_canonical,
    sound_ladder_has_monotone_violation,
    sound_me_event_has_potential_surplus,
)
from semarb.universe.rulebooks import (
    DEFAULT_FRED_SERIES,
    DEFAULT_NOAA_STATIONS,
    DEFAULT_OPRA_UNDERLYINGS,
    DEFAULT_SEC_CIKS,
    FREDMacroIngestor,
    NOAANWSIngestor,
    OPRACrossAssetSurfaceIngestor,
    PMUSProductTermsRegistry,
    SECEdgarIngestor,
    build_kalshi_rulebook_doc,
    compute_model_free_digital_bounds_from_puts,
    parse_pmus_product_terms_text,
)
from semarb.universe.seam_compiler import (
    CompiledClusterBundle,
    LiveRFQAnalysis,
    UniversalSeamCompiler,
    analyze_live_rfq,
    build_opra_price_law_constraints,
)
from semarb.universe.settlement_bindings import (
    SettlementBound,
    listing_fingerprint,
    load_settlement_bounds,
)
from semarb.universe.shadow_runner import (
    ClusterAuditRow,
    UniversalShadowReport,
    UniversalShadowTapeStore,
    evaluate_universal_snapshot,
    run_live_shadow_pass,
)

__all__ = [
    "CatalogCoverageCertificate",
    "ClusterAuditRow",
    "CompiledClusterBundle",
    "DEFAULT_FRED_SERIES",
    "DEFAULT_NOAA_STATIONS",
    "DEFAULT_OPRA_UNDERLYINGS",
    "DEFAULT_SEC_CIKS",
    "ExternalSignalRecord",
    "FREDMacroIngestor",
    "KALSHI_EMPIRICAL_FEES",
    "LiveRFQAnalysis",
    "LiveRFQLeg",
    "LiveRFQObservation",
    "NOAANWSIngestor",
    "OPRACrossAssetSnapshot",
    "OPRACrossAssetSurfaceIngestor",
    "OPRADigitalBound",
    "PMUSProductTermsRegistry",
    "PMUS_EMPIRICAL_FEES",
    "PM_INTL_NON_EXEC_FEES",
    "PublicRFQTradePrint",
    "RulebookDocument",
    "SECEdgarIngestor",
    "SettlementBound",
    "UniversalEvent",
    "UniversalMarket",
    "UniversalMarketIngestor",
    "UniversalSeamCompiler",
    "UniversalShadowReport",
    "UniversalShadowTapeStore",
    "UniversalSnapshot",
    "UniverseStateTracker",
    "VenueFeeSchedule",
    "analyze_live_rfq",
    "build_kalshi_rulebook_doc",
    "build_opra_price_law_constraints",
    "compute_model_free_digital_bounds_from_puts",
    "evaluate_universal_snapshot",
    "is_event_cardinality_certified",
    "listing_fingerprint",
    "load_settlement_bounds",
    "parse_pmus_product_terms_text",
    "run_live_shadow_pass",
    "sha256_canonical",
    "sound_ladder_has_monotone_violation",
    "sound_me_event_has_potential_surplus",
]
