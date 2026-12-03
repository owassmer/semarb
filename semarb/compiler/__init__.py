"""Wave 2C universal cross-domain rulebook IR, N4 compiler, governance workspace, and active disagreement engine.

Compiles structured rulebooks from prediction markets AND external domains
(ISDA credit derivatives, SEC/M&A covenants, exchange settlement manuals,
statutory/regulatory XML amendments, official statistical oracle calendars)
into exact ``N4`` normative verdicts, ``SemanticFactorGraph`` world spaces,
and executable ``ClashMarket`` instances.
"""

from .compile import (
    CompilationReceipt,
    CompiledContract,
    GovernanceWorkspace,
    InvalidationReceipt,
    RulebookCompiler,
)
from .corpus import (
    AnchoredClauseExample,
    ClauseArchetype,
    ContractSlotSpec,
    ExternalDomain,
    NovelMarketScenario,
    build_cross_domain_corpus,
    build_novel_unforeseen_markets,
    compile_archetype_program,
)
from .disagreement import (
    CredibleSetAudit,
    DisagreementReport,
    EquivalenceResult,
    SourceInquiryTicket,
    analyze_interpretation_disagreement,
    check_program_equivalence,
    screen_candidate_beam,
)
from .ir import (
    AmendmentAction,
    AmendmentPatch,
    AtomOp,
    AtomPred,
    ClauseExpr,
    ClauseKind,
    ContractProgram,
    FactVar,
    FactVarKind,
    OracleSpec,
    RuleSection,
)
from .parser import (
    CrossDomainRuleExtractor,
    ExtractorMetrics,
    ParsedClauseProposal,
)

__all__ = [
    "FactVarKind",
    "FactVar",
    "AtomOp",
    "AtomPred",
    "ClauseKind",
    "ClauseExpr",
    "OracleSpec",
    "RuleSection",
    "AmendmentAction",
    "AmendmentPatch",
    "ContractProgram",
    "CompiledContract",
    "CompilationReceipt",
    "InvalidationReceipt",
    "RulebookCompiler",
    "GovernanceWorkspace",
    "EquivalenceResult",
    "SourceInquiryTicket",
    "DisagreementReport",
    "CredibleSetAudit",
    "check_program_equivalence",
    "analyze_interpretation_disagreement",
    "screen_candidate_beam",
    "ExternalDomain",
    "ClauseArchetype",
    "ContractSlotSpec",
    "AnchoredClauseExample",
    "NovelMarketScenario",
    "compile_archetype_program",
    "build_cross_domain_corpus",
    "build_novel_unforeseen_markets",
    "ParsedClauseProposal",
    "ExtractorMetrics",
    "CrossDomainRuleExtractor",
]
