"""Canonical Stage 3 Live Interface — ONE Single-Policy Execution Path, Zero Legacy Snipers.

Keeps package-level imports strictly acyclic (`auth` / `feeds` / `execution_state` lightweight;
`universal_executor` and `options_feed` exposed lazily via PEP 562 `__getattr__`).
"""

from __future__ import annotations

import importlib
from typing import Any

from .auth import (
    CoinbaseCDPSigner,
    CredentialBundle,
    ExecutionMode,
    KalshiSigner,
    PolymarketUSSigner,
    load_credentials,
)

_LAZY_EXPORTS: dict[str, tuple[str, str]] = {
    "DualOutcomeRiskEnvelope": ("semarb.live.execution_state", "DualOutcomeRiskEnvelope"),
    "ExecutionTruthLedger": ("semarb.live.execution_state", "ExecutionTruthLedger"),
    "OrderLifecycleState": ("semarb.live.execution_state", "OrderLifecycleState"),
    "compute_dual_outcome_risk": ("semarb.live.execution_state", "compute_dual_outcome_risk"),
    "parse_exchange_order_state": ("semarb.live.execution_state", "parse_exchange_order_state"),
    "AssetPriceTerms": ("semarb.live.feeds", "AssetPriceTerms"),
    "CoinbaseFeed": ("semarb.live.feeds", "CoinbaseFeed"),
    "KalshiFeed": ("semarb.live.feeds", "KalshiFeed"),
    "LiveBookSnapshot": ("semarb.live.feeds", "LiveBookSnapshot"),
    "LiveClarification": ("semarb.live.feeds", "LiveClarification"),
    "LiveIndexTick": ("semarb.live.feeds", "LiveIndexTick"),
    "LiveTradePrint": ("semarb.live.feeds", "LiveTradePrint"),
    "PolymarketIntlSignalFeed": ("semarb.live.feeds", "PolymarketIntlSignalFeed"),
    "PolymarketUSFeed": ("semarb.live.feeds", "PolymarketUSFeed"),
    "kalshi_fee_adjusted_ladder": ("semarb.live.feeds", "kalshi_fee_adjusted_ladder"),
    "kalshi_taker_fee_per_contract": ("semarb.live.feeds", "kalshi_taker_fee_per_contract"),
    "pmus_fee_adjusted_ladder": ("semarb.live.feeds", "pmus_fee_adjusted_ladder"),
    "CrossAssetMarketDataFeed": ("semarb.live.options_feed", "CrossAssetMarketDataFeed"),
    "LiveOptionChainESReport": ("semarb.live.options_feed", "LiveOptionChainESReport"),
    "LIVE_ARM_TOKEN": ("semarb.live.universal_executor", "LIVE_ARM_TOKEN"),
    "ActiveRFQQuoteState": ("semarb.live.universal_executor", "ActiveRFQQuoteState"),
    "CausalSingleBankrollArmReport": ("semarb.live.universal_executor", "CausalSingleBankrollArmReport"),
    "CausalSingleBankrollReplayReport": ("semarb.live.universal_executor", "CausalSingleBankrollReplayReport"),
    "ExchangeReconciliationSnapshot": ("semarb.live.universal_executor", "ExchangeReconciliationSnapshot"),
    "LiveRiskController": ("semarb.live.universal_executor", "LiveRiskController"),
    "MonetaryScoreboard": ("semarb.live.universal_executor", "MonetaryScoreboard"),
    "ParsedV2OrderResponse": ("semarb.live.universal_executor", "ParsedV2OrderResponse"),
    "PolicyExecutionReceipt": ("semarb.live.universal_executor", "PolicyExecutionReceipt"),
    "RFQQuoteLifecycleState": ("semarb.live.universal_executor", "RFQQuoteLifecycleState"),
    "RestingPassiveOrder": ("semarb.live.universal_executor", "RestingPassiveOrder"),
    "Rule53nComplianceGuard": ("semarb.live.universal_executor", "Rule53nComplianceGuard"),
    "Rule53nComplianceViolation": ("semarb.live.universal_executor", "Rule53nComplianceViolation"),
    "UniversalExecutionEngine": ("semarb.live.universal_executor", "UniversalExecutionEngine"),
    "build_kalshi_v2_order_payload": ("semarb.live.universal_executor", "build_kalshi_v2_order_payload"),
    "build_pmus_rfq_quote_payload": ("semarb.live.universal_executor", "build_pmus_rfq_quote_payload"),
    "build_pmus_v2_order_payload": ("semarb.live.universal_executor", "build_pmus_v2_order_payload"),
    "parse_pmus_v2_order_response": ("semarb.live.universal_executor", "parse_pmus_v2_order_response"),
    "run_causal_single_bankroll_replay": ("semarb.live.universal_executor", "run_causal_single_bankroll_replay"),
}


def __getattr__(name: str) -> Any:
    if name in _LAZY_EXPORTS:
        mod_name, attr = _LAZY_EXPORTS[name]
        mod = importlib.import_module(mod_name)
        return getattr(mod, attr)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = [
    "CoinbaseCDPSigner",
    "CredentialBundle",
    "ExecutionMode",
    "KalshiSigner",
    "PolymarketUSSigner",
    "load_credentials",
    *sorted(_LAZY_EXPORTS.keys()),
]
