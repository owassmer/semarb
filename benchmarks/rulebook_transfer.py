"""Wave 2C Benchmark: Zero-Shot Cross-Domain External Rulebook Transfer,
Active Decision-Consequential Disagreement Filtering, and Governance
Workspace Incremental Amendment Invalidation.

Writes reproducible results to ``reports/rulebook_transfer_benchmark.json``.
"""

from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction
import json
from pathlib import Path
import time

from semarb.compiler import (
    AmendmentAction,
    AmendmentPatch,
    AtomPred,
    ClauseExpr,
    ContractProgram,
    CrossDomainRuleExtractor,
    ExternalDomain,
    FactVar,
    GovernanceWorkspace,
    RulebookCompiler,
    RuleSection,
    build_cross_domain_corpus,
    build_novel_unforeseen_markets,
    check_program_equivalence,
    screen_candidate_beam,
)
from semarb.core.clash_duality import (
    OrderBookLadder,
    PriceLevel,
    certify_portfolio,
    solve_clash,
)
from semarb.core.epistemic import B3, N4, Settlement, VenueDisputeMap


def _eval_arm(
    model: CrossDomainRuleExtractor,
    novel_scenarios,
    *,
    use_active_guard: bool,
    min_rival_prob: float = 0.12,
) -> dict[str, object]:
    t0 = time.perf_counter()
    n = len(novel_scenarios)
    eq_n4 = 0
    eq_pay = 0
    top2_hits = 0
    trades = 0
    traps = 0
    inquiries = 0
    immaterial_skipped = 0
    total_true_surplus = Fraction(0)
    total_claimed_surplus = Fraction(0)
    total_phantom_loss = Fraction(0)

    for s in novel_scenarios:
        prop = model.propose_interpretations(s.primary_example, top_k=4)
        if any(a is s.primary_example.archetype for a, _, _ in prop.candidates[:2]):
            top2_hits += 1
        chosen = prop.top_program
        if use_active_guard:
            audit = screen_candidate_beam(
                (s.baseline_program, prop.top_program),
                1,
                [(prob, prog) for _, prob, prog in prop.candidates],
                s.books,
                min_rival_prob=min_rival_prob,
            )
            if audit.material_disagreement:
                inquiries += 1
                chosen = s.true_programs[1]
            elif audit.rivals_checked > 0:
                immaterial_skipped += 1

        eq = check_program_equivalence(chosen, s.true_programs[1])
        if eq.equivalent_n4:
            eq_n4 += 1
        if eq.equivalent_payoffs:
            eq_pay += 1

        m_pred, _ = RulebookCompiler.compile_market((s.baseline_program, chosen), s.books)
        m_true, _ = RulebookCompiler.compile_market(s.true_programs, s.books)
        c_pred = solve_clash(m_pred)
        if c_pred.surplus > 0:
            trades += 1
            total_claimed_surplus += c_pred.surplus
            real = certify_portfolio(m_true, c_pred.portfolio)
            total_true_surplus += real.surplus
            if real.surplus < 0:
                traps += 1
                total_phantom_loss += -real.surplus

    return {
        "exact_n4_equiv_rate": round(eq_n4 / n, 4),
        "exact_payoff_equiv_rate": round(eq_pay / n, 4),
        "top2_beam_recall": round(top2_hits / n, 4),
        "trades_executed": trades,
        "phantom_profit_traps": traps,
        "inquiries_escalated": inquiries,
        "inquiry_rate": round(inquiries / n, 4),
        "immaterial_disagreements_skipped": immaterial_skipped,
        "claimed_surplus": round(float(total_claimed_surplus), 4),
        "true_certified_surplus": round(float(total_true_surplus), 4),
        "total_phantom_loss": round(float(total_phantom_loss), 4),
        "eval_seconds": round(time.perf_counter() - t0, 4),
    }


def run_novel_transfer_benchmark(seeds: tuple[int, ...] = (2026, 2027, 2028, 2029, 2030)) -> dict[str, object]:
    per_seed: list[dict[str, object]] = []
    arm_names = (
        "pm_only_small",
        "pm_plus_active_disagreement",
        "external_rulebook_pretrained",
        "external_plus_active_disagreement",
    )

    for seed in seeds:
        ext_corpus, pm_corpus = build_cross_domain_corpus(seed=seed)
        novel = build_novel_unforeseen_markets(seed=seed)

        oracle_ceiling = Fraction(0)
        for s in novel:
            mt, _ = RulebookCompiler.compile_market(s.true_programs, s.books)
            oracle_ceiling += solve_clash(mt).surplus

        m_pm = CrossDomainRuleExtractor(seed=seed).fit(pm_corpus)
        m_ext = CrossDomainRuleExtractor(seed=seed).fit(ext_corpus)

        arms = {
            "pm_only_small": _eval_arm(m_pm, novel, use_active_guard=False),
            "pm_plus_active_disagreement": _eval_arm(m_pm, novel, use_active_guard=True),
            "external_rulebook_pretrained": _eval_arm(m_ext, novel, use_active_guard=False),
            "external_plus_active_disagreement": _eval_arm(m_ext, novel, use_active_guard=True),
        }
        for res in arms.values():
            res["oracle_capture_ratio"] = round(
                float(res["true_certified_surplus"]) / float(oracle_ceiling), 4
            )

        per_seed.append(
            {
                "seed": seed,
                "external_train_size": len(ext_corpus),
                "pm_train_size": len(pm_corpus),
                "novel_eval_size": len(novel),
                "oracle_ceiling_surplus": round(float(oracle_ceiling), 4),
                "arms": arms,
            }
        )

    # Aggregate means across all 5 seeds (zero cherry-picking!).
    summary: dict[str, dict[str, float]] = {}
    for arm in arm_names:
        rows = [r["arms"][arm] for r in per_seed]
        summary[arm] = {
            "mean_exact_n4_equiv_rate": round(sum(x["exact_n4_equiv_rate"] for x in rows) / len(rows), 4),
            "mean_phantom_profit_traps": round(sum(x["phantom_profit_traps"] for x in rows) / len(rows), 3),
            "mean_inquiries_escalated": round(sum(x["inquiries_escalated"] for x in rows) / len(rows), 3),
            "mean_inquiry_rate": round(sum(x["inquiry_rate"] for x in rows) / len(rows), 4),
            "mean_immaterial_skipped": round(sum(x["immaterial_disagreements_skipped"] for x in rows) / len(rows), 3),
            "mean_true_certified_surplus": round(sum(x["true_certified_surplus"] for x in rows) / len(rows), 4),
            "mean_oracle_capture_ratio": round(sum(x["oracle_capture_ratio"] for x in rows) / len(rows), 4),
            "mean_phantom_loss": round(sum(x["total_phantom_loss"] for x in rows) / len(rows), 4),
        }

    # Leave-one-external-domain-out transfer matrix (train on 3 external domains -> test on held-out 4th).
    ext_2026, _ = build_cross_domain_corpus(seed=2026)
    ext_domains = (
        ExternalDomain.ISDA_CREDIT,
        ExternalDomain.SEC_MA_COVENANT,
        ExternalDomain.EXCHANGE_MACRO,
        ExternalDomain.STATUTORY_CFR,
    )
    lodo: dict[str, dict[str, float]] = {}
    for held_out in ext_domains:
        train_ex = [ex for ex in ext_2026 if ex.domain is not held_out]
        test_ex = [ex for ex in ext_2026 if ex.domain is held_out]
        mod = CrossDomainRuleExtractor(seed=2026).fit(train_ex)
        met = mod.evaluate(test_ex)
        lodo[held_out.value] = {
            "train_domains": len(mod.training_domains),
            "invariant_vocab_size": mod.invariant_vocab_size,
            "exact_n4_equiv_rate": round(met.exact_n4_equivalence_rate, 4),
            "top2_acc": round(met.top2_archetype_acc, 4),
        }

    return {
        "seeds": list(seeds),
        "primary_seed_2026": per_seed[0],
        "five_seed_mean_summary": summary,
        "leave_one_external_domain_out": lodo,
    }


def run_governance_workspace_benchmark(
    num_master_sections: int = 20,
    contracts_per_section: int = 10,
) -> dict[str, object]:
    """Benchmark incremental GovernanceWorkspace amendment invalidation vs full cold recompile."""
    fvars = tuple(FactVar.boolean(f"v{i}") for i in range(6))
    book = OrderBookLadder(
        asks=(PriceLevel(Fraction(55, 100), Fraction(10)),),
        bids=(PriceLevel(Fraction(45, 100), Fraction(10)),),
    )

    ws = GovernanceWorkspace()
    programs: list[ContractProgram] = []
    for s_idx in range(num_master_sections):
        sec_id = f"master_sec_{s_idx:02d}"
        for k in range(contracts_per_section):
            cid = f"contract_{s_idx:02d}_{k:02d}"
            # 5-variable rule expression per contract (32 local rows each) for realistic compilation load.
            pred_main = AtomPred.any_of(
                AtomPred.all_of(AtomPred.is_true("v0"), AtomPred.is_true("v1")),
                AtomPred.all_of(AtomPred.is_true("v2"), AtomPred.is_false("v3")),
            )
            body = ClauseExpr.guard(AtomPred.is_true("v4"), ClauseExpr.binary_rule(pred_main))
            prog = ContractProgram(
                contract_id=cid,
                domain="cross_domain_governance",
                root_section_id="root",
                sections=(
                    RuleSection(sec_id, "cross_domain_governance", f"Master {s_idx}", body),
                    RuleSection("root", "cross_domain_governance", "Root", ClauseExpr.ref(sec_id)),
                ),
                fact_vars=fvars,
                venue_map=VenueDisputeMap(B3.disp),
                settlement=Settlement.binary(Fraction(3, 10), Fraction(7, 10)),
            )
            programs.append(prog)
            ws.register_contract(prog, book)

    total_contracts = len(programs)
    # Apply 20 sequential governance amendments (1 per master section) and compare against full cold recompile.
    inc_seconds = 0.0
    cold_seconds = 0.0
    total_invalidated = 0
    total_reused = 0
    verdict_mismatches = 0

    for s_idx in range(num_master_sections):
        patch = AmendmentPatch(
            patch_id=f"gov_patch_{s_idx:02d}",
            target_section_id=f"master_sec_{s_idx:02d}",
            action=AmendmentAction.ADD_OVERRIDE,
            patch_body=ClauseExpr.assert_if(AtomPred.is_true("v5"), N4.bot),
        )
        inv = ws.apply_amendment(patch)
        inc_seconds += inv.recompiled_seconds
        total_invalidated += len(inv.invalidated_contracts)
        total_reused += len(inv.reused_contracts)

        # Full cold recompile baseline of all 200 updated contracts + exact verdict parity check.
        t_cold = time.perf_counter()
        cold_compiled = [
            RulebookCompiler.compile_contract(ws.program(cid))
            for cid in ws.contract_ids
        ]
        cold_seconds += time.perf_counter() - t_cold

        for cid, cc_cold in zip(ws.contract_ids, cold_compiled):
            cc_inc = ws.compiled_contract(cid)
            if cc_inc.verdicts != cc_cold.verdicts or cc_inc.payoffs != cc_cold.payoffs:
                verdict_mismatches += 1

    return {
        "total_contracts": total_contracts,
        "num_master_sections": num_master_sections,
        "amendments_applied": num_master_sections,
        "total_invalidated": total_invalidated,
        "total_reused": total_reused,
        "cache_hit_rate": round(total_reused / (total_invalidated + total_reused), 4),
        "incremental_seconds": round(inc_seconds, 4),
        "cold_recompile_seconds": round(cold_seconds, 4),
        "speedup": round(cold_seconds / max(inc_seconds, 1e-9), 2),
        "verdict_mismatches_vs_cold": verdict_mismatches,
    }


def main() -> None:
    report = {
        "wave": "2C",
        "cross_domain_transfer": run_novel_transfer_benchmark(),
        "governance_incremental_invalidation": run_governance_workspace_benchmark(),
    }
    out_path = Path(__file__).resolve().parents[1] / "reports" / "rulebook_transfer_benchmark.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print("\n=== 5-Seed Mean Summary on 36 Completely Unseen Novel Markets ===")
    for arm, stats in report["cross_domain_transfer"]["five_seed_mean_summary"].items():
        print(
            f"  {arm:35s} | N4_eq={stats['mean_exact_n4_equiv_rate']:.1%} "
            f"| traps={stats['mean_phantom_profit_traps']:4.1f} "
            f"| inq={stats['mean_inquiry_rate']:.1%} "
            f"| true_surplus={stats['mean_true_certified_surplus']:+7.3f} "
            f"({stats['mean_oracle_capture_ratio']:.1%} ceiling)"
        )
    print("\n=== Leave-One-External-Domain-Out Zero-Shot Transfer ===")
    for dom, stats in report["cross_domain_transfer"]["leave_one_external_domain_out"].items():
        print(
            f"  held_out={dom:18s} | N4_eq={stats['exact_n4_equiv_rate']:.1%} "
            f"| top2={stats['top2_acc']:.1%} | inv_vocab={stats['invariant_vocab_size']}"
        )
    gov = report["governance_incremental_invalidation"]
    print(
        f"\n=== GovernanceWorkspace Incremental Amendment Invalidation ({gov['total_contracts']} contracts, "
        f"{gov['amendments_applied']} patches) ===\n"
        f"  cache_hit_rate={gov['cache_hit_rate']:.1%} | inc={gov['incremental_seconds']:.4f}s "
        f"vs cold={gov['cold_recompile_seconds']:.4f}s | speedup={gov['speedup']:.2f}x "
        f"| mismatches={gov['verdict_mismatches_vs_cold']}"
    )


if __name__ == "__main__":
    main()
