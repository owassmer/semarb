"""Export strictly causal, cut-authenticated OOS forecasts over the ENTIRE issued population
from `PermittedTransitionBatch` JSONL exported by `rust/dataset`!

Closes every causality & censoring defect (`sierra-centre-a399a10.md` §1, Owen's "no arbitrary thresholds"):
- **ZERO stale pickle cache / duplicate parser:** loads strictly via `load_permitted_dataset(...)`;
- **NEVER backdates `t_pose_ns`:** stamps actual `issued_wall_ns` + explicit `observation_age_ns`
  (`issued_wall_ns - last_observation_wall_ns`) and `issued_cut_next`;
- **RETAINS ALL RIGHT-CENSORED OOS ROWS:** emits EVERY issued OOS posing including unresolved /
  right-censored / conflict rows with `"outcome_y": null` and explicit `"censoring_status"` so
  full-denominator censoring brackets are always reproducible from the exported JSONL;
- **ZERO hardcoded venue fees or simulated crossing slip:** attaches ONLY actual taped
  `AssertionContent::FillPosting` records when present (never fabricated simulated trades!).
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import mlx.core as mx
import numpy as np

from model.architecture import ArchSpec, ZStarModel
from model.permitted_dataset import (
    PermittedTrajectory,
    SemanticEncoderLike,
    entity_key_str,
    load_permitted_dataset,
)
from model.semantic_blocks import BgeSemanticBlockEncoder
from model.train_and_export import DEFAULT_OUT_DIR, evaluate_cohort_on_universe


def load_exported_model(bundle_dir: Path) -> ZStarModel:
    manifest = json.loads((bundle_dir / "manifest.json").read_text(encoding="utf-8"))
    w_flat = np.frombuffer((bundle_dir / "weights.bin").read_bytes(), dtype="<f4")
    spec = ArchSpec(**manifest["spec"])
    model = ZStarModel(spec=spec, seed=0)
    for tmeta in manifest["tensors"]:
        off = int(tmeta["offset_floats"])
        ln = int(tmeta["len_floats"])
        arr = w_flat[off : off + ln].reshape(tmeta["shape"])
        setattr(model, str(tmeta["name"]).replace(".", "_"), mx.array(arr))
    return model


def build_forecast_record(
    traj: PermittedTrajectory,
    p_law: float,
    p_minute_one: float,
) -> dict[str, Any]:
    """Build one cut-authenticated OOS forecast record retaining right-censored `outcome_y: null`
    and explicit `observation_age_ns` (ZERO simulated fees/slip!)."""
    rec: dict[str, Any] = {
        "posing_id": int(traj.posing_id),
        "query_id": traj.query_id,
        "issued_cut_next": int(traj.issued_cut_next),
        "issued_cut_digest": traj.issued_cut_digest,
        "issued_permitted_step": int(traj.issued_permitted_step),
        "t_pose_ns": int(traj.issued_wall_ns),
        "last_observation_wall_ns": (
            int(traj.last_observation_wall_ns)
            if traj.last_observation_wall_ns is not None
            else None
        ),
        "observation_age_ns": (
            int(traj.observation_age_ns) if traj.observation_age_ns is not None else None
        ),
        "entity_key": entity_key_str(traj.entity_key),
        "event_id": traj.event_cluster,
        "p_market": (
            round(float(traj.last_quoted_mid), 6) if traj.last_quoted_mid is not None else None
        ),
        "p_law": round(float(p_law), 6),
        "p_minute_one": round(float(p_minute_one), 6),
        "censoring_status": traj.censoring_status,
        "outcome_y": float(traj.outcome_y) if traj.outcome_y is not None else None,
        "outcome_cash": float(traj.outcome_cash) if traj.outcome_cash is not None else None,
        "assessment_evaluation_cut_next": traj.assessment_evaluation_cut_next,
        "n_semantic_blocks": int(traj.semantic_blocks.shape[0]),
        "recorded_fills": [
            {
                "fill_id": f.fill_id,
                "instrument_id": f.instrument_id,
                "side": f.side,
                "fill_price": f"{f.fill_price.numerator}/{f.fill_price.denominator}",
                "fill_qty": f"{f.fill_qty.numerator}/{f.fill_qty.denominator}",
                "fee_charged": f"{f.fee_charged.numerator}/{f.fee_charged.denominator}",
                "balance_delta": f"{f.balance_delta.numerator}/{f.balance_delta.denominator}",
                "currency": f.currency,
                "tape_cut_next": int(f.tape_cut_next),
            }
            for f in traj.recorded_fills
        ],
    }
    return rec


def export_oos_predictions_jsonl(
    *,
    export_jsonl_path: Path | str,
    selection_cut_next: int,
    bundle_dir: Path = DEFAULT_OUT_DIR,
    out_jsonl_path: Path | None = None,
    window_end_cut_next: int | None = None,
    encoder: SemanticEncoderLike | None = None,
) -> dict[str, Any]:
    model = load_exported_model(bundle_dir)
    enc = BgeSemanticBlockEncoder() if encoder is None else encoder
    ds = load_permitted_dataset(
        export_jsonl_path,
        enc,
        selection_cut_next=selection_cut_next,
        window_end_cut_next=window_end_cut_next,
        d_sem=model.spec.d_sem,
    )
    probs, m1_probs, _ = evaluate_cohort_on_universe(model, ds, ds.oos_all)

    rows: list[dict[str, Any]] = []
    n_resolved = 0
    n_censored = 0
    for traj, p, p_m1 in zip(ds.oos_all, probs, m1_probs):
        assert traj.issued_cut_next >= selection_cut_next, (
            f"Causal violation: issued_cut_next {traj.issued_cut_next} < selection_cut_next {selection_cut_next}"
        )
        rec = build_forecast_record(traj, p, p_m1)
        rows.append(rec)
        if traj.censoring_status == "right_censored":
            n_censored += 1
        else:
            n_resolved += 1

    target = out_jsonl_path if out_jsonl_path is not None else (bundle_dir / "oos_forecasts_full.jsonl")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(
        "\n".join(json.dumps(r) for r in rows) + ("\n" if rows else ""),
        encoding="utf-8",
    )

    return {
        "selection_cut_next": selection_cut_next,
        "window_end_cut_next": window_end_cut_next,
        "out_path": str(target),
        "total_issued": len(rows),
        "resolved_count": n_resolved,
        "right_censored_count": n_censored,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Export full issued OOS predictions (including right-censored outcome_y: null rows)"
    )
    parser.add_argument("--export-jsonl", required=True, type=Path)
    parser.add_argument("--selection-cut-next", required=True, type=int)
    parser.add_argument("--bundle-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--out-jsonl", type=Path, default=None)
    parser.add_argument("--window-end-cut-next", type=int, default=None)
    args = parser.parse_args()

    meta = export_oos_predictions_jsonl(
        export_jsonl_path=args.export_jsonl,
        selection_cut_next=args.selection_cut_next,
        bundle_dir=args.bundle_dir,
        out_jsonl_path=args.out_jsonl,
        window_end_cut_next=args.window_end_cut_next,
    )
    print(json.dumps(meta, indent=2), flush=True)


if __name__ == "__main__":
    main()
