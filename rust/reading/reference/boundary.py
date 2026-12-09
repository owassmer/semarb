"""Read GLiNER2.5's reference score on spans of every archived encoder-check chunk.

Run with the published GLiNER2.5 implementation installed, offline.
Usage: boundary.py CHECKPOINT_DIR SOURCES_DIR ENCODER_REFERENCE OUT_FILE SEED

The encoder reference supplies the original draw and token states. Each span runs through the
checkpoint's explicit shared-pool span scorer, retaining every label logit. Sampling is only for
the parity measurement. The native scorer takes arbitrary span coordinates.
"""

from __future__ import annotations

import json
import random
import runpy
import sys
from pathlib import Path

import torch
from safetensors import safe_open
from safetensors.torch import save_file
from transformers import AutoTokenizer

from gliner2.configuration import BoundaryHeadSettings
from gliner2.models.boundary.model import BoundaryHead
from gliner2.processor import SchemaTransformer


def main() -> int:
    if len(sys.argv) != 6:
        print(__doc__, file=sys.stderr)
        return 2
    checkpoint, sources, reference, out = map(Path, sys.argv[1:5])
    seed = int(sys.argv[5])
    draw = random.Random(seed)
    torch.set_num_threads(2)
    config = json.loads((checkpoint / "config.json").read_text())
    settings = BoundaryHeadSettings(**config["boundary_head"])
    head = BoundaryHead(config["encoder_config"]["hidden_size"], settings,
                        build_candidate_states=True).eval()
    prefix = "boundary_head."
    with safe_open(checkpoint / "model.safetensors", framework="pt") as weights:
        head.load_state_dict({key.removeprefix(prefix): weights.get_tensor(key)
                              for key in weights.keys() if key.startswith(prefix)})
    processor = SchemaTransformer(tokenizer=AutoTokenizer.from_pretrained(str(checkpoint)),
                                  token_pooling=config["token_pooling"])
    # The encoder manifest serializes JSON object keys in sorted order. The model receives the
    # fixture's original ordered label schema, which the encoder harness declares.
    schema = runpy.run_path(str(Path(__file__).with_name("encoder.py")))["SCHEMA"]
    tensors = {}
    with safe_open(reference, framework="pt") as encoded, torch.no_grad():
        manifest = json.loads(encoded.metadata()["manifest"])
        for k, chunk in enumerate(manifest["draw"]):
            start, stop = chunk["words"]
            path = sources / chunk["file"]
            text = " ".join(path.read_text(encoding="utf-8").split()[start:stop])
            prepared = processor.transform_record(text, schema)
            hidden = encoded.get_tensor(f"hidden.{k}")
            assert prepared.input_ids == encoded.get_tensor(f"ids.{k}").tolist(), k
            words = hidden[prepared.text_word_first_positions].unsqueeze(0)
            prompts = hidden[prepared.schema_special_positions[0][1:]].unsqueeze(0)
            n, q = words.shape[1], prompts.shape[1]
            spans = {(0, 1), (n - 1, n), (0, n)}
            for _ in range(12):
                left = draw.randrange(n)
                spans.add((left, draw.randrange(left + 1, n + 1)))
            indices = torch.tensor(sorted(spans), dtype=torch.int64)
            scores = head.score_explicit_spans(
                words, torch.ones((1, n), dtype=torch.bool),
                prompts, torch.ones((1, q), dtype=torch.bool),
                indices[None, None].expand(1, q, -1, -1).contiguous(),
            )
            tensors[f"spans.{k}"] = indices
            tensors[f"logits.{k}"] = scores[0].transpose(0, 1).contiguous()
    save_file(tensors, str(out), metadata={"seed": str(seed), "weights": manifest["weights_sha256"]})
    print(f"{len(tensors) // 2} archived chunks scored")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
