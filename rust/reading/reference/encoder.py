"""GLiNER2.5's published reference implementation, run on chunks drawn at random from the archive, so
the Rust port in `rust/reading` can be checked against it (docs/SYSTEM_ONE.md section 7: each port is
checked against the model's own published reference implementation, on a random sample of the
archive's chunks).

Run with an interpreter that has the reference installed (gliner2, torch, transformers, safetensors),
isolated (`-I`), offline. Usage:

    encoder.py CHECKPOINT_DIR SOURCES_DIR OUT_FILE SEED SAMPLES LABELS_JSON

The draw, with random.Random(SEED), SAMPLES times: a file, uniformly among the files under
SOURCES_DIR that decode as UTF-8 and hold at least 64 whitespace-separated words; then a window of
16 to 384 of its words, its length and then its start uniform. The window's words, joined by single
spaces, are the chunk. A whitespace-separated word of the archive can be thousands of characters
(minified JSON), so where the processor's input for the window is longer than the encoder reads
(MAX_LEN tokens), the window is cut to its longest prefix of words that fits, and where not even
its first word fits, the draw is made again; the manifest records every cut and every redraw.

Each chunk goes through the reference processor (`SchemaTransformer.transform_record`) with the
schema below, and the reference encoder (`model.encoder`, Hugging Face's DebertaV2Model), every token
attended to. OUT_FILE (safetensors) holds, for chunk k, `ids.k` (I64 [n]), the processor's input ids,
and `hidden.k` (F32 [n, 768]), the encoder's last hidden state; and `buckets` (I64 [8191]), the
reference's `make_log_bucket_position(r, 256, 512)` for r from -4095 to 4095. Its metadata `manifest`
holds the seed, the draw (each file, its SHA-256 and the window), the schema, the weights' SHA-256,
and the versions of the reference's packages.
"""

from __future__ import annotations

import hashlib
import importlib.metadata
import json
import random
import sys
from pathlib import Path

import torch
from safetensors.torch import save_file
from transformers.models.deberta_v2.modeling_deberta_v2 import make_log_bucket_position

from gliner2.auto import AutoExtractor

MAX_LEN = 4096
SMALLEST_FILE = 64
WINDOW = (16, 384)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def documents(sources: Path) -> list[tuple[Path, list[str]]]:
    """Every file under `sources` that decodes as UTF-8 with at least SMALLEST_FILE words, in path order."""
    found = []
    for path in sorted(p for p in sources.rglob("*") if p.is_file()):
        try:
            words = path.read_text(encoding="utf-8").split()
        except UnicodeDecodeError:
            continue
        if len(words) >= SMALLEST_FILE:
            found.append((path, words))
    return found


def main() -> int:
    if len(sys.argv) != 7:
        print(__doc__, file=sys.stderr)
        return 2
    checkpoint, sources, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    seed, samples = int(sys.argv[4]), int(sys.argv[5])
    labels = json.loads(Path(sys.argv[6]).read_bytes())
    if (not isinstance(labels, list) or not labels
            or not all(isinstance(label, str) and label.strip() for label in labels)
            or len(set(labels)) != len(labels)):
        raise ValueError("supply distinct, nonempty span labels")
    schema = {"entities": {label: [] for label in labels}}
    torch.set_num_threads(4)
    model = AutoExtractor.from_pretrained(str(checkpoint))
    model.eval()
    pool = documents(sources)
    draw = random.Random(seed)
    tensors: dict[str, torch.Tensor] = {}
    drawn = []
    redrawn = []

    def ids_of(words: list[str]) -> list[int]:
        return list(model.processor.transform_record(" ".join(words), schema).input_ids)

    with torch.no_grad():
        for k in range(samples):
            while True:
                path, words = pool[draw.randrange(len(pool))]
                length = draw.randint(WINDOW[0], min(WINDOW[1], len(words)))
                start = draw.randint(0, len(words) - length)
                window = words[start : start + length]
                ids = ids_of(window)
                drawn_length = length
                if len(ids) > MAX_LEN:
                    # The longest prefix of the window whose input fits: inputs grow with words.
                    low, high = 0, length
                    while low < high:
                        middle = (low + high + 1) // 2
                        if len(ids_of(window[:middle])) <= MAX_LEN:
                            low = middle
                        else:
                            high = middle - 1
                    length = low
                    if length == 0:
                        redrawn.append({"chunk": k, "file": str(path.relative_to(sources)),
                                        "words": [start, start + drawn_length]})
                        continue
                    window = window[:length]
                    ids = ids_of(window)
                break
            input_ids = torch.tensor([ids], dtype=torch.long)
            mask = torch.ones_like(input_ids)
            hidden = model.encoder(input_ids=input_ids, attention_mask=mask).last_hidden_state[0]
            tensors[f"ids.{k}"] = input_ids[0].clone()
            tensors[f"hidden.{k}"] = hidden.to(torch.float32).contiguous().clone()
            drawn.append({"chunk": k, "file": str(path.relative_to(sources)), "sha256": sha256(path),
                          "words": [start, start + length], "drawn_words": drawn_length,
                          "tokens": len(ids)})
    relative = torch.arange(-(MAX_LEN - 1), MAX_LEN, dtype=torch.long)
    tensors["buckets"] = make_log_bucket_position(relative, 256, 512).to(torch.long).contiguous()
    versions = {name: importlib.metadata.version(name)
                for name in ("gliner2", "torch", "transformers", "tokenizers", "safetensors")}
    manifest = {"seed": seed, "samples": samples, "window": list(WINDOW), "max_len": MAX_LEN,
                "labels": labels,
                "schema": schema, "weights_sha256": sha256(checkpoint / "model.safetensors"),
                "versions": versions, "draw": drawn, "redrawn": redrawn}
    save_file(tensors, str(out), metadata={"manifest": json.dumps(manifest, sort_keys=True)})
    print(json.dumps({"out": str(out), "chunks": samples,
                      "tokens": [d["tokens"] for d in drawn], "versions": versions}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
