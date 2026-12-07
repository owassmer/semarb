"""Lossless, variable-length pretrained semantic text backbone for `S_t` (ZERO hashed n-grams,
ZERO `max_blocks` truncation cap, ZERO live network HTTP I/O!).

1. Byte-exact lossless UTF-8 span chunker (`extract_utf8_block_spans`) matching
   `rust/reading/src/passage.rs::extract_block_spans` — every byte of arbitrarily long
   rulebooks, legal filings, prospectuses, and amendments is covered verbatim (late void,
   discretion, and escalation clauses are NEVER truncated!);
2. Pure-Python WordPiece tokenizer (`WordPieceTokenizer`) emitting unbounded variable-length
   token blocks covering 100% of tokens with zero `max_blocks` cap;
3. Native Apple Silicon Metal GPU (`mlx`) `bge-small-en-v1.5` (33M-param 12-layer BERT-small)
   encoder computing canonical `output_blocks_digest` and `transform_digest` byte-for-byte
   identical to `rust/latent/src/engine.rs::BoundSemanticBlocks`.

Taped `SystemOneReply` judgments enter strictly through `PermittedTransitionBatch` records
exported by `rust/dataset` (protocol workers in `wire`/`desk` own network I/O).
"""
from __future__ import annotations

import hashlib
import json
import struct
import time
import unicodedata
from dataclasses import dataclass
from pathlib import Path

import mlx.core as mx
import mlx.nn as nn
import numpy as np

def resolve_default_bge_dir() -> Path:
    """Resolve local `bge-small-en-v1.5` directory from `SEMARB_BGE_DIR` or repo-relative paths
    (ZERO hardcoded username/machine paths!)."""
    import os

    env_dir = os.environ.get("SEMARB_BGE_DIR")
    if env_dir:
        return Path(env_dir)
    repo_root = Path(__file__).resolve().parent.parent
    local = repo_root / "data/models/bge-small-en-v1.5"
    if local.exists():
        return local
    sibling = repo_root.parent / "semarb/data/models/bge-small-en-v1.5"
    if sibling.exists():
        return sibling
    return local


DEFAULT_BGE_DIR = resolve_default_bge_dir()


@dataclass(frozen=True)
class Utf8BlockSpan:
    """One lossless UTF-8 byte-span slice matching `rust/reading/src/passage.rs::Passage`."""

    start_byte: int
    end_byte: int
    text: str


def unitize_lossless_utf8(text: str) -> list[Utf8BlockSpan]:
    """Lossless zero-regex byte-span unitizer matching `reading::passage::unitize_lossless`.

    Splits along newline runs (`\\n+`) without dropping or altering a single byte:
    `"".join(s.text for s in unitize_lossless_utf8(text)) == text` always holds!
    """
    raw = text.encode("utf-8")
    if not raw:
        return []
    spans: list[Utf8BlockSpan] = []
    start = 0
    i = 0
    n = len(raw)
    while i < n:
        if raw[i] == 0x0A:
            end = i + 1
            while end < n and raw[end] == 0x0A:
                end += 1
            spans.append(Utf8BlockSpan(start, end, raw[start:end].decode("utf-8")))
            start = end
            i = end
        else:
            i += 1
    if start < n:
        spans.append(Utf8BlockSpan(start, n, raw[start:n].decode("utf-8")))
    return spans


def _is_utf8_char_boundary(raw: bytes, idx: int) -> bool:
    if idx == 0 or idx == len(raw):
        return True
    # UTF-8 continuation bytes have top two bits 10 (0x80..=0xBF).
    return (raw[idx] & 0xC0) != 0x80


def extract_utf8_block_spans(text: str, target_block_bytes: int = 512) -> list[Utf8BlockSpan]:
    """Lossless variable-length UTF-8 block span extractor with ZERO `max_blocks` cap!

    Exact byte-for-byte mirror of `rust/reading/src/passage.rs::extract_block_spans`:
    groups consecutive `unitize_lossless_utf8` spans up to `target_block_bytes` and splits
    any individual line exceeding `target_block_bytes` strictly on UTF-8 character boundaries.
    """
    if target_block_bytes <= 0:
        raise ValueError("extract_utf8_block_spans requires target_block_bytes > 0")
    raw = text.encode("utf-8")
    if not raw:
        return []

    unit_spans = unitize_lossless_utf8(text)
    blocks: list[Utf8BlockSpan] = []
    cur_start: int | None = None
    cur_end = 0

    for span in unit_spans:
        s, e = span.start_byte, span.end_byte
        length = e - s
        if length > target_block_bytes:
            if cur_start is not None:
                blocks.append(
                    Utf8BlockSpan(cur_start, cur_end, raw[cur_start:cur_end].decode("utf-8"))
                )
                cur_start = None
            pos = s
            while pos < e:
                next_end = min(pos + target_block_bytes, e)
                while next_end > pos and not _is_utf8_char_boundary(raw, next_end):
                    next_end -= 1
                if next_end == pos:
                    step = pos + 1
                    while step < e and not _is_utf8_char_boundary(raw, step):
                        step += 1
                    next_end = step
                blocks.append(Utf8BlockSpan(pos, next_end, raw[pos:next_end].decode("utf-8")))
                pos = next_end
        else:
            if cur_start is None:
                cur_start = s
                cur_end = e
            elif e - cur_start <= target_block_bytes:
                cur_end = e
            else:
                blocks.append(
                    Utf8BlockSpan(cur_start, cur_end, raw[cur_start:cur_end].decode("utf-8"))
                )
                cur_start = s
                cur_end = e

    if cur_start is not None:
        blocks.append(Utf8BlockSpan(cur_start, cur_end, raw[cur_start:cur_end].decode("utf-8")))
    return blocks


def compute_blocks_digest(blocks: np.ndarray) -> str:
    """Canonical SHA-256 hex digest matching `rust/latent/src/engine.rs::BoundSemanticBlocks::compute_blocks_digest`."""
    arr = np.ascontiguousarray(np.asarray(blocks, dtype="<f4"))
    if arr.ndim != 2 or arr.shape[0] == 0:
        raise ValueError(f"Expected non-empty 2D float32 block matrix, got shape {arr.shape}")
    if not np.all(np.isfinite(arr)):
        raise ValueError("Semantic blocks contain non-finite coordinates")
    h = hashlib.sha256()
    h.update(b"semarb/semantic_blocks/v1\0")
    h.update(struct.pack("<Q", int(arr.shape[0])))
    for row in arr:
        h.update(struct.pack("<Q", int(row.shape[0])))
        h.update(row.tobytes())
    return h.hexdigest()


def compute_transform_digest(
    encoder_digest_hex: str, payload_digest_hex: str, output_blocks_digest_hex: str
) -> str:
    """Canonical SHA-256 hex digest matching `BoundSemanticBlocks::compute_digest`."""
    h = hashlib.sha256()
    h.update(bytes.fromhex(encoder_digest_hex))
    h.update(bytes.fromhex(payload_digest_hex))
    h.update(bytes.fromhex(output_blocks_digest_hex))
    return h.hexdigest()


class WordPieceTokenizer:
    """Exact pure-Python WordPiece tokenizer loading HuggingFace `tokenizer.json` directly."""

    def __init__(self, tokenizer_json_path: Path) -> None:
        raw = json.loads(tokenizer_json_path.read_text(encoding="utf-8"))
        model = raw["model"]
        self.vocab: dict[str, int] = model["vocab"]
        self.unk_token: str = model.get("unk_token", "[UNK]")
        self.continuing_prefix: str = model.get("continuing_subword_prefix", "##")
        self.max_chars_per_word: int = int(model.get("max_input_chars_per_word", 100))
        self.cls_id: int = self.vocab["[CLS]"]
        self.sep_id: int = self.vocab["[SEP]"]
        self.pad_id: int = self.vocab["[PAD]"]
        self.unk_id: int = self.vocab[self.unk_token]

    @staticmethod
    def _basic_tokenize(text: str) -> list[str]:
        norm = unicodedata.normalize("NFD", text.lower())
        cleaned = "".join(ch for ch in norm if unicodedata.category(ch) != "Mn")
        tokens: list[str] = []
        buf: list[str] = []
        for ch in cleaned:
            cat = unicodedata.category(ch)
            if ch.isspace() or cat.startswith("Z") or cat.startswith("C"):
                if buf:
                    tokens.append("".join(buf))
                    buf = []
            elif cat.startswith("P") or cat.startswith("S"):
                if buf:
                    tokens.append("".join(buf))
                    buf = []
                tokens.append(ch)
            else:
                buf.append(ch)
        if buf:
            tokens.append("".join(buf))
        return tokens

    def _wordpiece(self, token: str) -> list[int]:
        if len(token) > self.max_chars_per_word:
            return [self.unk_id]
        ids: list[int] = []
        start = 0
        while start < len(token):
            end = len(token)
            matched_id: int | None = None
            while start < end:
                substr = token[start:end]
                if start > 0:
                    substr = self.continuing_prefix + substr
                if substr in self.vocab:
                    matched_id = self.vocab[substr]
                    break
                end -= 1
            if matched_id is None:
                return [self.unk_id]
            ids.append(matched_id)
            start = end
        return ids

    def encode_blocks(
        self,
        text: str,
        *,
        max_tokens_per_block: int = 128,
        stride: int = 96,
    ) -> list[list[int]]:
        """Split governing text into variable-length overlapping `[CLS] ... [SEP]` token blocks
        covering 100% of tokens with ZERO `max_blocks` cap!"""
        piece_ids: list[int] = []
        for tok in self._basic_tokenize(text):
            piece_ids.extend(self._wordpiece(tok))
        inner_cap = max(8, max_tokens_per_block - 2)
        if not piece_ids:
            return [[self.cls_id, self.sep_id]]
        blocks: list[list[int]] = []
        pos = 0
        step = max(1, min(stride, inner_cap))
        while pos < len(piece_ids):
            chunk = piece_ids[pos : pos + inner_cap]
            blocks.append([self.cls_id, *chunk, self.sep_id])
            if pos + inner_cap >= len(piece_ids):
                break
            pos += step
        return blocks

    def encode_lossless_span_blocks(
        self,
        text: str,
        *,
        target_block_bytes: int = 512,
        max_tokens_per_block: int = 128,
        stride: int = 96,
    ) -> tuple[list[Utf8BlockSpan], list[list[int]]]:
        """Extract lossless UTF-8 spans (matching `reading::passage::extract_block_spans`) and
        tokenize EVERY span completely into variable-length `[CLS] ... [SEP]` token blocks."""
        spans = extract_utf8_block_spans(text, target_block_bytes=target_block_bytes)
        if not spans:
            return [], [[self.cls_id, self.sep_id]]
        out_blocks: list[list[int]] = []
        for sp in spans:
            out_blocks.extend(
                self.encode_blocks(
                    sp.text, max_tokens_per_block=max_tokens_per_block, stride=stride
                )
            )
        return spans, out_blocks


def _iter_pb_fields(buf: bytes, start: int = 0, end: int | None = None):
    """Zero-dependency protobuf wire-format scanner extracting fp16 initializers from ONNX."""
    if end is None:
        end = len(buf)
    pos = start
    while pos < end:
        tag = 0
        shift = 0
        while True:
            b = buf[pos]
            pos += 1
            tag |= (b & 0x7F) << shift
            if not (b & 0x80):
                break
            shift += 7
        fnum, wtype = tag >> 3, tag & 7
        if wtype == 0:
            v = 0
            shift = 0
            while True:
                b = buf[pos]
                pos += 1
                v |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
            yield fnum, wtype, v
        elif wtype == 2:
            ln = 0
            shift = 0
            while True:
                b = buf[pos]
                pos += 1
                ln |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
            yield fnum, wtype, (pos, pos + ln)
            pos += ln
        elif wtype == 5:
            yield fnum, wtype, buf[pos : pos + 4]
            pos += 4
        elif wtype == 1:
            yield fnum, wtype, buf[pos : pos + 8]
            pos += 8
        else:
            raise ValueError(f"Unsupported protobuf wire type {wtype}")


def _load_bge_fp16_weights_to_mlx(onnx_path: Path) -> dict[str, mx.array]:
    """Load all 149 fp16 initializers from pinned `bge-small-en-v1.5/model_optimized.onnx` into MLX Metal GPU."""
    data = onnx_path.read_bytes()
    graph_span = None
    for fnum, wt, val in _iter_pb_fields(data):
        if fnum == 7 and wt == 2:
            graph_span = val
            break
    if graph_span is None:
        raise RuntimeError(f"Missing GraphProto in {onnx_path}")
    weights: dict[str, mx.array] = {}
    for fnum, wt, val in _iter_pb_fields(data, graph_span[0], graph_span[1]):
        if fnum == 5 and wt == 2:
            dims: list[int] = []
            dt = 0
            name = ""
            raw: bytes | None = None
            for tf, tw, tv in _iter_pb_fields(data, val[0], val[1]):
                if tf == 1 and tw == 0:
                    dims.append(int(tv))
                elif tf == 1 and tw == 2:
                    p0, p1 = tv
                    while p0 < p1:
                        v = 0
                        sh = 0
                        while True:
                            b = data[p0]
                            p0 += 1
                            v |= (b & 0x7F) << sh
                            if not (b & 0x80):
                                break
                            sh += 7
                        dims.append(v)
                elif tf == 2 and tw == 0:
                    dt = int(tv)
                elif tf == 8 and tw == 2:
                    name = data[tv[0] : tv[1]].decode("utf-8")
                elif tf == 9 and tw == 2:
                    raw = data[tv[0] : tv[1]]
            if raw is not None and dt == 10:
                weights[name] = mx.array(np.frombuffer(raw, dtype=np.float16).reshape(dims))
    return weights


def _mlx_bert_layernorm(x: mx.array, w: mx.array, b: mx.array) -> mx.array:
    xf = x.astype(mx.float32)
    m = mx.mean(xf, axis=-1, keepdims=True)
    v = mx.mean((xf - m) * (xf - m), axis=-1, keepdims=True)
    y = (xf - m) * mx.rsqrt(v + 1e-12)
    return (y * w.astype(mx.float32) + b.astype(mx.float32)).astype(mx.float16)


class BgeSemanticBlockEncoder:
    """Apple Silicon Metal GPU (`mlx`) `bge-small-en-v1.5` (33M-param 12-layer BERT-small) encoder.

    Produces unbounded variable-length `[K_i, 384]` float32 block matrices covering 100% of every
    admitted governing text with ZERO `max_blocks` cap, and exposes a pinned cryptographic
    `encoder_digest` matching `rust/latent/src/engine.rs::BoundSemanticBlocks`.
    """

    def __init__(self, model_dir: Path = DEFAULT_BGE_DIR) -> None:
        self.model_dir = Path(model_dir)
        tok_path = self.model_dir / "tokenizer.json"
        onnx_path = self.model_dir / "model_optimized.onnx"
        self.tokenizer = WordPieceTokenizer(tok_path)
        self._w = _load_bge_fp16_weights_to_mlx(onnx_path)
        self._cache: dict[tuple[str, int, int, int], np.ndarray] = {}
        h = hashlib.sha256()
        h.update(b"semarb/bge-small-en-v1.5/mlx-lossless-v1\0")
        h.update(hashlib.sha256(tok_path.read_bytes()).digest())
        h.update(hashlib.sha256(onnx_path.read_bytes()).digest())
        self.encoder_digest: str = h.hexdigest()

    def _forward_mlx(self, input_ids: mx.array, attn_mask: mx.array) -> mx.array:
        W = self._w
        B, L = input_ids.shape
        pos = mx.arange(L)[None, :]
        x = (
            W["embeddings.word_embeddings.weight"][input_ids]
            + W["embeddings.position_embeddings.weight"][pos]
            + W["embeddings.token_type_embeddings.weight"][0]
        )
        x = _mlx_bert_layernorm(
            x, W["embeddings.LayerNorm.weight"], W["embeddings.LayerNorm.bias"]
        )
        mask = ((1.0 - attn_mask.astype(mx.float32)) * -1e4).astype(mx.float16)[:, None, None, :]
        scale = float(1.0 / (32.0**0.5))
        for i in range(12):
            qkv = mx.matmul(x, W[f"Attention_{i}_qkv_weight"]) + W[f"Attention_{i}_qkv_bias"]
            q, k, v = mx.split(qkv, 3, axis=-1)
            q = q.reshape(B, L, 12, 32).transpose(0, 2, 1, 3)
            k = k.reshape(B, L, 12, 32).transpose(0, 2, 1, 3)
            v = v.reshape(B, L, 12, 32).transpose(0, 2, 1, 3)
            ctx = mx.fast.scaled_dot_product_attention(q, k, v, scale=scale, mask=mask)
            ctx = ctx.transpose(0, 2, 1, 3).reshape(B, L, 384)
            base_mm = 1536 + 13 * i
            h = (
                mx.matmul(ctx, W[f"onnx::MatMul_{base_mm}"])
                + W[f"encoder.layer.{i}.attention.output.dense.bias"]
            )
            x = _mlx_bert_layernorm(
                x + h,
                W[f"encoder.layer.{i}.attention.output.LayerNorm.weight"],
                W[f"encoder.layer.{i}.attention.output.LayerNorm.bias"],
            )
            ff = nn.gelu_approx(
                mx.matmul(x, W[f"onnx::MatMul_{base_mm + 1}"])
                + W[f"encoder.layer.{i}.intermediate.dense.bias"]
            )
            ff = (
                mx.matmul(ff, W[f"onnx::MatMul_{base_mm + 2}"])
                + W[f"encoder.layer.{i}.output.dense.bias"]
            )
            x = _mlx_bert_layernorm(
                x + ff,
                W[f"encoder.layer.{i}.output.LayerNorm.weight"],
                W[f"encoder.layer.{i}.output.LayerNorm.bias"],
            )
        cls = x[:, 0, :].astype(mx.float32)
        return cls / mx.maximum(mx.sqrt(mx.sum(cls * cls, axis=-1, keepdims=True)), 1e-8)

    def embed_token_blocks(self, block_id_lists: list[list[int]]) -> np.ndarray:
        """Run batched Metal GPU MLX forward pass and return L2-normalized `[N, 384]` float32 array."""
        if not block_id_lists:
            raise ValueError("embed_token_blocks requires non-empty blocks")
        max_len = max(len(b) for b in block_id_lists)
        n = len(block_id_lists)
        input_ids = np.full((n, max_len), self.tokenizer.pad_id, dtype=np.int32)
        attention_mask = np.zeros((n, max_len), dtype=np.int32)
        for i, seq in enumerate(block_id_lists):
            L = len(seq)
            input_ids[i, :L] = seq
            attention_mask[i, :L] = 1
        out = self._forward_mlx(mx.array(input_ids), mx.array(attention_mask))
        mx.eval(out)
        return np.array(out, dtype=np.float32)

    def encode_text_blocks(
        self,
        text: str,
        *,
        target_block_bytes: int = 512,
        max_tokens_per_block: int = 128,
        stride: int = 96,
    ) -> np.ndarray:
        """Return cached variable-length `[K, 384]` float32 semantic block matrix covering 100%
        of `text` (ZERO `max_blocks` cap!)."""
        payload_digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
        cache_key = (payload_digest, target_block_bytes, max_tokens_per_block, stride)
        cached = self._cache.get(cache_key)
        if cached is not None:
            return cached
        _, blocks = self.tokenizer.encode_lossless_span_blocks(
            text,
            target_block_bytes=target_block_bytes,
            max_tokens_per_block=max_tokens_per_block,
            stride=stride,
        )
        vecs = self.embed_token_blocks(blocks)
        self._cache[cache_key] = vecs
        return vecs

    def encode_many_texts(
        self,
        texts: list[str],
        *,
        target_block_bytes: int = 512,
        max_tokens_per_block: int = 128,
        stride: int = 96,
        batch_size: int = 256,
    ) -> dict[str, np.ndarray]:
        """Batch-encode arbitrarily long governing texts cleanly on Metal GPU with ZERO
        `max_blocks` truncation cap, deduplicating by exact UTF-8 SHA-256."""
        pending_spans: list[tuple[tuple[str, int, int, int], int, int]] = []
        flat_blocks: list[list[int]] = []
        seen_pending: set[tuple[str, int, int, int]] = set()

        for text in texts:
            payload_digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
            ckey = (payload_digest, target_block_bytes, max_tokens_per_block, stride)
            if ckey in self._cache or ckey in seen_pending:
                continue
            seen_pending.add(ckey)
            _, blocks = self.tokenizer.encode_lossless_span_blocks(
                text,
                target_block_bytes=target_block_bytes,
                max_tokens_per_block=max_tokens_per_block,
                stride=stride,
            )
            start = len(flat_blocks)
            flat_blocks.extend(blocks)
            pending_spans.append((ckey, start, len(flat_blocks)))

        if flat_blocks:
            t0 = time.perf_counter()
            all_vecs: list[np.ndarray] = []
            total = len(flat_blocks)
            for idx in range(0, total, batch_size):
                batch = flat_blocks[idx : idx + batch_size]
                all_vecs.append(self.embed_token_blocks(batch))
                done = min(total, idx + batch_size)
                if done == total or (done % 4096 < batch_size):
                    print(
                        f"  [BGE Metal GPU] {done}/{total} blocks ({time.perf_counter()-t0:.1f}s)",
                        flush=True,
                    )
            stacked = np.concatenate(all_vecs, axis=0)
            for ckey, start, end in pending_spans:
                self._cache[ckey] = stacked[start:end]

        result: dict[str, np.ndarray] = {}
        for t in texts:
            pd = hashlib.sha256(t.encode("utf-8")).hexdigest()
            result[pd] = self._cache[(pd, target_block_bytes, max_tokens_per_block, stride)]
        return result
