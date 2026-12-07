"""Real pretrained semantic text backbones for `S_t` (ZERO hashed n-grams!):
1. Local CoreML-accelerated `bge-small-en-v1.5` 33M-param transformer ONNX (`384`-d block vectors)
   with an exact pure-Python WordPiece tokenizer over `tokenizer.json`;
2. Desk-native hosted System One (`bison-1` / `groundhog-1`) client matching the Baseten
   `POST /v1/systemone` wire protocol with canonical request/reply SHA-256 digests and explicit
   spend authorization gate (NEVER logs or prints `BASETEN_API_KEY`).
"""
from __future__ import annotations

import hashlib
import json
import os
import unicodedata
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
import onnxruntime as ort

DEFAULT_BGE_DIR = Path("/Users/owenwassmer/dev/semarb/data/models/bge-small-en-v1.5")
SYSTEMONE_URL = "https://inference.baseten.co/v1/systemone"
SYSTEMONE_MODELS = {
    "bison": "decision-models/baseten-bison-latest",
    "groundhog": "decision-models/baseten-groundhog-latest",
}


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
        # Standard BERT/BGE uncased normalization: strip accents + split whitespace & punctuation.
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
        max_blocks: int = 4,
    ) -> list[list[int]]:
        """Split governing text into overlapping token blocks wrapped in `[CLS] ... [SEP]`."""
        piece_ids: list[int] = []
        for tok in self._basic_tokenize(text):
            piece_ids.extend(self._wordpiece(tok))
        inner_cap = max(8, max_tokens_per_block - 2)
        if not piece_ids:
            return [[self.cls_id, self.sep_id]]
        blocks: list[list[int]] = []
        pos = 0
        while pos < len(piece_ids) and len(blocks) < max_blocks:
            chunk = piece_ids[pos : pos + inner_cap]
            blocks.append([self.cls_id, *chunk, self.sep_id])
            if pos + inner_cap >= len(piece_ids):
                break
            pos += min(stride, inner_cap)
        return blocks


class BgeSemanticBlockEncoder:
    """CoreML-accelerated local `bge-small-en-v1.5` (33M-param transformer) block embedder.

    Produces real L2-normalized `384`-d transformer block representations (`K x 384`) cached by
    SHA-256 of the raw governing text bytes.
    """

    def __init__(self, model_dir: Path = DEFAULT_BGE_DIR) -> None:
        self.model_dir = Path(model_dir)
        self.tokenizer = WordPieceTokenizer(self.model_dir / "tokenizer.json")
        providers = [
            p
            for p in ("CoreMLExecutionProvider", "CPUExecutionProvider")
            if p in ort.get_available_providers()
        ]
        self.session = ort.InferenceSession(
            str(self.model_dir / "model_optimized.onnx"),
            providers=providers,
        )
        self._cache: dict[str, np.ndarray] = {}

    def embed_token_blocks(self, block_id_lists: list[list[int]]) -> np.ndarray:
        """Run batched ONNX forward pass and return L2-normalized `[N, 384]` float32 array."""
        if not block_id_lists:
            raise ValueError("embed_token_blocks requires non-empty blocks")
        max_len = max(len(b) for b in block_id_lists)
        n = len(block_id_lists)
        input_ids = np.full((n, max_len), self.tokenizer.pad_id, dtype=np.int64)
        attention_mask = np.zeros((n, max_len), dtype=np.int64)
        token_type_ids = np.zeros((n, max_len), dtype=np.int64)
        for i, seq in enumerate(block_id_lists):
            L = len(seq)
            input_ids[i, :L] = seq
            attention_mask[i, :L] = 1
        outputs = self.session.run(
            ["last_hidden_state"],
            {
                "input_ids": input_ids,
                "attention_mask": attention_mask,
                "token_type_ids": token_type_ids,
            },
        )
        cls_vecs = outputs[0][:, 0, :].astype(np.float32)
        norms = np.linalg.norm(cls_vecs, axis=1, keepdims=True)
        norms = np.maximum(norms, 1e-8)
        return cls_vecs / norms

    def encode_text_blocks(
        self,
        text: str,
        *,
        max_tokens_per_block: int = 128,
        max_blocks: int = 3,
    ) -> np.ndarray:
        """Return cached `[K, 384]` float32 semantic block matrix for `text`."""
        key = hashlib.sha256(text.encode("utf-8")).hexdigest()
        cached = self._cache.get(key)
        if cached is not None:
            return cached
        blocks = self.tokenizer.encode_blocks(
            text, max_tokens_per_block=max_tokens_per_block, max_blocks=max_blocks
        )
        vecs = self.embed_token_blocks(blocks)
        self._cache[key] = vecs
        return vecs

    def encode_many_texts(
        self,
        texts: list[str],
        *,
        max_tokens_per_block: int = 96,
        max_blocks: int = 2,
        batch_size: int = 32,
    ) -> dict[str, np.ndarray]:
        """Batch-encode many governing texts cleanly through CoreML ONNX, deduplicating by SHA-256."""
        pending_keys: list[str] = []
        pending_spans: list[tuple[str, int, int]] = []
        flat_blocks: list[list[int]] = []
        seen_pending: set[str] = set()

        for text in texts:
            key = hashlib.sha256(text.encode("utf-8")).hexdigest()
            if key in self._cache or key in seen_pending:
                continue
            seen_pending.add(key)
            blocks = self.tokenizer.encode_blocks(
                text, max_tokens_per_block=max_tokens_per_block, max_blocks=max_blocks
            )
            start = len(flat_blocks)
            flat_blocks.extend(blocks)
            pending_spans.append((key, start, len(flat_blocks)))
            pending_keys.append(key)

        if flat_blocks:
            all_vecs: list[np.ndarray] = []
            for idx in range(0, len(flat_blocks), batch_size):
                batch = flat_blocks[idx : idx + batch_size]
                all_vecs.append(self.embed_token_blocks(batch))
            stacked = np.concatenate(all_vecs, axis=0)
            for key, start, end in pending_spans:
                self._cache[key] = stacked[start:end]

        return {
            hashlib.sha256(t.encode("utf-8")).hexdigest(): self._cache[
                hashlib.sha256(t.encode("utf-8")).hexdigest()
            ]
            for t in texts
        }


@dataclass(frozen=True)
class RecordedSystemOneReply:
    model_slug: str
    deployment_version: str | None
    request_digest: str
    reply_digest: str
    answers: dict[str, Any]
    input_tokens: int


class DeskSystemOneClient:
    """Desk-native recorded client for hosted Baseten System One (`bison-1` / `groundhog-1`).

    Requires explicit `authorize_spend=True` for any live network request; reads `BASETEN_API_KEY`
    strictly at call time from environment or `~/dev/scenario-ledger/.env` without logging it.
    """

    def __init__(self, *, authorize_spend: bool = False, timeout_s: float = 60.0) -> None:
        self.authorize_spend = authorize_spend
        self.timeout_s = timeout_s

    @staticmethod
    def _load_api_key() -> str:
        val = os.environ.get("BASETEN_API_KEY")
        if val:
            return val.strip()
        env_path = Path.home() / "dev/scenario-ledger/.env"
        if env_path.exists():
            for line in env_path.read_text(encoding="utf-8").splitlines():
                s = line.strip()
                if s.startswith("BASETEN_API_KEY="):
                    return s.split("=", 1)[1].strip().strip('"').strip("'")
        raise RuntimeError("BASETEN_API_KEY not present in env or ~/dev/scenario-ledger/.env")

    def ask(
        self,
        model: str,
        state_text: str,
        questions: dict[str, dict[str, Any]],
    ) -> RecordedSystemOneReply:
        if not self.authorize_spend:
            raise PermissionError(
                "Hosted System One call refused: explicit authorize_spend=True required"
            )
        import httpx

        slug = SYSTEMONE_MODELS[model]
        body = {"model": slug, "state": state_text, "questions": questions}
        req_bytes = json.dumps(body, ensure_ascii=False, sort_keys=True).encode("utf-8")
        req_digest = hashlib.sha256(req_bytes).hexdigest()

        headers = {"Authorization": f"Bearer {self._load_api_key()}"}
        with httpx.Client(timeout=self.timeout_s) as client:
            resp = client.post(SYSTEMONE_URL, json=body, headers=headers)
            resp.raise_for_status()
            raw_reply = resp.content
            data = resp.json()
        usage = data.get("usage") or {}
        return RecordedSystemOneReply(
            model_slug=slug,
            deployment_version=resp.headers.get("x-baseten-model-version-id"),
            request_digest=req_digest,
            reply_digest=hashlib.sha256(raw_reply).hexdigest(),
            answers=data.get("answers") or {},
            input_tokens=int(usage.get("input_tokens") or usage.get("prompt_tokens") or 0),
        )
