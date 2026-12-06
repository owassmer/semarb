"""Pinned local BGE passage encoder. Provision its files once with semarb-prepare-encoder."""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import sqlite3
import tempfile
from threading import Lock
import urllib.request

import numpy as np


REVISION = "aa8f8b060edb00e03bfdd08813a2949946c8ba55"
FILES = {
    "model_optimized.onnx": "51f1bd0addd6e859e42c2c8021a5e5461385bb676a649f4b269aa445449f2431",
    "tokenizer.json": "d241a60d5e8f04cc1b2b3e9ef7a4921b27bf526d9f6050ab90f9267a1f9e5c66",
}


def model_directory() -> Path:
    return Path(os.environ.get("SEMARB_SEMANTIC_MODEL_DIR", Path(__file__).resolve().parents[2]
                               / "data/models/bge-small-en-v1.5"))


def verify_file(path: Path, digest: str) -> None:
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != digest:
        raise ValueError(f"checkpoint digest mismatch for {path}")


def prepare() -> None:
    directory = model_directory()
    directory.mkdir(parents=True, exist_ok=True)
    for name, digest in FILES.items():
        path = directory / name
        if path.exists():
            verify_file(path, digest)
            continue
        url = f"https://huggingface.co/Qdrant/bge-small-en-v1.5-onnx-Q/resolve/{REVISION}/{name}"
        with tempfile.NamedTemporaryFile(dir=directory, delete=False) as tmp:
            staging = Path(tmp.name)
        try:
            urllib.request.urlretrieve(url, staging)
            verify_file(staging, digest)
            staging.replace(path)
        finally:
            staging.unlink(missing_ok=True)


@dataclass(frozen=True, slots=True)
class Passage:
    start: int
    stop: int
    embedding: np.ndarray


class LocalPassageEncoder:
    """Content-addressed overlapping passages with a local pretrained readout."""

    def __init__(self, directory: Path, *, index_path: Path | None = None) -> None:
        from tokenizers import Tokenizer

        for name, digest in FILES.items():
            verify_file(directory / name, digest)
        self.directory = directory
        identity = "|".join((*FILES.values(), "clause-windows-510-96-v1"))
        self.model_digest = hashlib.sha256(identity.encode()).hexdigest()
        index = index_path if index_path is not None else directory.parent / "passage-index.sqlite"
        index.parent.mkdir(parents=True, exist_ok=True)
        self._lock = Lock()
        self._session = None
        self._index = sqlite3.connect(index, check_same_thread=False, timeout=60)
        self._index.execute("PRAGMA journal_mode=WAL")
        self._index.execute("""CREATE TABLE IF NOT EXISTS passage_features (
            model_digest TEXT NOT NULL, text_digest TEXT NOT NULL,
            spans BLOB NOT NULL, features BLOB NOT NULL,
            PRIMARY KEY(model_digest,text_digest)
        ) WITHOUT ROWID""")
        self.tokenizer = Tokenizer.from_file(str(directory / "tokenizer.json"))
        self.tokenizer.no_truncation()
        self.tokenizer.no_padding()
        self.cls = self.tokenizer.token_to_id("[CLS]")
        self.sep = self.tokenizer.token_to_id("[SEP]")
        self.pad = self.tokenizer.token_to_id("[PAD]")

    def close(self) -> None:
        with self._lock:
            self._index.close()

    def _runtime(self):
        import onnxruntime as ort

        with self._lock:
            if self._session is None:
                options = ort.SessionOptions()
                options.intra_op_num_threads = 2
                options.inter_op_num_threads = 1
                self._session = ort.InferenceSession(str(self.directory / "model_optimized.onnx"), options,
                                                     providers=["CPUExecutionProvider"])
            return self._session

    @staticmethod
    def _windows(text: str, offsets: list[tuple[int, int]]) -> list[tuple[int, int]]:
        boundaries = {i for i in range(1, len(offsets))
                      if "\n" in text[offsets[i - 1][1]:offsets[i][0]] or text[offsets[i - 1][1] - 1] in ".;:!?"}
        start, n = 0, len(offsets)
        windows = []
        while start < n:
            cap = min(start + 510, n)
            if cap == n:
                windows.append((start, n))
                break
            stop = next((i for i in range(cap, cap - 96, -1) if i in boundaries), cap)
            windows.append((start, stop))
            start = next((i for i in range(stop - 96, stop - 192, -1) if i in boundaries), stop - 96)
        return windows

    def passages(self, text: str) -> tuple[Passage, ...]:
        key = (self.model_digest, hashlib.sha256(text.encode("utf-8")).hexdigest())
        with self._lock:
            cached = self._index.execute(
                "SELECT spans,features FROM passage_features WHERE model_digest=? AND text_digest=?", key,
            ).fetchone()
        if cached is not None:
            spans = np.frombuffer(cached[0], dtype="<i8").reshape(-1, 2)
            features = np.frombuffer(cached[1], dtype="<f4").reshape(-1, 384)
            return tuple(Passage(int(start), int(stop), vector) for (start, stop), vector in zip(spans, features, strict=True))

        encoded = self.tokenizer.encode(text, add_special_tokens=False)
        ids, offsets = encoded.ids, encoded.offsets
        windows = self._windows(text, offsets)
        spans = np.array([(0 if start == 0 else offsets[start][0],
                           len(text) if stop == len(ids) else offsets[stop - 1][1])
                          for start, stop in windows], dtype="<i8")
        features = np.empty((len(windows), 384), dtype="<f4")
        for first in range(0, len(windows), 16):
            group = windows[first:first + 16]
            size = max(stop - start for start, stop in group) + 2
            inputs = np.full((len(group), size), self.pad, dtype=np.int64)
            attention = np.zeros_like(inputs)
            for row, (start, stop) in enumerate(group):
                length = stop - start + 2
                inputs[row, :length] = [self.cls, *ids[start:stop], self.sep]
                attention[row, :length] = 1
            hidden, = self._runtime().run(None, {
                "input_ids": inputs, "attention_mask": attention,
                "token_type_ids": np.zeros_like(inputs),
            })
            vectors = hidden[:, 0]
            lengths = np.linalg.norm(vectors, axis=1, keepdims=True)
            features[first:first + len(group)] = np.divide(vectors, lengths, out=np.zeros_like(vectors), where=lengths != 0)
        with self._lock, self._index:
            self._index.execute("INSERT OR IGNORE INTO passage_features VALUES (?,?,?,?)",
                                (*key, spans.tobytes(), features.tobytes()))
        features.flags.writeable = False
        return tuple(Passage(int(start), int(stop), vector) for (start, stop), vector in zip(spans, features, strict=True))


@lru_cache(maxsize=1)
def semantic_memory() -> LocalPassageEncoder:
    return LocalPassageEncoder(model_directory())
