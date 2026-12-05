"""Lossless immutable body storage using the shadow tape's own SQLite transaction."""

from __future__ import annotations

from collections.abc import Iterable
from hashlib import sha256
import sqlite3
from struct import Struct

import zstandard as zstd


_SPLICE = Struct(">QQ")
_CODEC_LEVEL = 5
_DICTIONARY_BYTES = 32768
_TRAINING_BYTES = 2**22


class SourceBodyStore:
    def __init__(self, connection: sqlite3.Connection):
        self.conn = connection
        self._compressors = {None: zstd.ZstdCompressor(level=_CODEC_LEVEL)}
        self._decompressors = {None: zstd.ZstdDecompressor()}

    def create_tables(self) -> None:
        self.conn.execute("""CREATE TABLE IF NOT EXISTS source_dictionaries (
            digest TEXT PRIMARY KEY, family TEXT NOT NULL UNIQUE,
            samples_digest TEXT NOT NULL, dictionary BLOB NOT NULL
        )""")
        self.conn.execute("""CREATE TABLE IF NOT EXISTS source_bodies (
            digest TEXT PRIMARY KEY, size_bytes INTEGER NOT NULL, data BLOB NOT NULL,
            dictionary_digest TEXT REFERENCES source_dictionaries(digest),
            base_digest TEXT REFERENCES source_bodies(digest)
        )""")

    def train_dictionary(self, family: str, samples: Iterable[str]) -> str | None:
        """Publish one reproducible dictionary per source family from supplied observed bodies."""
        row = self.conn.execute("SELECT digest FROM source_dictionaries WHERE family=?", (family,)).fetchone()
        if row is not None:
            return row[0]
        sample_hashes = {}
        size = 0
        for text in samples:
            body = text.encode("utf-8")
            key = sha256(body).digest()
            if key not in sample_hashes:
                sample_hashes[key] = body
                size += len(body)
            if size >= _TRAINING_BYTES:
                break
        if size < 4 * _DICTIONARY_BYTES or len(sample_hashes) < 16:
            return None
        ordered = sorted(sample_hashes)
        corpus = sha256(b"".join(ordered)).hexdigest()
        # zstd otherwise selects a random dictionary identifier.
        codec_id = 32768 + int(corpus[:7], 16)
        dictionary = zstd.train_dictionary(
            _DICTIONARY_BYTES, [sample_hashes[key] for key in ordered], level=_CODEC_LEVEL,
            dict_id=codec_id, threads=1,
        ).as_bytes()
        digest = sha256(dictionary).hexdigest()
        self.conn.execute("INSERT INTO source_dictionaries VALUES (?,?,?,?)", (digest, family, corpus, dictionary))
        return digest

    def _load_codecs(self, digest: str | None) -> None:
        if digest in self._decompressors:
            return
        record = self.conn.execute("SELECT dictionary FROM source_dictionaries WHERE digest=?", (digest,)).fetchone()
        if record is None or sha256(record[0]).hexdigest() != digest:
            raise ValueError(f"Source dictionary {digest} is unavailable or corrupt")
        dictionary = zstd.ZstdCompressionDict(record[0])
        self._compressors[digest] = zstd.ZstdCompressor(level=_CODEC_LEVEL, dict_data=dictionary)
        self._decompressors[digest] = zstd.ZstdDecompressor(dict_data=dictionary)

    def record(self, text: str, *, dictionary: str | None = None, base: str | None = None) -> str:
        """Deduplicate by exact bytes, and encode a revision as a splice over its previous body."""
        source = text.encode("utf-8")
        digest = sha256(source).hexdigest()
        if self.conn.execute("SELECT 1 FROM source_bodies WHERE digest=?", (digest,)).fetchone():
            return digest
        payload = source
        if base is not None:
            old = self._read_bytes(base)
            end = min(len(old), len(source))
            prefix = 0
            while prefix < end and old[prefix] == source[prefix]:
                prefix += 1
            suffix = 0
            while suffix < end - prefix and old[-1 - suffix] == source[-1 - suffix]:
                suffix += 1
            payload = _SPLICE.pack(prefix, suffix) + source[prefix:len(source) - suffix]
        self._load_codecs(dictionary)
        block = self._compressors[dictionary].compress(payload)
        self.conn.execute("INSERT INTO source_bodies VALUES (?,?,?,?,?)", (digest, len(source), block, dictionary, base))
        return digest

    def _read_bytes(self, digest: str) -> bytes:
        chain = []
        walking = set()
        parent = digest
        while parent is not None:
            if parent in walking:
                raise ValueError(f"Source body delta cycle at {parent}")
            walking.add(parent)
            row = self.conn.execute(
                "SELECT size_bytes,data,dictionary_digest,base_digest FROM source_bodies WHERE digest=?", (parent,),
            ).fetchone()
            if row is None:
                raise ValueError(f"Source body {parent} is unavailable")
            size, data, dictionary, base = row
            self._load_codecs(dictionary)
            block = self._decompressors[dictionary].decompress(data)
            chain.append((parent, size, block, base is not None))
            parent = base

        body = b""
        for key, size, data, splice in reversed(chain):
            if splice:
                prefix, suffix = _SPLICE.unpack_from(data)
                if prefix + suffix > len(body):
                    raise ValueError(f"Invalid source body splice for {key}")
                body = body[:prefix] + data[_SPLICE.size:] + body[len(body) - suffix:]
            else:
                body = data
            if len(body) != size or sha256(body).hexdigest() != key:
                raise ValueError(f"Source body {key} failed content verification")
        return body

    def get(self, digest: str | None) -> str | None:
        return None if digest is None else self._read_bytes(digest).decode("utf-8")
