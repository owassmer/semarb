"""Transferable Cross-Domain Structural Rulebook Extractor (Wave 2C).

Implements multi-domain invariant representation discovery + a compact 2-layer
neural structural compiler (pure NumPy/SciPy, exact analytic L-BFGS-B, zero
external ML dependencies, zero hardcoded domain rules):

1. **Multi-Domain Invariant Feature Discovery:** Extracts section-scoped word
   unigrams, bigrams, negation-scoped skip-grams, and morphological character
   n-grams from ``(base_text, amendment_text, query_context)``. When trained on
   multiple external rulebook domains (e.g., ISDA + SEC/M&A + Exchange/Macro +
   Statutory/CFR), features occurring in only a single domain (domain-private
   nouns like ``bankruptcy``, ``antitrust``, ``CPI``, ``federal register``) are
   automatically filtered out (``domain_support >= 2``), isolating the
   domain-invariant legal/deontic operator subspace without any hand-coded
   lexicon.
2. **Non-Linear Base-vs-Amendment MLP:** Learns non-linear interactions between
   primary clauses, supplemental amendments, negation scope, and query context
   (e.g., separating ``override + cutoff`` from ``override + carve-out``, and
   ``no override`` from ``override``), outputting a calibrated top-``k`` beam of
   executable ``ContractProgram`` hypotheses ready for exact verification and
   active decision-consequential disagreement filtering.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import re
from typing import Sequence

import numpy as np
from scipy.optimize import minimize

from .corpus import (
    AnchoredClauseExample,
    ClauseArchetype,
    compile_archetype_program,
)
from .disagreement import check_program_equivalence
from .ir import ContractProgram


_TOKEN_RE = re.compile(r"[a-z0-9]+")
_NEGATION_TOKENS = frozenset({
    "no", "not", "without", "neither", "absent", "fails", "fail",
    "omits", "omit", "lacking", "lacks", "none", "never", "unmodified",
})
_ARCHETYPES: tuple[ClauseArchetype, ...] = tuple(ClauseArchetype)
_NUM_CLASSES = len(_ARCHETYPES)


@dataclass(frozen=True, slots=True)
class ParsedClauseProposal:
    """Ranked beam of executable ``ContractProgram`` hypotheses for one clause."""

    example_id: str
    top_archetype: ClauseArchetype
    top_program: ContractProgram
    candidates: tuple[tuple[ClauseArchetype, float, ContractProgram], ...]
    confidence: float
    margin: float


@dataclass(frozen=True, slots=True)
class ExtractorMetrics:
    """Exact algebraic equivalence and beam coverage metrics over an evaluation set."""

    num_examples: int
    top1_archetype_acc: float
    top2_archetype_acc: float
    exact_n4_equivalence_rate: float
    exact_payoff_equivalence_rate: float
    mean_confidence: float


def _tokenize(text: str) -> list[str]:
    return _TOKEN_RE.findall(text.lower())


def _extract_section_terms(tokens: Sequence[str], prefix: str) -> set[str]:
    """Extract section-scoped unigrams, bigrams, negation skip-grams, and char-5grams."""
    terms: set[str] = set()
    if not tokens:
        return terms
    for tok in tokens:
        terms.add(f"{prefix}:U:{tok}")
        if len(tok) >= 5:
            # Morphological character 5-grams capture inflections (override/overrides/overridden,
            # revise/revised/revision, conflict/conflicting) purely from text with zero hand-coded stems.
            padded = f"^{tok}$"
            for i in range(len(padded) - 4):
                terms.add(f"{prefix}:C5:{padded[i:i + 5]}")
    for a, b in zip(tokens, tokens[1:]):
        terms.add(f"{prefix}:B:{a}_{b}")
    for i, tok in enumerate(tokens):
        if tok in _NEGATION_TOKENS:
            for j in range(i + 1, min(len(tokens), i + 4)):
                terms.add(f"{prefix}:NEG:{tok}_{tokens[j]}")
    return terms


def _extract_example_terms(base_text: str, amendment_text: str, query_context: str) -> set[str]:
    bt = _tokenize(base_text)
    at = _tokenize(amendment_text)
    qt = _tokenize(query_context)
    terms = _extract_section_terms(bt, "B")
    terms.update(_extract_section_terms(at, "A"))
    terms.update(_extract_section_terms(qt, "Q"))
    # Also include section-agnostic union terms so wording moving between base/amendment/query transfers!
    terms.update(_extract_section_terms(bt + at, "ALL"))
    return terms


def _structural_stats(base_text: str, amendment_text: str, query_context: str) -> np.ndarray:
    """Domain-agnostic base-vs-amendment-vs-query structural interaction vector (16 dims)."""
    base_toks = _tokenize(base_text)
    amend_toks = _tokenize(amendment_text)
    query_toks = _tokenize(query_context)

    base_set = set(base_toks)
    amend_set = set(amend_toks)
    query_set = set(query_toks)
    union_ba = base_set | amend_set
    inter_ba = base_set & amend_set

    has_amend = 1.0 if len(amend_toks) > 0 else 0.0
    len_ratio = float(len(amend_toks)) / max(1.0, float(len(base_toks)))
    jaccard_ba = float(len(inter_ba)) / max(1.0, float(len(union_ba)))
    overlap_qa = float(len(query_set & amend_set)) / max(1.0, float(len(query_set)))
    overlap_qb = float(len(query_set & base_set)) / max(1.0, float(len(query_set)))
    neg_base = sum(1 for t in base_toks if t in _NEGATION_TOKENS) / max(1.0, float(len(base_toks)))
    neg_amend = sum(1 for t in amend_toks if t in _NEGATION_TOKENS) / max(1.0, float(len(amend_toks)))
    has_neg_amend = 1.0 if any(t in _NEGATION_TOKENS for t in amend_toks) else 0.0
    punct_base = float(base_text.count(":") + base_text.count(";")) / 4.0
    punct_amend = float(amendment_text.count(":") + amendment_text.count(";")) / 4.0
    qa_shared = len(query_set & amend_set)
    qb_shared = len(query_set & base_set)

    return np.array(
        [
            has_amend,
            min(len_ratio, 3.0) / 3.0,
            jaccard_ba,
            overlap_qa,
            overlap_qb,
            neg_base * 5.0,
            neg_amend * 5.0,
            has_neg_amend,
            min(len(base_toks) / 40.0, 2.0),
            min(len(amend_toks) / 40.0, 2.0),
            min(len(query_toks) / 20.0, 2.0),
            min(punct_base, 1.0),
            min(punct_amend, 1.0),
            min(qa_shared / 5.0, 1.0),
            min(qb_shared / 5.0, 1.0),
            1.0,
        ],
        dtype=np.float64,
    )


def _softmax(logits: np.ndarray) -> np.ndarray:
    shifted = logits - np.max(logits, axis=-1, keepdims=True)
    ex = np.exp(shifted)
    return ex / np.sum(ex, axis=-1, keepdims=True)


class CrossDomainRuleExtractor:
    """Learned multi-domain invariant neural compiler for structured rulebook clauses."""

    def __init__(
        self,
        *,
        hidden_dim: int = 24,
        l2_reg: float = 5e-3,
        max_vocab: int = 512,
        seed: int = 2026,
    ) -> None:
        self.hidden_dim = hidden_dim
        self.l2_reg = l2_reg
        self.max_vocab = max_vocab
        self.seed = seed
        self.num_classes = _NUM_CLASSES

        self._word_vocab: dict[str, int] = {}
        self._char_vocab: dict[str, int] = {}
        self._word_idf: np.ndarray | None = None
        self._char_idf: np.ndarray | None = None
        self._input_dim: int = 16
        self._W1: np.ndarray | None = None
        self._b1: np.ndarray | None = None
        self._W2: np.ndarray | None = None
        self._b2: np.ndarray | None = None

        self.train_loss: float = float("inf")
        self.train_examples: int = 0
        self.training_domains: tuple[str, ...] = ()
        self.invariant_vocab_size: int = 0

    def _build_invariant_vocab(self, examples: Sequence[AnchoredClauseExample]) -> list[set[str]]:
        """Discover domain-invariant structural terms via cross-domain co-occurrence."""
        doc_terms: list[set[str]] = []
        term_domains: dict[str, set[str]] = {}
        term_df: Counter[str] = Counter()
        all_domains: set[str] = set()

        for ex in examples:
            dom = ex.domain.value
            all_domains.add(dom)
            terms = _extract_example_terms(ex.base_text, ex.amendment_text, ex.query_context)
            doc_terms.append(terms)
            for t in terms:
                term_df[t] += 1
                term_domains.setdefault(t, set()).add(dom)

        self.training_domains = tuple(sorted(all_domains))
        n_domains = len(all_domains)
        # Multi-domain invariance filter: when trained across >=2 distinct domains, drop
        # domain-private vocabulary occurring in only 1 domain!
        min_dom_support = 2 if n_domains >= 2 else 1

        word_cands = [
            (len(term_domains[t]), term_df[t], t)
            for t in term_df
            if ":C5:" not in t and len(term_domains[t]) >= min_dom_support and term_df[t] >= 2
        ]
        char_cands = [
            (len(term_domains[t]), term_df[t], t)
            for t in term_df
            if ":C5:" in t and len(term_domains[t]) >= min_dom_support and term_df[t] >= 2
        ]
        if not word_cands:
            word_cands = [(len(term_domains[t]), term_df[t], t) for t in term_df if ":C5:" not in t]
        if not char_cands:
            char_cands = [(len(term_domains[t]), term_df[t], t) for t in term_df if ":C5:" in t]

        # Rank by multi-domain breadth first, then informative document frequency (avoiding constant words).
        n_docs = len(examples)
        rank_key = lambda item: (-item[0], -min(item[1], n_docs - item[1] + 1), item[2])
        word_cands.sort(key=rank_key)
        char_cands.sort(key=rank_key)

        w_cap = max(1, (self.max_vocab * 2) // 3)
        c_cap = max(1, self.max_vocab - w_cap)
        sel_words = [t for _, _, t in word_cands[:w_cap]]
        sel_chars = [t for _, _, t in char_cands[:c_cap]]

        self._word_vocab = {t: i for i, t in enumerate(sel_words)}
        self._char_vocab = {t: i for i, t in enumerate(sel_chars)}
        self.invariant_vocab_size = len(sel_words) + len(sel_chars)
        self._word_idf = np.array(
            [np.log((1.0 + n_docs) / (1.0 + term_df[t])) + 1.0 for t in sel_words],
            dtype=np.float64,
        )
        self._char_idf = np.array(
            [np.log((1.0 + n_docs) / (1.0 + term_df[t])) + 1.0 for t in sel_chars],
            dtype=np.float64,
        )
        self._input_dim = len(sel_words) + len(sel_chars) + 16
        return doc_terms

    def _vectorize(self, base_text: str, amendment_text: str, query_context: str, terms: set[str] | None = None) -> np.ndarray:
        assert self._word_idf is not None and self._char_idf is not None
        if terms is None:
            terms = _extract_example_terms(base_text, amendment_text, query_context)
        vw = np.zeros(len(self._word_vocab), dtype=np.float64)
        vc = np.zeros(len(self._char_vocab), dtype=np.float64)
        for t in terms:
            wi = self._word_vocab.get(t)
            if wi is not None:
                vw[wi] = self._word_idf[wi]
            ci = self._char_vocab.get(t)
            if ci is not None:
                vc[ci] = self._char_idf[ci]
        nw = float(np.linalg.norm(vw))
        if nw > 0.0:
            vw /= nw
        nc = float(np.linalg.norm(vc))
        if nc > 0.0:
            vc = 0.5 * (vc / nc)
        stats = _structural_stats(base_text, amendment_text, query_context)
        return np.concatenate([vw, vc, stats])

    def _unpack(self, theta: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        d, h, c = self._input_dim, self.hidden_dim, self.num_classes
        i1 = d * h
        i2 = i1 + h
        i3 = i2 + h * c
        W1 = theta[:i1].reshape(d, h)
        b1 = theta[i1:i2]
        W2 = theta[i2:i3].reshape(h, c)
        b2 = theta[i3:]
        return W1, b1, W2, b2

    def fit(
        self,
        examples: Sequence[AnchoredClauseExample],
        *,
        max_iter: int = 200,
    ) -> "CrossDomainRuleExtractor":
        """Fit the invariant vocabulary and 2-layer neural compiler via L-BFGS-B."""
        if not examples:
            raise ValueError("CrossDomainRuleExtractor.fit requires at least one training example")
        doc_terms = self._build_invariant_vocab(examples)
        X = np.vstack(
            [
                self._vectorize(ex.base_text, ex.amendment_text, ex.query_context, terms)
                for ex, terms in zip(examples, doc_terms)
            ]
        )
        y = np.array([ex.archetype.value for ex in examples], dtype=np.int64)
        n = X.shape[0]
        Y_onehot = np.zeros((n, self.num_classes), dtype=np.float64)
        Y_onehot[np.arange(n), y] = 1.0

        rng = np.random.default_rng(self.seed)
        d, h, c = self._input_dim, self.hidden_dim, self.num_classes
        W1_0 = rng.normal(0.0, 0.12 / np.sqrt(max(1, d)), size=(d, h))
        b1_0 = np.zeros(h, dtype=np.float64)
        W2_0 = rng.normal(0.0, 0.12 / np.sqrt(max(1, h)), size=(h, c))
        b2_0 = np.zeros(c, dtype=np.float64)
        theta0 = np.concatenate([W1_0.ravel(), b1_0, W2_0.ravel(), b2_0])
        reg = self.l2_reg

        def loss_and_grad(theta: np.ndarray) -> tuple[float, np.ndarray]:
            W1, b1, W2, b2 = self._unpack(theta)
            pre = X @ W1 + b1
            hid = np.tanh(pre)
            logits = hid @ W2 + b2
            probs = _softmax(logits)

            ce = -float(np.mean(np.log(np.clip(probs[np.arange(n), y], 1e-12, 1.0))))
            reg_loss = 0.5 * reg * (float(np.sum(W1 * W1)) + float(np.sum(W2 * W2)))
            loss = ce + reg_loss

            dlogits = (probs - Y_onehot) / float(n)
            dW2 = hid.T @ dlogits + reg * W2
            db2 = np.sum(dlogits, axis=0)
            dhid = dlogits @ W2.T
            dpre = dhid * (1.0 - hid * hid)
            dW1 = X.T @ dpre + reg * W1
            db1 = np.sum(dpre, axis=0)
            grad = np.concatenate([dW1.ravel(), db1, dW2.ravel(), db2])
            return loss, grad

        res = minimize(
            loss_and_grad,
            theta0,
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": max_iter, "ftol": 1e-10},
        )
        self._W1, self._b1, self._W2, self._b2 = self._unpack(res.x)
        self.train_loss = float(res.fun)
        self.train_examples = n
        return self

    def predict_proba(self, example: AnchoredClauseExample) -> np.ndarray:
        """Return calibrated class probabilities over ``ClauseArchetype``."""
        if self._W1 is None or self._b1 is None or self._W2 is None or self._b2 is None:
            raise RuntimeError("CrossDomainRuleExtractor must be fitted before prediction")
        x = self._vectorize(example.base_text, example.amendment_text, example.query_context)
        hid = np.tanh(x @ self._W1 + self._b1)
        logits = hid @ self._W2 + self._b2
        return _softmax(logits)

    def propose_interpretations(
        self,
        example: AnchoredClauseExample,
        *,
        top_k: int = 2,
    ) -> ParsedClauseProposal:
        """Propose top-``k`` ranked executable ``ContractProgram`` interpretations for ``example``."""
        probs = self.predict_proba(example)
        order = np.argsort(-probs)
        k = max(1, min(top_k, self.num_classes))
        cands: list[tuple[ClauseArchetype, float, ContractProgram]] = []
        for idx in order[:k]:
            arch = _ARCHETYPES[int(idx)]
            prog = compile_archetype_program(arch, example.slot)
            cands.append((arch, float(probs[int(idx)]), prog))
        conf = cands[0][1]
        margin = conf - (cands[1][1] if len(cands) > 1 else 0.0)
        return ParsedClauseProposal(
            example_id=example.example_id,
            top_archetype=cands[0][0],
            top_program=cands[0][2],
            candidates=tuple(cands),
            confidence=conf,
            margin=margin,
        )

    def evaluate(self, examples: Sequence[AnchoredClauseExample]) -> ExtractorMetrics:
        """Evaluate exact N4 equivalence, payoff equivalence, and top-1/top-2 beam recall."""
        if not examples:
            return ExtractorMetrics(0, 0.0, 0.0, 0.0, 0.0, 0.0)
        top1_ok = 0
        top2_ok = 0
        eq_n4_ok = 0
        eq_pay_ok = 0
        conf_sum = 0.0
        for ex in examples:
            prop = self.propose_interpretations(ex, top_k=2)
            conf_sum += prop.confidence
            if prop.top_archetype is ex.archetype:
                top1_ok += 1
            if any(arch is ex.archetype for arch, _, _ in prop.candidates):
                top2_ok += 1
            eq = check_program_equivalence(prop.top_program, ex.program)
            if eq.equivalent_n4:
                eq_n4_ok += 1
            if eq.equivalent_payoffs:
                eq_pay_ok += 1
        n = len(examples)
        return ExtractorMetrics(
            num_examples=n,
            top1_archetype_acc=top1_ok / n,
            top2_archetype_acc=top2_ok / n,
            exact_n4_equivalence_rate=eq_n4_ok / n,
            exact_payoff_equivalence_rate=eq_pay_ok / n,
            mean_confidence=conf_sum / n,
        )
