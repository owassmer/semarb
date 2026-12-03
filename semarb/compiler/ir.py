"""Universal cross-domain typed Rulebook IR (Wave 2C).

Represents governing contractual, statutory, exchange, and oracle clauses from
any domain (prediction markets, ISDA credit definitions, SEC/M&A covenants,
CME/CBOE exchange specs, US Code/CFR amendments) in one exact algebraic IR
grounded in ``semarb.core.epistemic`` (``N4``, exact ``Fraction`` thresholds,
exact ``CalendarDate`` ordinals, exact ``Timestamp`` rationals).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import enum
from fractions import Fraction
import hashlib
import json
from typing import Mapping, Sequence

from semarb.core.epistemic import (
    CalendarDate,
    N4,
    Number,
    Settlement,
    Timestamp,
    VenueDisputeMap,
    as_fraction,
)


def _format_date(d: CalendarDate) -> str:
    try:
        return d.to_date().isoformat()
    except (ValueError, OverflowError):
        return f"ordinal:{d.ordinal}"


class FactVarKind(enum.Enum):
    BOOL = "bool"
    ENUM = "enum"
    ORDERED_BUCKET = "ordered_bucket"  # exact ordered partition of numeric/date/timestamp values


@dataclass(frozen=True, slots=True)
class FactVar:
    """One finite factual variable in a rulebook's shared factual schema.

    Continuous numeric quantities, calendar dates, and timestamps are discretized
    at exact clause breakpoints into ordered discrete buckets (preserving exact
    relational comparisons with zero floating-point rounding).
    """

    name: str
    kind: FactVarKind
    labels: tuple[str, ...]
    # Optional exact ordered representative values per bucket (Fraction, CalendarDate, or Timestamp).
    values: tuple[Fraction | CalendarDate | Timestamp | None, ...] = ()

    def __post_init__(self) -> None:
        if not self.name or not isinstance(self.name, str):
            raise ValueError("FactVar requires a non-empty string name")
        labels = tuple(self.labels)
        if not labels or len(set(labels)) != len(labels):
            raise ValueError(f"FactVar {self.name}: labels must be non-empty and unique")
        object.__setattr__(self, "labels", labels)
        if self.values:
            if len(self.values) != len(labels):
                raise ValueError(f"FactVar {self.name}: values length must match labels length")
            object.__setattr__(self, "values", tuple(self.values))
        else:
            object.__setattr__(self, "values", (None,) * len(labels))

    @classmethod
    def boolean(cls, name: str) -> "FactVar":
        return cls(name, FactVarKind.BOOL, ("false", "true"))

    @classmethod
    def enum(cls, name: str, labels: Sequence[str]) -> "FactVar":
        return cls(name, FactVarKind.ENUM, tuple(labels))

    @classmethod
    def numeric_buckets(cls, name: str, values: Sequence[Number], labels: Sequence[str] | None = None) -> "FactVar":
        vals = tuple(as_fraction(v) for v in values)
        if any(a >= b for a, b in zip(vals, vals[1:])):
            raise ValueError(f"FactVar {name}: numeric bucket values must be strictly ascending")
        lbls = tuple(labels) if labels is not None else tuple(str(v) for v in vals)
        return cls(name, FactVarKind.ORDERED_BUCKET, lbls, vals)

    @classmethod
    def date_buckets(cls, name: str, dates: Sequence[CalendarDate], labels: Sequence[str] | None = None) -> "FactVar":
        ds = tuple(dates)
        if any(not isinstance(d, CalendarDate) for d in ds):
            raise TypeError("date_buckets requires CalendarDate values")
        if any(a.ordinal >= b.ordinal for a, b in zip(ds, ds[1:])):
            raise ValueError(f"FactVar {name}: dates must be strictly ascending")
        lbls = tuple(labels) if labels is not None else tuple(_format_date(d) for d in ds)
        return cls(name, FactVarKind.ORDERED_BUCKET, lbls, ds)

    @property
    def alphabet_size(self) -> int:
        return len(self.labels)

    def symbol_index(self, label: str) -> int:
        return self.labels.index(label)


class AtomOp(enum.Enum):
    TRUE = "true"
    FALSE = "false"
    IS_TRUE = "is_true"
    IS_FALSE = "is_false"
    IN_SET = "in_set"
    GE = "ge"
    GT = "gt"
    LE = "le"
    LT = "lt"
    VAR_LE_VAR = "var_le_var"
    VAR_LT_VAR = "var_lt_var"
    VAR_EQ_VAR = "var_eq_var"
    AND = "and"
    OR = "or"
    NOT = "not"


@dataclass(frozen=True, slots=True)
class AtomPred:
    """Exact factual predicate evaluated over a typed variable assignment."""

    op: AtomOp
    var: str | None = None
    other_var: str | None = None
    target_labels: tuple[str, ...] = ()
    threshold: Fraction | CalendarDate | Timestamp | None = None
    children: tuple["AtomPred", ...] = ()

    @classmethod
    def const(cls, value: bool) -> "AtomPred":
        return cls(AtomOp.TRUE if value else AtomOp.FALSE)

    @classmethod
    def is_true(cls, var: str) -> "AtomPred":
        return cls(AtomOp.IS_TRUE, var=var)

    @classmethod
    def is_false(cls, var: str) -> "AtomPred":
        return cls(AtomOp.IS_FALSE, var=var)

    @classmethod
    def in_set(cls, var: str, labels: Sequence[str]) -> "AtomPred":
        return cls(AtomOp.IN_SET, var=var, target_labels=tuple(labels))

    @classmethod
    def ge(cls, var: str, threshold: Number | CalendarDate | Timestamp) -> "AtomPred":
        val = threshold if isinstance(threshold, (CalendarDate, Timestamp)) else as_fraction(threshold)
        return cls(AtomOp.GE, var=var, threshold=val)

    @classmethod
    def gt(cls, var: str, threshold: Number | CalendarDate | Timestamp) -> "AtomPred":
        val = threshold if isinstance(threshold, (CalendarDate, Timestamp)) else as_fraction(threshold)
        return cls(AtomOp.GT, var=var, threshold=val)

    @classmethod
    def le(cls, var: str, threshold: Number | CalendarDate | Timestamp) -> "AtomPred":
        val = threshold if isinstance(threshold, (CalendarDate, Timestamp)) else as_fraction(threshold)
        return cls(AtomOp.LE, var=var, threshold=val)

    @classmethod
    def lt(cls, var: str, threshold: Number | CalendarDate | Timestamp) -> "AtomPred":
        val = threshold if isinstance(threshold, (CalendarDate, Timestamp)) else as_fraction(threshold)
        return cls(AtomOp.LT, var=var, threshold=val)

    @classmethod
    def var_le(cls, left_var: str, right_var: str) -> "AtomPred":
        return cls(AtomOp.VAR_LE_VAR, var=left_var, other_var=right_var)

    @classmethod
    def var_lt(cls, left_var: str, right_var: str) -> "AtomPred":
        return cls(AtomOp.VAR_LT_VAR, var=left_var, other_var=right_var)

    @classmethod
    def var_eq(cls, left_var: str, right_var: str) -> "AtomPred":
        return cls(AtomOp.VAR_EQ_VAR, var=left_var, other_var=right_var)

    @classmethod
    def all_of(cls, *preds: "AtomPred") -> "AtomPred":
        return cls(AtomOp.AND, children=tuple(preds))

    @classmethod
    def any_of(cls, *preds: "AtomPred") -> "AtomPred":
        return cls(AtomOp.OR, children=tuple(preds))

    @classmethod
    def negate(cls, pred: "AtomPred") -> "AtomPred":
        return cls(AtomOp.NOT, children=(pred,))

    def referenced_vars(self) -> frozenset[str]:
        out: set[str] = set()
        if self.var is not None:
            out.add(self.var)
        if self.other_var is not None:
            out.add(self.other_var)
        for ch in self.children:
            out.update(ch.referenced_vars())
        return frozenset(out)

    def evaluate(self, assignment: Mapping[str, int], schema: Mapping[str, FactVar]) -> bool:
        op = self.op
        if op is AtomOp.TRUE:
            return True
        if op is AtomOp.FALSE:
            return False
        if op is AtomOp.AND:
            return all(ch.evaluate(assignment, schema) for ch in self.children)
        if op is AtomOp.OR:
            return any(ch.evaluate(assignment, schema) for ch in self.children)
        if op is AtomOp.NOT:
            return not self.children[0].evaluate(assignment, schema)

        assert self.var is not None
        fv = schema[self.var]
        sym = assignment[self.var]
        if op is AtomOp.IS_TRUE:
            return sym == 1
        if op is AtomOp.IS_FALSE:
            return sym == 0
        if op is AtomOp.IN_SET:
            return fv.labels[sym] in self.target_labels

        if op in (AtomOp.GE, AtomOp.GT, AtomOp.LE, AtomOp.LT):
            val = fv.values[sym]
            thr = self.threshold
            if val is None or thr is None:
                raise ValueError(f"ordered comparison on {self.var} requires typed bucket values")
            if isinstance(val, CalendarDate) and isinstance(thr, CalendarDate):
                lv, rv = val.ordinal, thr.ordinal
            elif isinstance(val, Timestamp) and isinstance(thr, Timestamp):
                if val.aware != thr.aware:
                    raise ValueError("cannot compare naive and timezone-aware timestamps")
                lv, rv = val.seconds, thr.seconds
            elif isinstance(val, Fraction) and isinstance(thr, Fraction):
                lv, rv = val, thr
            else:
                raise TypeError(f"incompatible comparison types on {self.var}: {type(val)} vs {type(thr)}")
            if op is AtomOp.GE:
                return lv >= rv
            if op is AtomOp.GT:
                return lv > rv
            if op is AtomOp.LE:
                return lv <= rv
            return lv < rv

        if op in (AtomOp.VAR_LE_VAR, AtomOp.VAR_LT_VAR, AtomOp.VAR_EQ_VAR):
            assert self.other_var is not None
            fv2 = schema[self.other_var]
            sym2 = assignment[self.other_var]
            v1, v2 = fv.values[sym], fv2.values[sym2]
            if v1 is not None and v2 is not None:
                if isinstance(v1, CalendarDate) and isinstance(v2, CalendarDate):
                    a, b = v1.ordinal, v2.ordinal
                elif isinstance(v1, Timestamp) and isinstance(v2, Timestamp):
                    if v1.aware != v2.aware:
                        raise ValueError("cannot compare naive and timezone-aware timestamps")
                    a, b = v1.seconds, v2.seconds
                elif isinstance(v1, Fraction) and isinstance(v2, Fraction):
                    a, b = v1, v2
                else:
                    raise TypeError("incompatible relational variable types")
            else:
                a, b = sym, sym2
            if op is AtomOp.VAR_LE_VAR:
                return a <= b
            if op is AtomOp.VAR_LT_VAR:
                return a < b
            return a == b
        raise ValueError(f"unknown AtomOp {op}")


class ClauseKind(enum.Enum):
    CONST = "const"
    ASSERT_IF = "assert_if"
    GUARD = "guard"
    OP_NORM = "op_norm"
    OVERRIDE = "override"
    REF = "ref"


@dataclass(frozen=True, slots=True)
class ClauseExpr:
    """Algebraic N4 rulebook expression tree mapping directly to Lean-verified N4 operators."""

    kind: ClauseKind
    verdict: N4 | None = None
    pred: AtomPred | None = None
    left: "ClauseExpr | None" = None
    right: "ClauseExpr | None" = None
    ref_section: str | None = None

    @classmethod
    def const(cls, verdict: N4) -> "ClauseExpr":
        return cls(ClauseKind.CONST, verdict=verdict)

    @classmethod
    def assert_if(cls, pred: AtomPred, verdict: N4 = N4.top) -> "ClauseExpr":
        """Emit ``verdict`` when ``pred`` holds and ``N4.uGap`` otherwise."""
        return cls(ClauseKind.ASSERT_IF, verdict=verdict, pred=pred)

    @classmethod
    def binary_rule(cls, pred: AtomPred) -> "ClauseExpr":
        """Emit ``N4.top`` when ``pred`` holds and ``N4.bot`` when ``not pred`` holds."""
        return cls.override(cls.assert_if(pred, N4.top), cls.const(N4.bot))

    @classmethod
    def guard(cls, pred: AtomPred, body: "ClauseExpr") -> "ClauseExpr":
        """``epistemic.guard(pred, body)``: active only when ``pred`` holds."""
        return cls(ClauseKind.GUARD, pred=pred, left=body)

    @classmethod
    def combine(cls, left: "ClauseExpr", right: "ClauseExpr") -> "ClauseExpr":
        """``epistemic.op_norm(left, right)``: symmetric normative combination (``top + bot = kRule``)."""
        return cls(ClauseKind.OP_NORM, left=left, right=right)

    @classmethod
    def override(cls, exception: "ClauseExpr", base: "ClauseExpr") -> "ClauseExpr":
        """``epistemic.override(exception, base)``: ``notwithstanding base, exception governs``."""
        return cls(ClauseKind.OVERRIDE, left=exception, right=base)

    @classmethod
    def ref(cls, section_id: str) -> "ClauseExpr":
        return cls(ClauseKind.REF, ref_section=section_id)

    def referenced_sections(self) -> frozenset[str]:
        out: set[str] = set()
        if self.ref_section is not None:
            out.add(self.ref_section)
        if self.left is not None:
            out.update(self.left.referenced_sections())
        if self.right is not None:
            out.update(self.right.referenced_sections())
        return frozenset(out)

    def referenced_vars(self) -> frozenset[str]:
        out: set[str] = set()
        if self.pred is not None:
            out.update(self.pred.referenced_vars())
        if self.left is not None:
            out.update(self.left.referenced_vars())
        if self.right is not None:
            out.update(self.right.referenced_vars())
        return frozenset(out)


@dataclass(frozen=True, slots=True)
class OracleSpec:
    """Formal source/oracle binding specifying which official release & revision governs."""

    source_agency: str
    series_id: str
    revision_policy: str  # e.g. "preliminary", "final", "dc_ruling", "sec_8k", "court_final"
    cutoff_date: CalendarDate | None = None


@dataclass(frozen=True, slots=True)
class RuleSection:
    """One versioned, content-hashed governing clause or definition section."""

    section_id: str
    domain: str
    title: str
    body: ClauseExpr
    source_text: str = ""
    effective_from: CalendarDate | None = None
    governs_scope: str = "global"
    provenance: str = ""

    def content_hash(self) -> str:
        payload = json.dumps({
            "section_id": self.section_id,
            "domain": self.domain,
            "title": self.title,
            "body": repr(self.body),
            "source_text": self.source_text,
            "effective_from": None if self.effective_from is None else _format_date(self.effective_from),
            "governs_scope": self.governs_scope,
            "provenance": self.provenance,
        }, sort_keys=True)
        return hashlib.sha256(payload.encode()).hexdigest()[:16]


class AmendmentAction(enum.Enum):
    REPLACE = "replace"
    ADD_OVERRIDE = "add_override"  # wraps existing section body as override(patch_body, old_body)
    ADD_CONFLICTING = "add_conflicting"  # combines via op_norm(old_body, patch_body)
    REPEAL = "repeal"  # replaces body with N4.uGap


@dataclass(frozen=True, slots=True)
class AmendmentPatch:
    """Explicit governance amendment targeting an existing ``RuleSection``."""

    patch_id: str
    target_section_id: str
    action: AmendmentAction
    patch_body: ClauseExpr | None = None
    new_source_text: str = ""
    effective_at: CalendarDate | None = None
    provenance: str = ""

    def apply(self, section: RuleSection) -> RuleSection:
        if section.section_id != self.target_section_id:
            raise ValueError("amendment target_section_id mismatch")
        if self.action is AmendmentAction.REPLACE:
            if self.patch_body is None:
                raise ValueError("REPLACE amendment requires patch_body")
            new_body = self.patch_body
        elif self.action is AmendmentAction.ADD_OVERRIDE:
            if self.patch_body is None:
                raise ValueError("ADD_OVERRIDE amendment requires patch_body")
            new_body = ClauseExpr.override(self.patch_body, section.body)
        elif self.action is AmendmentAction.ADD_CONFLICTING:
            if self.patch_body is None:
                raise ValueError("ADD_CONFLICTING amendment requires patch_body")
            new_body = ClauseExpr.combine(section.body, self.patch_body)
        elif self.action is AmendmentAction.REPEAL:
            new_body = ClauseExpr.const(N4.uGap)
        else:
            raise ValueError(f"unknown amendment action {self.action}")
        text = self.new_source_text or f"{section.source_text} [AMENDED {self.patch_id}]"
        return RuleSection(
            section_id=section.section_id,
            domain=section.domain,
            title=section.title,
            body=new_body,
            source_text=text,
            effective_from=self.effective_at or section.effective_from,
            governs_scope=section.governs_scope,
            provenance=self.provenance or section.provenance,
        )


@dataclass(frozen=True, slots=True)
class ContractProgram:
    """Complete typed specification of one contract/obligation ready for exact compilation."""

    contract_id: str
    domain: str
    root_section_id: str
    sections: tuple[RuleSection, ...]
    fact_vars: tuple[FactVar, ...]
    venue_map: VenueDisputeMap
    settlement: Settlement
    oracle_spec: OracleSpec | None = None
    _section_map: Mapping[str, RuleSection] = field(init=False, repr=False, compare=False)
    _var_map: Mapping[str, FactVar] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        sec_map: dict[str, RuleSection] = {}
        for sec in self.sections:
            if sec.section_id in sec_map:
                raise ValueError(f"duplicate section_id {sec.section_id}")
            sec_map[sec.section_id] = sec
        if self.root_section_id not in sec_map:
            raise ValueError(f"unknown root_section_id {self.root_section_id}")
        var_map: dict[str, FactVar] = {}
        for fv in self.fact_vars:
            if fv.name in var_map:
                raise ValueError(f"duplicate FactVar {fv.name}")
            var_map[fv.name] = fv
        object.__setattr__(self, "_section_map", sec_map)
        object.__setattr__(self, "_var_map", var_map)

    def section(self, section_id: str) -> RuleSection:
        return self._section_map[section_id]

    def with_amendment(self, patch: AmendmentPatch) -> "ContractProgram":
        if patch.target_section_id not in self._section_map:
            return self
        updated = tuple(
            patch.apply(sec) if sec.section_id == patch.target_section_id else sec
            for sec in self.sections
        )
        return ContractProgram(
            contract_id=self.contract_id,
            domain=self.domain,
            root_section_id=self.root_section_id,
            sections=updated,
            fact_vars=self.fact_vars,
            venue_map=self.venue_map,
            settlement=self.settlement,
            oracle_spec=self.oracle_spec,
        )
