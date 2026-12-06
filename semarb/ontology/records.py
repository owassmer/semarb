"""The record types of the ontology: one immutable record per type the Lean schema declares.

The source is lean/SemArb/Ontology.lean, specified in docs/ONTOLOGY_SPEC.md. Lean prints its own
declarations into tests/fixtures/ontology_schema.json (lean/tools/export_schema.py), and
tests/test_ontology_schema.py holds every class here to that printout: its name, its fields in
order, and each field's type.

How a Lean declaration reads here:

- A primitive type of `Schema` (Party, Source, ...) is a record with its identifier and one
  field per relation out of it. A relation of two arguments is a tuple of pairs.
- A structure is a record with the same fields, in snake case.
- An inductive whose constructors carry nothing is an `Enum` with the constructors' own names.
- An inductive whose constructors carry arguments is one record per constructor.
- `ℚ` is `Fraction`, `List` is a tuple, `Option` is `| None`, and a reference to a primitive
  type is its identifier.
"""

from __future__ import annotations

import enum
from dataclasses import dataclass
from fractions import Fraction
from typing import NewType

from semarb.ontology.expressions import Expr

PartyId = NewType("PartyId", str)
SourceId = NewType("SourceId", str)
VersionId = NewType("VersionId", str)
PassageId = NewType("PassageId", str)
AgreementId = NewType("AgreementId", str)
RoleId = NewType("RoleId", str)
TermId = NewType("TermId", str)
QuantityId = NewType("QuantityId", str)
AssetId = NewType("AssetId", str)
ClockId = NewType("ClockId", str)


class LegalRelation(enum.Enum):
    """The four pairs of legal relation a term can create (Hohfeld)."""

    duty = "duty"
    permission = "permission"
    power = "power"
    immunity = "immunity"


class Change(enum.Enum):
    """The three kinds of change."""

    worldChanged = "worldChanged"
    ruleChanged = "ruleChanged"
    deskLearned = "deskLearned"


class Occurrence(enum.Enum):
    """What happens."""

    report = "report"
    determination = "determination"
    trade = "trade"
    posting = "posting"
    transition = "transition"
    action = "action"
    sourceVersion = "sourceVersion"
    agreementChange = "agreementChange"
    arrival = "arrival"
    derivation = "derivation"


def change_of(occurrence: Occurrence) -> Change:
    """Each occurrence is one kind of change."""
    if occurrence in (Occurrence.sourceVersion, Occurrence.agreementChange):
        return Change.ruleChanged
    if occurrence in (Occurrence.arrival, Occurrence.derivation):
        return Change.deskLearned
    return Change.worldChanged


class Stratum(enum.Enum):
    """What a statement that restricts the admitted worlds rests on."""

    recordObs = "recordObs"
    corpusDecl = "corpusDecl"
    defEq = "defEq"
    normConseq = "normConseq"
    queryHyp = "queryHyp"

    @property
    def rank(self) -> int:
        """The height of a stratum. The two primary strata share the lowest."""
        return {"recordObs": 0, "corpusDecl": 0, "defEq": 1, "normConseq": 2, "queryHyp": 3}[self.name]


def flows_to(a: Stratum, b: Stratum) -> bool:
    """A statement of stratum `a` may be a premise of a statement of stratum `b`."""
    return a is b or a.rank < b.rank


class Force(enum.Enum):
    """Whether stating a thing makes it so."""

    constitutive = "constitutive"
    reportive = "reportive"


class OrderState(enum.Enum):
    """The lifecycle states of an order, by their FIX `OrdStatus` names."""

    pendingNew = "pendingNew"
    new = "new"
    partiallyFilled = "partiallyFilled"
    filled = "filled"
    replaced = "replaced"
    canceled = "canceled"
    rejected = "rejected"
    expired = "expired"


class TransferState(enum.Enum):
    """The lifecycle states of a transfer."""

    initiated = "initiated"
    inTransit = "inTransit"
    settled = "settled"
    returned = "returned"


class ActionKind(enum.Enum):
    """What an act of the desk does."""

    place = "place"
    amend = "amend"
    cancel = "cancel"
    quote = "quote"
    accept = "accept"
    transfer = "transfer"
    exercise = "exercise"
    read = "read"
    inquire = "inquire"
    acquire = "acquire"
    compute = "compute"
    train = "train"


@dataclass(frozen=True, slots=True)
class Instant:
    """An instant: a tick count on a named clock."""

    clock: ClockId
    tick: int


# The primitive types of a world, each with the relations out of it.


@dataclass(frozen=True, slots=True)
class Party:
    """A legal person or a mechanism."""

    id: PartyId
    is_mechanism: bool
    governed_by: SourceId | None


@dataclass(frozen=True, slots=True)
class Source:
    """A document, record series, or program with one issuer."""

    id: SourceId
    issuer: PartyId


@dataclass(frozen=True, slots=True)
class Version:
    """The exact bytes of a source at one publication."""

    id: VersionId
    version_of: SourceId
    digest: str
    published_at: Instant
    effective_from: Instant | None
    effective_until: Instant | None


@dataclass(frozen=True, slots=True)
class Passage:
    """An addressable span of a version."""

    id: PassageId
    passage_of: VersionId
    span_start: int
    span_end: int


@dataclass(frozen=True, slots=True)
class Agreement:
    """A legal relationship among parties, each in a role it names."""

    id: AgreementId
    constituted_by: VersionId
    begins: Instant | None
    ends: Instant | None
    fills: tuple[tuple[RoleId, PartyId], ...]
    transferable: bool


@dataclass(frozen=True, slots=True)
class Role:
    """A role an agreement names."""

    id: RoleId


@dataclass(frozen=True, slots=True)
class Term:
    """One legal relation an agreement creates between two of its roles."""

    id: TermId
    term_of: AgreementId
    stated_at: PassageId
    relation: LegalRelation
    bound: RoleId
    holder: RoleId
    records_balances: bool
    pays_flows: bool
    admits_to_trading: bool
    admission: bool
    maintenance: bool
    moves_asset: bool
    amount: Expr | None
    condition: Expr | None


@dataclass(frozen=True, slots=True)
class Quantity:
    """Something that is the case in the world and takes a value on a clock."""

    id: QuantityId


@dataclass(frozen=True, slots=True)
class Asset:
    """What a balance is an amount of."""

    id: AssetId
    backing: PartyId


@dataclass(frozen=True, slots=True)
class Clock:
    """A named clock."""

    id: ClockId


# The value a report or a determination states.


@dataclass(frozen=True, slots=True)
class Number:
    value: Fraction


@dataclass(frozen=True, slots=True)
class Label:
    value: str


Reading = Number | Label


# What happens.


@dataclass(frozen=True, slots=True)
class Report:
    """A publisher states a value of a quantity."""

    id: str
    quantity: QuantityId
    publisher: PartyId
    value: Reading
    instant: Instant
    revises: str | None


@dataclass(frozen=True, slots=True)
class Determination:
    """A party exercises a power."""

    id: str
    exercises: TermId
    fixes: QuantityId | None
    value: Reading | None
    instant: Instant


@dataclass(frozen=True, slots=True)
class Trade:
    """A match under a protocol."""

    id: str
    listing: AgreementId
    price: Fraction
    quantity: Fraction
    instant: Instant


@dataclass(frozen=True, slots=True)
class Fill:
    """The allocation of a trade to one order. `quantity` is signed: positive buys."""

    trade: str
    order: str
    quantity: Fraction


@dataclass(frozen=True, slots=True)
class Posting:
    """A keeper changes a balance or an encumbrance."""

    id: str
    account: AgreementId
    asset: AssetId
    amount: Fraction
    encumbers: bool
    performs: TermId
    cause: str
    instant: Instant


@dataclass(frozen=True, slots=True)
class Transition:
    """An order or a transfer changes lifecycle state."""

    subject: str
    order: OrderState | None
    transfer: TransferState | None
    instant: Instant


@dataclass(frozen=True, slots=True)
class InterestChange:
    """Visible interest on a listing changes: the quantity now standing at a price."""

    listing: AgreementId
    protocol: PassageId
    price: Fraction
    quantity: Fraction
    instant: Instant


@dataclass(frozen=True, slots=True)
class Action:
    """One act of the desk, with the key under which it takes effect once."""

    key: str
    kind: ActionKind
    exercises: TermId
    addresses: AgreementId | None
    quantity: Fraction | None
    limit: Fraction | None
    target: str | None
    instant: Instant


# What the desk holds.


@dataclass(frozen=True, slots=True)
class Record:
    """Bytes received from one origin over one channel."""

    digest: str
    origin: PartyId
    channel: str
    source_instant: Instant | None
    received_monotonic: Instant
    received_wall: Instant
    available: Instant


@dataclass(frozen=True, slots=True)
class Scope:
    """What a statement or a certificate covers."""

    instruments: tuple[AgreementId, ...]
    quantities: tuple[QuantityId, ...]
    versions: tuple[VersionId, ...]


@dataclass(frozen=True, slots=True)
class Evidence:
    """What a statement rests on."""

    passages: tuple[PassageId, ...]
    records: tuple[str, ...]
    trace: tuple[tuple[str, str], ...]


@dataclass(frozen=True, slots=True)
class JointBound:
    """A bound on the joint image of instruments' claims: a union of polyhedra, each a tuple of
    half-spaces `coefficients · y ≤ bound`."""

    instruments: tuple[AgreementId, ...]
    pieces: tuple[tuple[tuple[tuple[Fraction, ...], Fraction], ...], ...]


@dataclass(frozen=True, slots=True)
class Holds:
    """The named relation takes this value at this subject."""

    relation: str
    subject: str
    value: Reading


@dataclass(frozen=True, slots=True)
class JointImage:
    """The joint image of these instruments' claims lies in this bound."""

    bound: JointBound


Proposition = Holds | JointImage


@dataclass(frozen=True, slots=True)
class Constraint:
    """A statement that restricts the admitted worlds."""

    proposition: Proposition
    stratum: Stratum
    force: Force | None
    evidence: Evidence
    valid_from: Instant | None
    valid_until: Instant | None
    known_at: Instant
    scope: Scope


@dataclass(frozen=True, slots=True)
class Law:
    """A statement that weights the admitted worlds: a belief with its calibration evidence."""

    proposition: Proposition
    fitted_on: tuple[str, ...]
    coverage: Fraction
    score: Fraction
    known_at: Instant
    scope: Scope
