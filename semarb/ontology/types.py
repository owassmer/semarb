"""The ontology's types. Generated from lean/SemArb/Ontology.lean by lean/tools/export_schema.py.

Edit the Lean and regenerate. Each type has Lean's name, fields, and docstring. An inductive
whose constructors carry nothing is an Enum. Any other inductive is a class whose constructors
are classes inside it under their Lean names. A structure is a dataclass, and a structure
indexed by a value carries the index as its first field.
"""

from __future__ import annotations

import enum
import json
from dataclasses import dataclass
from fractions import Fraction


class _Applied:
    """A type that takes arguments in Lean."""

    def __class_getitem__(cls, item):
        return cls


class Rounding(enum.Enum):
    """How an amount is rounded to a multiple of a quantum."""
    down = "down"
    up = "up"
    halfUp = "halfUp"
    halfEven = "halfEven"


class Expr(_Applied):
    """An amount expression over inputs of type `ι`."""

    @dataclass(frozen=True, slots=True)
    class const:
        value: Fraction

    @dataclass(frozen=True, slots=True)
    class input:
        name: object

    @dataclass(frozen=True, slots=True)
    class add:
        a: Expr[object]
        b: Expr[object]

    @dataclass(frozen=True, slots=True)
    class mul:
        a: Expr[object]
        b: Expr[object]

    @dataclass(frozen=True, slots=True)
    class neg:
        a: Expr[object]

    @dataclass(frozen=True, slots=True)
    class div:
        a: Expr[object]
        b: Expr[object]

    @dataclass(frozen=True, slots=True)
    class least:
        a: Expr[object]
        b: Expr[object]

    @dataclass(frozen=True, slots=True)
    class greatest:
        a: Expr[object]
        b: Expr[object]

    @dataclass(frozen=True, slots=True)
    class ifLe:
        """`whenLe` if `a` is at most `b`, and `otherwise` if it is greater."""
        a: Expr[object]
        b: Expr[object]
        when_le: Expr[object]
        otherwise: Expr[object]

    @dataclass(frozen=True, slots=True)
    class round:
        mode: Rounding
        quantum: Fraction
        a: Expr[object]


class Kind(enum.Enum):
    """The kinds of thing that have names."""
    party = "party"
    source = "source"
    version = "version"
    passage = "passage"
    agreement = "agreement"
    role = "role"
    term = "term"
    quantity = "quantity"
    asset = "asset"
    clock = "clock"
    protocol = "protocol"
    state = "state"
    step = "step"
    interest = "interest"
    occurrence = "occurrence"


@dataclass(frozen=True, slots=True)
class Name:
    """A name of a thing of a kind. That two names are of one thing is a statement the desk holds with its evidence."""
    kind: Kind
    name: str


@dataclass(frozen=True, slots=True)
class Instant:
    """An instant: a tick count on a clock."""
    clock: Name
    tick: int


class LegalRelation(enum.Enum):
    """The four pairs of legal relation a term can create (Hohfeld)."""
    duty = "duty"
    permission = "permission"
    power = "power"
    immunity = "immunity"


class PartyKind(_Applied):
    """A party is a legal person, or a mechanism whose behavior a source fixes."""

    @dataclass(frozen=True, slots=True)
    class legalPerson:
        pass

    @dataclass(frozen=True, slots=True)
    class mechanism:
        governed_by: Name


class AssetKind(_Applied):
    """An asset is a currency, a token of an issuer, or holdings of an instrument."""

    @dataclass(frozen=True, slots=True)
    class currency:
        code: str

    @dataclass(frozen=True, slots=True)
    class token:
        issuer: Name
        symbol: str

    @dataclass(frozen=True, slots=True)
    class instrument:
        agreement: Name


class PriorityKey(enum.Enum):
    """A key by which a protocol orders standing interest."""
    price = "price"
    time = "time"
    size = "size"
    proRata = "proRata"
    requester = "requester"


class FillInput(enum.Enum):
    """What a fill gives a term to read."""
    quantity = "quantity"
    price = "price"
    maker = "maker"
    buys = "buys"


class StepInput(enum.Enum):
    """What a step of an interest gives a term to read."""
    quantity = "quantity"
    limit = "limit"
    buys = "buys"
    holding = "holding"
    remaining = "remaining"


class ExerciseInput(enum.Enum):
    """What a holder's exercise gives a term to read."""
    quantity = "quantity"


class Cause(_Applied):
    """What makes a term pay."""

    @dataclass(frozen=True, slots=True)
    class fill:
        """A fill of an interest routed through the term's agreement."""

    @dataclass(frozen=True, slots=True)
    class determination:
        """A value fixed under a power."""
        power: Name

    @dataclass(frozen=True, slots=True)
    class tick:
        """Each whole period on a clock."""
        clock: Name
        period: int

    @dataclass(frozen=True, slots=True)
    class step:
        """A step of an interest routed through the term's agreement."""
        taken: Name

    @dataclass(frozen=True, slots=True)
    class exercise:
        """The holder's own exercise."""


class Input(_Applied):
    """What an expression of a term can read: what its cause gives, what the term carried, what the account's other terms post on the same cause, and the standing of the world when the cause happened."""

    @dataclass(frozen=True, slots=True)
    class own:
        """An input the term's cause gives."""
        input: object

    @dataclass(frozen=True, slots=True)
    class carried:
        """What the term carried from the earlier fills of the same interest."""
        slot: int

    @dataclass(frozen=True, slots=True)
    class net:
        """What the account's other terms post to the balance of the term's asset on this cause."""

    @dataclass(frozen=True, slots=True)
    class balance:
        """The account's balance in an asset."""
        asset: Name

    @dataclass(frozen=True, slots=True)
    class encumbrance:
        """The encumbrance on the account's balance in an asset."""
        asset: Name

    @dataclass(frozen=True, slots=True)
    class determined:
        """The latest value fixed under a power."""
        power: Name

    @dataclass(frozen=True, slots=True)
    class reported:
        """The latest value a publisher reported of a quantity."""
        quantity: Name
        publisher: Name


class Conduct(_Applied):
    """What a term is about: something the bound role does."""

    @dataclass(frozen=True, slots=True)
    class pay:
        """Pay the holder role: on each cause, an amount of an asset, to the balance or to the encumbrance on it, with what the term carries to the next fill of the same interest."""
        cause: Cause
        asset: Name
        encumbers: bool
        amount: Expr[Input[object]]
        carries: tuple[Expr[Input[object]], ...]

    @dataclass(frozen=True, slots=True)
    class keep:
        """Record and pay the holder role's balances, under the rules of a pool."""
        pool: Name

    @dataclass(frozen=True, slots=True)
    class trade:
        """Send the steps of a protocol on an asset, at a tick and a minimum quantity."""
        asset: Name
        protocol: Name
        tick: Fraction
        minimum: Fraction

    @dataclass(frozen=True, slots=True)
    class accept:
        """Accept a step of an interest charged to the pool: the shortfall is at most zero."""
        taken: Name
        shortfall: Expr[Input[StepInput]]

    @dataclass(frozen=True, slots=True)
    class hold:
        """Keep a limit at most zero."""
        limit: Expr[Input[object]]

    @dataclass(frozen=True, slots=True)
    class move:
        """Move an asset between two accounts by a protocol."""
        asset: Name
        protocol: Name

    @dataclass(frozen=True, slots=True)
    class report:
        """Report a quantity."""
        quantity: Name

    @dataclass(frozen=True, slots=True)
    class fix:
        """Fix the value a quantity is paid on."""
        quantity: Name

    @dataclass(frozen=True, slots=True)
    class halt:
        """Halt and resume trading on a listing."""
        listing: Name

    @dataclass(frozen=True, slots=True)
    class bust:
        """Bust a trade on a listing."""
        listing: Name

    @dataclass(frozen=True, slots=True)
    class liquidate:
        """Liquidate the holdings of an account."""
        account: Name

    @dataclass(frozen=True, slots=True)
    class amend:
        """Issue versions of a source."""
        source: Name

    @dataclass(frozen=True, slots=True)
    class terminate:
        """End an agreement."""
        agreement: Name


@dataclass(frozen=True, slots=True)
class TermContent:
    """What a term provides: a legal relation over a conduct. A payment is a duty to pay, an admission to trading a permission to trade, a determination a power to fix, a market maker's obligation a duty to trade, and finality an immunity from a bust."""
    relation: LegalRelation
    conduct: Conduct


class Ty(_Applied):
    """The types a relation's value ranges over."""

    @dataclass(frozen=True, slots=True)
    class thing:
        kind: Kind

    @dataclass(frozen=True, slots=True)
    class truth:
        pass

    @dataclass(frozen=True, slots=True)
    class natural:
        pass

    @dataclass(frozen=True, slots=True)
    class rational:
        pass

    @dataclass(frozen=True, slots=True)
    class list:
        of: Ty

    @dataclass(frozen=True, slots=True)
    class partyKind:
        pass

    @dataclass(frozen=True, slots=True)
    class assetKind:
        pass

    @dataclass(frozen=True, slots=True)
    class termContent:
        pass

    @dataclass(frozen=True, slots=True)
    class priorityKey:
        pass


class Relation(enum.Enum):
    """The relations sources state. Each has one subject and one value."""
    partyKind = "partyKind"
    issuer = "issuer"
    passageOf = "passageOf"
    terms = "terms"
    statedAt = "statedAt"
    bound = "bound"
    holder = "holder"
    content = "content"
    assetKind = "assetKind"
    fixedBy = "fixedBy"
    priority = "priority"
    atomic = "atomic"
    rests = "rests"
    stepOf = "stepOf"
    stepFrom = "stepFrom"
    stepTo = "stepTo"
    sentBy = "sentBy"
    within = "within"
    scale = "scale"
    perSecond = "perSecond"


@dataclass(frozen=True, slots=True)
class Stamped(_Applied):
    """What a mechanism wrote, with the instant it wrote it at."""
    instant: Instant
    what: object


@dataclass(frozen=True, slots=True)
class Report:
    """A publisher states a value of a quantity."""
    value: Fraction
    revises: Name | None


class Exercise(_Applied):
    """The holder of a power exercises it. What it can do is the conduct of its term."""

    @dataclass(frozen=True, slots=True)
    class fixes:
        """It fixes the value the quantity is paid on."""
        value: Fraction

    @dataclass(frozen=True, slots=True)
    class halts:
        pass

    @dataclass(frozen=True, slots=True)
    class resumes:
        pass

    @dataclass(frozen=True, slots=True)
    class busts:
        trade: Name

    @dataclass(frozen=True, slots=True)
    class liquidates:
        pass


class MarketEvent(_Applied):
    """What a venue's protocol writes on a listing."""

    @dataclass(frozen=True, slots=True)
    class level:
        """The quantity now standing at a price. Signed: positive bids, negative offers."""
        price: Fraction
        quantity: Fraction

    @dataclass(frozen=True, slots=True)
    class trade:
        """A match."""
        price: Fraction
        quantity: Fraction

    @dataclass(frozen=True, slots=True)
    class fill:
        """The allocation of a trade to an interest. Signed: positive buys."""
        trade: Name
        interest: Name
        quantity: Fraction
        maker: bool

    @dataclass(frozen=True, slots=True)
    class step:
        """An interest takes a step of the protocol. A step the desk sent names the act that sent it."""
        interest: Name
        taken: Name
        sent: Name | None


@dataclass(frozen=True, slots=True)
class RailEvent:
    """A transfer takes a step of its rail's protocol."""
    transfer: Name
    taken: Name
    sent: Name | None


@dataclass(frozen=True, slots=True)
class Posting:
    """A keeper changes a balance or the encumbrance on it. What an account's terms provide on a cause is a list of these."""
    asset: Name
    amount: Fraction
    encumbers: bool
    performs: Name
    cause: Name | None


class SourceEvent(_Applied):
    """An issuer publishes or withdraws a version of its source."""

    @dataclass(frozen=True, slots=True)
    class issued:
        version: Name
        effective: Instant | None
        supersedes: tuple[Name, ...]

    @dataclass(frozen=True, slots=True)
    class withdrawn:
        version: Name


class AgreementEvent(_Applied):
    """The parties begin an agreement under its sources, change who fills a role, or end it."""

    @dataclass(frozen=True, slots=True)
    class began:
        sources: tuple[Name, ...]
        fills: tuple[tuple[Name, Name], ...]

    @dataclass(frozen=True, slots=True)
    class assigned:
        role: Name
        party: Name

    @dataclass(frozen=True, slots=True)
    class ended:
        pass


class Work(enum.Enum):
    """The desk's own work."""
    read = "read"
    inquire = "inquire"
    acquire = "acquire"
    compute = "compute"
    train = "train"


class Act(_Applied):
    """One act of the desk. It takes effect once, under the name it is written with."""

    @dataclass(frozen=True, slots=True)
    class opens:
        """Open an interest on a listing by a protocol's opening step, from an account, by a route. The quantity is signed: positive buys."""
        account: Name
        listing: Name
        through: tuple[Name, ...]
        taken: Name
        quantity: Fraction
        limit: Fraction

    @dataclass(frozen=True, slots=True)
    class sends:
        """Send a later step of the protocol on an interest."""
        interest: Name
        listing: Name
        taken: Name

    @dataclass(frozen=True, slots=True)
    class transfers:
        """Open a transfer on a rail by its protocol's opening step."""
        rail: Name
        origin: Name
        destination: Name
        taken: Name
        asset: Name
        amount: Fraction

    @dataclass(frozen=True, slots=True)
    class exercises:
        account: Name
        instrument: Name
        quantity: Fraction

    @dataclass(frozen=True, slots=True)
    class works:
        """Work on the desk's own state, with its cost."""
        work: Work
        cost: Fraction


class Stratum(enum.Enum):
    """What a statement that restricts the admitted worlds rests on. The five strata, with the names their non-interference theorems are proved under."""
    recordObs = "recordObs"
    corpusDecl = "corpusDecl"
    defEq = "defEq"
    normConseq = "normConseq"
    queryHyp = "queryHyp"


class Force(enum.Enum):
    """Whether stating a thing makes it so. Held on the two primary strata."""
    constitutive = "constitutive"
    reportive = "reportive"


class Basis(_Applied):
    """What a constraint rests on: a primary statement with its force, or a consequence."""

    @dataclass(frozen=True, slots=True)
    class record:
        force: Force

    @dataclass(frozen=True, slots=True)
    class declaration:
        force: Force

    @dataclass(frozen=True, slots=True)
    class definition:
        pass

    @dataclass(frozen=True, slots=True)
    class consequence:
        pass

    @dataclass(frozen=True, slots=True)
    class hypothesis:
        pass


@dataclass(frozen=True, slots=True)
class Interval:
    """A closed interval of amounts."""
    lo: Fraction
    hi: Fraction


class Bound(_Applied):
    """What is known of one amount: the amounts the evidence admits."""

    @dataclass(frozen=True, slots=True)
    class exactly:
        value: Fraction

    @dataclass(frozen=True, slots=True)
    class within:
        interval: Interval

    @dataclass(frozen=True, slots=True)
    class among:
        values: tuple[Fraction, ...]


class Reading(_Applied):
    """An amount a world has at an instant."""

    @dataclass(frozen=True, slots=True)
    class quantity:
        """The value of a quantity."""
        quantity: Name

    @dataclass(frozen=True, slots=True)
    class reported:
        """The latest value a publisher reported of a quantity."""
        quantity: Name
        publisher: Name

    @dataclass(frozen=True, slots=True)
    class determined:
        """The latest value fixed under a power."""
        power: Name

    @dataclass(frozen=True, slots=True)
    class balance:
        """The balance of an account in an asset."""
        account: Name
        asset: Name

    @dataclass(frozen=True, slots=True)
    class encumbrance:
        """The encumbrance on an account's balance in an asset."""
        account: Name
        asset: Name

    @dataclass(frozen=True, slots=True)
    class filled:
        """The quantity of an interest filled on a listing. Signed: positive bought."""
        listing: Name
        interest: Name

    @dataclass(frozen=True, slots=True)
    class completion:
        """What one unit of an instrument has paid its holder."""
        instrument: Name


class Proposition(_Applied):
    """What a statement says, in the schema's terms."""

    @dataclass(frozen=True, slots=True)
    class fact:
        """A relation takes a value at a subject."""
        fact: Fact

    @dataclass(frozen=True, slots=True)
    class amount:
        """An amount the world has lies in a bound."""
        of: Reading
        bound: Bound

    @dataclass(frozen=True, slots=True)
    class state:
        """An interest on a listing is in a state."""
        listing: Name
        interest: Name
        state: Name

    @dataclass(frozen=True, slots=True)
    class jointImage:
        """The joint completion of these instruments lies in a union of pieces."""
        instruments: tuple[Name, ...]
        pieces: tuple[tuple[Expr[int], ...], ...]


@dataclass(frozen=True, slots=True)
class Scope:
    """What a statement or a certificate covers."""
    instruments: tuple[Name, ...]
    quantities: tuple[Name, ...]
    versions: tuple[Name, ...]


@dataclass(frozen=True, slots=True)
class Evidence:
    """What a statement rests on."""
    passages: tuple[Name, ...]
    records: tuple[Name, ...]
    trace: tuple[tuple[str, str], ...]


@dataclass(frozen=True, slots=True)
class Constraint:
    """A statement that restricts the admitted worlds. Where a reading leaves alternatives, the statement holds all of them, and a world is admitted when one of them holds in it."""
    alternatives: tuple[Proposition, ...]
    basis: Basis
    evidence: Evidence
    valid_from: Instant | None
    valid_until: Instant | None
    known_at: Instant
    scope: Scope


@dataclass(frozen=True, slots=True)
class Cell:
    """A cell of a discretization: the worlds in which each of its propositions holds."""
    holds: tuple[Proposition, ...]


@dataclass(frozen=True, slots=True)
class Focal:
    """A focal element of a random set: an interval with its mass."""
    support: Interval
    mass: Fraction


@dataclass(frozen=True, slots=True)
class BoxPoint:
    """A point of a p-box: the probability of being at most `threshold` lies in `[lower, upper]`."""
    threshold: Fraction
    lower: Fraction
    upper: Fraction


class LawSet(_Applied):
    """A set of laws over the cells of a discretization."""

    @dataclass(frozen=True, slots=True)
    class exactly:
        weights: tuple[Fraction, ...]

    @dataclass(frozen=True, slots=True)
    class linear:
        """The laws `p` with `coefficients · p ≤ bound` for each row."""
        rows: tuple[tuple[tuple[Fraction, ...], Fraction], ...]

    @dataclass(frozen=True, slots=True)
    class ball:
        """The laws `p` whose Kullback–Leibler divergence from the center, `KL(center ‖ p)`, is at most the radius."""
        center: tuple[Fraction, ...]
        radius: Fraction


class Belief(_Applied):
    """What the desk believes of the admitted worlds: a set of laws."""

    @dataclass(frozen=True, slots=True)
    class cells:
        """Over the cells of a discretization: a union of law sets."""
        cells: tuple[Cell, ...]
        laws: tuple[LawSet, ...]

    @dataclass(frozen=True, slots=True)
    class randomSet:
        """Over one amount: masses on intervals."""
        of: Reading
        focals: tuple[Focal, ...]

    @dataclass(frozen=True, slots=True)
    class pbox:
        """Over one amount: bounds on its distribution function."""
        of: Reading
        points: tuple[BoxPoint, ...]


@dataclass(frozen=True, slots=True)
class Law:
    """A statement that weights the admitted worlds: a belief with its calibration evidence."""
    belief: Belief
    fitted_on: tuple[Name, ...]
    coverage: Fraction
    score: Fraction
    known_at: Instant
    scope: Scope


class Certificate(_Applied):
    """A proof object the exact core checks for a scope."""

    @dataclass(frozen=True, slots=True)
    class lower:
        bound: Fraction
        portfolio: tuple[tuple[Name, Fraction], ...]

    @dataclass(frozen=True, slots=True)
    class upper:
        bound: Fraction
        measure: tuple[Fraction, ...]

    @dataclass(frozen=True, slots=True)
    class bracket:
        lower: Fraction
        upper: Fraction

    @dataclass(frozen=True, slots=True)
    class counterexample:
        cell: Cell


class Derivation(_Applied):
    """What the reader and the exact core add to what the desk holds."""

    @dataclass(frozen=True, slots=True)
    class constraint:
        constraint: Constraint

    @dataclass(frozen=True, slots=True)
    class law:
        law: Law

    @dataclass(frozen=True, slots=True)
    class certificate:
        scope: Scope
        certificate: Certificate


@dataclass(frozen=True, slots=True)
class Record:
    """Bytes received from one origin over one channel. The record is named by the SHA-256 of its bytes."""
    origin: Name
    channel: str
    source_instant: Instant | None
    received_monotonic: Instant
    received_wall: Instant
    available: Instant


class Mechanism(_Applied):
    """What makes an occurrence happen. Every occurrence has exactly one."""

    @dataclass(frozen=True, slots=True)
    class nature:
        """The world moving a quantity."""
        quantity: Name

    @dataclass(frozen=True, slots=True)
    class publisher:
        """A publisher reporting a quantity."""
        quantity: Name
        party: Name

    @dataclass(frozen=True, slots=True)
    class power:
        """The holder of a power exercising it."""
        term: Name

    @dataclass(frozen=True, slots=True)
    class venue:
        """A venue's protocol on a listing."""
        listing: Name

    @dataclass(frozen=True, slots=True)
    class rail:
        """A rail's protocol."""
        rail: Name

    @dataclass(frozen=True, slots=True)
    class keeper:
        """The keeper of an account."""
        account: Name

    @dataclass(frozen=True, slots=True)
    class issuer:
        """The issuer of a source."""
        source: Name

    @dataclass(frozen=True, slots=True)
    class parties:
        """The parties to an agreement."""
        agreement: Name

    @dataclass(frozen=True, slots=True)
    class desk:
        """The desk's policy."""

    @dataclass(frozen=True, slots=True)
    class arrival:
        """Arrival of an origin's bytes at the desk."""
        origin: Name

    @dataclass(frozen=True, slots=True)
    class reader:
        """The desk's reader and exact core."""


@dataclass(frozen=True, slots=True)
class Standing:
    """What an agreement is at an instant: the sources it stands under, who fills its roles, and whether it has ended."""
    sources: tuple[Name, ...]
    fills: tuple[tuple[Name, Name], ...]
    ended: bool


@dataclass(frozen=True, slots=True)
class Keeping:
    """What an account is under: its pool, and the party its balances are owed to."""
    pool: Name
    keeper: Name | None
    holder: Name


@dataclass(frozen=True, slots=True)
class Trading:
    """What a listing admits to trading."""
    asset: Name
    protocol: Name
    tick: Fraction
    minimum: Fraction


@dataclass(frozen=True, slots=True)
class Payer(_Applied):
    """A term that pays on a cause, as one account sees it: the sign is plus one where the party the account's balances are owed to holds the term, and minus one where the term binds it."""
    term: Name
    sign: Fraction
    asset: Name
    encumbers: bool
    amount: Expr[Input[object]]
    carries: tuple[Expr[Input[object]], ...]


@dataclass(frozen=True, slots=True)
class Opened:
    """The act of the desk that opened an interest."""
    act: Name
    account: Name
    through: tuple[Name, ...]
    taken: Name
    quantity: Fraction
    limit: Fraction


@dataclass(frozen=True, slots=True)
class FillFacts:
    """What a fill gives a term to read, with its name and its instant."""
    occurrence: Name
    instant: Instant
    quantity: Fraction
    price: Fraction
    maker: bool
    buys: bool
    busted: bool


SIGNATURE: dict[Relation, tuple[Kind, object]] = {
    Relation.partyKind: (Kind.party, json.loads('"PartyKind"')),
    Relation.issuer: (Kind.source, json.loads('["Name", "Kind.party"]')),
    Relation.passageOf: (Kind.passage, json.loads('["Name", "Kind.version"]')),
    Relation.terms: (Kind.agreement, json.loads('["List", ["Name", "Kind.term"]]')),
    Relation.statedAt: (Kind.term, json.loads('["Name", "Kind.passage"]')),
    Relation.bound: (Kind.term, json.loads('["Name", "Kind.role"]')),
    Relation.holder: (Kind.term, json.loads('["Name", "Kind.role"]')),
    Relation.content: (Kind.term, json.loads('"TermContent"')),
    Relation.assetKind: (Kind.asset, json.loads('"AssetKind"')),
    Relation.fixedBy: (Kind.protocol, json.loads('["Name", "Kind.passage"]')),
    Relation.priority: (Kind.protocol, json.loads('["List", "PriorityKey"]')),
    Relation.atomic: (Kind.protocol, json.loads('"Bool"')),
    Relation.rests: (Kind.state, json.loads('"Bool"')),
    Relation.stepOf: (Kind.step, json.loads('["Name", "Kind.protocol"]')),
    Relation.stepFrom: (Kind.step, json.loads('["Name", "Kind.state"]')),
    Relation.stepTo: (Kind.step, json.loads('["Name", "Kind.state"]')),
    Relation.sentBy: (Kind.step, json.loads('["Name", "Kind.role"]')),
    Relation.within: (Kind.step, json.loads('"Rat"')),
    Relation.scale: (Kind.clock, json.loads('["Name", "Kind.clock"]')),
    Relation.perSecond: (Kind.clock, json.loads('"Nat"')),
}
"""For each relation, the kind of its subject and the tree of its value type."""

ENTRY: dict[str, object] = {
    'nature': json.loads('["Stamped", "Rat"]'),
    'publisher': json.loads('["Stamped", "Report"]'),
    'power': json.loads('["Stamped", "Exercise"]'),
    'venue': json.loads('["Stamped", "MarketEvent"]'),
    'rail': json.loads('["Stamped", "RailEvent"]'),
    'keeper': json.loads('["Stamped", "Posting"]'),
    'issuer': json.loads('["Stamped", "SourceEvent"]'),
    'parties': json.loads('["Stamped", "AgreementEvent"]'),
    'desk': json.loads('["Stamped", "Act"]'),
    'arrival': json.loads('"Record"'),
    'reader': json.loads('["Stamped", "Derivation"]'),
}
"""For each constructor of Mechanism, the tree of the type of what it writes."""

OWN: dict[str, object] = {
    'fill': json.loads('"FillInput"'),
    'determination': json.loads('"Empty"'),
    'tick': json.loads('"Empty"'),
    'step': json.loads('"StepInput"'),
    'exercise': json.loads('"ExerciseInput"'),
}
"""For each constructor of Cause, the tree of the type of what it gives a term to read."""

DECLARED: dict = json.loads('{"Rounding":{"form":"inductive","parameters":[],"doc":"How an amount is rounded to a multiple of a quantum.","fields":[],"constructors":[["down",[],"To the multiple at or below."],["up",[],"To the multiple at or above."],["halfUp",[],"To the nearest multiple, a half going up."],["halfEven",[],"To the nearest multiple, a half going to the even multiple."]]},"Expr":{"form":"inductive","parameters":[["ι","Type"]],"doc":"An amount expression over inputs of type `ι`.","fields":[],"constructors":[["const",[["value","Rat"]],""],["input",[["name","ι"]],""],["add",[["a",["Expr","ι"]],["b",["Expr","ι"]]],""],["mul",[["a",["Expr","ι"]],["b",["Expr","ι"]]],""],["neg",[["a",["Expr","ι"]]],""],["div",[["a",["Expr","ι"]],["b",["Expr","ι"]]],""],["least",[["a",["Expr","ι"]],["b",["Expr","ι"]]],""],["greatest",[["a",["Expr","ι"]],["b",["Expr","ι"]]],""],["ifLe",[["a",["Expr","ι"]],["b",["Expr","ι"]],["whenLe",["Expr","ι"]],["otherwise",["Expr","ι"]]],"`whenLe` if `a` is at most `b`, and `otherwise` if it is greater."],["round",[["mode","Rounding"],["quantum","Rat"],["a",["Expr","ι"]]],""]]},"Kind":{"form":"inductive","parameters":[],"doc":"The kinds of thing that have names.","fields":[],"constructors":[["party",[],"A legal person or a mechanism."],["source",[],"A document, record series, or program with one issuer."],["version",[],"The exact bytes of a source at one publication, named by their SHA-256."],["passage",[],"An addressable span of a version, named by the version and the span."],["agreement",[],"A legal relationship among parties, each in a role it names."],["role",[],"A role an agreement or a protocol names."],["term",[],"One legal relation an agreement creates between two of its roles."],["quantity",[],"Something that is the case in the world and takes a value over time."],["asset",[],"What a balance is an amount of."],["clock",[],"A count of ticks at a rate, on a scale."],["protocol",[],"A procedure a rulebook fixes for turning interest into trades, or for moving an asset."],["state",[],"A state of a protocol."],["step",[],"A step of a protocol: a message that takes an interest from one state to another."],["interest",[],"A standing offer, request, order, or transfer under a protocol, named by the mechanism that holds it."],["occurrence",[],"Something that happened, named by the mechanism that wrote it."]]},"Name":{"form":"structure","parameters":[["kind","Kind"]],"doc":"A name of a thing of a kind. That two names are of one thing is a statement the desk holds with its evidence.","fields":[["name","String",""]],"constructors":[]},"Instant":{"form":"structure","parameters":[],"doc":"An instant: a tick count on a clock.","fields":[["clock",["Name","Kind.clock"],""],["tick","Int",""]],"constructors":[]},"LegalRelation":{"form":"inductive","parameters":[],"doc":"The four pairs of legal relation a term can create (Hohfeld).","fields":[],"constructors":[["duty",[],"The bound role must."],["permission",[],"The bound role may."],["power",[],"The bound role can, and the holder role is subject to it."],["immunity",[],"The bound role is safe from it."]]},"PartyKind":{"form":"inductive","parameters":[],"doc":"A party is a legal person, or a mechanism whose behavior a source fixes.","fields":[],"constructors":[["legalPerson",[],""],["mechanism",[["governedBy",["Name","Kind.source"]]],""]]},"AssetKind":{"form":"inductive","parameters":[],"doc":"An asset is a currency, a token of an issuer, or holdings of an instrument.","fields":[],"constructors":[["currency",[["code","String"]],""],["token",[["issuer",["Name","Kind.party"]],["symbol","String"]],""],["instrument",[["agreement",["Name","Kind.agreement"]]],""]]},"PriorityKey":{"form":"inductive","parameters":[],"doc":"A key by which a protocol orders standing interest.","fields":[],"constructors":[["price",[],""],["time",[],""],["size",[],""],["proRata",[],""],["requester",[],""]]},"FillInput":{"form":"inductive","parameters":[],"doc":"What a fill gives a term to read.","fields":[],"constructors":[["quantity",[],"The absolute quantity filled."],["price",[],"The price of the trade."],["maker",[],"One when the interest filled was standing, and zero when it took."],["buys",[],"One when the fill buys, and zero when it sells."]]},"StepInput":{"form":"inductive","parameters":[],"doc":"What a step of an interest gives a term to read.","fields":[],"constructors":[["quantity",[],"The absolute quantity of the interest."],["limit",[],"The limit price of the interest."],["buys",[],"One when the interest buys, and zero when it sells."],["holding",[],"The account\'s balance in the asset the interest is on."],["remaining",[],"The quantity of the interest still to fill."]]},"ExerciseInput":{"form":"inductive","parameters":[],"doc":"What a holder\'s exercise gives a term to read.","fields":[],"constructors":[["quantity",[],"The quantity exercised."]]},"Cause":{"form":"inductive","parameters":[],"doc":"What makes a term pay.","fields":[],"constructors":[["fill",[],"A fill of an interest routed through the term\'s agreement."],["determination",[["power",["Name","Kind.term"]]],"A value fixed under a power."],["tick",[["clock",["Name","Kind.clock"]],["period","Int"]],"Each whole period on a clock."],["step",[["taken",["Name","Kind.step"]]],"A step of an interest routed through the term\'s agreement."],["exercise",[],"The holder\'s own exercise."]]},"Input":{"form":"inductive","parameters":[["Own","Type"]],"doc":"What an expression of a term can read: what its cause gives, what the term carried, what the account\'s other terms post on the same cause, and the standing of the world when the cause happened.","fields":[],"constructors":[["own",[["input","Own"]],"An input the term\'s cause gives."],["carried",[["slot","Nat"]],"What the term carried from the earlier fills of the same interest."],["net",[],"What the account\'s other terms post to the balance of the term\'s asset on this cause."],["balance",[["asset",["Name","Kind.asset"]]],"The account\'s balance in an asset."],["encumbrance",[["asset",["Name","Kind.asset"]]],"The encumbrance on the account\'s balance in an asset."],["determined",[["power",["Name","Kind.term"]]],"The latest value fixed under a power."],["reported",[["quantity",["Name","Kind.quantity"]],["publisher",["Name","Kind.party"]]],"The latest value a publisher reported of a quantity."]]},"Conduct":{"form":"inductive","parameters":[],"doc":"What a term is about: something the bound role does.","fields":[],"constructors":[["pay",[["cause","Cause"],["asset",["Name","Kind.asset"]],["encumbers","Bool"],["amount",["Expr",["Input",["Cause.Own","cause"]]]],["carries",["List",["Expr",["Input",["Cause.Own","cause"]]]]]],"Pay the holder role: on each cause, an amount of an asset, to the balance or to the encumbrance on it, with what the term carries to the next fill of the same interest."],["keep",[["pool",["Name","Kind.agreement"]]],"Record and pay the holder role\'s balances, under the rules of a pool."],["trade",[["asset",["Name","Kind.asset"]],["protocol",["Name","Kind.protocol"]],["tick","Rat"],["minimum","Rat"]],"Send the steps of a protocol on an asset, at a tick and a minimum quantity."],["accept",[["taken",["Name","Kind.step"]],["shortfall",["Expr",["Input","StepInput"]]]],"Accept a step of an interest charged to the pool: the shortfall is at most zero."],["hold",[["limit",["Expr",["Input","Empty"]]]],"Keep a limit at most zero."],["move",[["asset",["Name","Kind.asset"]],["protocol",["Name","Kind.protocol"]]],"Move an asset between two accounts by a protocol."],["report",[["quantity",["Name","Kind.quantity"]]],"Report a quantity."],["fix",[["quantity",["Name","Kind.quantity"]]],"Fix the value a quantity is paid on."],["halt",[["listing",["Name","Kind.agreement"]]],"Halt and resume trading on a listing."],["bust",[["listing",["Name","Kind.agreement"]]],"Bust a trade on a listing."],["liquidate",[["account",["Name","Kind.agreement"]]],"Liquidate the holdings of an account."],["amend",[["source",["Name","Kind.source"]]],"Issue versions of a source."],["terminate",[["agreement",["Name","Kind.agreement"]]],"End an agreement."]]},"TermContent":{"form":"structure","parameters":[],"doc":"What a term provides: a legal relation over a conduct. A payment is a duty to pay, an admission to trading a permission to trade, a determination a power to fix, a market maker\'s obligation a duty to trade, and finality an immunity from a bust.","fields":[["relation","LegalRelation",""],["conduct","Conduct",""]],"constructors":[]},"Ty":{"form":"inductive","parameters":[],"doc":"The types a relation\'s value ranges over.","fields":[],"constructors":[["thing",[["kind","Kind"]],""],["truth",[],""],["natural",[],""],["rational",[],""],["list",[["of","Ty"]],""],["partyKind",[],""],["assetKind",[],""],["termContent",[],""],["priorityKey",[],""]]},"Relation":{"form":"inductive","parameters":[],"doc":"The relations sources state. Each has one subject and one value.","fields":[],"constructors":[["partyKind",[],"Whether a party is a legal person or a mechanism."],["issuer",[],"The party that issues a source."],["passageOf",[],"The version a passage is a span of."],["terms",[],"The terms of an agreement, across the versions of its sources."],["statedAt",[],"The passage that states a term."],["bound",[],"The role a term binds."],["holder",[],"The role a term is owed to or exercised by."],["content",[],"What a term provides."],["assetKind",[],"What an asset is."],["fixedBy",[],"The rulebook passage that fixes a protocol."],["priority",[],"The keys by which a protocol orders standing interest, first key first."],["atomic",[],"An interest under the protocol fills whole."],["rests",[],"Interest in this state is standing: others can act on it."],["stepOf",[],"The protocol a step is of."],["stepFrom",[],"The state a step leaves. A step that opens an interest has none."],["stepTo",[],"The state a step enters."],["sentBy",[],"The role that sends a step."],["within",[],"The seconds after entering the state a step leaves within which the step is taken."],["scale",[],"The scale a clock realizes. Instants on clocks of one scale are compared."],["perSecond",[],"The ticks of a clock in one second."]]},"Stated":{"form":"structure","parameters":[],"doc":"What sources state and what things are: the value of each relation at each subject that has one.","fields":[["rel",["fun","Relation",["Name",["Relation.dom","r"]],["Option",["Ty.interp",["Relation.cod","r"]]]],""]],"constructors":[]},"Fact":{"form":"structure","parameters":[],"doc":"One fact: a relation, its subject, and its value. The statement language has exactly the relations the signature has.","fields":[["relation","Relation",""],["subject","dependent",""],["value","dependent",""]],"constructors":[]},"Stamped":{"form":"structure","parameters":[["α","Type"]],"doc":"What a mechanism wrote, with the instant it wrote it at.","fields":[["instant","Instant",""],["what","α",""]],"constructors":[]},"Report":{"form":"structure","parameters":[],"doc":"A publisher states a value of a quantity.","fields":[["value","Rat",""],["revises",["Option",["Name","Kind.occurrence"]],"The earlier report this one revises."]],"constructors":[]},"Exercise":{"form":"inductive","parameters":[],"doc":"The holder of a power exercises it. What it can do is the conduct of its term.","fields":[],"constructors":[["fixes",[["value","Rat"]],"It fixes the value the quantity is paid on."],["halts",[],""],["resumes",[],""],["busts",[["trade",["Name","Kind.occurrence"]]],""],["liquidates",[],""]]},"MarketEvent":{"form":"inductive","parameters":[],"doc":"What a venue\'s protocol writes on a listing.","fields":[],"constructors":[["level",[["price","Rat"],["quantity","Rat"]],"The quantity now standing at a price. Signed: positive bids, negative offers."],["trade",[["price","Rat"],["quantity","Rat"]],"A match."],["fill",[["trade",["Name","Kind.occurrence"]],["interest",["Name","Kind.interest"]],["quantity","Rat"],["maker","Bool"]],"The allocation of a trade to an interest. Signed: positive buys."],["step",[["interest",["Name","Kind.interest"]],["taken",["Name","Kind.step"]],["sent",["Option",["Name","Kind.occurrence"]]]],"An interest takes a step of the protocol. A step the desk sent names the act that sent it."]]},"RailEvent":{"form":"structure","parameters":[],"doc":"A transfer takes a step of its rail\'s protocol.","fields":[["transfer",["Name","Kind.interest"],""],["taken",["Name","Kind.step"],""],["sent",["Option",["Name","Kind.occurrence"]],"The act of the desk that sent the step."]],"constructors":[]},"Posting":{"form":"structure","parameters":[],"doc":"A keeper changes a balance or the encumbrance on it. What an account\'s terms provide on a cause is a list of these.","fields":[["asset",["Name","Kind.asset"],""],["amount","Rat",""],["encumbers","Bool","The posting changes the encumbrance on the balance, and the balance stays."],["performs",["Name","Kind.term"],"The term the posting performs."],["cause",["Option",["Name","Kind.occurrence"]],"The occurrence that caused it. A posting a clock caused has none."]],"constructors":[]},"SourceEvent":{"form":"inductive","parameters":[],"doc":"An issuer publishes or withdraws a version of its source.","fields":[],"constructors":[["issued",[["version",["Name","Kind.version"]],["effective",["Option","Instant"]],["supersedes",["List",["Name","Kind.version"]]]],""],["withdrawn",[["version",["Name","Kind.version"]]],""]]},"AgreementEvent":{"form":"inductive","parameters":[],"doc":"The parties begin an agreement under its sources, change who fills a role, or end it.","fields":[],"constructors":[["began",[["sources",["List",["Name","Kind.source"]]],["fills",["List",["Prod",["Name","Kind.role"],["Name","Kind.party"]]]]],""],["assigned",[["role",["Name","Kind.role"]],["party",["Name","Kind.party"]]],""],["ended",[],""]]},"Work":{"form":"inductive","parameters":[],"doc":"The desk\'s own work.","fields":[],"constructors":[["read",[],""],["inquire",[],""],["acquire",[],""],["compute",[],""],["train",[],""]]},"Act":{"form":"inductive","parameters":[],"doc":"One act of the desk. It takes effect once, under the name it is written with.","fields":[],"constructors":[["opens",[["account",["Name","Kind.agreement"]],["listing",["Name","Kind.agreement"]],["through",["List",["Name","Kind.agreement"]]],["taken",["Name","Kind.step"]],["quantity","Rat"],["limit","Rat"]],"Open an interest on a listing by a protocol\'s opening step, from an account, by a route. The quantity is signed: positive buys."],["sends",[["interest",["Name","Kind.interest"]],["listing",["Name","Kind.agreement"]],["taken",["Name","Kind.step"]]],"Send a later step of the protocol on an interest."],["transfers",[["rail",["Name","Kind.agreement"]],["origin",["Name","Kind.agreement"]],["destination",["Name","Kind.agreement"]],["taken",["Name","Kind.step"]],["asset",["Name","Kind.asset"]],["amount","Rat"]],"Open a transfer on a rail by its protocol\'s opening step."],["exercises",[["account",["Name","Kind.agreement"]],["instrument",["Name","Kind.agreement"]],["quantity","Rat"]],""],["works",[["work","Work"],["cost","Rat"]],"Work on the desk\'s own state, with its cost."]]},"Stratum":{"form":"inductive","parameters":[],"doc":"What a statement that restricts the admitted worlds rests on. The five strata, with the names their non-interference theorems are proved under.","fields":[],"constructors":[["recordObs",[],"A record of a fact."],["corpusDecl",[],"A declaration of a rule."],["defEq",[],"A definitional equality."],["normConseq",[],"A normative consequence."],["queryHyp",[],"A hypothesis a query assumed."]]},"Force":{"form":"inductive","parameters":[],"doc":"Whether stating a thing makes it so. Held on the two primary strata.","fields":[],"constructors":[["constitutive",[],"The statement of a party exercising a power, or of a keeper about what it keeps."],["reportive",[],"A description of what was made elsewhere."]]},"Basis":{"form":"inductive","parameters":[],"doc":"What a constraint rests on: a primary statement with its force, or a consequence.","fields":[],"constructors":[["record",[["force","Force"]],""],["declaration",[["force","Force"]],""],["definition",[],""],["consequence",[],""],["hypothesis",[],""]]},"Interval":{"form":"structure","parameters":[],"doc":"A closed interval of amounts.","fields":[["lo","Rat",""],["hi","Rat",""]],"constructors":[]},"Bound":{"form":"inductive","parameters":[],"doc":"What is known of one amount: the amounts the evidence admits.","fields":[],"constructors":[["exactly",[["value","Rat"]],""],["within",[["interval","Interval"]],""],["among",[["values",["List","Rat"]]],""]]},"Reading":{"form":"inductive","parameters":[],"doc":"An amount a world has at an instant.","fields":[],"constructors":[["quantity",[["quantity",["Name","Kind.quantity"]]],"The value of a quantity."],["reported",[["quantity",["Name","Kind.quantity"]],["publisher",["Name","Kind.party"]]],"The latest value a publisher reported of a quantity."],["determined",[["power",["Name","Kind.term"]]],"The latest value fixed under a power."],["balance",[["account",["Name","Kind.agreement"]],["asset",["Name","Kind.asset"]]],"The balance of an account in an asset."],["encumbrance",[["account",["Name","Kind.agreement"]],["asset",["Name","Kind.asset"]]],"The encumbrance on an account\'s balance in an asset."],["filled",[["listing",["Name","Kind.agreement"]],["interest",["Name","Kind.interest"]]],"The quantity of an interest filled on a listing. Signed: positive bought."],["completion",[["instrument",["Name","Kind.agreement"]]],"What one unit of an instrument has paid its holder."]]},"Proposition":{"form":"inductive","parameters":[],"doc":"What a statement says, in the schema\'s terms.","fields":[],"constructors":[["fact",[["fact","Fact"]],"A relation takes a value at a subject."],["amount",[["of","Reading"],["bound","Bound"]],"An amount the world has lies in a bound."],["state",[["listing",["Name","Kind.agreement"]],["interest",["Name","Kind.interest"]],["state",["Name","Kind.state"]]],"An interest on a listing is in a state."],["jointImage",[["instruments",["List",["Name","Kind.agreement"]]],["pieces",["List",["List",["Expr","Nat"]]]]],"The joint completion of these instruments lies in a union of pieces."]]},"Scope":{"form":"structure","parameters":[],"doc":"What a statement or a certificate covers.","fields":[["instruments",["List",["Name","Kind.agreement"]],""],["quantities",["List",["Name","Kind.quantity"]],""],["versions",["List",["Name","Kind.version"]],""]],"constructors":[]},"Evidence":{"form":"structure","parameters":[],"doc":"What a statement rests on.","fields":[["passages",["List",["Name","Kind.passage"]],""],["records",["List",["Name","Kind.occurrence"]],"The records, each named by the SHA-256 of its bytes."],["trace",["List",["Prod","String","String"]],"The read trace: each accessor with the digest of its reply, empty lookups included."]],"constructors":[]},"Constraint":{"form":"structure","parameters":[],"doc":"A statement that restricts the admitted worlds. Where a reading leaves alternatives, the statement holds all of them, and a world is admitted when one of them holds in it.","fields":[["alternatives",["List","Proposition"],""],["basis","Basis",""],["evidence","Evidence",""],["validFrom",["Option","Instant"],""],["validUntil",["Option","Instant"],""],["knownAt","Instant",""],["scope","Scope",""]],"constructors":[]},"Cell":{"form":"structure","parameters":[],"doc":"A cell of a discretization: the worlds in which each of its propositions holds.","fields":[["holds",["List","Proposition"],""]],"constructors":[]},"Focal":{"form":"structure","parameters":[],"doc":"A focal element of a random set: an interval with its mass.","fields":[["support","Interval",""],["mass","Rat",""]],"constructors":[]},"BoxPoint":{"form":"structure","parameters":[],"doc":"A point of a p-box: the probability of being at most `threshold` lies in `[lower, upper]`.","fields":[["threshold","Rat",""],["lower","Rat",""],["upper","Rat",""]],"constructors":[]},"LawSet":{"form":"inductive","parameters":[],"doc":"A set of laws over the cells of a discretization.","fields":[],"constructors":[["exactly",[["weights",["List","Rat"]]],""],["linear",[["rows",["List",["Prod",["List","Rat"],"Rat"]]]],"The laws `p` with `coefficients · p ≤ bound` for each row."],["ball",[["center",["List","Rat"]],["radius","Rat"]],"The laws `p` whose Kullback–Leibler divergence from the center, `KL(center ‖ p)`, is at most the radius."]]},"Belief":{"form":"inductive","parameters":[],"doc":"What the desk believes of the admitted worlds: a set of laws.","fields":[],"constructors":[["cells",[["cells",["List","Cell"]],["laws",["List","LawSet"]]],"Over the cells of a discretization: a union of law sets."],["randomSet",[["of","Reading"],["focals",["List","Focal"]]],"Over one amount: masses on intervals."],["pbox",[["of","Reading"],["points",["List","BoxPoint"]]],"Over one amount: bounds on its distribution function."]]},"Law":{"form":"structure","parameters":[],"doc":"A statement that weights the admitted worlds: a belief with its calibration evidence.","fields":[["belief","Belief",""],["fittedOn",["List",["Name","Kind.occurrence"]],"The records it was fitted on."],["coverage","Rat","Out-of-sample coverage."],["score","Rat","Out-of-sample score."],["knownAt","Instant",""],["scope","Scope",""]],"constructors":[]},"Certificate":{"form":"inductive","parameters":[],"doc":"A proof object the exact core checks for a scope.","fields":[],"constructors":[["lower",[["bound","Rat"],["portfolio",["List",["Prod",["Name","Kind.agreement"],"Rat"]]]],""],["upper",[["bound","Rat"],["measure",["List","Rat"]]],""],["bracket",[["lower","Rat"],["upper","Rat"]],""],["counterexample",[["cell","Cell"]],""]]},"Derivation":{"form":"inductive","parameters":[],"doc":"What the reader and the exact core add to what the desk holds.","fields":[],"constructors":[["constraint",[["constraint","Constraint"]],""],["law",[["law","Law"]],""],["certificate",[["scope","Scope"],["certificate","Certificate"]],""]]},"Record":{"form":"structure","parameters":[],"doc":"Bytes received from one origin over one channel. The record is named by the SHA-256 of its bytes.","fields":[["origin",["Name","Kind.party"],""],["channel","String",""],["sourceInstant",["Option","Instant"],""],["receivedMonotonic","Instant",""],["receivedWall","Instant",""],["available","Instant",""]],"constructors":[]},"Mechanism":{"form":"inductive","parameters":[],"doc":"What makes an occurrence happen. Every occurrence has exactly one.","fields":[],"constructors":[["nature",[["quantity",["Name","Kind.quantity"]]],"The world moving a quantity."],["publisher",[["quantity",["Name","Kind.quantity"]],["party",["Name","Kind.party"]]],"A publisher reporting a quantity."],["power",[["term",["Name","Kind.term"]]],"The holder of a power exercising it."],["venue",[["listing",["Name","Kind.agreement"]]],"A venue\'s protocol on a listing."],["rail",[["rail",["Name","Kind.agreement"]]],"A rail\'s protocol."],["keeper",[["account",["Name","Kind.agreement"]]],"The keeper of an account."],["issuer",[["source",["Name","Kind.source"]]],"The issuer of a source."],["parties",[["agreement",["Name","Kind.agreement"]]],"The parties to an agreement."],["desk",[],"The desk\'s policy."],["arrival",[["origin",["Name","Kind.party"]]],"Arrival of an origin\'s bytes at the desk."],["reader",[],"The desk\'s reader and exact core."]]},"World":{"form":"structure","parameters":[],"doc":"A world: what sources state, and what has happened.","fields":[["stated","Stated",""],["history",["fun","Mechanism",["Log",["Name","Kind.occurrence"],["Entry","k"]]],""]],"constructors":[]},"Standing":{"form":"structure","parameters":[],"doc":"What an agreement is at an instant: the sources it stands under, who fills its roles, and whether it has ended.","fields":[["sources",["List",["Name","Kind.source"]],""],["fills",["List",["Prod",["Name","Kind.role"],["Name","Kind.party"]]],""],["ended","Bool",""]],"constructors":[]},"Keeping":{"form":"structure","parameters":[],"doc":"What an account is under: its pool, and the party its balances are owed to.","fields":[["pool",["Name","Kind.agreement"],""],["keeper",["Option",["Name","Kind.party"]],""],["holder",["Name","Kind.party"],""]],"constructors":[]},"Trading":{"form":"structure","parameters":[],"doc":"What a listing admits to trading.","fields":[["asset",["Name","Kind.asset"],""],["protocol",["Name","Kind.protocol"],""],["tick","Rat",""],["minimum","Rat",""]],"constructors":[]},"Payer":{"form":"structure","parameters":[["Own","Type"]],"doc":"A term that pays on a cause, as one account sees it: the sign is plus one where the party the account\'s balances are owed to holds the term, and minus one where the term binds it.","fields":[["term",["Name","Kind.term"],""],["sign","Rat",""],["asset",["Name","Kind.asset"],""],["encumbers","Bool",""],["amount",["Expr",["Input","Own"]],""],["carries",["List",["Expr",["Input","Own"]]],""]],"constructors":[]},"Opened":{"form":"structure","parameters":[],"doc":"The act of the desk that opened an interest.","fields":[["act",["Name","Kind.occurrence"],""],["account",["Name","Kind.agreement"],""],["through",["List",["Name","Kind.agreement"]],""],["taken",["Name","Kind.step"],""],["quantity","Rat",""],["limit","Rat",""]],"constructors":[]},"FillFacts":{"form":"structure","parameters":[],"doc":"What a fill gives a term to read, with its name and its instant.","fields":[["occurrence",["Name","Kind.occurrence"],""],["instant","Instant",""],["quantity","Rat","The absolute quantity filled."],["price","Rat",""],["maker","Bool",""],["buys","Bool",""],["busted","Bool","The fill\'s trade was busted."]],"constructors":[]}}')
"""Lean's printout of every type it declares."""
