# System One corpus shard, schema 5

A tape is decoded once into a spool (`corpus spool TAPE_DIR BLOB_DIR TAPE_ID SPOOL_DIR WORKERS`),
its governing bodies read from the content-addressed store the manifest names: every item of public
evidence in tape order, read only from public frames (those the run's own source declarations state
its venue sends alike to everyone who asks, `Codecs::broadcast`; never a frame we sent, and never an
account's, whatever events it carries), in `events.jsonl` (spool format 3: each line `{subject,
content, item}`, the item with the two keys that decide whether it repeats its subject's last
content), with its digest, the first and the last receipt read on the tape (`from`, `through`), the
decoder's identity, and the harvest's accounting, including frames no declaration of the run binds
(`undeclared`, by origin and channel with what the declarations answered). A copy of a tape that
holds only its permanent ledger is read for its ledger; a copy holding rolling segments (a tape
written before the permanent ledger existed) is read whole. A declaration version, a determination,
a finalization, a served source version and a measurement are each an item; an item repeating its
subject's last content is one item.

A shard is built from the spools of the tapes it reads, one per tape (`corpus build BLOB_DIR OUT_DIR
WORKERS BUCKETS SPOOL_DIR...`). What no part of a build may split is stated by the issuer: a
listing's statements and determinations, and every sibling of each family its texts join. So the
subjects are partitioned by the components of the listing–parent graph (each statement joins its
subject to every parent it names; a statement naming none joins nothing), each component named by
its least node; each part (`BUCKETS` of them) is read whole in
receipt order across every tape, so an item one tape repeats from another is one item. The same
spools and bucket count make the same shard, byte for byte, whatever the number of workers.

A shard is one directory: eight JSONL files, this `SCHEMA.md`, and `manifest.json`, which holds
each file's SHA-256, line count and byte count (computed as the bytes were written), the generator's
identity (the SHA-256 of its binary), `tapes` (each tape read, with its first and last receipt), the
spools and their decoders, the partition, the alignment's search bounds, and what each channel read
and made. Every line is one JSON object tagged by `record`. An id is the SHA-256 of the parts that
identify the thing, so it names a claim, not a line: the same claim in two shards has one id.
`corpus check DIR` reads a shard back whole and holds it to all of this.

| file | record | what it is |
|---|---|---|
| bodies.jsonl | body | exact UTF-8 bytes of one page's text layer, once per sha256 |
| statements.jsonl | statement | one source's statement of one subject at one receipt: texts, fields, parents, legs |
| documents.jsonl | document | one served version of a governing source, read into its text layers |
| templates.jsonl | template | the text a family of sibling texts shares, with a slot wherever they differ |
| sites.jsonl | site | where one text fills each slot of one template |
| choices.jsonl | choice | which declared field a slot writes, as the evidence narrows it, version by version |
| cases.jsonl | case | a worked example: a statement in force and what its issuer determined it pays |
| revisions.jsonl | revision | an amendment: what changed between two statements by one source |

## Statements and texts

A statement is one source's statement of one subject (a listing, or a parent agreement whose terms
these are) at one receipt: `subject`, `stated_by`, `constituting_source`, `parents` (the agreements
it is declared under, sorted: its event, its series, its collection), `legs` (a combination's
instruments, sides and ratios, as declared), `fields` (each declared field exactly: an exact
rational `n` or `n/d`, an instant in nanoseconds on the UTC scale, or a word), and `texts`.
`previous` is the same source's previous statement of the subject. A text is `{id, parameter,
version, extraction, page}`: the parameter it fills, the source version it is (the source's registry
and code, and the SHA-256 of its exact bytes), and its one page (`number` 1, `layer` the SHA-256 of
its text layer and the key of its body, `bytes`). A venue's own field text is extraction
`inline-utf8`: the version's bytes are the layer, so `version.sha256` = `layer`. A text's id is the
SHA-256 of its subject, its source, its parameter and its version, so a text repeated by later
statements keeps its id, and two subjects with one body have two texts over one body.

## Sources

A listing or an agreement can be stated by more than one source: its venue on two channels (a
market list and a page of settled events), or two feeds (a public contract list and a broker's
session). `stated_by` names one source's statements: `origin`, who fetched them, and `grammar`, the
channel grammar of the run's own declaration that bound their reader. A revision compares two
statements by one source and never two sources; a case is one source's statement in force at a
determination, and every case of one determination names it in `determination`, so the
determination is scored once.

## Time

A receipt is `{cut_ns, tape, seq, wall_ns}`: the frame's place on its tape (`seq`), the recorder's
stamp (`wall_ns`), and the tape's cut clock (`cut_ns`), the greatest stamp on the tape through
`seq`. A recorder stamps a frame when it receives it and sequences it afterwards, so stamps and
`seq` can disagree; the cut clock never decreases along a tape. Receipts are ordered by `cut_ns`,
then `tape`, then `seq`, which is each tape's own order. `received` is the receipt a record's
evidence came in. `usable_from` is the receipt from which a record may train: at a cut instant C
(nanoseconds from the Unix epoch, exclusive), use the records with `usable_from.cut_ns < C`, which
on every tape is a prefix of it. The manifest's `tapes` give each tape's span; a cut says nothing of
a tape outside its span, so a prospective cut belongs inside the spans. `usable_from` is the
receipt of the latest evidence the record uses and of the observation that selected it:

- a statement: its own receipt.
- a template: the receipt of the text that founded it (the second founder of a new template; the
  text that generalized an earlier one).
- a site: the later of its text's receipt and its template's, so no text is placed by a template
  later texts founded.
- a choice version: the receipt of the observation whose evidence produced it.
- a case: the determination's receipt (or the finalization's).
- a revision: the second statement's receipt.
- a document: its receipt.

## Alignment

The issuer states which listings are siblings: the parents each is declared under. A family is one
parameter of the statements one source makes under one declared parent; a text joins one family
for each parent its statement names, once, when its id first appears. A statement that names no
parent has no declared siblings, and its texts join no family. A family's
texts are read in the order they were received, each cut into tokens: whitespace separates tokens
and is none; a run of other characters is cut into the characters before its first letter or digit
(one token each), the stretch from its first letter or digit to its last (one token), and the
characters after it (one token each). No grammar of values enters.

- A text matches a template when its tokens are the template's literal runs in order, each run at
  its earliest place after the run before, with one token or more in every slot and nothing outside
  a slot. A text takes the most specific template it matches (the most literal tokens) among its
  family's most recently used templates.
- A text that matches none is aligned (a longest common subsequence of tokens) with each of those
  templates and generalizes the one it shares the most literal tokens with, where the majority rule
  holds: the shared tokens outnumber what each side has apart. Failing that, it is aligned with the
  family's recent unmatched texts, and the first with which the majority rule holds founds a
  template of the two: the shared tokens are its literals and every place either text differs is a
  slot. A template whose founders do not match it is not founded.
- The search is bounded: a text is compared with its family's `recent` most recently used templates
  and `recent` most recent unmatched texts, and a pair is aligned only while its table stays within
  `alignment_cells`; the manifest states both and counts the texts no template placed (`unplaced`)
  and the pairs too long to align.

A template is `{id, family {stated_by, parameter, parent}, skeleton, slots, generalizes, lineage,
founders, usable_from, families}`. `skeleton` is its literal tokens and `{k}` for slot `k`,
separated by spaces, with a literal brace doubled. `generalizes` is the template a member differed
from where it had literal text; `lineage` is the first template of that line, which names the
construction. A site is `{id, text, statement, template, layer, fills}`: each fill is `{slot, start,
end}`, a half-open range of UTF-8 bytes on the text's page (`layer`), one per slot in order. The
fill's bytes are the body's `text[start..end]`.

## Choices

A choice asks which declared field's value a template's slot writes. `id` is the shared choice
(template and slot) and is the same in every version; `version` counts from 1. At a cut, use the
latest version with `usable_from.cut_ns < C` and score the choice once: the observed joint event is
that the slot writes one of `compatible`. `candidates` are every field declared by the statements of
the slot's observations, and `none`. A field stays compatible while, across the distinct pairs of
the slot's written value and the field's declared value in the members that declare it, each
determines the other; that is evidence, not proof, and `none` is never ruled out. `compatible` is a
strict subset; a version is written only when it changes and the evidence leaves fewer compatible
than candidates, so every version carries gradient. Each field candidate's `support`: observations
(distinct pairs), distinct written values, distinct declared values, `written_conflicts` (a written
value that met a second declared value) and `value_conflicts` (a declared value written a second
way), each with its first instance. A refuted field's counts stand as they were when it was
refuted. A repeated text (one body) is one observation however many subjects carry it.

## Families

`families.sources`: the constituting sources (the issuer's rulebook); `parents`: the agreements
the subject is declared under; `construction`: the template's lineage, on templates and choices.
Keep evaluation partitions apart by source and by construction.

## Cases

A case is a worked example the world published. `listing` names the subject, `stated_by` the source
whose statement was in force, `statement` that statement's id, `declared` its receipt, and `texts`
its texts' ids; its fields, parents, legs and constituting source are on the statement.
`determination` is the id of the determination, the same on each source's case of it. `outcome` is
what the issuer determined: `label`, `payout` per contract (exact) in `unit` (`numerator`,
`denominator`, `scale`), `basis` (nominal, fallback or review, where stated), `preliminary`,
`stated_underlying` (the value the issuer states the determination rests on: its text and, where it
is a decimal, its exact value), and the receipt and frame it came in. A correction, or a
preliminary determination made final, is a new case whose `supersedes` names the case it revises: at
a cut, use the latest case of a listing usable before it. A determination of a listing no public
statement on the tapes read preceded has no case; the manifest counts them as `undeclared`.

## Revisions

A revision is an amendment of a declaration: `subject`, `stated_by` (the one source both statements
are by), the statements `before_statement` and `after_statement` and their receipts `before` and
`after`, and every text (`parameter`, text ids `before` and `after`) and field (`name`, values
`before` and `after`) that changed; an absent side is a text or field added or withdrawn.

## Documents

A document is one version of a governing source an issuer served (`version`: the source and the
SHA-256 of its exact bytes), read into the text layers System One cites: `extraction` is
`reading-source-text-utf8-v1` (a UTF-8 text is one layer, its own bytes, so the layer is the
version), `reading-source-text-pdf-v1` (one layer per page) or `reading-source-text-workbook-v1` (one
layer per cell, with `cell` as `{sheet}!{coordinate}`). Each page names its layer's SHA-256, the key
of its body. The lineage is the issuer's: `version_tag`, `published_at` and `effective_at`
(nanoseconds from the Unix epoch), and `supersedes`, the SHA-256 of the version this one replaces. A
document is usable from its receipt. One document serves every subject it governs. The bytes are
the spool's (a body its frame carried) or the blob store's; a version whose bytes are not held or
that does not read has no record, and the manifest counts each by reason.
