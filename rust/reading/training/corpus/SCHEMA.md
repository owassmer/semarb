# System One corpus shard, schema 4

A tape is decoded once into a spool (`corpus spool TAPE_DIR BLOB_DIR TAPE_ID SPOOL_DIR WORKERS`), its
governing bodies read from the content-addressed store the manifest names: every
item of public evidence in tape order, read only from public frames (those the run's own source
declarations state its venue sends alike to everyone who asks, `Codecs::broadcast`; never a frame
we sent, and never an account's, whatever events it carries), in `events.jsonl` (spool format 3:
each line `{subject, content, item}`, the item with the two keys that decide whether it repeats its
subject's last content) with its digest in the spool's manifest, the first and the last receipt read on the tape (`from`, `through`), and the decoder's
identity. A declaration version, a determination, a finalization, a served source version and a
measurement are each an item; an item repeating its subject's last content is one item. A shard is
built from the spools of the tapes it reads, one per tape (`corpus build BLOB_DIR OUT_DIR
SPOOL_DIR...`), read as one stream in receipt order, twice, so an item one tape repeats from
another is one item too. A shard is one directory: nine JSONL files, this `SCHEMA.md`, and
`manifest.json`, which holds each file's SHA-256, line count and byte count (computed as the bytes
were written), the generator's identity (the SHA-256 of its binary), `tapes` (each tape read, with
its first and last receipt), the spools and their decoders, and the counts of each channel. Every
line is one JSON object tagged by `record`. An id is
the SHA-256 of the parts that identify the thing, so it names a claim, not a line: the same claim
in two shards has one id. `corpus check DIR` reads a shard back whole and holds it to all of this.

| file | record | what it is |
|---|---|---|
| bodies.jsonl | body | exact UTF-8 bytes of one page's text layer, once per sha256 |
| texts.jsonl | text | one edition of one source under one subject: every declared text |
| documents.jsonl | document | one served version of a governing source, read into its text layers |
| occurrences.jsonl | occurrence | a span of one text, addressed whole |
| propositions.jsonl | proposition | an observed fact about an occurrence |
| templates.jsonl | template | a typed skeleton seen in two or more distinct observations |
| choices.jsonl | choice | a question the evidence narrows, version by version |
| cases.jsonl | case | a worked example: the declaration in force and what its issuer determined it pays |
| revisions.jsonl | revision | an amendment: what changed between two versions of a declaration |

## Sources

A listing or an agreement can be stated by more than one source: its venue on two channels (a
market list and a page of settled events), or two feeds (a public contract list and a broker's
session). `stated_by` names one source's statements: `origin`, who fetched them, and `grammar`, the
channel grammar of the run's own declaration that bound their reader. Texts, propositions, cases and
revisions carry the `stated_by` of the statement they come from. A text is one edition under one
subject and one source, so two sources stating one text make two texts over one body; a revision
compares two statements by one source and never two sources; a case is one source's statement in
force at a determination, and every case of one determination names it in `determination`, so the
determination is scored once.

## Address

An occurrence's address is whole on the record: `version` (the source's registry and code, and
the SHA-256 of the version's bytes), `extraction`, `page` (from 1), `layer` (the SHA-256 of that
page's text layer, the key of its body), and `start`/`end`, a half-open range of UTF-8 bytes on
the page, with `quote` = body[start..end]. `cell` gives a workbook cell's address where the layer
is a workbook's. A venue's own field text is extraction `inline-utf8`: the version's bytes are
the layer, one page, so `version.sha256` = `layer`. An occurrence's id derives from its text and
its address, so subjects that share a body share bytes and no occurrence.

## Time

A receipt is `{cut_ns, tape, seq, wall_ns}`: the frame's place on its tape (`seq`), the recorder's
stamp (`wall_ns`), and the tape's cut clock (`cut_ns`), the greatest stamp on the tape through
`seq`. A recorder stamps a frame when it receives it and sequences it afterwards, so stamps and
`seq` can disagree; the cut clock never decreases along a tape. Receipts are ordered by `cut_ns`,
then `tape`, then `seq`, which is each tape's own order. `received` is the receipt a record's
evidence came in. `usable_from` is the receipt from which a record may train: at a cut instant C
(nanoseconds from the Unix epoch, exclusive), use the records with `usable_from.cut_ns < C`, which
on every tape is a prefix of it. The manifest's `tapes` give each tape's span, from `from.cut_ns`
through `through.cut_ns`; a cut says nothing of a tape outside its span, so a prospective cut
belongs inside the spans. `usable_from` is the receipt of the latest evidence the record uses and
of the observation that selected it:

- `rendered_value_equals`: the declaration's own receipt.
- `fills_slot`: the later of its own receipt and its template's second distinct observation.
- a choice version: the receipt of the observation whose evidence produced it.
- a text: the first declaration that carried it (a text is written once per edition: subject,
  parameter, source and bytes, so every version that repeats it references the same record).
- an occurrence: the earliest `usable_from` of the records about it.
- a case: the determination's receipt (or the finalization's).
- a revision: the new version's receipt.
- a template: its second distinct observation. Its counts (observations, texts, parents, written
  patterns) are as of `counted_through` and are not training inputs.

## Propositions

- `rendered_value_equals {occurrence, field, value, rendering {form, written, relation}}`: the
  occurrence's written value equals the field's declared value under `relation`. `equals`: exact
  rationals. `date_in:Z`: the instant's civil date in zone Z is the written date, to the precision
  written (a date is read in each zone the text names, and in UTC). `time_in:Z`: its time of day
  in Z is the written time exactly (in the zone written beside it, or else those). This is an
  equality and never an attachment: a fee and a strike that both print 0.50 give two propositions
  about one occurrence. Evidence: `structured_field {subject, field, value, received}`.
- `fills_slot {occurrence, template, slot}`. Evidence: `typed_skeleton {template}`.

`status` is always `affirmed`; nothing is negated, and what no record covers is unobserved, never
false. Propositions with one `observation` key are one piece of evidence (one body, one value),
whatever number of subjects reference the body.

## Choices

A choice asks which declared field's value a template's slot writes. `id` is the shared choice
(template and slot) and is the same in every version; `version` counts from 1. At a cut, use the
latest version with `usable_from.cut_ns < C` and score the choice once: the observed joint event is
that the slot writes one of `compatible`. `candidates` are every field of a comparable kind
(numbers for a number slot, instants for a date or time) declared on the template's
observations, and `none`. `compatible` is a strict subset; a version is written only when the
evidence leaves fewer compatible than candidates, so every version carries gradient. A field is
compatible while one relation held in every observation (`consistent_relations`) or written and
declared values determine each other (`one_to_one`); either is evidence, neither is proof, and
`none` is never ruled out. Each field candidate's `support`: observations (distinct body and
value pairs), renders by relation, distinct values, deviations (observations where no relation
held: first ten and count) and refuting pairs (occurrences whose written-to-declared or
declared-to-written mapping conflicts: first ten and count). `precision_changes`: values written
more than one way across the observations.

## Families

`families.sources`: the constituting sources (the issuer's rulebook); `parents`: the agreements
the subject is declared under; `construction`: the template. Keep evaluation partitions apart by
source and by construction.

## Values

A number is a numeral with `,` groups and one `.` fraction, signed by a `-` directly before it
that does not follow a digit; its key is the exact rational `n` or `n/d`. A date is `Dec 9, 2026`,
`December 9th 2026`, `Dec. 9`, `December 2026`, `9 December 2026`, `2026-12-09` or `12/09/2026`;
its key is ISO 8601 (`--MM-DD` with no year). A time is `5 PM`, `5:00 p.m.`, `17:00` or
`11:59:59 PM`, with a zone beside it bare or in parentheses; its key is `HH:MM:SS` and the zone.
Zones: `UTC`, `GMT`; fixed `EST EDT CST CDT MST MDT PST PDT`; US daylight time `ET CT MT PT` (an
hour ahead from the second Sunday of March, 02:00 local standard time, to the first Sunday of
November, 02:00 local daylight time). A pattern writes each digit as `9` and a month as `Month` or
`Mon`.

## Cases

A case is a worked example the world published. `listing`, `constituting_source` and `parents`
(the issuer's own construction: the event, the series) name the subject, and `stated_by` the source
whose statement was in force; `declared` is the receipt of that statement, `texts` its texts by id
and `fields` its fields. `determination` is the id of the determination, the same on each source's
case of it. `outcome` is what the issuer determined: `label`, `payout` per contract
(exact) in `unit` (`numerator`, `denominator`, `scale`), `basis` (nominal, fallback or review,
where stated), `preliminary`, `stated_underlying` (the value the issuer states the determination
rests on: its text and, where it is a decimal, its exact value), and the receipt and frame it came
in. A correction, or a preliminary determination made final, is a new case whose `supersedes`
names the case it revises: at a cut, use the latest case of a listing usable before it. A
determination of a listing no public declaration on the tapes read preceded has no case; the
manifest counts them as `undeclared`.

## Revisions

A revision is an amendment of a declaration: `subject`, `stated_by` (the one source both statements
are by), the receipts `before` and `after`, and every text (`parameter`, text ids `before` and `after`) and field (`name`, values `before` and
`after`) that changed; an absent side is a text or field added or withdrawn.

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
