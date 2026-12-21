//! System One's own types in a root's bytes (`super::super::root`): each stated beside the type,
//! where its fields are seen, so a field added to one and not stated here stops the build.
//! What a root does not carry is stated `derived`: the compiler's memo of checked addresses
//! (it revalidates every lineage on a hit, so an empty one compiles the same), the reader and
//! bodies a fold is opened with, and the intern table of programs, which a restore fills from
//! the root's own table of programs.

use super::*;
use crate::semantic::graph::BindingTarget;
use view::encoding::{Encoded, Form, Input, Malformed};
use view::{encoded_choice, encoded_record};

encoded_record!(SystemOne {
    origin_cut, evict_ended, ended, purged, receipts, tick_frontier, declarations, construction_search, text_keys, version, claims, graph, term_clock, scope_index, listings, unread, hidden, cohorts, inheritors, constructions, decision, recount, authority_counts, by_clause, combinations_by_leg, aligned, whole_text, names, values, scalar_run, observing, under, verbatim, fixed_on, fixing_of, fixing_spans, fixing_by_base, fixing_basis, fixing_dirty, verbatim_of, verbatim_signed, anchors, counts, changed_trials, changed_terms, changed_parents, changed_pools, stated_under, kinds, untried, families, undeclared, weighed, pools, pool_programs, prior_pools, applicable, pages, documents, unreadable_governing, naming, at_tick_zero, tick_zero, reading_kind, without_candidates, lessons, keeping, taught, taught_records, deferred, dirty_spaces, observed;
    derived strings, compiler, reader, bodies, programs, cross_venue, oracle_basis, doc_dependents, inline_dependents, weigh_dependents, queued_live_docs, queued_live_inlines, queued_live_weighs, pending_live_docs, pending_live_inlines, pending_live_weighs, indexed_cross_venue_text, pending_cross_venue_listings, pending_cross_venue_removals, live_weigh_version, fixed_by_series_instant, claim_series_instant, changed_authority_kinds
});

impl SystemOne {
    /// Stream every persisted field of `SystemOne` in the exact `encoded_record!` field order
    /// through bounded 64 KiB chunks so Meaning root serialization never allocates multi-GB buffers.
    pub(in crate::semantic) fn encode_stream(
        &self,
        out: &mut crate::semantic::root::RootSink<'_>,
    ) -> std::io::Result<()> {
        out.put(&self.origin_cut)?;
        out.put(&self.evict_ended)?;
        out.put_btree_set(&self.ended)?;
        out.put_btree_set(&self.purged)?;
        out.put(&self.receipts)?;
        out.put(&self.tick_frontier)?;
        out.put(&self.declarations)?;
        out.put(&self.construction_search)?;
        out.put(&self.text_keys)?;
        out.put(&self.version)?;
        self.claims.encode_stream(out)?;
        self.graph.encode_stream(out)?;
        out.put(&self.term_clock)?;
        out.put_btree_map(&self.scope_index)?;
        out.put_btree_map(&self.listings)?;
        out.put_btree_map(&self.unread)?;
        out.put_btree_map(&self.hidden)?;
        out.put_btree_map(&self.cohorts)?;
        out.put_btree_map(&self.inheritors)?;
        out.put_btree_map(&self.constructions)?;
        out.put(&self.decision)?;
        out.put_btree_set(&self.recount)?;
        out.put_btree_map(&self.authority_counts)?;
        out.put_btree_map(&self.by_clause)?;
        out.put_btree_map(&self.combinations_by_leg)?;
        self.aligned.encode_stream(out)?;
        out.put_btree_map(&self.whole_text)?;
        out.put_btree_map(&self.names)?;
        out.put_btree_map(&self.values)?;
        out.put(&self.scalar_run)?;
        out.put_btree_map(&self.observing)?;
        out.put_btree_map(&self.under)?;
        out.put_btree_map(&self.verbatim)?;
        out.put_btree_map(&self.fixed_on)?;
        out.put_btree_map(&self.fixing_of)?;
        out.put_btree_map(&self.fixing_spans)?;
        out.put_btree_map(&self.fixing_by_base)?;
        out.put_btree_map(&self.fixing_basis)?;
        out.put_hash_set(&self.fixing_dirty)?;
        out.put_btree_map(&self.verbatim_of)?;
        out.put_btree_map(&self.verbatim_signed)?;
        out.put_btree_map(&self.anchors)?;
        out.put_btree_map(&self.counts)?;
        out.put_btree_set(&self.changed_trials)?;
        out.put_btree_set(&self.changed_terms)?;
        out.put_btree_set(&self.changed_parents)?;
        out.put_btree_set(&self.changed_pools)?;
        out.put_btree_map(&self.stated_under)?;
        out.put_btree_map(&self.kinds)?;
        out.put_btree_map(&self.untried)?;
        out.put_hash_map(&self.families)?;
        out.put_btree_map(&self.undeclared)?;
        out.put_btree_map(&self.weighed)?;
        out.put_btree_map(&self.pools)?;
        out.put_btree_map(&self.pool_programs)?;
        out.put_btree_map(&self.prior_pools)?;
        out.put(&self.applicable)?;
        out.put_btree_map(&self.pages)?;
        out.put(&self.documents)?;
        out.put_btree_map(&self.unreadable_governing)?;
        out.put_btree_map(&self.naming)?;
        out.put_btree_map(&self.at_tick_zero)?;
        out.put_btree_map(&self.tick_zero)?;
        out.put_btree_map(&self.reading_kind)?;
        out.put_btree_set(&self.without_candidates)?;
        out.put_slice(&self.lessons)?;
        out.put(&self.keeping)?;
        out.put_btree_map(&self.taught)?;
        out.put_btree_set(&self.taught_records)?;
        out.put(&self.deferred)?;
        out.put(&self.dirty_spaces)?;
        self.observed.encode_stream(out)
    }
}

encoded_choice!(Coordinate {
    0 => Number(f0),
    1 => Word(f0),
});
encoded_choice!(Declared {
    0 => Number(f0),
    1 => Instant { clock, ticks_ns, step_ns },
    2 => Named(f0, f1),
    3 => Leg { instrument, long, ratio },
});
encoded_record!(Family { terms, scalars, labels, members, first, varying, pairs, support, places, outcomes, words; derived census_terms });
impl Encoded for FamilyKey {
    fn encode(&self, out: &mut Vec<u8>) { Encoded::encode(&self.0, out); Encoded::encode(&self.1, out); Encoded::encode(&self.2, out); }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> { Ok(FamilyKey(Encoded::decode(input)?, Encoded::decode(input)?, Encoded::decode(input)?)) }
    fn form(form: &mut Form) { form.record(std::any::type_name::<Self>(), vec![("0", <Arc<str> as Encoded>::form), ("1", <Terms as Encoded>::form), ("2", <u64 as Encoded>::form)]); }
}
encoded_record!(Listed { read, written, construction, form, determined, binding });
encoded_record!(Occurrences { declarations, written });
encoded_record!(PendingRestatement { touched, anchors, purge });
encoded_record!(Read { claim, pool, terms, terms_hash, parents, parent_scopes, references_closed, text, texts, layer, scalars, numerals, sources, dependencies, legs, fields, scalar_fields, roles, text_spans });
encoded_record!(ScalarRun { ordered, sorted, ids });
encoded_record!(ScopeGroup { context, members });
encoded_record!(ScopeIndex { fields, ordered, codes, memberships, identifiers, groups, next });
encoded_record!(ScopeMembership { code, group });
encoded_record!(SignedText { signature, dirty });
encoded_record!(TermClock { at, boundaries, scopes });
encoded_choice!(Unread {
    0 => NotUtf8,
    1 => NoText,
});
encoded_choice!(Untried {
    0 => Preliminary,
    1 => Disputed,
    2 => Combination,
    3 => Unit,
    4 => Unstated,
    5 => Word,
});
impl Encoded for Label {
    fn encode(&self, out: &mut Vec<u8>) { Encoded::encode(&self.0, out); }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> { Ok(Label(Encoded::decode(input)?)) }
    fn form(form: &mut Form) { form.record(std::any::type_name::<Self>(), vec![("0", <Arc<String> as Encoded>::form)]); }
}
encoded_record!(Readers { resolution, retry, claims });
impl Encoded for Record {
    fn encode(&self, out: &mut Vec<u8>) { Encoded::encode(&self.0, out); }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> { Ok(Record(Encoded::decode(input)?)) }
    fn form(form: &mut Form) { form.record(std::any::type_name::<Self>(), vec![("0", <Mag as Encoded>::form)]); }
}

impl SystemOne {
    /// This state, read from a root, given what `fresh` was opened with: a fold opened on the
    /// same documents edition, with no transition since. Its reader, bodies, compiler and the
    /// edition's shards are `fresh`'s; the programs of the root's table are interned again, so
    /// every later reading of one shares its allocation. A different version or edition pin is
    /// refused.
    pub(in crate::semantic) fn opened_as(
        mut self,
        fresh: SystemOne,
        programs: impl IntoIterator<Item = Program>,
    ) -> Result<SystemOne, String> {
        if self.version != fresh.version {
            return Err(format!("the root states version {} and the fold opens {}", self.version, fresh.version));
        }
        if self.evict_ended != fresh.evict_ended {
            return Err(format!(
                "the root states evict_ended={} and the fold opens evict_ended={}",
                self.evict_ended, fresh.evict_ended
            ));
        }
        self.claims.rebuild_index();
        self.reintern_strings();
        self.documents = std::mem::take(&mut self.documents).with_edition_of(fresh.documents)?;
        self.compiler = fresh.compiler;
        self.reader = fresh.reader;
        self.bodies = fresh.bodies;
        for program in programs {
            self.programs.share(&program);
        }
        // A construction's form prefix is the hash begun on its label, as the fold begins it.
        for (label, construction) in &mut self.constructions {
            construction.form_prefix = Sha256::new().chain_update(label.0.as_bytes()).chain_update([0]);
        }
        Ok(self)
    }
}

encoded_choice!(Slot {
    0 => Number(f0),
    1 => Word(f0),
});
encoded_record!(Lesson { evidence, record, choice, programs, layers, slots, bodies, construction });
encoded_record!(Construction { pool, space, unexplained, members, settled_members, offers, literals, source_owner, failures, slots, strikes, coordinates; derived form_prefix });
encoded_choice!(FixingSpan {
    0 => Point { at_ns },
    1 => Running { maximum, eval_start_ns, eval_end_ns, start_closed, end_closed },
});
encoded_record!(Binding { fixing, non_negative_domain, declared, governing, documents, evidence, combination });

impl Encoded for PortLayout {
    fn encode(&self, out: &mut Vec<u8>) { Encoded::encode(&self.0, out); }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> { Ok(PortLayout(Encoded::decode(input)?)) }
    fn form(form: &mut Form) { form.record(std::any::type_name::<Self>(), vec![("0", <Vec<bool> as Encoded>::form)]); }
}
encoded_choice!(ValidationFailure {
    0 => MissingInput(f0),
    1 => DifferentAward,
});
encoded_record!(GraphChoice { id, task, alternatives, compatible });
encoded_record!(Candidates { programs; derived uniform });
encoded_record!(TypedEdge { source_layer, source_bytes, relation, target });
encoded_choice!(BindingTarget {
    0 => Span { layer, bytes },
    1 => Descriptor(f0),
    2 => Null,
    3 => Composed { head, parts },
});
