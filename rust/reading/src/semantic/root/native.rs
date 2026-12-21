//! The documents index in a root's bytes (`super::super::root`): what the fold has bound of the
//! edition, not the edition. The edition's model, roles and shards are what a fold is opened
//! with ([`super::open`]), so a restored index takes them from a fold freshly opened on the same
//! pin ([`Index::with_edition_of`]).

use super::*;
use view::encoding::{Encoded, Form, Input, Malformed};
use view::encoded_record;

encoded_record!(DocumentProposals { digest, spans, links, classifications, candidates });
encoded_record!(DocumentSpan { document, model, page, layer, clause, bytes, role, logit, text });
encoded_record!(DocumentEvidence { document, model, page, layer, clause, head, tail, relation, head_role, tail_role, logits, text, citation });
encoded_record!(DocumentClassification { document, model, task, options });

/// The edition's pin and partition model, then what the fold has bound and counted of it.
impl Encoded for Index {
    fn encode(&self, out: &mut Vec<u8>) {
        let Index {
            pin,
            live_enabled: _,
            model: _,
            roles: _,
            shards: _,
            bound,
            partition_model,
            partitions: _,
            partition_shards: _,
            inline_bound,
            work,
            missing,
            abstained,
            proposed,
            spans,
            windows,
            witness: _,
        } = self;
        pin.encode(out);
        bound.encode(out);
        partition_model.encode(out);
        inline_bound.encode(out);
        work.encode(out);
        missing.encode(out);
        abstained.encode(out);
        proposed.encode(out);
        spans.encode(out);
        windows.encode(out);
    }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> {
        Ok(Index {
            pin: Encoded::decode(input)?,
            bound: Encoded::decode(input)?,
            partition_model: Encoded::decode(input)?,
            inline_bound: Encoded::decode(input)?,
            work: Encoded::decode(input)?,
            missing: Encoded::decode(input)?,
            abstained: Encoded::decode(input)?,
            proposed: Encoded::decode(input)?,
            spans: Encoded::decode(input)?,
            windows: Encoded::decode(input)?,
            ..Index::default()
        })
    }
    fn form(form: &mut Form) {
        form.record(
            std::any::type_name::<Self>(),
            vec![
                ("pin", <Option<[u8; 32]> as Encoded>::form),
                ("bound", <BTreeMap<[u8; 32], Arc<DocumentProposals>> as Encoded>::form),
                ("partition_model", <Option<[u8; 32]> as Encoded>::form),
                ("inline_bound", <BTreeMap<[u8; 32], Arc<DocumentProposals>> as Encoded>::form),
                ("work", <Work as Encoded>::form),
                ("missing", <Arc<std::collections::BTreeSet<[u8; 32]>> as Encoded>::form),
                ("abstained", <usize as Encoded>::form),
                ("proposed", <usize as Encoded>::form),
                ("spans", <usize as Encoded>::form),
                ("windows", <usize as Encoded>::form),
            ],
        );
    }
}

impl Index {
    /// This index, read from a root, with the edition `fresh` was opened on: refused where the
    /// pins or partition models differ, or where `fresh` still holds an unfolded witness.
    pub(in crate::semantic) fn with_edition_of(mut self, fresh: Index) -> Result<Index, String> {
        if self.pin != fresh.pin || self.partition_model != fresh.partition_model {
            return Err("the root was written on another documents edition".into());
        }
        if fresh.witness.is_some() {
            return Err("a fold whose edition witness is not yet folded".into());
        }
        self.model = fresh.model;
        self.roles = fresh.roles;
        self.shards = fresh.shards;
        for key in self.bound.keys() {
            self.shards.remove(&hex(key));
        }
        self.partitions = fresh.partitions;
        self.partition_shards = fresh.partition_shards;
        for key in self.inline_bound.keys() {
            self.partition_shards.remove(&hex(key));
        }
        Ok(self)
    }
}
