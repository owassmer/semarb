//! The fixing search in a root's bytes (`super::super::root`). What a root leaves out is the memo
//! of window statistics: each is a function of a path's values, which only ever gain a second,
//! so an empty memo computes the same statistics again.

use super::*;
use view::encoding::{Encoded, Form, Input, Malformed};
use view::{encoded_choice, encoded_record};

encoded_record!(Observed { paths, ids, spelled, listings, groups, pool_terms, forecasts, tick_zero, trialed, members, identified, revisit, stale, retry_series, mentions, mention_work, ids_version, doc_refs, doc_mentions, doc_claims, unrestricted, by_endpoint, ambiguous, changed_groups, changed_pools, by_pool, waiting; derived statistics, doc_matches });
encoded_record!(Path { values, runs });
encoded_record!(Group { releases, endpoints, pool, windows, decimals, determinations, unheld, reads, identified, tried });
encoded_record!(Windows { series, series_index, shapes });
encoded_record!(Trials { held, refuted });
encoded_record!(Stated { pool, construction, instants, wholes, percentages, tokens, doc_ids, documents, word_group, attribution, point_observation });
encoded_record!(Forecast { pool, mean, places, disagreement });
encoded_record!(Mention { claim, hash });
impl Encoded for GroupKey {
    fn encode(&self, out: &mut Vec<u8>) { Encoded::encode(&self.0, out); Encoded::encode(&self.1, out); }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> { Ok(GroupKey(Encoded::decode(input)?, Encoded::decode(input)?)) }
    fn form(form: &mut Form) { form.record(std::any::type_name::<Self>(), vec![("0", <Arc<String> as Encoded>::form), ("1", <Arc<str> as Encoded>::form)]); }
}
encoded_record!(ReleaseKey { instants, value, decimals });
encoded_choice!(Attribution {
    0 => NoMatch,
    1 => Unique(f0),
    2 => Multiple,
});
impl Encoded for OrderedQ {
    fn encode(&self, out: &mut Vec<u8>) { Encoded::encode(&self.0, out); }
    fn decode(input: &mut Input<'_>) -> Result<Self, Malformed> { Ok(OrderedQ(Encoded::decode(input)?)) }
    fn form(form: &mut Form) { form.record(std::any::type_name::<Self>(), vec![("0", <Q as Encoded>::form)]); }
}
encoded_record!(Candidates { tokens, wholes, percentages, point_observation });

encoded_record!(Series { publisher, id });
encoded_record!(Shape { end, seconds, closure, trim, running });
encoded_record!(Held { windows });
encoded_choice!(Closure {
    0 => StartClosedEndOpen,
    1 => StartOpenEndClosed,
});
encoded_record!(Running { start, interval, maximum });
