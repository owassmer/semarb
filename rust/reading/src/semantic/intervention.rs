//! Real-world amendment-intervention supervision over same-source declaration revisions.
//!
//! When one declared stating source amends a live contract declaration (`revisions.jsonl` in
//! Schema 4, keyed strictly by `(subject, stated_by)` where `stated_by = { origin, grammar }`
//! so distinct feeds stating different field subsets never synthesize false amendments), the
//! world runs a controlled natural experiment: one or a few terms change while the rest of
//! that source's governing text and declared fields stay fixed.
//!
//! This module extracts:
//! 1. **Exact UTF-8 token-aligned minimal edited byte spans** `(before_span, after_span)`
//!    without regexes, closed token grammars, or fabricated counterfactuals.
//! 2. **Causal amendment `GraphChoice`s**: when a same-reader text edit accompanies a strict
//!    non-empty subset of declared field changes, every unchanged declared field is ruled out
//!    while changed fields AND calibrated abstention (`BindingTarget::Null`) remain compatible
//!    (never falsely assuming an edit could not also alter an undeclared prose clause).
//! 3. **Positive material `AmendmentContrast` pairs**: emitted ONLY when at least one declared
//!    economic field positively changed (never assuming an edit with empty `changed_fields` is
//!    economically equivalent — undeclared prose clauses may have changed).

use std::collections::BTreeSet;

use crate::semantic::graph::{BindingTarget, ByteSpan, GraphChoice, TypedEdge};
use crate::semantic::shard::{Name, StatedBy};

/// One observed same-source declaration revision linking its `before` and `after` verified
/// text layers alongside that source's declared field inventory and the subset that changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AmendmentEvidence {
    pub id: String,
    pub stated_by: StatedBy,
    pub before_layer: String,
    pub before_text: String,
    pub after_layer: String,
    pub after_text: String,
    pub declared_fields: Vec<Name>,
    pub changed_fields: Vec<Name>,
}

/// A positively established material semantic intervention pair linking the exact edited spans
/// across two versions from the same declared stating source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AmendmentContrast {
    pub id: String,
    pub stated_by: StatedBy,
    pub before_layer: String,
    pub before_span: ByteSpan,
    pub after_layer: String,
    pub after_span: ByteSpan,
}

fn is_token_char(c: char) -> bool {
    !c.is_whitespace()
}

/// Expand a raw byte interval `[start, end)` outward to contiguous non-whitespace token
/// boundaries (valid UTF-8 char boundaries), preventing edits like `"90000" -> "95000"`
/// from slicing a single number into `"0"` vs `"5"`.
fn expand_to_tokens(text: &str, mut start: usize, mut end: usize) -> Result<ByteSpan, String> {
    if start > end || end > text.len() {
        return Err("invalid diff interval".into());
    }
    while start > 0 {
        let Some(prev_ch) = text[..start].chars().next_back() else {
            break;
        };
        if !is_token_char(prev_ch) {
            break;
        }
        start -= prev_ch.len_utf8();
    }
    while end < text.len() {
        let Some(next_ch) = text[end..].chars().next() else {
            break;
        };
        if !is_token_char(next_ch) {
            break;
        }
        end += next_ch.len_utf8();
    }
    // Trim leading/trailing whitespace if the raw diff started or ended on spaces.
    while start < end {
        let Some(ch) = text[start..end].chars().next() else {
            break;
        };
        if ch.is_whitespace() {
            start += ch.len_utf8();
        } else {
            break;
        }
    }
    while start < end {
        let Some(ch) = text[start..end].chars().next_back() else {
            break;
        };
        if ch.is_whitespace() {
            end -= ch.len_utf8();
        } else {
            break;
        }
    }
    if start >= end {
        if text.trim().is_empty() {
            return Err("empty amended text".into());
        }
        return ByteSpan::new(0, text.len());
    }
    ByteSpan::new(start, end)
}

/// Compute the minimal token-aligned edited UTF-8 byte spans `(before_span, after_span)`
/// between two editions of a governing text. Returns `None` when the texts are identical.
pub fn diff_spans(before: &str, after: &str) -> Result<Option<(ByteSpan, ByteSpan)>, String> {
    if before == after {
        return Ok(None);
    }
    if before.trim().is_empty() || after.trim().is_empty() {
        return Ok(None);
    }

    // 1. Longest common prefix on UTF-8 character boundaries.
    let mut prefix = 0usize;
    for (bc, ac) in before.chars().zip(after.chars()) {
        if bc != ac {
            break;
        }
        prefix += bc.len_utf8();
    }

    // 2. Longest common suffix on UTF-8 character boundaries without overlapping `prefix`.
    let before_tail = &before[prefix..];
    let after_tail = &after[prefix..];
    let mut suffix = 0usize;
    for (bc, ac) in before_tail.chars().rev().zip(after_tail.chars().rev()) {
        if bc != ac {
            break;
        }
        let step = bc.len_utf8();
        if suffix + step > before_tail.len() || suffix + step > after_tail.len() {
            break;
        }
        suffix += step;
    }

    let b_end = before.len() - suffix;
    let a_end = after.len() - suffix;
    let b_span = expand_to_tokens(before, prefix, b_end)?;
    let a_span = expand_to_tokens(after, prefix, a_end)?;
    Ok(Some((b_span, a_span)))
}

/// Derive a causal, non-vacuous `GraphChoice` from a same-reader live amendment whenever:
/// - `before_text` and `after_text` differ on a valid non-empty edited span,
/// - `changed_fields` is non-empty, AND
/// - at least one declared field on the subject remained unchanged (strict subset, so
///   the observation carries genuine discriminating gradient).
///
/// Always retains `BindingTarget::Null` as compatible (calibrated abstention), never
/// assuming the edited prose cannot also touch an undeclared clause.
pub fn extract_amendment_choice(ev: &AmendmentEvidence) -> Result<Option<GraphChoice>, String> {
    if ev.changed_fields.is_empty() || ev.declared_fields.is_empty() {
        return Ok(None);
    }
    let Some((_, after_span)) = diff_spans(&ev.before_text, &ev.after_text)? else {
        return Ok(None);
    };
    let changed_set: BTreeSet<&Name> = ev.changed_fields.iter().collect();
    let mut unique_declared = BTreeSet::<&Name>::new();
    let mut candidates = Vec::new();
    for field in &ev.declared_fields {
        if unique_declared.insert(field) {
            candidates.push(field.clone());
        }
    }
    let mut alternatives = Vec::with_capacity(candidates.len() + 1);
    let mut compatible = Vec::with_capacity(candidates.len() + 1);
    let mut excluded_any = false;
    let mut matched_any = false;

    for field in &candidates {
        let is_changed = changed_set.contains(field);
        if is_changed {
            matched_any = true;
        } else {
            excluded_any = true;
        }
        alternatives.push(vec![TypedEdge {
            source_layer: ev.after_layer.clone(),
            source_bytes: after_span,
            relation: "amendment changes declared field".into(),
            target: BindingTarget::Descriptor(field.descriptor()),
        }]);
        compatible.push(is_changed);
    }
    if !matched_any || !excluded_any {
        return Ok(None);
    }
    // Always keep calibrated abstention (`Null`) compatible.
    alternatives.push(vec![TypedEdge {
        source_layer: ev.after_layer.clone(),
        source_bytes: after_span,
        relation: "amendment changes declared field".into(),
        target: BindingTarget::Null,
    }]);
    compatible.push(true);

    let choice = GraphChoice {
        id: format!("amendment:{}", ev.id),
        task: "amendment_intervention".into(),
        alternatives,
        compatible,
    };
    Ok(Some(choice.distinguishing()?))
}

/// Extract a positively established material edited-span contrast ONLY when at least one
/// declared economic field changed alongside the text edit. Empty `changed_fields` returns
/// `None` (never treating silence on declared fields as proof of semantic equivalence).
pub fn extract_material_amendment_contrast(
    ev: &AmendmentEvidence,
) -> Result<Option<AmendmentContrast>, String> {
    if ev.changed_fields.is_empty() {
        return Ok(None);
    }
    let Some((before_span, after_span)) = diff_spans(&ev.before_text, &ev.after_text)? else {
        return Ok(None);
    };
    Ok(Some(AmendmentContrast {
        id: ev.id.clone(),
        stated_by: ev.stated_by.clone(),
        before_layer: ev.before_layer.clone(),
        before_span,
        after_layer: ev.after_layer.clone(),
        after_span,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(reg: &str, code: &str) -> Name {
        Name {
            registry: reg.into(),
            code: code.into(),
        }
    }

    fn stated_by() -> StatedBy {
        StatedBy {
            origin: "kalshi".into(),
            grammar: "rest/markets".into(),
        }
    }

    #[test]
    fn diff_spans_expands_numeric_and_multibyte_utf8_tokens_cleanly() {
        let b = "If BTC is at or above $90000 on Dec 15, 2026, then Yes.";
        let a = "If BTC is at or above $95000 on Dec 15, 2026, then Yes.";
        let (bs, as_) = diff_spans(b, a).unwrap().expect("diff spans");
        assert_eq!(&b[bs.range()], "$90000");
        assert_eq!(&a[as_.range()], "$95000");

        // Multi-byte UTF-8 punctuation and degree symbol must never split a char boundary.
        let b_utf8 = "Temperature between 42–43°F in Louisville";
        let a_utf8 = "Temperature between 44–45°F in Louisville";
        let (bu, au) = diff_spans(b_utf8, a_utf8).unwrap().expect("utf8 diff");
        assert_eq!(&b_utf8[bu.range()], "42–43°F");
        assert_eq!(&a_utf8[au.range()], "44–45°F");

        assert!(diff_spans(b, b).unwrap().is_none());
    }

    #[test]
    fn amendment_choice_excludes_unchanged_fields_and_preserves_calibrated_null() {
        let floor = name("term", "floor_strike");
        let cap = name("term", "cap_strike");
        let close = name("term", "close_ts");
        let ev = AmendmentEvidence {
            id: "rev-1".into(),
            stated_by: stated_by(),
            before_layer: "layer-before".into(),
            before_text: "If BTC is at or above $90000 on Dec 15, 2026, then Yes.".into(),
            after_layer: "layer-after".into(),
            after_text: "If BTC is at or above $95000 on Dec 15, 2026, then Yes.".into(),
            declared_fields: vec![floor.clone(), cap.clone(), close.clone()],
            changed_fields: vec![floor.clone()],
        };
        let choice = extract_amendment_choice(&ev)
            .unwrap()
            .expect("non-vacuous amendment choice");
        // 3 declared fields + Null = 4 alternatives; only floor_strike and Null compatible.
        assert_eq!(choice.alternatives.len(), 4);
        assert_eq!(choice.compatible, vec![true, false, false, true]);
        assert_eq!(
            &ev.after_text[choice.alternatives[0][0].source_bytes.range()],
            "$95000"
        );

        let contrast = extract_material_amendment_contrast(&ev)
            .unwrap()
            .expect("material contrast");
        assert_eq!(&ev.before_text[contrast.before_span.range()], "$90000");
        assert_eq!(&ev.after_text[contrast.after_span.range()], "$95000");

        // Vacuous control: when ALL declared fields changed, zero gradient -> None.
        let all_changed = AmendmentEvidence {
            changed_fields: vec![floor, cap, close],
            ..ev.clone()
        };
        assert!(extract_amendment_choice(&all_changed).unwrap().is_none());

        // Epistemic control: empty changed_fields emits neither a choice nor a false
        // equivalence label (an undeclared prose clause could have changed).
        let undeclared_edit = AmendmentEvidence {
            changed_fields: Vec::new(),
            ..ev
        };
        assert!(extract_amendment_choice(&undeclared_edit)
            .unwrap()
            .is_none());
        assert!(extract_material_amendment_contrast(&undeclared_edit)
            .unwrap()
            .is_none());
    }
}
