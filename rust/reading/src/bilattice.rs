//! Catala default-bilattice and partial-assertion semantics (`lean/S1/WorkspaceProvenance.lean`).
//!
//! Realizes the three algebraically separated operators proved irreducible by
//! `evVsNormAlgebraicObstruction`, `kFactVsKRuleOverrideSeparation`, and
//! `flatNullableCollapsesEpistemicStates`:
//! - [`ev_merge`] ($\oplus_{\text{ev}}$): commutative, associative, **idempotent** factual
//!   corroboration yielding irrecoverable [`EpistemicValue::KFact`] on factual disagreement.
//! - [`norm_merge`] ($\oplus_{\text{norm}}$): commutative, associative, **non-idempotent** normative
//!   exception merge yielding [`EpistemicValue::KRule`] whenever two active exceptions fire together
//!   (even if both assert the same value!).
//! - [`override_with`] ($\triangleright$): prioritized rule override where [`EpistemicValue::KFact`]
//!   is **irrecoverable** (`Val ▷ KFact = KFact`) while [`EpistemicValue::KRule`] is cleanly resolved
//!   by a higher-priority rule (`Val ▷ KRule = Val`).
//! - [`EpistemicValue::UndefinedPartial`] stays strictly distinct from
//!   [`EpistemicValue::UnassertedRecord`] and `Value(false)`.

/// Epistemic value of a proposition or rule slot preserving partiality and distinguishing factual
/// impossibility (`KFact`) from resolvable normative clash (`KRule`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EpistemicValue<T> {
    /// No record has asserted this slot (bottom of the information order).
    UnassertedRecord,
    /// Guarded partial definition was undefined/bypassed (e.g. division by zero or inapplicable clause),
    /// strictly distinct from both `UnassertedRecord` and `Value(false)`!
    UndefinedPartial { reason: String },
    /// Positively established value.
    Value(T),
    /// Irrecoverable factual contradiction across ground observations (`RecordObs`).
    KFact { conflicts: Vec<T> },
    /// Normative exception clash (`NormConseq`) resolvable by a higher-priority rule via `override_with`.
    KRule { conflicting_rules: Vec<String> },
}

/// Factual corroboration (`⊕_ev`): commutative, associative, **idempotent** on equal values,
/// producing irrecoverable `KFact` on disagreeing factual assertions (`evVsNormAlgebraicObstruction`).
pub fn ev_merge<T: Clone + PartialEq>(
    lhs: EpistemicValue<T>,
    rhs: EpistemicValue<T>,
) -> EpistemicValue<T> {
    match (lhs, rhs) {
        (EpistemicValue::UnassertedRecord, other) | (other, EpistemicValue::UnassertedRecord) => {
            other
        }
        (EpistemicValue::KFact { mut conflicts }, EpistemicValue::KFact { conflicts: other }) => {
            conflicts.extend(other);
            EpistemicValue::KFact { conflicts }
        }
        (EpistemicValue::KFact { mut conflicts }, EpistemicValue::Value(v))
        | (EpistemicValue::Value(v), EpistemicValue::KFact { mut conflicts }) => {
            if !conflicts.contains(&v) {
                conflicts.push(v);
            }
            EpistemicValue::KFact { conflicts }
        }
        (EpistemicValue::KFact { conflicts }, EpistemicValue::UndefinedPartial { .. })
        | (EpistemicValue::UndefinedPartial { .. }, EpistemicValue::KFact { conflicts })
        | (EpistemicValue::KFact { conflicts }, EpistemicValue::KRule { .. })
        | (EpistemicValue::KRule { .. }, EpistemicValue::KFact { conflicts }) => {
            EpistemicValue::KFact { conflicts }
        }
        (EpistemicValue::Value(a), EpistemicValue::Value(b)) => {
            if a == b {
                EpistemicValue::Value(a)
            } else {
                EpistemicValue::KFact {
                    conflicts: vec![a, b],
                }
            }
        }
        (EpistemicValue::UndefinedPartial { reason }, EpistemicValue::UndefinedPartial { .. }) => {
            EpistemicValue::UndefinedPartial { reason }
        }
        (EpistemicValue::UndefinedPartial { .. }, EpistemicValue::Value(v))
        | (EpistemicValue::Value(v), EpistemicValue::UndefinedPartial { .. }) => {
            EpistemicValue::Value(v)
        }
        (
            EpistemicValue::KRule {
                mut conflicting_rules,
            },
            EpistemicValue::KRule {
                conflicting_rules: other,
            },
        ) => {
            conflicting_rules.extend(other);
            EpistemicValue::KRule { conflicting_rules }
        }
        (EpistemicValue::KRule { conflicting_rules }, EpistemicValue::Value(_))
        | (EpistemicValue::Value(_), EpistemicValue::KRule { conflicting_rules })
        | (EpistemicValue::KRule { conflicting_rules }, EpistemicValue::UndefinedPartial { .. })
        | (EpistemicValue::UndefinedPartial { .. }, EpistemicValue::KRule { conflicting_rules }) => {
            EpistemicValue::KRule { conflicting_rules }
        }
    }
}

/// Normative exception merge (`⊕_norm`): commutative, associative, **NON-IDEMPOTENT** — whenever
/// two distinct active rules fire simultaneously at the same priority level, they produce `KRule`
/// even if both assert the same value (`evVsNormAlgebraicObstruction`)!
pub fn norm_merge<T: Clone>(
    lhs: (EpistemicValue<T>, &str),
    rhs: (EpistemicValue<T>, &str),
) -> EpistemicValue<T> {
    let (lv, lname) = lhs;
    let (rv, rname) = rhs;
    match (lv, rv) {
        (EpistemicValue::UnassertedRecord, other) | (other, EpistemicValue::UnassertedRecord) => {
            other
        }
        (EpistemicValue::UndefinedPartial { .. }, other)
        | (other, EpistemicValue::UndefinedPartial { .. }) => other,
        (EpistemicValue::KFact { mut conflicts }, EpistemicValue::KFact { conflicts: other }) => {
            conflicts.extend(other);
            EpistemicValue::KFact { conflicts }
        }
        (EpistemicValue::KFact { conflicts }, EpistemicValue::Value(_))
        | (EpistemicValue::Value(_), EpistemicValue::KFact { conflicts })
        | (EpistemicValue::KFact { conflicts }, EpistemicValue::KRule { .. })
        | (EpistemicValue::KRule { .. }, EpistemicValue::KFact { conflicts }) => {
            EpistemicValue::KFact { conflicts }
        }
        (EpistemicValue::Value(_), EpistemicValue::Value(_)) => EpistemicValue::KRule {
            conflicting_rules: vec![lname.to_owned(), rname.to_owned()],
        },
        (
            EpistemicValue::KRule {
                mut conflicting_rules,
            },
            EpistemicValue::Value(_),
        ) => {
            conflicting_rules.push(rname.to_owned());
            EpistemicValue::KRule { conflicting_rules }
        }
        (
            EpistemicValue::Value(_),
            EpistemicValue::KRule {
                mut conflicting_rules,
            },
        ) => {
            conflicting_rules.insert(0, lname.to_owned());
            EpistemicValue::KRule { conflicting_rules }
        }
        (
            EpistemicValue::KRule {
                mut conflicting_rules,
            },
            EpistemicValue::KRule {
                conflicting_rules: other,
            },
        ) => {
            conflicting_rules.extend(other);
            EpistemicValue::KRule { conflicting_rules }
        }
    }
}

/// Prioritized rule override (`higher ▷ lower`):
/// - `KFact` in EITHER operand is **irrecoverable** (a rule cannot override an impossible fact!).
/// - `KRule` in `lower` IS cleanly resolved by a concrete `Value` in `higher`
///   (`kFactVsKRuleOverrideSeparation`).
/// - If `higher` is `UnassertedRecord` or `UndefinedPartial`, falls through to `lower`.
pub fn override_with<T>(higher: EpistemicValue<T>, lower: EpistemicValue<T>) -> EpistemicValue<T> {
    match (higher, lower) {
        (EpistemicValue::KFact { mut conflicts }, EpistemicValue::KFact { conflicts: other }) => {
            conflicts.extend(other);
            EpistemicValue::KFact { conflicts }
        }
        (EpistemicValue::KFact { conflicts }, EpistemicValue::UnassertedRecord)
        | (EpistemicValue::KFact { conflicts }, EpistemicValue::UndefinedPartial { .. })
        | (EpistemicValue::KFact { conflicts }, EpistemicValue::Value(_))
        | (EpistemicValue::KFact { conflicts }, EpistemicValue::KRule { .. })
        | (EpistemicValue::UnassertedRecord, EpistemicValue::KFact { conflicts })
        | (EpistemicValue::UndefinedPartial { .. }, EpistemicValue::KFact { conflicts })
        | (EpistemicValue::Value(_), EpistemicValue::KFact { conflicts })
        | (EpistemicValue::KRule { .. }, EpistemicValue::KFact { conflicts }) => {
            EpistemicValue::KFact { conflicts }
        }
        (EpistemicValue::Value(v), EpistemicValue::UnassertedRecord)
        | (EpistemicValue::Value(v), EpistemicValue::UndefinedPartial { .. })
        | (EpistemicValue::Value(v), EpistemicValue::Value(_))
        | (EpistemicValue::Value(v), EpistemicValue::KRule { .. }) => EpistemicValue::Value(v),
        (EpistemicValue::KRule { conflicting_rules }, EpistemicValue::UnassertedRecord)
        | (EpistemicValue::KRule { conflicting_rules }, EpistemicValue::UndefinedPartial { .. })
        | (EpistemicValue::KRule { conflicting_rules }, EpistemicValue::Value(_))
        | (EpistemicValue::KRule { conflicting_rules }, EpistemicValue::KRule { .. }) => {
            EpistemicValue::KRule { conflicting_rules }
        }
        (EpistemicValue::UnassertedRecord, lower_val) => lower_val,
        (EpistemicValue::UndefinedPartial { reason }, EpistemicValue::UnassertedRecord) => {
            EpistemicValue::UndefinedPartial { reason }
        }
        (
            EpistemicValue::UndefinedPartial { .. },
            lower_val @ (EpistemicValue::UndefinedPartial { .. }
            | EpistemicValue::Value(_)
            | EpistemicValue::KRule { .. }),
        ) => lower_val,
    }
}
