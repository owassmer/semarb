//! Exact sampling of the policy's rational masses from a recorded byte stream.
//!
//! The entropy source is outside the pure kernel. Conditional on independent uniform bytes,
//! rejection before reduction gives every grid point the same number of byte preimages.
//! A state hash is not such a source. Replay checks the complete prefix, including rejections.

use crate::certificate::{RejectReason, Verdict};
use crate::num::{Cmp, Mag, PosMag, PosQ, Sign, Q};
use crate::policy_binding::{check_policy_choice, ChoiceDomain, RecordedPolicyChoice};

#[derive(Clone, PartialEq, Eq)]
pub struct DrawDomain {
    pub modulus: PosMag,
    pub bytes_per_attempt: usize,
    pub byte_range: Mag,
    pub accepted_range: Mag,
}

#[derive(Clone, PartialEq, Eq)]
pub struct EntropyChoice {
    pub choice: RecordedPolicyChoice,
    pub action: usize,
    pub consumed: usize,
    pub attempts: usize,
    pub modulus: PosMag,
}

#[derive(Clone, PartialEq, Eq)]
pub enum DrawProgress {
    Complete {
        value: EntropyChoice,
    },
    /// The source must supply this many further bytes. There is no attempt or precision cap.
    More {
        bytes: usize,
    },
}

/// Reduction of D/d supplies d/g in the denominator. D*(d/g) is a common multiple of D,d;
/// using the reduced ratio avoids multiplying repeated denominators unnecessarily.
pub fn extend_modulus(current: &PosMag, denominator: &PosMag) -> PosMag {
    let ratio = PosQ::of(current.clone(), denominator.clone());
    current.mul(ratio.denom())
}

pub fn byte_domain(modulus: &PosMag) -> DrawDomain {
    let radix = Mag::from_u64(256);
    let mut byte_range = Mag::one();
    let mut bytes_per_attempt = 0;
    while matches!(byte_range.compare(modulus.as_mag()), Cmp::Less) {
        byte_range = byte_range.mul(&radix);
        bytes_per_attempt += 1;
    }
    let quotient = byte_range.div_rem(modulus).quot;
    DrawDomain {
        modulus: modulus.clone(),
        bytes_per_attempt,
        byte_range,
        accepted_range: quotient.mul(modulus.as_mag()),
    }
}

pub fn policy_draw_domain(
    model: &ChoiceDomain,
    probabilities: &[Q],
    state: usize,
) -> Verdict<DrawDomain> {
    let initial = RecordedPolicyChoice {
        state,
        draw: Q::zero(),
    };
    match check_policy_choice(model, probabilities, &initial) {
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Established { .. } => {}
    }
    let mut modulus = PosMag::one();
    let mut action = 0;
    while action < model.actions.len() {
        if model.actions[action] == state {
            if let Q::Of { size, .. } = &probabilities[action] {
                modulus = extend_modulus(&modulus, size.denom());
            }
        }
        action += 1;
    }
    Verdict::Established {
        checked: byte_domain(&modulus),
    }
}

/// Interpret one complete byte block in big-endian order. The caller checks its boundaries.
pub fn byte_value(bytes: &[u8], offset: usize, length: usize) -> Mag {
    let radix = Mag::from_u64(256);
    let mut value = Mag::zero();
    let mut index = 0;
    while index < length {
        value = value
            .mul(&radix)
            .add(&Mag::from_u64(u64::from(bytes[offset + index])));
        index += 1;
    }
    value
}

/// Evaluate the first accepted entropy block. Supplying a later accepted block while omitting
/// an earlier block does not reproduce this calculation. Extra bytes after acceptance are not
/// consumed; the durable receipt must contain exactly the returned prefix.
pub fn choice_from_entropy(
    model: &ChoiceDomain,
    probabilities: &[Q],
    state: usize,
    entropy: &[u8],
) -> Verdict<DrawProgress> {
    let domain = match policy_draw_domain(model, probabilities, state) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            };
        }
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
    };
    let mut offset = 0;
    let mut attempts = 0;
    loop {
        let available = entropy.len() - offset;
        if available < domain.bytes_per_attempt {
            return Verdict::Established {
                checked: DrawProgress::More {
                    bytes: domain.bytes_per_attempt - available,
                },
            };
        }
        let candidate = byte_value(entropy, offset, domain.bytes_per_attempt);
        offset += domain.bytes_per_attempt;
        attempts += 1;
        if matches!(candidate.compare(&domain.accepted_range), Cmp::Less) {
            let residue = candidate.div_rem(&domain.modulus).rem;
            let choice = RecordedPolicyChoice {
                state,
                draw: Q::from_ratio(Sign::Pos, residue, domain.modulus.clone()),
            };
            return match check_policy_choice(model, probabilities, &choice) {
                Verdict::Established { checked } => Verdict::Established {
                    checked: DrawProgress::Complete {
                        value: EntropyChoice {
                            choice,
                            action: checked,
                            consumed: offset,
                            attempts,
                            modulus: domain.modulus,
                        },
                    },
                },
                Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                } => Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                },
                Verdict::Rejected { reason } => Verdict::Rejected { reason },
            };
        }
        // D=1 has a zero-byte candidate 0 below its positive acceptance bound, so the
        // zero-byte branch above always returns and cannot spin without consuming entropy.
        if domain.bytes_per_attempt == 0 {
            return Verdict::Rejected {
                reason: RejectReason::InvalidProbabilityLaw,
            };
        }
    }
}
