//! The read: a question asked of the state, its whole answer, and the evidence it rests on.
//!
//! Each question has its own answer type, so a reading holds the answer its question asks for
//! and no other (`Reading<Asked, Answer>`). A read stands on the view: it is asked of a state
//! that has stepped through every record the view has taken, and it refuses a state behind the
//! view, so the state and whatever the read takes from the view stand at one cut. It forks the
//! state and leaves it as it was.
//!
//! **What a reading carries.** The question, the answer, and the evidence: the cut; the weights'
//! identity and the cut they were fitted through; the subjects whose states the read fused; how
//! many subjects the universe summed, through which the read depends on every record before the
//! cut; and the reports a branch moved. That is what the kernel's calibration law needs to score
//! it, and what permitted information is checked against.
//!
//! The head scores compiler-supplied joint rows. The binary payout query below is
//! its one-claim, two-outcome specialization for explicitly binary inspections.
//!
//! The read fuses the listing's own state; the parameters its terms state, exactly, each a member
//! of one set and each instant measured from the read's now; every publisher's report of each
//! quantity a parameter names, as one set of states; and the universe's mean.
//!
//! **A branch.** A question may name a move of a quantity: each publisher's last report of it,
//! again, at its value times a ratio, arriving some time after the state's now, with its instants
//! where they stood against its own stamp. The read steps a fork of each such report's state on
//! it, moves the universe by the forks' contributions, and reads with its now moved by that time.
//! A branch reaches the read through those and nothing else, so a read on a branch is the read of
//! the state that took the record it describes, and a branch on a quantity the listing's terms do
//! not name, after no time, is no branch. So a reaction armed on a level of an index is priced at
//! that level before the index reaches it, and the state is left as it was.
//!
//! Reads of a batch are computed together, a lone read beside a padding row, so a read gives the
//! same law alone and in any batch.

use burn::prelude::*;
use burn::tensor::TensorData;

use exact::name::{Agreement, Quantity};
use exact::num::{Cmp, Mag, PosMag, PosQ, Sign, Q};
use view::{Event, View};

use crate::encode::{self, Encoded, MEMBER};
use crate::model::{read_back, Latent, LatentError, PayoutInput, Weights, D, GRID_STEPS, S, U};
use crate::number::{count, count_of, integer, rational, since, NUMBER};
use crate::state::{LatentState, ReportSnapshot};
use crate::step::on_grid_row;
use crate::subject::Subject;

/// How many coordinates a payout question's row has.
pub(crate) const PAYOUT_ROW: usize = 12;

/// What a listing's fix pays of the whole.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Paid {
    Nothing,
    /// A part strictly between nothing and the whole: the open interval, kept as it is.
    Part,
    Whole,
}

impl Paid {
    /// What a fix of this amount pays of this whole: nothing, a part strictly between, or the
    /// whole. None where the amount is below nothing or above the whole, which no claim that pays
    /// a part of a whole fixes.
    pub fn of(amount: &Q, whole: &PosQ) -> Option<Paid> {
        if amount.is_negative() {
            return None;
        }
        if amount.is_zero() {
            return Some(Paid::Nothing);
        }
        match amount.compare(&whole.to_q()) {
            Cmp::Less => Some(Paid::Part),
            Cmp::Equal => Some(Paid::Whole),
            Cmp::Greater => None,
        }
    }
}

/// Binary inspection. Interior payouts require the native-domain query.
#[derive(Clone, PartialEq, Eq)]
pub struct PayoutLaw {
    law: Vec<Q>,
}
impl PayoutLaw {
    pub fn probabilities(&self) -> &[Q] {
        &self.law
    }
    pub fn paid(&self, grade: Paid) -> Q {
        match grade {
            Paid::Nothing => self.law[0].clone(),
            Paid::Whole => self.law[1].clone(),
            Paid::Part => Q::zero(),
        }
    }
    pub fn expected_bounds(&self) -> (Q, Q) {
        (self.law[1].clone(), self.law[1].clone())
    }
}

/// A move of a quantity: each publisher's last report of it, again, at its value times `ratio`,
/// arriving `after_ns` nanoseconds after the state's now.
#[derive(Clone, PartialEq, Eq)]
pub struct Branch {
    pub quantity: Quantity,
    pub ratio: PosQ,
    pub after_ns: Mag,
}

/// What a listing's fix pays of `whole`, as the state reads it at its now, or on a branch.
#[derive(Clone, PartialEq, Eq)]
pub struct Payout {
    pub listing: Agreement,
    /// The whole a contract pays, in the base unit of what its fixes state.
    pub whole: PosQ,
    pub branch: Option<Branch>,
}

/// What a read's answer rests on.
#[derive(Clone, PartialEq, Eq)]
pub struct Evidence {
    /// The view's cut, through which the state had stepped every record.
    pub cut: Mag,
    /// The weights' identity: the SHA-256 of their shapes and bits.
    pub weights: [u8; 32],
    /// The cut the weights were fitted through; none for weights a seed gave.
    pub fitted_through: Option<Mag>,
    /// The shared view's declaration and governing term records used by this read.
    pub term_records: Vec<Mag>,
    /// The subjects whose states the read fused: the listing, then each report of a quantity its
    /// terms name, in the order of their keys, which carries nothing.
    pub fused: Vec<Subject>,
    /// How many subjects the universe summed: the read depends on every record before the cut.
    pub universe: u64,
    /// The reports a branch moved, each once.
    pub branched: Vec<Subject>,
}

/// A read, whole: what was asked, the answer, and what it rests on.
pub struct Reading<Asked, Answer> {
    pub question: Asked,
    pub answer: Answer,
    pub evidence: Evidence,
}

/// The input and issued probabilities at a pre-settlement cut. A resolution can teach this
/// read without recreating the inputs from a view that has already seen the answer.
pub struct IssuedPayout {
    pub reading: Reading<Payout, PayoutLaw>,
    pub(crate) prepared: Prepared,
    // Record the actual issuance, independently of the publicly readable forecast. A later
    // head may use the original feature input but cannot relabel its source model or cut.
    pub(crate) encoder_digest: [u8; 32],
    pub(crate) issuer_digest: [u8; 32],
    pub(crate) issued_cut: Mag,
    pub(crate) issued_question: Payout,
}

/// Why a read gave no reading.
pub enum Refused {
    /// The state has not stepped through every record the view has taken: its cut is not the
    /// view's.
    Behind { state: Option<Mag>, view: Mag },
    /// The weights learned from a prefix beyond the question's permitted view.
    WeightsAhead { fitted: Mag, view: Mag },
    /// A defect, or a failure of the device.
    Defect(LatentError),
}

/// A cut as a numeral, where it is below 2^64, as every record's place is.
fn place(cut: &Mag) -> String {
    match cut.limb_len() {
        0 => "0".to_string(),
        1 => cut.limb_at(0).to_string(),
        _ => "a place past 2^64".to_string(),
    }
}

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Refused::Behind { state, view } => match state {
                None => write!(
                    f,
                    "the state has taken no record, and the view stands at {}",
                    place(view)
                ),
                Some(cut) => write!(
                    f,
                    "the state stands at {} and the view at {}",
                    place(cut),
                    place(view)
                ),
            },
            Refused::WeightsAhead { fitted, view } => write!(
                f,
                "the weights learned through {} and the view stands at {}",
                place(fitted),
                place(view)
            ),
            Refused::Defect(defect) => write!(f, "{defect}"),
        }
    }
}

impl std::fmt::Debug for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, f)
    }
}

impl std::error::Error for Refused {}

impl From<LatentError> for Refused {
    fn from(defect: LatentError) -> Refused {
        Refused::Defect(defect)
    }
}

/// The view's cut, where the state stands at it.
fn at_view(state: &LatentState, view: &View) -> Result<Mag, Refused> {
    let next = view.cut();
    match state.cut() {
        Some(cut) if cut == &next => Ok(next),
        stood => Err(Refused::Behind {
            state: stood.cloned(),
            view: next,
        }),
    }
}

/// A question's row, built a part at a time.
struct Row {
    row: [f32; PAYOUT_ROW],
    at: usize,
    overflowed: bool,
}

impl Row {
    fn new() -> Row {
        Row {
            row: [0.0; PAYOUT_ROW],
            at: 0,
            overflowed: false,
        }
    }

    fn push(&mut self, value: f32) {
        if self.at < PAYOUT_ROW {
            self.row[self.at] = value;
            self.at += 1;
        } else {
            self.overflowed = true;
        }
    }

    fn extend(&mut self, values: &[f32]) {
        for v in values {
            self.push(*v);
        }
    }

    fn flag(&mut self, value: bool) {
        self.push(if value { 1.0 } else { 0.0 });
    }

    fn zeros(&mut self, n: usize) {
        for _ in 0..n {
            self.push(0.0);
        }
    }

    /// The row, where every coordinate was filled and none more.
    fn finish(self) -> Result<[f32; PAYOUT_ROW], LatentError> {
        if self.overflowed || self.at != PAYOUT_ROW {
            Err(LatentError::Range("a question's row"))
        } else {
            Ok(self.row)
        }
    }
}

pub(crate) fn catalog_question(terms: usize, scale: &Q) -> Result<[f32; PAYOUT_ROW], LatentError> {
    let mut row = Row::new();
    row.flag(true);
    row.push(count_of(1));
    row.zeros(1 + NUMBER);
    row.push(count_of(0));
    row.push(count_of(0));
    row.push(count_of(terms));
    row.extend(&rational(scale));
    row.finish()
}

/// A payout question as the model takes it, before it meets the weights.
pub(crate) struct Prepared {
    question: [f32; PAYOUT_ROW],
    listing: Vec<f32>,
    terms: Vec<[f32; MEMBER]>,
    related: Vec<Vec<f32>>,
    universe: Vec<f32>,
    fused: Vec<Subject>,
    branched: Vec<Subject>,
    term_records: Vec<Mag>,
}

/// Whether a subject is a quantity as a publisher reports it, and that quantity is this one.
fn reports(subject: &Subject, quantity: &Quantity) -> bool {
    match subject {
        Subject::Reported {
            party: _,
            quantity: reported,
        } => reported == quantity,
        Subject::Agreement(_) | Subject::Intervention(_) | Subject::Source(_) | Subject::Desk => {
            false
        }
    }
}

/// A publisher's last report again, scaled by `branch.ratio`, arriving at `now`.
fn moved_report(
    view: &View,
    report: &ReportSnapshot,
    subject: &Subject,
    branch: &Branch,
    now: &Mag,
) -> Result<Option<Encoded>, LatentError> {
    let mut moved_ev = report.event.clone();
    match &mut moved_ev {
        Event::StreamTick { value, .. } | Event::OfficialRelease { value, .. } => {
            *value = value.mul(&branch.ratio.to_q());
        }
        Event::ListingDeclared { .. }
        | Event::AgreementTerms { .. }
        | Event::VenueTermDeclared(_)
        | Event::BookSnapshot { .. }
        | Event::BookUpdates { .. }
        | Event::TradePrint { .. }
        | Event::RfqSignal { .. }
        | Event::Determination { .. }
        | Event::SettlementFinalized { .. }
        | Event::LifecycleSignal { .. }
        | Event::ClockReading { .. }
        | Event::BalanceAttested { .. }
        | Event::PositionAttested { .. }
        | Event::CashPosting { .. }
        | Event::AccountTerms { .. }
        | Event::AccountLifecycle { .. }
        | Event::AccountSourceServed { .. }
        | Event::AccountEvidence { .. }
        | Event::PositionEvidence { .. }
        | Event::HistoryWindow { .. }
        | Event::Fill { .. }
        | Event::OrderState { .. }
        | Event::SourceServed { .. }
        | Event::SourceUnavailable { .. }
        | Event::Maintenance { .. }
        | Event::WordStated { .. }
        | Event::OrderSubmitted { .. }
        | Event::OrderDispatched { .. }
        | Event::ForecastIssued { .. } => return Ok(None),
    }
    let dt = since(now, &Mag::from_u64(report.stamp.wall_ns));
    encode::event(&moved_ev, subject, report.stamp, Some(&dt), view).map_err(|o| {
        LatentError::Encoding {
            kind: o.kind.index(),
        }
    })
}

/// The universe as a read takes it: each coordinate the mean of the subjects' contributions, as
/// a number enters, computed exactly from the integer sums and the count of subjects.
fn universe_of(sums: &[i64], subjects: usize) -> Result<Vec<f32>, LatentError> {
    if subjects == 0 {
        return Ok(vec![0.0; NUMBER * U]);
    }
    let count = u64::try_from(subjects).map_err(|_| LatentError::Range("a count of subjects"))?;
    let steps = Mag::from_u64(count).mul(&Mag::from_u64(GRID_STEPS));
    let denom = PosMag::from_mag(steps).ok_or(LatentError::Range("the universe's denominator"))?;
    let mut out = Vec::with_capacity(NUMBER * U);
    for sum in sums {
        let sign = if *sum < 0 { Sign::Neg } else { Sign::Pos };
        let mean = Q::from_ratio(sign, Mag::from_u64(sum.unsigned_abs()), denom.clone());
        out.extend_from_slice(&rational(&mean));
    }
    Ok(out)
}

/// `2^k`.
fn power_of_two(k: u32) -> PosMag {
    let mut out = PosMag::one();
    let mut left = k;
    while left > 0 {
        let step = left.min(127);
        out = out.mul(&PosMag::one().plus(&Mag::from_u128((1u128 << step) - 1)));
        left -= step;
    }
    out
}

/// The exact value of a float that is finite and not negative.
fn exact_of(value: f32) -> Result<Q, LatentError> {
    let bits = value.to_bits();
    if bits & 0x7FFF_FFFF == 0 {
        return Ok(Q::zero());
    }
    let exponent = (bits >> 23) & 0xFF;
    if bits >> 31 == 1 || exponent == 0xFF {
        return Err(LatentError::Range("a probability"));
    }
    let fraction = bits & 0x7F_FFFF;
    // A float is its mantissa times two to a power: below the normal range, the fraction times
    // 2^-149; within it, the fraction with its leading one, times 2^(exponent − 150).
    let (mantissa, down) = if exponent == 0 {
        (fraction, 149i64)
    } else {
        (fraction | 0x80_0000, 150 - i64::from(exponent))
    };
    let m = Mag::from_u64(u64::from(mantissa));
    if down > 0 {
        let k = u32::try_from(down).map_err(|_| LatentError::Range("a float's exponent"))?;
        Ok(Q::from_ratio(Sign::Pos, m, power_of_two(k)))
    } else {
        let k = u32::try_from(-down).map_err(|_| LatentError::Range("a float's exponent"))?;
        Ok(Q::from_ratio(
            Sign::Pos,
            m.mul(power_of_two(k).as_mag()),
            PosMag::one(),
        ))
    }
}

/// Floats that are a law up to their rounding, as the exact law they are: each over the exact
/// sum of all.
pub(crate) fn likelihoods(logits: Tensor<2>) -> Result<Vec<f32>, LatentError> {
    read_back(logits.clone().sub(logits.max_dim(1)).exp())
}

pub(crate) fn normalized(values: &[f32]) -> Result<Vec<Q>, LatentError> {
    let exact: Vec<Q> = values
        .iter()
        .map(|v| exact_of(*v))
        .collect::<Result<Vec<Q>, LatentError>>()?;
    let mut total = Q::zero();
    for q in &exact {
        total = total.add(q);
    }
    let size = match total {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => size,
        Q::Zero
        | Q::Of {
            sign: Sign::Neg,
            size: _,
        } => return Err(LatentError::Range("a law's total")),
    };
    Ok(exact.iter().map(|q| q.over(Sign::Pos, &size)).collect())
}

impl Latent {
    pub(crate) fn permitted_cut(&self, state: &LatentState, view: &View) -> Result<Mag, Refused> {
        let cut = at_view(state, view)?;
        if self.archive_origin().is_some_and(|initial| {
            view.last_stamp()
                .is_none_or(|s| s.wall_ns < initial.available_ns)
        }) {
            return Err(
                LatentError::Range("historical weights unavailable at this receipt").into(),
            );
        }
        if let Some(fitted) = self.fitted_through() {
            if fitted.compare(&cut) == Cmp::Greater {
                return Err(Refused::WeightsAhead {
                    fitted: fitted.clone(),
                    view: cut,
                });
            }
        }
        if state
            .encoder
            .is_some_and(|digest| digest != self.encoder_digest)
        {
            return Err(LatentError::Range("state belongs to another encoder").into());
        }
        Ok(cut)
    }

    /// What a listing's fix pays, as the state reads it at the view's cut.
    pub fn payout(
        &self,
        state: &LatentState,
        view: &View,
        question: &Payout,
    ) -> Result<Reading<Payout, PayoutLaw>, Refused> {
        let mut readings = self.payouts(state, view, std::slice::from_ref(question))?;
        readings.pop().ok_or(Refused::Defect(LatentError::Range(
            "a read that gave no reading",
        )))
    }

    /// Payout reads of one state, computed together: each gives the law it gives alone.
    pub fn payouts(
        &self,
        state: &LatentState,
        view: &View,
        questions: &[Payout],
    ) -> Result<Vec<Reading<Payout, PayoutLaw>>, Refused> {
        let cut = self.permitted_cut(state, view)?;
        if questions.is_empty() {
            return Ok(Vec::new());
        }
        let prepared = questions
            .iter()
            .map(|question| self.prepare_payout(state, view, question, &[]))
            .collect::<Result<Vec<Prepared>, LatentError>>()?;
        let rows: Vec<_> = prepared.iter().collect();
        let laws = likelihoods(Self::payout_logits(
            &self.weights,
            &self.device,
            &self.initial,
            &rows,
        ))?;
        let subjects = u64::try_from(state.world_len())
            .map_err(|_| LatentError::Range("a count of subjects"))?;
        let mut readings = Vec::with_capacity(questions.len());
        for (i, (question, prepared)) in questions.iter().zip(prepared).enumerate() {
            readings.push(self.payout_read(
                question,
                &prepared,
                &laws[2 * i..2 * i + 2],
                &cut,
                subjects,
            )?);
        }
        Ok(readings)
    }

    pub fn issue_payout(
        &self,
        state: &LatentState,
        view: &View,
        question: &Payout,
    ) -> Result<IssuedPayout, Refused> {
        let cut = self.permitted_cut(state, view)?;
        let prepared = self.prepare_payout(state, view, question, &[])?;
        let law = likelihoods(Self::payout_logits(
            &self.weights,
            &self.device,
            &self.initial,
            &[&prepared],
        ))?;
        let subjects = u64::try_from(state.world_len())
            .map_err(|_| LatentError::Range("a count of subjects"))?;
        let reading = self.payout_read(question, &prepared, &law[..2], &cut, subjects)?;
        Ok(IssuedPayout {
            reading,
            prepared,
            encoder_digest: self.encoder_digest,
            issuer_digest: *self.digest(),
            issued_cut: cut,
            issued_question: question.clone(),
        })
    }

    fn payout_read(
        &self,
        question: &Payout,
        prepared: &Prepared,
        law: &[f32],
        cut: &Mag,
        subjects: u64,
    ) -> Result<Reading<Payout, PayoutLaw>, LatentError> {
        Ok(Reading {
            question: question.clone(),
            answer: PayoutLaw {
                law: normalized(law)?,
            },
            evidence: Evidence {
                cut: cut.clone(),
                weights: *self.digest(),
                fitted_through: self.fitted_through().cloned(),
                term_records: prepared.term_records.clone(),
                fused: prepared.fused.clone(),
                universe: subjects,
                branched: prepared.branched.clone(),
            },
        })
    }

    /// A payout question as the model takes it.
    pub(crate) fn prepare_payout(
        &self,
        state: &LatentState,
        view: &View,
        question: &Payout,
        linked: &[Subject],
    ) -> Result<Prepared, LatentError> {
        let subject = Subject::Agreement(question.listing.clone());
        let key = subject.key();
        let kept = state.subjects.get(&key);
        let listing = match kept {
            Some(kept) => kept.state.clone(),
            None => self.initial.clone(),
        };

        // The read's now: the state's, moved by the branch's time.
        let now: Option<Mag> = match (&state.now, &question.branch) {
            (Some(now), Some(branch)) => Some(now.add(&branch.after_ns)),
            (Some(now), None) => Some(now.clone()),
            (None, Some(_)) | (None, None) => None,
        };

        // The reports of what the terms name, each forked and moved where the branch moves it.
        let (parameters, term_records, source) = match view.listing(&question.listing) {
            Some(stated) => (
                stated.params,
                stated.records,
                Some(stated.constituting_source),
            ),
            None => (Vec::new(), Vec::new(), None),
        };
        let related_keys = state.related(&parameters, source.as_ref(), &subject, linked);
        let mut fused = vec![subject.clone()];
        let mut related: Vec<Vec<f32>> = Vec::with_capacity(related_keys.len());
        let mut moves: Vec<(usize, Encoded)> = Vec::new();
        for (i, related_key) in related_keys.iter().enumerate() {
            let reporter = state
                .subjects
                .get(related_key)
                .ok_or(LatentError::Range("a reporter that is no subject"))?;
            fused.push(reporter.subject.clone());
            related.push(reporter.state.clone());
            if let (Some(branch), Some(now)) = (&question.branch, &now) {
                if reports(&reporter.subject, &branch.quantity) {
                    if let Some(report) = state.reports.get(related_key) {
                        if let Some(encoded) =
                            moved_report(view, report, &reporter.subject, branch, now)?
                        {
                            moves.push((i, encoded));
                        }
                    }
                }
            }
        }
        let mut universe = state.universe.clone();
        let mut branched = Vec::with_capacity(moves.len());
        if !moves.is_empty() {
            let computed = {
                let rows: Vec<(&Encoded, &[f32])> = moves
                    .iter()
                    .map(|(i, encoded)| (encoded, related[*i].as_slice()))
                    .collect();
                self.compute(&rows)?
            };
            for (j, (i, _)) in moves.iter().enumerate() {
                let reporter = state
                    .subjects
                    .get(&related_keys[*i])
                    .ok_or(LatentError::Range("a reporter that is no subject"))?;
                let contribution = on_grid_row(&computed.contributions, j)?;
                for (sum, (new, old)) in universe
                    .iter_mut()
                    .zip(contribution.iter().zip(&reporter.contribution))
                {
                    *sum += i64::from(*new) - i64::from(*old);
                }
                related[*i] = computed.next[j * D..(j + 1) * D].to_vec();
                branched.push(reporter.subject.clone());
            }
        }

        // The terms, whole, each instant measured directly from exact `Option<&Mag>` (no `u64`
        // truncation on `Mag::Wide`, and missing time encoded orthogonally to `0.0` offset).
        let mut terms: Vec<[f32; MEMBER]> = Vec::new();
        for param in parameters {
            terms.push(encode::term(&param, &subject, now.as_ref()).map_err(|o| {
                LatentError::Encoding {
                    kind: o.kind.index(),
                }
            })?);
        }

        let mut row = Row::new();
        row.flag(kept.is_some());
        match kept {
            Some(kept) => {
                row.push(count(&Mag::from_u64(kept.records)));
            }
            None => row.zeros(1),
        }
        let last = kept.and_then(|kept| kept.last_wall_ns.as_ref());
        match (&now, last) {
            (Some(now), Some(last)) => {
                row.flag(true);
                row.extend(&integer(&since(now, last)));
            }
            (Some(_), None) | (None, Some(_)) | (None, None) => row.zeros(1 + NUMBER),
        }
        row.push(count_of(related_keys.len()));
        row.push(count_of(state.world_len()));
        row.push(count_of(terms.len()));
        row.extend(&rational(&question.whole.to_q()));

        Ok(Prepared {
            question: row.finish()?,
            listing,
            terms,
            related,
            universe: universe_of(&universe, state.world_len())?,
            fused,
            branched,
            term_records,
        })
    }

    /// The members of one kind of set as the weights take them: a matrix of two rows or more, a
    /// lone member beside a padding row that belongs to no read; and which read each belongs to.
    /// None where the set has no member in any read. A product of one row can take another path
    /// than a product of two, and gives other bits: the cell's and the read's trunk do, measured.
    /// The sets' products of one row gave the bits of two on this host, so here the padding row
    /// holds the rule where nothing has shown it is needed.
    fn set_input(
        device: &Device,
        mut members: Vec<f32>,
        owners: &[usize],
        width: usize,
    ) -> Option<Tensor<2>> {
        if owners.is_empty() {
            return None;
        }
        let mut count = owners.len();
        if count == 1 {
            members.extend(std::iter::repeat_n(0.0, width));
            count = 2;
        }
        Some(Tensor::from_data(
            TensorData::new(members, [count, width]),
            device,
        ))
    }

    /// The logits of a batch of payout reads, in the same definition used by training.
    pub(crate) fn payout_logits(
        weights: &Weights,
        device: &Device,
        initial: &[f32],
        prepared: &[&Prepared],
    ) -> Tensor<2> {
        Self::binary_logits(weights, device, initial, prepared, None)
    }

    pub(crate) fn binary_logits(
        weights: &Weights,
        device: &Device,
        initial: &[f32],
        prepared: &[&Prepared],
        recurrent: Option<&crate::training::Recurrent>,
    ) -> Tensor<2> {
        let claims = Self::logits(weights, device, initial, prepared, recurrent);
        let n = prepared.len();
        let mut values = Vec::new();
        let mut columns = Vec::new();
        for (i, p) in prepared.iter().enumerate() {
            values.extend_from_slice(&rational(&Q::zero()));
            values.extend_from_slice(&p.question[PAYOUT_ROW - NUMBER..]);
            columns.extend([crate::number::index_of(i); 2]);
        }
        weights
            .energies(
                claims,
                &values,
                &columns,
                &(0..2 * n).collect::<Vec<_>>(),
                2 * n,
            )
            .reshape([n, 2])
    }

    pub(crate) fn logits(
        weights: &Weights,
        device: &Device,
        initial: &[f32],
        prepared: &[&Prepared],
        recurrent: Option<&crate::training::Recurrent>,
    ) -> Tensor<2> {
        let n = prepared.len();
        let rows = n.max(2);
        let mut question: Vec<f32> = Vec::with_capacity(rows * PAYOUT_ROW);
        let mut listing: Vec<f32> = Vec::with_capacity(rows * D);
        let mut universe: Vec<f32> = Vec::with_capacity(rows * NUMBER * U);
        let mut terms: Vec<f32> = Vec::new();
        let mut terms_owners: Vec<usize> = Vec::new();
        let mut related: Vec<f32> = Vec::new();
        let mut related_owners: Vec<usize> = Vec::new();
        for (i, p) in prepared.iter().enumerate() {
            question.extend_from_slice(&p.question);
            listing.extend_from_slice(&p.listing);
            universe.extend_from_slice(&p.universe);
            for member in &p.terms {
                terms.extend_from_slice(member);
                terms_owners.push(i);
            }
            for reporter in &p.related {
                related.extend_from_slice(reporter);
                related_owners.push(i);
            }
        }
        // The padding row: no question, the state before a first record, and no universe.
        let padding = rows - n;
        question.extend(std::iter::repeat_n(0.0, padding * PAYOUT_ROW));
        for _ in 0..padding {
            listing.extend_from_slice(initial);
        }
        universe.extend(std::iter::repeat_n(0.0, padding * NUMBER * U));

        let terms = match Self::set_input(device, terms, &terms_owners, MEMBER) {
            None => Tensor::<2>::zeros([rows, S], device),
            Some(members) => weights.terms(members, &terms_owners, rows),
        };
        let mut listing = Tensor::from_data(TensorData::new(listing, [rows, D]), device);
        let mut universe = Tensor::from_data(TensorData::new(universe, [rows, NUMBER * U]), device);
        let mut reporters = Self::set_input(device, related, &related_owners, D);
        if let Some(graph) = recurrent {
            // Preserve live forward bits, differentiating through every contributing
            // state, including repeated references to a shared source or underlying.
            let attach =
                |actual: Tensor<2>, path: Tensor<2>| actual.add(path.clone().sub(path.detach()));
            let mut subjects = Vec::new();
            let mut linked = Vec::new();
            for p in prepared {
                subjects.push(graph.filter(&p.fused[0]));
                for related in &p.fused[1..] {
                    linked.push(graph.filter(related));
                }
            }
            if subjects.len() == 1 {
                subjects.push(weights.initial_state());
            }
            listing = attach(listing, Tensor::cat(subjects, 0));
            universe = universe.add(graph.universe());
            if linked.len() == 1 {
                linked.push(weights.initial_state());
            }
            reporters = reporters.map(|actual| attach(actual, Tensor::cat(linked, 0)));
        }
        let related = match reporters {
            None => Tensor::<2>::zeros([rows, S], device),
            Some(states) => weights.related(states, &related_owners, rows),
        };
        let input = PayoutInput {
            question: Tensor::from_data(TensorData::new(question, [rows, PAYOUT_ROW]), device),
            terms,
            related,
            listing,
            universe,
        };
        weights.payout(input)
    }
}

#[cfg(test)]
mod tests {
    use exact::num::{Mag, PosMag, PosQ, Sign, Q};

    use super::{exact_of, normalized, Paid};

    fn cents(c: u64) -> Q {
        Q::from_ratio(
            Sign::Pos,
            Mag::from_u64(c),
            PosMag::from_u64(100).expect("a hundred is not zero"),
        )
    }

    /// A float enters as its exact value: a half is a half, and floats a law's softmax could
    /// give sum with the rest to exactly one once each is over the exact total.
    #[test]
    fn a_float_is_its_exact_value() {
        let half = exact_of(0.5).expect("a half is a probability");
        assert!(half.add(&half) == Q::one());
        assert!(exact_of(0.0).expect("zero").is_zero());
        assert!(exact_of(-1.0).is_err());
        assert!(exact_of(f32::NAN).is_err());
        // The smallest float above zero, 2^-149, is not zero.
        assert!(!exact_of(f32::from_bits(1)).expect("a subnormal").is_zero());
        let law = normalized(&[0.1, 0.2, 0.3000001]).expect("a law");
        let mut total = Q::zero();
        for p in &law {
            total = total.add(p);
        }
        assert!(total == Q::one());
    }

    /// A fix pays nothing, a part strictly between, or the whole, of the whole a question names;
    /// and a fix below nothing or above the whole is of no such claim.
    #[test]
    fn what_a_fix_pays_is_read_against_the_whole() {
        let dollar = PosQ::whole(PosMag::from_u64(1).expect("one is not zero"));
        assert_eq!(Paid::of(&Q::zero(), &dollar), Some(Paid::Nothing));
        assert_eq!(Paid::of(&cents(1), &dollar), Some(Paid::Part));
        assert_eq!(Paid::of(&cents(99), &dollar), Some(Paid::Part));
        assert_eq!(Paid::of(&cents(100), &dollar), Some(Paid::Whole));
        assert_eq!(Paid::of(&cents(101), &dollar), None);
        assert_eq!(Paid::of(&cents(1).neg(), &dollar), None);
        // The same amount against another whole.
        let hundred = PosQ::whole(PosMag::from_u64(100).expect("a hundred is not zero"));
        assert_eq!(Paid::of(&cents(100), &hundred), Some(Paid::Part));
    }
}
