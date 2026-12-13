//! The weights, and what they compute: a record's encoding, the sum of a record's sets, a
//! subject's step, a subject's contribution to the universe, and the law a read gives.
//!
//! The weights are one Burn module. The same module steps on Flex and trains on any device with
//! autodiff, so what was trained is what runs. Their identity is the SHA-256 of their shapes and
//! their bits, in the order they are declared, and a reading carries it. Their bytes are exactly
//! what that digest is of, followed by the cut they were fitted through, so the weights a desk
//! saves are the weights its readings name.
//!
//! Set members and subject contributions are rounded to the 2^-12 grid and reduced in
//! signed 64-bit grid units. Only the final sum is converted to model precision.

use burn::module::{Module, Param};
use burn::prelude::*;
use burn::tensor::{IndexingUpdateOp, Int, IntDType, TensorData};
use exact::num::Mag;
use sha2::{Digest as _, Sha256};

use crate::encode::{KINDS, MEMBER, SETS, WIDTH};
use crate::number::{float_of_usize, index_of, NUMBER};
use crate::read::PAYOUT_ROW;

/// The width of an encoded record.
pub(crate) const X: usize = 64;
/// The width of a subject's state.
pub(crate) const D: usize = 128;
/// The width of a set's sum.
pub(crate) const S: usize = 16;
/// The width of a subject's contribution to the universe.
pub(crate) const U: usize = 64;
/// The width of the read's hidden layers.
pub(crate) const R: usize = 128;
/// Steps of the grid to one: sums are taken of multiples of 1/GRID.
pub(crate) const GRID: f32 = 4096.0;
/// The same, as the whole number it is.
pub(crate) const GRID_STEPS: u64 = 4096;

/// What went wrong in a step or a read, each of which is a defect or a failure of the device,
/// and none a fact about the world; or bytes that are not weights of this model.
#[derive(Debug)]
pub enum LatentError {
    InvalidEvidence(String),
    /// A tensor could not be read back from its device.
    ReadBack(String),
    /// A record's row would hold more coordinates than it has: a defect of the encoder.
    Encoding {
        kind: usize,
    },
    /// A value outside the range its type holds: a defect of the model.
    Range(&'static str),
    /// Bytes that are not the weights of this model, and why.
    Weights(&'static str),
}

impl std::fmt::Display for LatentError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LatentError::InvalidEvidence(flow) => {
                write!(f, "cannot step on undecoded evidence: {flow}")
            }
            LatentError::ReadBack(why) => write!(f, "a tensor was not read back: {why}"),
            LatentError::Encoding { kind } => {
                write!(
                    f,
                    "a record of kind {kind} has more coordinates than its row"
                )
            }
            LatentError::Range(what) => write!(f, "{what} is outside its range"),
            LatentError::Weights(why) => write!(f, "these bytes are not the weights: {why}"),
        }
    }
}

impl std::error::Error for LatentError {}

/// How many tensors the weights are.
const TENSORS: usize = 33;
/// The recurrent and contribution tensors, up to (but not including) the payout head.
const ENCODER_TENSORS: usize = 16;

/// How many inputs the read's first layer takes, which sets the size each of its weights starts
/// at: the question's row, the sums of the terms and of the related subjects, the listing's state
/// and the universe.
const FIRST: usize = PAYOUT_ROW + 2 * S + D + NUMBER * U;

/// The shapes of the weights, in the order they are declared and digested: the step's sixteen,
/// then the shared claim and native-row read.
const SHAPES: [&[usize]; TENSORS] = [
    // The step.
    &[KINDS, WIDTH, X],
    &[KINDS, X],
    &[SETS, MEMBER, S],
    &[SETS, S],
    &[SETS * S, X],
    &[X, D],
    &[D, D],
    &[1, D],
    &[X, D],
    &[D, D],
    &[1, D],
    &[X, D],
    &[D, D],
    &[1, D],
    &[1, D],
    &[D, U],
    // The read.
    &[MEMBER, S],
    &[1, S],
    &[S, R],
    &[D, S],
    &[1, S],
    &[S, R],
    &[PAYOUT_ROW, R],
    &[D, R],
    &[NUMBER * U, R],
    &[1, R],
    &[R, R],
    &[1, R],
    &[R, S],
    &[1, S],
    &[NUMBER, S],
    &[S, S],
    &[S, 1],
];

/// How many inputs each weight reads, which sets the size it starts at; a bias and the state
/// before a subject's first record start at zero.
const FAN_IN: [usize; TENSORS] = [
    WIDTH,
    0,
    MEMBER,
    0,
    SETS * S,
    X,
    D,
    0,
    X,
    D,
    0,
    X,
    D,
    0,
    0,
    D,
    MEMBER,
    0,
    FIRST,
    D,
    0,
    FIRST,
    FIRST,
    FIRST,
    FIRST,
    0,
    R,
    0,
    R,
    0,
    NUMBER,
    S,
    S,
];

/// Where the state before a subject's first record is among the weights.
const INITIAL: usize = 14;

/// What the weights' bytes begin with, and what the digest of their shapes and bits begins with.
const HEADER: &[u8] = b"semarb latent weights\n";

/// What the cut the weights were fitted through follows in their bytes.
const LINEAGE: &[u8] = b"fitted through\n";

/// The weights as numbers on the host, in the order of `SHAPES`.
#[derive(Clone)]
pub(crate) struct HostWeights {
    pub(crate) values: Vec<Vec<f32>>,
}

/// A fixed stream of numbers in [-1, 1), so that a seed gives one set of weights everywhere.
pub(crate) struct Stream(u64);

impl Stream {
    /// The stream a seed starts.
    pub(crate) fn of(seed: u64) -> Stream {
        Stream(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub(crate) fn next(&mut self) -> f32 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        let b = (x.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 41).to_le_bytes();
        let mantissa = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        // In [1, 2), then moved to [-1, 1).
        f32::from_bits(0x3F80_0000 | mantissa) * 2.0 - 3.0
    }
}

impl HostWeights {
    /// The weights a seed gives: each weight uniform in ±1/√(its inputs), each bias zero.
    pub(crate) fn seeded(seed: u64) -> HostWeights {
        let mut stream = Stream::of(seed);
        let values = SHAPES
            .iter()
            .zip(FAN_IN)
            .map(|(shape, fan_in)| {
                let n: usize = shape.iter().product();
                if fan_in == 0 {
                    vec![0.0; n]
                } else {
                    let scale = 1.0 / float_of_usize(fan_in).sqrt();
                    (0..n).map(|_| stream.next() * scale).collect()
                }
            })
            .collect();
        HostWeights { values }
    }

    /// The weights' shapes and bits, in the order they are declared: what their digest is of.
    pub(crate) fn preimage(&self) -> Vec<u8> {
        self.prefix(TENSORS)
    }

    fn prefix(&self, count: usize) -> Vec<u8> {
        let mut out = HEADER.to_vec();
        for (shape, values) in SHAPES.iter().zip(&self.values).take(count) {
            out.extend_from_slice(&shape.len().to_le_bytes());
            for d in shape.iter() {
                out.extend_from_slice(&d.to_le_bytes());
            }
            for v in values {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out
    }

    /// The SHA-256 of the weights' shapes and bits.
    pub(crate) fn digest(&self) -> [u8; 32] {
        Sha256::digest(self.preimage()).into()
    }
}

/// Bytes read from the front.
struct Bytes<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Bytes<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], LatentError> {
        let end = self
            .at
            .checked_add(n)
            .ok_or(LatentError::Weights("a length past any bytes"))?;
        let part = self
            .bytes
            .get(self.at..end)
            .ok_or(LatentError::Weights("the bytes end before the weights do"))?;
        self.at = end;
        Ok(part)
    }

    fn word(&mut self) -> Result<u64, LatentError> {
        let part: [u8; 8] = self
            .take(8)?
            .try_into()
            .map_err(|_| LatentError::Weights("a word"))?;
        Ok(u64::from_le_bytes(part))
    }

    fn count(&mut self) -> Result<usize, LatentError> {
        usize::try_from(self.word()?).map_err(|_| LatentError::Weights("a count"))
    }

    fn float(&mut self) -> Result<f32, LatentError> {
        let part: [u8; 4] = self
            .take(4)?
            .try_into()
            .map_err(|_| LatentError::Weights("a number"))?;
        let value = f32::from_le_bytes(part);
        if value.is_finite() {
            Ok(value)
        } else {
            Err(LatentError::Weights("a weight that is not a finite number"))
        }
    }

    fn expect(&mut self, text: &[u8]) -> Result<(), LatentError> {
        if self.take(text.len())? == text {
            Ok(())
        } else {
            Err(LatentError::Weights("a heading that is not the weights'"))
        }
    }

    fn done(&self) -> bool {
        self.at == self.bytes.len()
    }
}

/// A cut as the weights' bytes hold it: a record's place, which is below 2^64.
fn cut_word(cut: &Mag) -> Result<u64, LatentError> {
    match cut.limb_len() {
        0 => Ok(0),
        1 => Ok(cut.limb_at(0)),
        _ => Err(LatentError::Range("a cut past 2^64 records")),
    }
}

/// The weights, as one module.
#[derive(Module, Debug)]
pub(crate) struct Weights {
    // The step.
    kind_w: Param<Tensor<3>>,
    kind_b: Param<Tensor<2>>,
    member_w: Param<Tensor<3>>,
    member_b: Param<Tensor<2>>,
    sets_w: Param<Tensor<2>>,
    wz: Param<Tensor<2>>,
    uz: Param<Tensor<2>>,
    bz: Param<Tensor<2>>,
    wr: Param<Tensor<2>>,
    ur: Param<Tensor<2>>,
    br: Param<Tensor<2>>,
    wn: Param<Tensor<2>>,
    un: Param<Tensor<2>>,
    bn: Param<Tensor<2>>,
    initial: Param<Tensor<2>>,
    contribution_w: Param<Tensor<2>>,
    // The read.
    terms_member_w: Param<Tensor<2>>,
    terms_member_b: Param<Tensor<2>>,
    terms_w: Param<Tensor<2>>,
    related_member_w: Param<Tensor<2>>,
    related_member_b: Param<Tensor<2>>,
    related_w: Param<Tensor<2>>,
    question_w: Param<Tensor<2>>,
    listing_w: Param<Tensor<2>>,
    universe_w: Param<Tensor<2>>,
    hidden_b: Param<Tensor<2>>,
    second_w: Param<Tensor<2>>,
    second_b: Param<Tensor<2>>,
    payout_w: Param<Tensor<2>>,
    payout_b: Param<Tensor<2>>,
    payoff_w: Param<Tensor<2>>,
    joint_w: Param<Tensor<2>>,
    energy_w: Param<Tensor<2>>,
}

fn param2(values: &[f32], shape: &[usize], device: &Device) -> Param<Tensor<2>> {
    Param::from_tensor(Tensor::from_data(
        TensorData::new(values.to_vec(), [shape[0], shape[1]]),
        device,
    ))
}

fn param3(values: &[f32], shape: &[usize], device: &Device) -> Param<Tensor<3>> {
    Param::from_tensor(Tensor::from_data(
        TensorData::new(values.to_vec(), [shape[0], shape[1], shape[2]]),
        device,
    ))
}

fn sigmoid(x: Tensor<2>) -> Tensor<2> {
    x.mul_scalar(0.5).tanh().mul_scalar(0.5).add_scalar(0.5)
}

/// A tensor on the grid, whose gradient passes through as though it were not: its value is the
/// grid value itself, with `x − x` held in the graph beside it.
pub(crate) fn on_grid(x: Tensor<2>) -> Tensor<2> {
    let at = x.clone().mul_scalar(GRID).round().div_scalar(GRID).detach();
    at.add(x.clone().sub(x.detach()))
}

/// Sparse incidence: one owner index per member, never a batch × members matrix.
/// Reduce bounded tanh outputs exactly in integer grid units. Even for a set with
/// more than 4096 members cancellation must be independent of the input order.
/// For training, the zero-valued second sum scatters the derivative to every
/// member of the group (including repeated indices), not just the last member.
pub(crate) fn grouped(read: Tensor<2>, owners: &[usize], rows: usize) -> Tensor<2> {
    let n = owners.len();
    let device = read.device();
    let ids = owners.iter().copied().map(index_of).collect::<Vec<_>>();
    let ids = Tensor::<1, Int>::from_data(TensorData::new(ids, [n]), &device);
    let values = read.narrow(0, 0, n);
    let zeros = Tensor::<2, Int>::zeros([rows, S], &device).cast(IntDType::I64);
    let grid = values
        .clone()
        .detach()
        .mul_scalar(GRID)
        .round()
        .int()
        .cast(IntDType::I64);
    let result = zeros
        .select_assign(0, ids.clone(), grid, IndexingUpdateOp::Add)
        .float()
        .div_scalar(GRID);
    // is_require_grad() means retain this tensor's own gradient. Intermediate
    // nodes need not retain it in order to propagate it to their parents.
    if values.is_tracked() {
        let gradient = values.clone().sub(values.detach());
        result.select_assign(0, ids, gradient, IndexingUpdateOp::Add)
    } else {
        result
    }
}

fn summed(
    members: Tensor<2>,
    w: Tensor<2>,
    b: Tensor<2>,
    owners: &[usize],
    rows: usize,
) -> Tensor<2> {
    grouped(members.matmul(w).add(b).tanh(), owners, rows)
}

/// What a payout read's law is computed from, for each row of a batch.
pub(crate) struct PayoutInput {
    /// The question and what the state holds of its listing, as numbers: `[rows, PAYOUT_ROW]`.
    pub(crate) question: Tensor<2>,
    /// The sum of the listing's terms, each parameter a member: `[rows, S]`.
    pub(crate) terms: Tensor<2>,
    /// The sum of the states of the reports of what the terms name: `[rows, S]`.
    pub(crate) related: Tensor<2>,
    /// The listing's state: `[rows, D]`.
    pub(crate) listing: Tensor<2>,
    /// The universe, each coordinate the mean contribution as a number enters: `[rows, NUMBER · U]`.
    pub(crate) universe: Tensor<2>,
}

impl Weights {
    pub(crate) fn of(host: &HostWeights, device: &Device) -> Weights {
        let v = &host.values;
        Weights {
            kind_w: param3(&v[0], SHAPES[0], device),
            kind_b: param2(&v[1], SHAPES[1], device),
            member_w: param3(&v[2], SHAPES[2], device),
            member_b: param2(&v[3], SHAPES[3], device),
            sets_w: param2(&v[4], SHAPES[4], device),
            wz: param2(&v[5], SHAPES[5], device),
            uz: param2(&v[6], SHAPES[6], device),
            bz: param2(&v[7], SHAPES[7], device),
            wr: param2(&v[8], SHAPES[8], device),
            ur: param2(&v[9], SHAPES[9], device),
            br: param2(&v[10], SHAPES[10], device),
            wn: param2(&v[11], SHAPES[11], device),
            un: param2(&v[12], SHAPES[12], device),
            bn: param2(&v[13], SHAPES[13], device),
            initial: param2(&v[INITIAL], SHAPES[INITIAL], device),
            contribution_w: param2(&v[15], SHAPES[15], device),
            terms_member_w: param2(&v[16], SHAPES[16], device),
            terms_member_b: param2(&v[17], SHAPES[17], device),
            terms_w: param2(&v[18], SHAPES[18], device),
            related_member_w: param2(&v[19], SHAPES[19], device),
            related_member_b: param2(&v[20], SHAPES[20], device),
            related_w: param2(&v[21], SHAPES[21], device),
            question_w: param2(&v[22], SHAPES[22], device),
            listing_w: param2(&v[23], SHAPES[23], device),
            universe_w: param2(&v[24], SHAPES[24], device),
            hidden_b: param2(&v[25], SHAPES[25], device),
            second_w: param2(&v[26], SHAPES[26], device),
            second_b: param2(&v[27], SHAPES[27], device),
            payout_w: param2(&v[28], SHAPES[28], device),
            payout_b: param2(&v[29], SHAPES[29], device),
            payoff_w: param2(&v[30], SHAPES[30], device),
            joint_w: param2(&v[31], SHAPES[31], device),
            energy_w: param2(&v[32], SHAPES[32], device),
        }
    }

    /// The weights as numbers on the host, read back from their device, in the order of
    /// `SHAPES`: what runs, as it runs.
    pub(crate) fn host(&self) -> Result<HostWeights, LatentError> {
        let values = vec![
            read_back(self.kind_w.val())?,
            read_back(self.kind_b.val())?,
            read_back(self.member_w.val())?,
            read_back(self.member_b.val())?,
            read_back(self.sets_w.val())?,
            read_back(self.wz.val())?,
            read_back(self.uz.val())?,
            read_back(self.bz.val())?,
            read_back(self.wr.val())?,
            read_back(self.ur.val())?,
            read_back(self.br.val())?,
            read_back(self.wn.val())?,
            read_back(self.un.val())?,
            read_back(self.bn.val())?,
            read_back(self.initial.val())?,
            read_back(self.contribution_w.val())?,
            read_back(self.terms_member_w.val())?,
            read_back(self.terms_member_b.val())?,
            read_back(self.terms_w.val())?,
            read_back(self.related_member_w.val())?,
            read_back(self.related_member_b.val())?,
            read_back(self.related_w.val())?,
            read_back(self.question_w.val())?,
            read_back(self.listing_w.val())?,
            read_back(self.universe_w.val())?,
            read_back(self.hidden_b.val())?,
            read_back(self.second_w.val())?,
            read_back(self.second_b.val())?,
            read_back(self.payout_w.val())?,
            read_back(self.payout_b.val())?,
            read_back(self.payoff_w.val())?,
            read_back(self.joint_w.val())?,
            read_back(self.energy_w.val())?,
        ];
        Ok(HostWeights { values })
    }

    /// The sums of a batch of records' sets: each member read with its set's weights, put on the
    /// grid, and added exactly into its record's place for its set.
    pub(crate) fn sets(
        &self,
        members: Tensor<2>,
        member_sets: Tensor<1, Int>,
        owners: &[usize],
        batch: usize,
    ) -> Tensor<2> {
        let n = members.dims()[0];
        let w = self.member_w.val().select(0, member_sets.clone());
        let b = self.member_b.val().select(0, member_sets);
        let read = members
            .unsqueeze_dim::<3>(1)
            .matmul(w)
            .reshape([n, S])
            .add(b)
            .tanh();
        grouped(read, owners, batch * SETS).reshape([batch, SETS * S])
    }

    /// Each record's encoding: its row read with its kind's weights, with its sets' sums.
    pub(crate) fn encode(
        &self,
        kinds: Tensor<1, Int>,
        rows: Tensor<2>,
        sets: Tensor<2>,
    ) -> Tensor<2> {
        let batch = rows.dims()[0];
        let w = self.kind_w.val().select(0, kinds.clone());
        let b = self.kind_b.val().select(0, kinds);
        rows.unsqueeze_dim::<3>(1)
            .matmul(w)
            .reshape([batch, X])
            .add(b)
            .add(sets.matmul(self.sets_w.val()))
            .tanh()
    }

    pub(crate) fn initial_state(&self) -> Tensor<2> {
        self.initial.val()
    }

    /// A homogeneous page has one record kind. Multiply all members of each
    /// set by its one matrix, avoiding a separate matrix copy per text block.
    pub(crate) fn declarations(
        &self,
        rows: Tensor<2>,
        members: Vec<(Tensor<2>, Vec<usize>, usize)>,
    ) -> (Tensor<2>, Tensor<2>) {
        use crate::encode::{Kind, Set};
        let batch = rows.dims()[0];
        let empty = Tensor::zeros([batch, S], &rows.device());
        let mut sets = vec![empty.clone(); SETS];
        let mut terms = empty;
        for (input, ids, index) in members {
            if index == Set::Params.index() {
                terms = self.terms(input.clone(), &ids, batch);
            }
            let matrix = self.member_w.val().narrow(0, index, 1).reshape([MEMBER, S]);
            let bias = self.member_b.val().narrow(0, index, 1);
            sets[index] = summed(input, matrix, bias, &ids, batch);
        }
        let kind = Kind::ListingDeclared.index();
        let w = self.kind_w.val().narrow(0, kind, 1).reshape([WIDTH, X]);
        let b = self.kind_b.val().narrow(0, kind, 1);
        let x = rows
            .matmul(w)
            .add(b)
            .add(Tensor::cat(sets, 1).matmul(self.sets_w.val()))
            .tanh();
        (x, terms)
    }

    /// One step of each subject's filter: the state `h` takes the encoded record `x`.
    pub(crate) fn cell(&self, h: Tensor<2>, x: Tensor<2>) -> Tensor<2> {
        let z = sigmoid(
            x.clone()
                .matmul(self.wz.val())
                .add(h.clone().matmul(self.uz.val()))
                .add(self.bz.val()),
        );
        let r = sigmoid(
            x.clone()
                .matmul(self.wr.val())
                .add(h.clone().matmul(self.ur.val()))
                .add(self.br.val()),
        );
        let n = x
            .matmul(self.wn.val())
            .add(r.mul(h.clone()).matmul(self.un.val()))
            .add(self.bn.val())
            .tanh();
        let keep = z.clone().mul(h);
        z.ones_like().sub(z).mul(n).add(keep)
    }

    /// Each subject's contribution to the universe, before it is put on the grid.
    pub(crate) fn contribution(&self, h: Tensor<2>) -> Tensor<2> {
        h.matmul(self.contribution_w.val()).tanh()
    }

    /// The sum, for each read, of its listing's terms, each parameter a member.
    pub(crate) fn terms(&self, members: Tensor<2>, owners: &[usize], rows: usize) -> Tensor<2> {
        summed(
            members,
            self.terms_member_w.val(),
            self.terms_member_b.val(),
            owners,
            rows,
        )
    }

    /// The sum, for each read, of the states of the reports of what its listing's terms name.
    pub(crate) fn related(&self, states: Tensor<2>, owners: &[usize], rows: usize) -> Tensor<2> {
        summed(
            states,
            self.related_member_w.val(),
            self.related_member_b.val(),
            owners,
            rows,
        )
    }

    /// Shared claim representation; the number of outcomes is not a tensor width.
    pub(crate) fn payout(&self, input: PayoutInput) -> Tensor<2> {
        let first = input
            .question
            .matmul(self.question_w.val())
            .add(input.terms.matmul(self.terms_w.val()))
            .add(input.related.matmul(self.related_w.val()))
            .add(input.listing.matmul(self.listing_w.val()))
            .add(input.universe.matmul(self.universe_w.val()))
            .add(self.hidden_b.val())
            .tanh();
        let second = first
            .matmul(self.second_w.val())
            .add(self.second_b.val())
            .tanh();
        second.matmul(self.payout_w.val()).add(self.payout_b.val())
    }

    /// Each native row binds a payout to its claim before permutation-invariant
    /// pooling. The nonlinear interaction is inside the energy, before normalizing
    /// over joint outcomes. This is not a product of marginal probabilities.
    pub(crate) fn energies(
        &self,
        claims: Tensor<2>,
        payoffs: &[f32],
        columns: &[i64],
        owners: &[usize],
        rows: usize,
    ) -> Tensor<2> {
        let device = claims.device();
        let ids = Tensor::<1, Int>::from_data(
            TensorData::new(columns.to_vec(), [columns.len()]),
            &device,
        );
        let values = Tensor::<2>::from_data(
            TensorData::new(payoffs.to_vec(), [columns.len(), NUMBER]),
            &device,
        );
        let amounts = values.matmul(self.payoff_w.val());
        let state = claims.select(0, ids);
        let pairs = state
            .clone()
            .mul(amounts.clone())
            .add(amounts)
            .add(state)
            .tanh();
        let pooled = grouped(pairs, owners, rows);
        pooled
            .matmul(self.joint_w.val())
            .tanh()
            .matmul(self.energy_w.val())
    }
}

/// The desk's learned state's weights, on the device they run on.
#[derive(Clone)]
pub struct Latent {
    pub(crate) weights: Weights,
    pub(crate) device: Device,
    pub(crate) initial: Vec<f32>,
    digest: [u8; 32],
    pub(crate) encoder_digest: [u8; 32],
    fitted_through: Option<Mag>,
    archive: Option<crate::archive::Origin>,
}

impl Latent {
    /// The weights a seed gives, on Flex, Burn's pure-Rust CPU device.
    pub fn new(seed: u64) -> Latent {
        Latent::of(&HostWeights::seeded(seed), Device::flex(), None, None)
    }

    /// The weights a seed gives, on a device of the caller's.
    pub fn on(seed: u64, device: Device) -> Latent {
        Latent::of(&HostWeights::seeded(seed), device, None, None)
    }

    pub(crate) fn of(
        host: &HostWeights,
        device: Device,
        fitted_through: Option<Mag>,
        archive: Option<crate::archive::Origin>,
    ) -> Latent {
        Latent {
            weights: Weights::of(host, &device),
            device,
            initial: host.values[INITIAL].clone(),
            digest: host.digest(),
            encoder_digest: Sha256::digest(host.prefix(ENCODER_TENSORS)).into(),
            fitted_through,
            archive,
        }
    }

    pub fn archive_origin(&self) -> Option<crate::archive::Origin> {
        self.archive
    }

    pub fn encoder_digest(&self) -> &[u8; 32] {
        &self.encoder_digest
    }

    /// The weights' identity: the SHA-256 of their shapes and bits.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    /// Every training record on the current tape precedes this exclusive cut.
    /// An off-tape initialization carries a separate archive origin.
    pub fn fitted_through(&self) -> Option<&Mag> {
        self.fitted_through.as_ref()
    }

    /// The weights as bytes: their shapes and bits, which their digest is of, then the cut they
    /// were fitted through.
    pub fn to_bytes(&self) -> Result<Vec<u8>, LatentError> {
        let mut out = self.weights.host()?.preimage();
        out.extend_from_slice(LINEAGE);
        out.push(u8::from(self.fitted_through.is_some()) | (u8::from(self.archive.is_some()) << 1));
        if let Some(cut) = &self.fitted_through {
            out.extend_from_slice(&cut_word(cut)?.to_le_bytes());
        }
        if let Some(origin) = self.archive {
            out.extend_from_slice(&origin.training);
            out.extend_from_slice(&origin.available_ns.to_le_bytes());
        }
        Ok(out)
    }

    /// The weights these bytes are, on Flex: every tensor of this model's shapes, every number
    /// finite, the cut they were fitted through, and nothing after.
    pub fn from_bytes(bytes: &[u8]) -> Result<Latent, LatentError> {
        Latent::from_bytes_on(bytes, Device::flex())
    }

    /// The weights these bytes are, on a device of the caller's.
    pub fn from_bytes_on(bytes: &[u8], device: Device) -> Result<Latent, LatentError> {
        let mut read = Bytes { bytes, at: 0 };
        read.expect(HEADER)?;
        let mut values: Vec<Vec<f32>> = Vec::with_capacity(TENSORS);
        for shape in SHAPES.iter() {
            if read.count()? != shape.len() {
                return Err(LatentError::Weights("a tensor of another rank"));
            }
            for d in shape.iter() {
                if read.count()? != *d {
                    return Err(LatentError::Weights("a tensor of another shape"));
                }
            }
            let n: usize = shape.iter().product();
            let mut tensor = Vec::with_capacity(n);
            for _ in 0..n {
                tensor.push(read.float()?);
            }
            values.push(tensor);
        }
        read.expect(LINEAGE)?;
        let flags = read.take(1)?[0];
        if flags > 3 {
            return Err(LatentError::Weights("unknown model origin"));
        }
        let fitted_through = if flags & 1 == 1 {
            Some(Mag::from_u64(read.word()?))
        } else {
            None
        };
        let archive = if flags & 2 == 2 {
            let training = read
                .take(32)?
                .try_into()
                .map_err(|_| LatentError::Weights("training digest"))?;
            Some(
                crate::archive::Origin {
                    training,
                    available_ns: read.word()?,
                }
                .validate()?,
            )
        } else {
            None
        };
        if !read.done() {
            return Err(LatentError::Weights("bytes after the weights"));
        }
        Ok(Latent::of(
            &HostWeights { values },
            device,
            fitted_through,
            archive,
        ))
    }
}

pub(crate) fn read_back<const N: usize>(t: Tensor<N>) -> Result<Vec<f32>, LatentError> {
    t.try_into_vec_as::<f32>()
        .map_err(|e| LatentError::ReadBack(format!("{e:?}")))
}

pub(crate) fn read_back_ints<const N: usize>(t: Tensor<N, Int>) -> Result<Vec<i64>, LatentError> {
    t.try_into_vec_as::<i64>()
        .map_err(|e| LatentError::ReadBack(format!("{e:?}")))
}

#[cfg(test)]
mod tests {
    //! Facts about the weights' arithmetic that the step rests on, and their bytes.

    use burn::prelude::*;
    use burn::tensor::TensorData;

    use super::{read_back, HostWeights, Stream, Weights, D, X};

    fn inputs(seed: u64, n: usize) -> Vec<f32> {
        let mut stream = Stream::of(seed);
        (0..n).map(|_| stream.next() * 0.5).collect()
    }

    fn first_rows(values: &[f32], rows: usize, width: usize, device: &Device) -> Tensor<2> {
        Tensor::from_data(
            TensorData::new(values[..rows * width].to_vec(), [rows, width]),
            device,
        )
    }

    fn differing(a: &[f32], b: &[f32]) -> usize {
        a.iter()
            .zip(b)
            .filter(|(p, q)| p.to_bits() != q.to_bits())
            .count()
    }

    #[test]
    fn sparse_sets_keep_repeated_owners_exact_in_both_directions() {
        use super::{grouped, GRID, S};
        let device = Device::flex().autodiff();
        // A float scatter loses the last grid step when the positive terms arrive first.
        let mut values = vec![1.0; 5000 * S];
        values.extend(std::iter::repeat_n(1.0 / GRID, S));
        values.extend(std::iter::repeat_n(-1.0, 5000 * S));
        values.extend(std::iter::repeat_n(0.5, S));
        let mut owners = vec![0; 10001];
        owners.push(2);
        for _ in 0..2 {
            let x = first_rows(&values, owners.len(), S, &device).require_grad();
            let y = grouped(x.clone(), &owners, 3);
            let mut expected = vec![1.0 / GRID; S];
            expected.extend(vec![0.0; S]);
            expected.extend(vec![0.5; S]);
            assert_eq!(read_back(y.clone()).unwrap(), expected);
            let g = y.narrow(0, 0, 1).sum().backward();
            let dx = read_back(x.grad(&g).expect("scatter gradient")).unwrap();
            for (&owner, row) in owners.iter().zip(dx.as_chunks::<S>().0) {
                assert!(row.iter().all(|&v| v == if owner == 0 { 1.0 } else { 0.0 }));
            }
            values.reverse();
            owners.reverse();
        }
    }

    /// Padded rows agree with batched rows bit for bit. Some devices choose a different
    /// matrix kernel for one row, but a numerical difference is not required by that choice.
    #[test]
    fn padding_and_neighboring_rows_preserve_the_subject_and_its_own_input_matters() {
        let device = Device::flex();
        let weights = Weights::of(&HostWeights::seeded(1), &device);
        let x = inputs(2, 3 * X);
        let h = inputs(3, 3 * D);
        let step = |rows: usize| {
            read_back(weights.cell(
                first_rows(&h, rows, D, &device),
                first_rows(&x, rows, X, &device),
            ))
            .expect("read back")
        };
        let two = step(2);
        let three = step(3);
        assert_eq!(differing(&two[..D], &three[..D]), 0);
        assert_eq!(differing(&two[D..2 * D], &three[D..2 * D]), 0);

        let mut padded_x = x[..2 * X].to_vec();
        let mut padded_h = h[..2 * D].to_vec();
        padded_x[X..].fill(0.0);
        padded_h[D..].fill(0.0);
        let padded = read_back(weights.cell(
            first_rows(&padded_h, 2, D, &device),
            first_rows(&padded_x, 2, X, &device),
        ))
        .expect("read padded row");
        assert_eq!(differing(&padded[..D], &two[..D]), 0);

        padded_x[0] += 1.0;
        let changed = read_back(weights.cell(
            first_rows(&padded_h, 2, D, &device),
            first_rows(&padded_x, 2, X, &device),
        ))
        .expect("read changed subject");
        assert!(
            differing(&padded[..D], &changed[..D]) > 0,
            "the subject's own changed input must affect its state"
        );
        assert_eq!(differing(&padded[D..], &changed[D..]), 0);
    }

    /// The cell's gradient, by Burn's autodiff, against a central difference of its value.
    #[test]
    fn the_cell_s_gradient_matches_a_finite_difference() {
        let plain = Device::flex();
        let ad = Device::flex().autodiff();
        let host = HostWeights::seeded(4);
        let x = inputs(5, 2 * X);
        let h = inputs(6, 2 * D);
        let t = inputs(7, 2 * D);
        let loss = |weights: &Weights, device: &Device| {
            weights
                .cell(first_rows(&h, 2, D, device), first_rows(&x, 2, X, device))
                .mul(first_rows(&t, 2, D, device))
                .sum()
        };
        let weights = Weights::of(&host, &ad);
        let grads = loss(&weights, &ad).backward();
        let gradient =
            read_back(weights.uz.val().grad(&grads).expect("uz has a gradient")).expect("read");
        let eps = 1e-2f32;
        let difference = |index: usize| -> f64 {
            let value_at = |delta: f32| -> f64 {
                let mut moved = host.clone();
                moved.values[6][index] += delta;
                let w = Weights::of(&moved, &plain);
                f64::from(read_back(loss(&w, &plain)).expect("read")[0])
            };
            (value_at(eps) - value_at(-eps)) / (2.0 * f64::from(eps))
        };
        let relative = |numeric: f64, index: usize| {
            (numeric - f64::from(gradient[index])).abs()
                / f64::from(gradient[index].abs()).max(1e-3)
        };
        for index in [3 * D + 5, 17 * D + 90, 100 * D + 1] {
            let error = relative(difference(index), index);
            assert!(error < 5e-2, "uz[{index}]: relative error {error}");
        }
        // The control: one entry's gradient against another entry's difference.
        let error = relative(difference(3 * D + 6), 3 * D + 5);
        assert!(error > 5e-2, "two entries were not told apart: {error}");
    }

    /// The weights read back from their device are the weights they were made from, bit for
    /// bit, so the digest of what runs is the digest of what was made.
    #[test]
    fn the_weights_read_back_are_the_weights_put_in() {
        let host = HostWeights::seeded(9);
        let weights = Weights::of(&host, &Device::flex());
        let back = weights.host().expect("the weights read back");
        assert_eq!(back.values.len(), host.values.len());
        for (put, got) in host.values.iter().zip(&back.values) {
            assert_eq!(put.len(), got.len());
            assert!(put.iter().zip(got).all(|(p, g)| p.to_bits() == g.to_bits()));
        }
        assert_eq!(back.digest(), host.digest());
    }
}
