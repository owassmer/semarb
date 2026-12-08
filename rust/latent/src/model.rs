//! The weights, and what they compute: a record's encoding, the sum of a record's sets, a
//! subject's step, and a subject's contribution to the universe.
//!
//! The weights are one Burn module. The same module steps on Flex and trains on any device with
//! autodiff, so what was trained is what runs. Their identity is the SHA-256 of their shapes and
//! their bits, in the order they are declared, and a reading carries it.
//!
//! Two sums are exact, and the rest follows from that. A set's members and the universe's
//! subjects are put on a grid of 2^-12 before they are summed; a sum of grid values that stays
//! below 2^12 in size is exact in an `f32`, whatever the order of its terms, so a set is the same
//! bits whichever way its members came. The gradient passes through the grid as though it were
//! not there.

use burn::module::{Module, Param};
use burn::prelude::*;
use burn::tensor::{Int, TensorData};
use sha2::{Digest as _, Sha256};

use crate::encode::{KINDS, MEMBER, SETS, WIDTH};
use crate::number::float_of_usize;

/// The width of an encoded record.
pub(crate) const X: usize = 64;
/// The width of a subject's state.
pub(crate) const D: usize = 128;
/// The width of a set's sum.
pub(crate) const S: usize = 16;
/// The width of a subject's contribution to the universe.
pub(crate) const U: usize = 64;
/// Steps of the grid to one: sums are taken of multiples of 1/GRID.
pub(crate) const GRID: f32 = 4096.0;

/// What went wrong in a step, each of which is a defect or a failure of the device, and none a
/// fact about the world.
#[derive(Debug)]
pub enum LatentError {
    /// A tensor could not be read back from its device.
    ReadBack(String),
    /// A record's row would hold more coordinates than it has: a defect of the encoder.
    Encoding { kind: usize },
    /// A value outside the range its type holds: a defect of the model.
    Range(&'static str),
}

impl std::fmt::Display for LatentError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LatentError::ReadBack(why) => write!(f, "a tensor was not read back: {why}"),
            LatentError::Encoding { kind } => {
                write!(
                    f,
                    "a record of kind {kind} has more coordinates than its row"
                )
            }
            LatentError::Range(what) => write!(f, "{what} is outside its range"),
        }
    }
}

impl std::error::Error for LatentError {}

/// The shapes of the weights, in the order they are declared and digested.
const SHAPES: [&[usize]; 16] = [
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
];

/// How many inputs each weight reads, which sets the size it starts at; a bias and the state
/// before a subject's first record start at zero.
const FAN_IN: [usize; 16] = [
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
];

/// The weights as numbers on the host, in the order of `SHAPES`.
#[derive(Clone)]
pub(crate) struct HostWeights {
    pub(crate) values: Vec<Vec<f32>>,
}

/// A fixed stream of numbers in [-1, 1), so that a seed gives one set of weights everywhere.
struct Stream(u64);

impl Stream {
    fn next(&mut self) -> f32 {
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
        let mut stream = Stream(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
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

    /// The SHA-256 of the weights' shapes and bits.
    pub(crate) fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"semarb latent weights\n");
        for (shape, values) in SHAPES.iter().zip(&self.values) {
            h.update(shape.len().to_le_bytes());
            for d in shape.iter() {
                h.update(d.to_le_bytes());
            }
            for v in values {
                h.update(v.to_le_bytes());
            }
        }
        h.finalize().into()
    }
}

/// The weights, as one module.
#[derive(Module, Debug)]
pub(crate) struct Weights {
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
            initial: param2(&v[14], SHAPES[14], device),
            contribution_w: param2(&v[15], SHAPES[15], device),
        }
    }

    /// The sums of a batch's sets: each member read with its set's weights, put on the grid, and
    /// added exactly into its record's place for its set. `assignment` has a one where a member
    /// belongs to a record's set, and zeros elsewhere.
    pub(crate) fn sets(
        &self,
        members: Tensor<2>,
        member_sets: Tensor<1, Int>,
        assignment: Tensor<2>,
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
        assignment.matmul(on_grid(read)).reshape([batch, SETS * S])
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
}

/// The desk's learned state's weights, on the device they run on.
pub struct Latent {
    pub(crate) weights: Weights,
    pub(crate) device: Device,
    pub(crate) initial: Vec<f32>,
    digest: [u8; 32],
}

impl Latent {
    /// The weights a seed gives, on Flex, Burn's pure-Rust CPU device.
    pub fn new(seed: u64) -> Latent {
        Latent::of(&HostWeights::seeded(seed), Device::flex())
    }

    /// The weights a seed gives, on a device of the caller's.
    pub fn on(seed: u64, device: Device) -> Latent {
        Latent::of(&HostWeights::seeded(seed), device)
    }

    pub(crate) fn of(host: &HostWeights, device: Device) -> Latent {
        Latent {
            weights: Weights::of(host, &device),
            device,
            initial: host.values[14].clone(),
            digest: host.digest(),
        }
    }

    /// The weights' identity: the SHA-256 of their shapes and bits.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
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
    //! Two facts about the weights' arithmetic that the step rests on.

    use burn::prelude::*;
    use burn::tensor::TensorData;

    use super::{read_back, HostWeights, Stream, Weights, D, X};

    fn inputs(seed: u64, n: usize) -> Vec<f32> {
        let mut stream = Stream(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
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

    /// From two rows on, a row's bits do not depend on the rows beside it; a row alone takes
    /// another path and gives other bits. So a lone record is stepped beside a padding row.
    #[test]
    fn a_row_alone_takes_another_path_and_rows_beside_it_change_nothing() {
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
        let alone = step(1);
        let two = step(2);
        let three = step(3);
        assert_eq!(differing(&two[..D], &three[..D]), 0);
        assert_eq!(differing(&two[D..2 * D], &three[D..2 * D]), 0);
        assert!(
            differing(&alone[..D], &two[..D]) > 0,
            "a row alone gave the bits it gives beside another"
        );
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
}
