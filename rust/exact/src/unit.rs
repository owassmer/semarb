//! Units, and the dimension of a formula.
//!
//! A number on the wire is a quantity only with its unit. A unit is `Schema.lean`'s `UnitSpec`: a
//! numerator dimension, an optional denominator dimension, and a scale. (It has the Lean's name
//! here too. A type named `Unit` would be read, in the model Aeneas writes, as Lean's own `Unit`.)
//!
//! - **The scale is a multiplier.** A wire value `v` in a unit of scale `s` is the quantity
//!   `v · s` in the unit's dimensions. A field in whole cents has scale 1/100 in dollars; a field
//!   in dollars has scale 1. A field's grid is not its unit: a tick is a term of the instrument.
//!
//! A formula over quantities has a dimension of its own, which this module calls its **shape**: a
//! product of base dimensions to whole powers, some over and some under. Dollars per contract
//! times contracts is dollars; dollars over dollars is a pure number. Shapes are the free
//! commutative group on the base dimensions, so every product and quotient has one, and a shape
//! is that product and nothing coarser: there is no list of the shapes that have names.
//!
//! - The **base dimensions** are each asset, nanoseconds and probability.
//! - **A contract is an asset.** A listing's instrument is one (`AssetKind.instrument`), so a
//!   number of contracts is an amount of that asset, and contracts of two listings are two
//!   dimensions, as dollars and euros are.
//! - A **ratio** and a **count** have no base dimension: they are pure numbers. They differ in
//!   which values they take (a count is a whole number), and that is checked where a field is
//!   read, not here.
//! - **Probability is a base dimension**, so a price is never a probability and a pure fraction is
//!   never one either. A price becomes a probability only through a law.
//!
//! What uses a shape: when a row is compiled, each number slot's formula is given its shape from
//! what the bindings it reads are in, and is compared with the shape the slot takes. A row that
//! adds a price to a quantity, or fills an amount with a price, is not a row.
//!
//! A row is compiled before any frame is read and without the terms of what it describes. So
//! what a row's number is in is often not an asset anyone can yet name: a price of the entry's
//! subject, a quantity of it, an amount of the asset a key of the frame will name. Each of those
//! is a base dimension as itself (`Base`). That a listing's price is one asset for another is
//! what its terms say, and a law that reads the terms is where that is used.

use alloc::vec::Vec;

use crate::name::{Asset, Scoped};
use crate::num::{PosQ, Sign, Q};

/// A dimension a unit is stated in. One constructor for each of `Schema.lean`'s `BaseDimension`.
#[derive(Clone, PartialEq, Eq)]
pub enum Dimension {
    Asset { asset: Asset },
    Nanoseconds,
    Ratio,
    Probability,
    Count,
}

/// What a unit is per: nothing, or one of a dimension.
#[derive(Clone, PartialEq, Eq)]
pub enum Denominator {
    One,
    Of { dimension: Dimension },
}

/// The unit a field or a constant is stated in.
#[derive(Clone, PartialEq, Eq)]
pub struct UnitSpec {
    numerator: Dimension,
    denominator: Denominator,
    scale: PosQ,
}

impl UnitSpec {
    pub(crate) fn of(numerator: Dimension, denominator: Denominator, scale: PosQ) -> UnitSpec {
        UnitSpec {
            numerator,
            denominator,
            scale,
        }
    }

    pub fn numerator(&self) -> &Dimension {
        &self.numerator
    }

    pub fn denominator(&self) -> &Denominator {
        &self.denominator
    }

    pub fn scale(&self) -> &PosQ {
        &self.scale
    }

    /// The quantity a wire value is, in the unit's dimensions: the value times the scale.
    pub fn quantity(&self, wire: &Q) -> Q {
        wire.scaled(Sign::Pos, &self.scale)
    }

    /// The unit's dimensions as a shape. A unit over its own numerator is a pure number.
    pub fn shape(&self) -> Shape {
        let top = Shape::pure().by_dimension(&self.numerator, true);
        match &self.denominator {
            Denominator::One => top,
            Denominator::Of { dimension } => top.by_dimension(dimension, false),
        }
    }
}

/// What a description calls a thing by, before any frame is read: a code it states, or the key
/// binding at a place. A place is how many lists its group is from the root, along the chain of
/// lists being read, and which of that group's keys it is. On one chain that is one binding.
#[derive(Clone, PartialEq, Eq)]
pub(crate) enum Called {
    Code { id: Scoped },
    At { depth: usize, at: usize },
}

/// A dimension that has a size. A ratio and a count have none.
///
/// The first three are what an entry's unit is stated in. The rest are what a number of a
/// description is in, where no frame has yet said which asset that is.
#[derive(Clone, PartialEq, Eq)]
pub(crate) enum Base {
    Asset {
        asset: Asset,
    },
    Nanoseconds,
    Probability,
    /// The asset the key binding at a place names.
    AssetAt {
        depth: usize,
        at: usize,
    },
    /// A price of the subject of an entry, in what the subject's terms make a price.
    SubjectPrice,
    /// A quantity of that subject.
    SubjectQuantity,
    /// The quantity of a name, of that subject: a step's field, a parameter, a projection.
    Named {
        quantity: Called,
    },
    /// The price of an instrument.
    PriceOf {
        instrument: Called,
    },
}

/// A dimension as a base, or that it is a pure number.
enum Sized {
    Base { base: Base },
    Pure,
}

fn sized(dimension: &Dimension) -> Sized {
    match dimension {
        Dimension::Asset { asset } => Sized::Base {
            base: Base::Asset {
                asset: asset.clone(),
            },
        },
        Dimension::Nanoseconds => Sized::Base {
            base: Base::Nanoseconds,
        },
        Dimension::Probability => Sized::Base {
            base: Base::Probability,
        },
        Dimension::Ratio => Sized::Pure,
        Dimension::Count => Sized::Pure,
    }
}

/// A base dimension to a power of one or more.
#[derive(Clone, PartialEq, Eq)]
struct Factor {
    base: Base,
    power: usize,
}

/// The dimension of a formula: the base dimensions over, and those under. No base is in both,
/// and none is in either twice.
#[derive(Clone)]
pub struct Shape {
    over: Vec<Factor>,
    under: Vec<Factor>,
}

// A loop over factors below has no branch in its body: each step is one call, and the branch is
// in the function called. Aeneas cannot join the two sides of a branch that follows a borrow of
// a slice's element inside a loop (nightly-2026.12.06).

/// The factor's power where it is of `base`, and `otherwise` where it is not.
fn power_where(factor: &Factor, base: &Base, otherwise: usize) -> usize {
    if factor.base == *base {
        factor.power
    } else {
        otherwise
    }
}

/// The power of `base` among `factors`, which is zero where it is not among them.
fn power_in(factors: &[Factor], base: &Base) -> usize {
    let mut power: usize = 0;
    let mut i: usize = 0;
    while i < factors.len() {
        power = power_where(&factors[i], base, power);
        i += 1;
    }
    power
}

/// `kept` with `factor` after it, unless the factor is of `base`.
///
/// The test is written with `==`. One `!=` on a type whose equality is derived makes the trait's
/// `ne` a method every implementation must supply to the model, and `Box`'s is one Aeneas does
/// not have (nightly-2026.12.06).
fn kept_unless(mut kept: Vec<Factor>, factor: &Factor, base: &Base) -> Vec<Factor> {
    if factor.base == *base {
        kept
    } else {
        kept.push(factor.clone());
        kept
    }
}

/// `factors` with `base` at `power`, where a power of zero is its absence.
fn with_power(factors: &[Factor], base: &Base, power: usize) -> Vec<Factor> {
    let mut out: Vec<Factor> = Vec::new();
    let mut i: usize = 0;
    while i < factors.len() {
        out = kept_unless(out, &factors[i], base);
        i += 1;
    }
    if power > 0 {
        out.push(Factor {
            base: base.clone(),
            power,
        });
    }
    out
}

fn copied(factors: &[Factor]) -> Vec<Factor> {
    let mut out: Vec<Factor> = Vec::new();
    let mut i: usize = 0;
    while i < factors.len() {
        out.push(factors[i].clone());
        i += 1;
    }
    out
}

/// The shape `over / under` times `base`: one power of it comes off the bottom where it is there,
/// and goes on top otherwise.
fn multiplied(over: &[Factor], under: &[Factor], base: &Base) -> Shape {
    let below = power_in(under, base);
    if below > 0 {
        Shape {
            over: copied(over),
            under: with_power(under, base, below - 1),
        }
    } else {
        Shape {
            over: with_power(over, base, power_in(over, base) + 1),
            under: copied(under),
        }
    }
}

/// `so_far`, and `factor` is among `others` at its own power.
fn and_within(so_far: bool, factor: &Factor, others: &[Factor]) -> bool {
    if so_far {
        power_in(others, &factor.base) == factor.power
    } else {
        false
    }
}

/// Every factor of `left` is in `right` at the same power.
fn within(left: &[Factor], right: &[Factor]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < left.len() {
        all = and_within(all, &left[i], right);
        i += 1;
    }
    all
}

impl Shape {
    /// The shape of a pure number.
    pub fn pure() -> Shape {
        Shape {
            over: Vec::new(),
            under: Vec::new(),
        }
    }

    /// One over this shape.
    fn inverse(&self) -> Shape {
        Shape {
            over: copied(&self.under),
            under: copied(&self.over),
        }
    }

    /// The shape that is one base dimension.
    pub(crate) fn atom(base: &Base) -> Shape {
        Shape::pure().by_base(base, true)
    }

    /// This shape times `base` where `on_top`, and over it otherwise.
    pub(crate) fn by_base(&self, base: &Base, on_top: bool) -> Shape {
        if on_top {
            multiplied(&self.over, &self.under, base)
        } else {
            multiplied(&self.under, &self.over, base).inverse()
        }
    }

    /// This shape times a dimension where `on_top`, and over it otherwise. A pure dimension
    /// leaves it as it was.
    fn by_dimension(&self, dimension: &Dimension, on_top: bool) -> Shape {
        match sized(dimension) {
            Sized::Base { base } => self.by_base(&base, on_top),
            Sized::Pure => self.clone(),
        }
    }

    /// This shape times `factor` where `on_top`, and over it otherwise: one power at a time.
    fn by_factor(&self, factor: &Factor, on_top: bool) -> Shape {
        let mut shape = self.clone();
        let mut k: usize = 0;
        while k < factor.power {
            shape = shape.by_base(&factor.base, on_top);
            k += 1;
        }
        shape
    }

    /// This shape times each of `factors` to its power where `on_top`, and over them otherwise.
    fn by_factors(&self, factors: &[Factor], on_top: bool) -> Shape {
        let mut shape = self.clone();
        let mut i: usize = 0;
        while i < factors.len() {
            shape = shape.by_factor(&factors[i], on_top);
            i += 1;
        }
        shape
    }

    /// The shape of a product.
    pub fn times(&self, other: &Shape) -> Shape {
        self.by_factors(&other.over, true)
            .by_factors(&other.under, false)
    }

    /// The shape of a quotient.
    pub fn per(&self, other: &Shape) -> Shape {
        self.by_factors(&other.over, false)
            .by_factors(&other.under, true)
    }

    /// Two shapes are the same dimension. The order their factors are held in is not part of it.
    pub fn same(&self, other: &Shape) -> bool {
        within(&self.over, &other.over)
            && within(&other.over, &self.over)
            && within(&self.under, &other.under)
            && within(&other.under, &self.under)
    }
}

#[cfg(test)]
mod tests {
    //! Claims about shapes, on assets only this crate can name.

    use super::{Denominator, Dimension, Shape, UnitSpec};
    use crate::name::{Asset, Scoped};
    use crate::num::{PosMag, PosQ, Sign, Q};

    fn asset(code: &str) -> Dimension {
        Dimension::Asset {
            asset: Asset::of(Scoped::of(b"asset", code.as_bytes())),
        }
    }

    fn unit(numerator: Dimension, denominator: Option<Dimension>) -> UnitSpec {
        let denominator = match denominator {
            Some(dimension) => Denominator::Of { dimension },
            None => Denominator::One,
        };
        UnitSpec::of(numerator, denominator, PosQ::one())
    }

    fn shape(numerator: Dimension, denominator: Option<Dimension>) -> Shape {
        unit(numerator, denominator).shape()
    }

    fn dollars() -> Shape {
        shape(asset("USD"), None)
    }

    /// A number of contracts of one listing: an amount of its instrument.
    fn contracts() -> Shape {
        shape(asset("a listing's instrument"), None)
    }

    fn price() -> Shape {
        shape(asset("USD"), Some(asset("a listing's instrument")))
    }

    #[test]
    fn a_price_times_a_quantity_is_an_amount() {
        assert!(price().times(&contracts()).same(&dollars()));
        assert!(contracts().times(&price()).same(&dollars()));
        assert!(!price().same(&dollars()));
        assert!(!price().same(&contracts()));
    }

    /// Contracts of two listings are two dimensions: a price of one times a quantity of the
    /// other is not an amount of dollars.
    #[test]
    fn contracts_of_two_listings_are_two_dimensions() {
        let others = shape(asset("another listing's instrument"), None);
        assert!(!contracts().same(&others));
        assert!(!price().times(&others).same(&dollars()));
        assert!(price()
            .times(&others)
            .per(&others)
            .times(&contracts())
            .same(&dollars()));
    }

    #[test]
    fn a_spot_price_is_one_asset_for_another() {
        let spot = shape(asset("USD"), Some(asset("BTC")));
        let coins = shape(asset("BTC"), None);
        assert!(spot.times(&coins).same(&dollars()));
        assert!(dollars().per(&coins).same(&spot));
        assert!(!spot.same(&price()));
        // The other way up is another shape.
        assert!(!spot.same(&shape(asset("BTC"), Some(asset("USD")))));
    }

    #[test]
    fn a_ratio_and_a_count_are_pure_and_leave_a_shape_as_it_was() {
        let ratio = shape(Dimension::Ratio, None);
        let count = shape(Dimension::Count, None);
        assert!(ratio.same(&Shape::pure()));
        assert!(count.same(&Shape::pure()));
        assert!(dollars().times(&ratio).same(&dollars()));
        assert!(count.times(&dollars()).same(&dollars()));
        assert!(shape(asset("USD"), Some(Dimension::Ratio)).same(&dollars()));
        assert!(dollars().per(&dollars()).same(&Shape::pure()));
        assert!(shape(asset("USD"), Some(asset("USD"))).same(&Shape::pure()));
    }

    /// The fee formula a venue states, `coefficient · quantity · price · (1 − price / payout)`,
    /// is an amount only when the price is first made a fraction of the payout.
    #[test]
    fn a_price_is_a_fraction_only_over_a_payout() {
        let payout = price();
        let fraction = price().per(&payout);
        assert!(fraction.same(&Shape::pure()));
        let fee = contracts().times(&price()).times(&fraction);
        assert!(fee.same(&dollars()));
        let naive = contracts().times(&price()).times(&price());
        assert!(!naive.same(&dollars()));
        assert!(naive.per(&price()).same(&dollars()));
    }

    #[test]
    fn a_price_is_not_a_probability_and_neither_is_a_fraction() {
        let probability = shape(Dimension::Probability, None);
        assert!(!price().same(&probability));
        assert!(!price().per(&price()).same(&probability));
        assert!(!probability.same(&Shape::pure()));
        assert!(!probability.times(&dollars()).same(&dollars()));
        assert!(probability
            .times(&dollars())
            .per(&probability)
            .same(&dollars()));
    }

    #[test]
    fn two_assets_are_two_dimensions() {
        let stablecoin = shape(asset("USDC"), None);
        assert!(!dollars().same(&stablecoin));
        assert!(dollars()
            .times(&stablecoin)
            .same(&stablecoin.times(&dollars())));
        assert!(dollars()
            .times(&stablecoin)
            .per(&stablecoin)
            .same(&dollars()));
    }

    /// Any product has a shape, and a power is counted: there is no shape that is only "other".
    #[test]
    fn a_shape_is_its_powers() {
        let squared = dollars().times(&dollars());
        let cubed = squared.times(&dollars());
        assert!(!squared.same(&dollars()));
        assert!(!cubed.same(&squared));
        assert!(cubed.per(&dollars()).same(&squared));
        assert!(cubed.per(&squared).same(&dollars()));
        let inverse_squared = Shape::pure().per(&squared);
        assert!(!inverse_squared.same(&squared));
        assert!(inverse_squared.times(&cubed).same(&dollars()));
        assert!(squared.times(&inverse_squared).same(&Shape::pure()));
    }

    #[test]
    fn dividing_by_a_price_gives_contracts() {
        assert!(dollars().per(&price()).same(&contracts()));
    }

    #[test]
    fn the_scale_is_a_multiplier() {
        let hundred = PosMag::from_u64(100).expect("a hundred is not zero");
        let cents = UnitSpec::of(
            asset("USD"),
            Denominator::Of {
                dimension: asset("a listing's instrument"),
            },
            PosQ::unit_fraction(hundred.clone()),
        );
        let in_dollars = unit(asset("USD"), Some(asset("a listing's instrument")));
        let fifty_three_hundredths = Q::from_u64_ratio(Sign::Pos, 53, hundred);
        assert!(cents.quantity(&Q::from_u64(53)) == fifty_three_hundredths);
        assert!(in_dollars.quantity(&fifty_three_hundredths) == fifty_three_hundredths);
        assert!(cents.shape().same(&in_dollars.shape()));
    }
}
