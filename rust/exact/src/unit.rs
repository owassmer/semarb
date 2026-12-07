//! Units, and the dimension of a formula.
//!
//! A number on the wire is a quantity only with its unit. A unit is what `Schema.lean` calls a
//! `UnitSpec`: a numerator dimension, an optional denominator dimension, and a scale.
//!
//! - **The scale is a multiplier.** A wire value `v` in a unit of scale `s` is the quantity
//!   `v · s` in the unit's dimensions. A field in whole cents has scale 1/100 in dollars; a field
//!   in dollars has scale 1. A field's grid is not its unit: a tick is a term of the instrument.
//!
//! A formula over quantities has a dimension of its own, which this module calls its **shape**: a
//! product of base dimensions to whole powers, some over and some under. Dollars per contract
//! times contracts is dollars; dollars over dollars is a pure number. Shapes form the free
//! commutative group on the base dimensions, so every product and quotient has one and none is
//! refused for being unusual.
//!
//! - The **base dimensions** are each asset, contracts, nanoseconds and probability.
//! - A **ratio** and a **count** have no base dimension: they are pure numbers. They differ in
//!   which values they take (a count is a whole number), and that is checked where a field is
//!   read, not here.
//! - **Probability is a base dimension**, so a price is never a probability and a pure fraction is
//!   never one either. A price becomes a probability only through a law.
//!
//! What uses a shape: when a row is compiled, each number slot's formula is given its shape from
//! the units of the fields it reads, and the slot says which shapes it takes (`Kind`). A row that
//! adds a price to a quantity, or fills an amount with a price, is refused then.

use alloc::vec::Vec;

use crate::amount::Quantum;
use crate::name::Asset;
use crate::num::Q;

/// A dimension a unit is stated in. One constructor for each of `Schema.lean`'s `BaseDimension`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Dimension {
    Asset { asset: Asset },
    Contracts,
    Nanoseconds,
    Ratio,
    Probability,
    Count,
}

/// What a unit is per: nothing, or one of a dimension. It is its own type and not an `Option`
/// because a type that derives `Clone` and `PartialEq` over an `Option` calls `Option`'s own,
/// which Aeneas does not model (nightly-2026.12.06).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Denominator {
    One,
    Of { dimension: Dimension },
}

/// The unit a field or a constant is stated in.
#[derive(Clone, PartialEq, Eq)]
pub struct Unit {
    numerator: Dimension,
    denominator: Denominator,
    scale: Quantum,
}

impl Unit {
    pub(crate) fn of(numerator: Dimension, denominator: Denominator, scale: Quantum) -> Unit {
        Unit {
            numerator,
            denominator,
            scale,
        }
    }

    pub fn numerator(&self) -> Dimension {
        self.numerator
    }

    pub fn denominator(&self) -> Denominator {
        self.denominator
    }

    pub fn scale(&self) -> &Quantum {
        &self.scale
    }

    /// The quantity a wire value is, in the unit's dimensions: the value times the scale.
    pub fn quantity(&self, wire: &Q) -> Q {
        wire.mul(self.scale.value())
    }

    /// The unit's dimensions as a shape. A unit over its own numerator is a pure number.
    pub fn shape(&self) -> Shape {
        let top = match base_of(self.numerator) {
            Some(base) => multiplied(&[], &[], base),
            None => Shape::pure(),
        };
        match self.denominator {
            Denominator::One => top,
            Denominator::Of { dimension } => match base_of(dimension) {
                Some(base) => divided(&top.over, &top.under, base),
                None => top,
            },
        }
    }
}

/// A dimension that has a size. A ratio and a count have none.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Base {
    Asset { asset: Asset },
    Contracts,
    Nanoseconds,
    Probability,
}

fn base_of(dimension: Dimension) -> Option<Base> {
    match dimension {
        Dimension::Asset { asset } => Some(Base::Asset { asset }),
        Dimension::Contracts => Some(Base::Contracts),
        Dimension::Nanoseconds => Some(Base::Nanoseconds),
        Dimension::Probability => Some(Base::Probability),
        Dimension::Ratio => None,
        Dimension::Count => None,
    }
}

/// A base dimension to a power of one or more.
#[derive(Clone, Copy, PartialEq, Eq)]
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

/// Two bases are one. Taken by value, so that no borrow of a factor is held across a branch:
/// Aeneas cannot join two branches when one is (nightly-2026.12.06).
fn same_base(left: Base, right: Base) -> bool {
    left == right
}

/// The power of `base` among `factors`: zero where it is not there.
fn power_in(factors: &[Factor], base: Base) -> usize {
    let mut i: usize = 0;
    while i < factors.len() {
        let factor = factors[i];
        if same_base(factor.base, base) {
            return factor.power;
        }
        i += 1;
    }
    0
}

/// `factors` with `base` at `power`, where a power of zero is its absence.
fn with_power(factors: &[Factor], base: Base, power: usize) -> Vec<Factor> {
    let mut out: Vec<Factor> = Vec::new();
    let mut i: usize = 0;
    while i < factors.len() {
        let factor = factors[i];
        if !same_base(factor.base, base) {
            out.push(factor);
        }
        i += 1;
    }
    if power > 0 {
        out.push(Factor { base, power });
    }
    out
}

fn copied(factors: &[Factor]) -> Vec<Factor> {
    let mut out: Vec<Factor> = Vec::new();
    let mut i: usize = 0;
    while i < factors.len() {
        out.push(factors[i]);
        i += 1;
    }
    out
}

/// The shape `over / under` times `base`: one power of it comes off the bottom where it is there,
/// and goes on top otherwise.
fn multiplied(over: &[Factor], under: &[Factor], base: Base) -> Shape {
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

/// The shape `over / under` divided by `base`.
fn divided(over: &[Factor], under: &[Factor], base: Base) -> Shape {
    let flipped = multiplied(under, over, base);
    Shape {
        over: flipped.under,
        under: flipped.over,
    }
}

/// `shape` times `factor` where `on_top`, and divided by it otherwise: one power at a time.
fn raised(shape: Shape, factor: Factor, on_top: bool) -> Shape {
    let mut out = shape;
    let mut k: usize = 0;
    while k < factor.power {
        out = if on_top {
            multiplied(&out.over, &out.under, factor.base)
        } else {
            divided(&out.over, &out.under, factor.base)
        };
        k += 1;
    }
    out
}

/// Every factor of `left` is in `right` at the same power.
fn within(left: &[Factor], right: &[Factor]) -> bool {
    let mut i: usize = 0;
    while i < left.len() {
        let factor = left[i];
        if power_in(right, factor.base) != factor.power {
            return false;
        }
        i += 1;
    }
    true
}

/// What a shape is, among the kinds a slot can ask for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A pure number: a ratio, a count.
    Pure,
    /// An amount of one asset.
    Asset { asset: Asset },
    /// A number of contracts.
    Contracts,
    /// A duration.
    Nanoseconds,
    /// A probability.
    Probability,
    /// An amount of an asset for each contract.
    AssetPerContract { asset: Asset },
    /// An amount of one asset for each unit of another.
    AssetPerAsset { asset: Asset, per: Asset },
    /// Any other product of base dimensions. No slot takes one; a formula may pass through one.
    Compound,
}

impl Shape {
    /// The shape of a pure number.
    pub fn pure() -> Shape {
        Shape {
            over: Vec::new(),
            under: Vec::new(),
        }
    }

    /// The shape of a product.
    pub fn times(&self, other: &Shape) -> Shape {
        let mut shape = self.clone();
        let mut i: usize = 0;
        while i < other.over.len() {
            let factor = other.over[i];
            shape = raised(shape, factor, true);
            i += 1;
        }
        let mut j: usize = 0;
        while j < other.under.len() {
            let factor = other.under[j];
            shape = raised(shape, factor, false);
            j += 1;
        }
        shape
    }

    /// The shape of a quotient.
    pub fn per(&self, other: &Shape) -> Shape {
        let inverse = Shape {
            over: copied(&other.under),
            under: copied(&other.over),
        };
        self.times(&inverse)
    }

    /// Two shapes are the same dimension. The order their factors are held in is not part of it.
    pub fn same(&self, other: &Shape) -> bool {
        within(&self.over, &other.over)
            && within(&other.over, &self.over)
            && within(&self.under, &other.under)
            && within(&other.under, &self.under)
    }

    /// What the shape is, among the kinds a slot can ask for.
    pub fn kind(&self) -> Kind {
        if self.over.is_empty() && self.under.is_empty() {
            return Kind::Pure;
        }
        if self.over.len() != 1 || self.over[0].power != 1 {
            return Kind::Compound;
        }
        let top = self.over[0].base;
        if self.under.is_empty() {
            return match top {
                Base::Asset { asset } => Kind::Asset { asset },
                Base::Contracts => Kind::Contracts,
                Base::Nanoseconds => Kind::Nanoseconds,
                Base::Probability => Kind::Probability,
            };
        }
        if self.under.len() != 1 || self.under[0].power != 1 {
            return Kind::Compound;
        }
        match (top, self.under[0].base) {
            (Base::Asset { asset }, Base::Contracts) => Kind::AssetPerContract { asset },
            (Base::Asset { asset }, Base::Asset { asset: per }) => {
                Kind::AssetPerAsset { asset, per }
            }
            (Base::Asset { asset: _ }, Base::Nanoseconds)
            | (Base::Asset { asset: _ }, Base::Probability)
            | (Base::Contracts, Base::Asset { asset: _ })
            | (Base::Contracts, Base::Contracts)
            | (Base::Contracts, Base::Nanoseconds)
            | (Base::Contracts, Base::Probability)
            | (Base::Nanoseconds, Base::Asset { asset: _ })
            | (Base::Nanoseconds, Base::Contracts)
            | (Base::Nanoseconds, Base::Nanoseconds)
            | (Base::Nanoseconds, Base::Probability)
            | (Base::Probability, Base::Asset { asset: _ })
            | (Base::Probability, Base::Contracts)
            | (Base::Probability, Base::Nanoseconds)
            | (Base::Probability, Base::Probability) => Kind::Compound,
        }
    }
}

#[cfg(test)]
mod tests {
    //! Claims about shapes, on assets only this crate can name.

    use super::{Denominator, Dimension, Kind, Shape, Unit};
    use crate::amount::Quantum;
    use crate::name::{Asset, Names};
    use crate::num::{PosMag, Sign, Q};

    struct Assets {
        dollars: Asset,
        stablecoin: Asset,
        bitcoin: Asset,
    }

    fn assets() -> Assets {
        let mut names = Names::empty();
        let registry = names.registry(b"asset");
        Assets {
            dollars: names.asset(registry, b"USD"),
            stablecoin: names.asset(registry, b"USDC"),
            bitcoin: names.asset(registry, b"BTC"),
        }
    }

    fn unit(numerator: Dimension, denominator: Option<Dimension>) -> Unit {
        let denominator = match denominator {
            Some(dimension) => Denominator::Of { dimension },
            None => Denominator::One,
        };
        Unit::of(numerator, denominator, Quantum::one())
    }

    fn shape(numerator: Dimension, denominator: Option<Dimension>) -> Shape {
        unit(numerator, denominator).shape()
    }

    #[test]
    fn a_price_times_a_quantity_is_an_amount() {
        let a = assets();
        let price = shape(Dimension::Asset { asset: a.dollars }, Some(Dimension::Contracts));
        let quantity = shape(Dimension::Contracts, None);
        assert!(price.kind() == Kind::AssetPerContract { asset: a.dollars });
        assert!(quantity.kind() == Kind::Contracts);
        assert!(price.times(&quantity).kind() == Kind::Asset { asset: a.dollars });
        assert!(quantity.times(&price).kind() == Kind::Asset { asset: a.dollars });
    }

    #[test]
    fn a_spot_price_is_one_asset_for_another() {
        let a = assets();
        let spot = shape(
            Dimension::Asset { asset: a.dollars },
            Some(Dimension::Asset { asset: a.bitcoin }),
        );
        let coins = shape(Dimension::Asset { asset: a.bitcoin }, None);
        assert!(
            spot.kind()
                == Kind::AssetPerAsset {
                    asset: a.dollars,
                    per: a.bitcoin
                }
        );
        assert!(spot.times(&coins).kind() == Kind::Asset { asset: a.dollars });
    }

    #[test]
    fn a_ratio_and_a_count_are_pure_and_leave_a_shape_as_it_was() {
        let a = assets();
        let amount = shape(Dimension::Asset { asset: a.dollars }, None);
        let ratio = shape(Dimension::Ratio, None);
        let count = shape(Dimension::Count, None);
        assert!(ratio.kind() == Kind::Pure);
        assert!(count.kind() == Kind::Pure);
        assert!(ratio.same(&count));
        assert!(amount.times(&ratio).same(&amount));
        assert!(count.times(&amount).same(&amount));
        assert!(shape(Dimension::Asset { asset: a.dollars }, Some(Dimension::Ratio)).same(&amount));
        assert!(amount.per(&amount).kind() == Kind::Pure);
        assert!(
            shape(
                Dimension::Asset { asset: a.dollars },
                Some(Dimension::Asset { asset: a.dollars })
            )
            .kind()
                == Kind::Pure
        );
    }

    /// The fee formula a venue states, `coefficient · quantity · price · (1 − price / payout)`,
    /// is an amount only when the price is first made a fraction of the payout.
    #[test]
    fn a_price_is_a_fraction_only_over_a_payout() {
        let a = assets();
        let price = shape(Dimension::Asset { asset: a.dollars }, Some(Dimension::Contracts));
        let payout = price.clone();
        let quantity = shape(Dimension::Contracts, None);
        let fraction = price.per(&payout);
        assert!(fraction.kind() == Kind::Pure);
        let fee = quantity.times(&price).times(&fraction);
        assert!(fee.kind() == Kind::Asset { asset: a.dollars });
        let naive = quantity.times(&price).times(&price);
        assert!(naive.kind() == Kind::Compound);
        assert!(!naive.same(&fee));
        assert!(naive.per(&price).same(&fee));
    }

    #[test]
    fn a_price_is_not_a_probability_and_neither_is_a_fraction() {
        let a = assets();
        let price = shape(Dimension::Asset { asset: a.dollars }, Some(Dimension::Contracts));
        let probability = shape(Dimension::Probability, None);
        let amount = shape(Dimension::Asset { asset: a.dollars }, None);
        assert!(probability.kind() == Kind::Probability);
        assert!(!price.same(&probability));
        assert!(!price.per(&price).same(&probability));
        assert!(probability.times(&amount).kind() == Kind::Compound);
    }

    #[test]
    fn two_assets_are_two_dimensions() {
        let a = assets();
        let dollars = shape(Dimension::Asset { asset: a.dollars }, None);
        let stablecoin = shape(Dimension::Asset { asset: a.stablecoin }, None);
        assert!(!dollars.same(&stablecoin));
        assert!(dollars.times(&stablecoin).kind() == Kind::Compound);
        assert!(dollars.times(&stablecoin).same(&stablecoin.times(&dollars)));
        assert!(dollars.times(&stablecoin).per(&stablecoin).same(&dollars));
    }

    #[test]
    fn dividing_by_a_price_gives_contracts() {
        let a = assets();
        let price = shape(Dimension::Asset { asset: a.dollars }, Some(Dimension::Contracts));
        let amount = shape(Dimension::Asset { asset: a.dollars }, None);
        assert!(amount.per(&price).kind() == Kind::Contracts);
    }

    #[test]
    fn the_scale_is_a_multiplier() {
        let a = assets();
        let hundred = PosMag::from_u64(100).expect("a hundred is positive");
        let cents = Unit::of(
            Dimension::Asset { asset: a.dollars },
            Denominator::Of {
                dimension: Dimension::Contracts,
            },
            Quantum::unit_fraction(hundred.clone()),
        );
        let dollars = unit(Dimension::Asset { asset: a.dollars }, Some(Dimension::Contracts));
        let fifty_three_hundredths =
            Q::from_u64_ratio(Sign::NonNeg, 53, hundred);
        assert!(cents.quantity(&Q::from_u64(53)) == fifty_three_hundredths);
        assert!(dollars.quantity(&fifty_three_hundredths) == fifty_three_hundredths);
        assert!(cents.shape().same(&dollars.shape()));
    }
}
