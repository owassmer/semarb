//! Declarative venue term records loaded from primary governing documents into [`crate::View`].
//!
//! Every published venue fee, rebate, rounding fold, balance precision, minimum fill increment,
//! contract spec, and order endpoint enters [`crate::View`] as data carrying its archived document
//! SHA-256 digest, verbatim passage, and `[effective_from, effective_until)` UTC validity window.
//! Neither the order gate, nor the scanner, nor replay hardcodes venue rates, dates, or precisions.

use std::borrow::Cow;
use std::collections::BTreeMap;

use exact::amount::Rounding;
use exact::amount::ScalarExpr;
use exact::fees::{FeeComponent, FeeRounding, FeeSchedule};
use exact::opt::Opt;
use exact::instant::{Precision, UtcInstant};
use exact::name::{Asset, Clock, Scoped};
use exact::num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q};
use exact::schema::{ParamValue, SourceVersion};

use crate::state::Listing;

mod order;
pub use order::OrderConditions;

/// Trading liquidity role governed by a fee or rebate term.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TermRole {
    Taker,
    Maker,
}

/// Verbatim provenance anchor binding a venue term to an archived primary source document.
#[derive(Clone, PartialEq, Eq)]
pub struct TermCitation {
    pub version: SourceVersion,
    pub file: String,
    pub from: String,
    pub through: String,
    /// Required for a workbook: prose recurs across several product
    /// columns on a single sheet, sometimes against different numbers.
    pub cells: Option<CellRange>,
}

impl TermCitation {
    /// Lossless identity of the document version, independent of the passage.
    pub fn version_key(&self) -> (crate::Key, Vec<u8>) {
        (crate::scoped_key(self.version.source.id()), self.version.digest.bytes().to_vec())
    }

    /// Bundle document codes originate in JSON strings. Only for display;
    /// lookup and equality always use the full scoped version.
    pub fn document_label(&self) -> std::borrow::Cow<'_, str> {
        String::from_utf8_lossy(self.version.source.id().code())
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CellRange {
    pub sheet: String,
    pub from: String,
    pub through: String,
}

/// One positive matching condition on listing/order context tags (`term in values`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TermCondition {
    pub term: String,
    pub values: Vec<String>,
}

/// Declarative applicability scope for a [`VenueTermRecord`].
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TermScope {
    pub role: Option<TermRole>,
    pub when: Vec<TermCondition>,
}

/// Exact rational rate source for a fee formula — either a document-stated constant or a live
/// parameter inherited from the listing (`market -> event -> series`) or account agreement in `View`.
#[derive(Clone, PartialEq, Eq)]
pub enum RateSource {
    Const(Q),
    ListingParam(String),
    ListingParamScaled { param: String, factor: Q },
    AccountParam(String),
    /// A private rate for exactly the account and agreement being priced.
    AccountListingParam { scope: String, param: String },
}

/// Declarative per-fill fee formula stated in a venue's fee schedule document.
#[derive(Clone, PartialEq, Eq)]
pub enum FeeFormulaSpec {
    Zero,
    Quadratic {
        rate: RateSource,
        trade_rounding: Option<(Rounding, PosQ)>,
    },
    Notional {
        rate: RateSource,
        rounding: Rounding,
        quantum: PosQ,
    },
    PerContract {
        rate: RateSource,
        rounding: Rounding,
        quantum: PosQ,
    },
    MinTicketPerContract {
        rate: RateSource,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    MinTicketNotional {
        rate: RateSource,
        min_fee: Q,
        rounding: Rounding,
        quantum: PosQ,
    },
    FlatTicket {
        fee: Q,
    },
    /// Additive sum of elementary fee formulas (e.g. cost-plus broker notional commission +
    /// per-contract exchange fee + per-contract clearing fee), with optional outer rounding.
    Sum {
        parts: Vec<FeeFormulaSpec>,
        rounding: Option<(Rounding, PosQ)>,
    },
}

/// Declarative order-level fee aggregation/rounding fold across fills of one order.
#[derive(Clone, PartialEq, Eq)]
pub enum OrderFeeFoldSpec {
    /// Each fill is charged and rounded independently.
    PerFill,
    /// Each fill is charged and rounded independently, and on a paid-in-full spot sale the venue
    /// nets the quote-denominated fill commission directly out of the same fill's quote proceeds
    /// (allowing `exact::funding::spot_reserve(..., fee_netted = true)` without an artificial
    /// `max_fill_price` ceiling whenever the marginal fee rate is <= 1).
    PerFillNetted,
    /// Order total is capped at `rounding(quantum, sum raw_i)` (e.g. Polymarket US).
    /// `empirical_buy_per_price_level` explicitly flags empirical per-price-level buy accumulation
    /// separately from the published order-cap rule.
    CumulativeCap {
        rounding: Rounding,
        quantum: PosQ,
        empirical_buy_per_price_level: bool,
    },
    /// Per-order rounding-fee accumulator aligned to the active `BalancePrecision` (e.g. Kalshi).
    FeeAccumulator,
}

/// Whether a rebate credits immediately on fill or settles later in arrears.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RebateTiming {
    /// Paid in arrears (e.g. daily): custody reserves gross cash at execution while economic
    /// valuation nets the rebate.
    InArrearsDaily,
    /// Credited directly at execution.
    AtFill,
}

/// Declarative rebate program with explicit rate, rounding, quantum, and timing.
#[derive(Clone, PartialEq, Eq)]
pub struct RebateSpec {
    pub rate: Q,
    pub rounding: Rounding,
    pub quantum: PosQ,
    pub timing: RebateTiming,
}

/// Declarative contract-class mechanics (binary vs. linear, settlement scale, short liability,
/// and direct-sell admissibility).
#[derive(Clone, PartialEq, Eq)]
pub struct ContractSpecRule {
    pub is_binary: bool,
    pub full_payout: Option<Q>,
    /// The contract's own settlement unit and the native instant at
    /// which its rule ends order entry, when specified by the issuer.
    pub settlement_currency: Option<Asset>,
    pub trading_close: Vec<(TermScope, String)>,
    /// Contract attributes that identify the answer bought on this listing.
    pub answer_side: Vec<(TermScope, String)>,
    pub contract_size: Option<Q>,
    pub short_unbounded: bool,
    pub admits_sell: bool,
    /// Explicit delivery terms. A non-binary label, quote currency, or
    /// contract multiplier alone never establishes a spot exchange.
    pub exchange: Option<ExchangeRule>,
    /// A measured cash award. A multiplier alone cannot supply this law.
    pub measured: Option<Box<MeasurementRule>>,
}

/// An issuer's observation, the unit of the native strike, the conversion
/// applied to the publication and the payment attached to either side of
/// that strike.
#[derive(Clone, PartialEq, Eq)]
pub struct MeasurementRule {
    /// What the award pays on, as the governing text states it; each listing fills its bindings.
    /// None where the term names no published series: the award pays on the value the listing's
    /// venue determines for that listing, and which listings share that value is not the term's
    /// to say.
    pub observation: Option<ObservationTerm>,
    /// The listing parameter that states the knot the shape is bound at: a strike, a floor, a cap.
    pub threshold: crate::Key,
    /// Where the listing states its strike's unit and scale (an IBKR contract's strike_unit,
    /// underlying_conid, contract_size and price_magnifier), the registry of the underlier the unit
    /// names. None where the strike is in the observation's own units at the term's scale.
    pub unit_registry: Option<String>,
    pub domain: exact::certificate::UnderlyingDomain,
    pub scale: PosQ,
    pub shape: exact::payout::measured::Shape,
    /// Calendar count, without inferring an instant of keeper release.
    pub payment_business_days: Option<u32>,
    /// The award after the last permitted rescheduling date.
    pub delayed: Option<(u32, Q)>,
    /// The exchange can substitute a value within these cash limits.
    pub determination: Option<(Q, Q)>,
    /// Further legs the award adds to the first, each bound at its own listing parameter: an
    /// award between two bounds is a step up at one and a step down past the other.
    pub further: Vec<FurtherLeg>,
}

/// An instant an observation's operator names, as the observation names it: the moment on the
/// UTC scale. A venue's codec reads the instant on that venue's own clock and at the precision it
/// was written, but the window it bounds is the publisher's: two venues writing 16:00:00Z name one
/// window of one series, so the fixing states the moment alone, on the clock of the UTC scale.
pub fn observation_instant(at: &UtcInstant) -> UtcInstant {
    UtcInstant::on(Clock::of(Scoped::of(b"clock", b"utc")), at.ticks_ns().clone(), Precision::of(PosMag::one()))
}

fn observation_value(value: ParamValue) -> ParamValue {
    match value {
        ParamValue::Instant { value } => ParamValue::Instant { value: observation_instant(&value) },
        other @ (ParamValue::Scalar { .. }
        | ParamValue::Quantity { .. }
        | ParamValue::Flag { .. }
        | ParamValue::Asset { .. }
        | ParamValue::Legs { .. }
        | ParamValue::Agreement { .. }
        | ParamValue::Source { .. }
        | ParamValue::Inline { .. }) => other,
    }
}

/// A leg of a measured award beyond its first: the listing parameter stating its knot, and its
/// shape there.
#[derive(Clone, PartialEq, Eq)]
pub struct FurtherLeg {
    pub threshold: crate::Key,
    pub shape: exact::payout::measured::Shape,
}

/// A publisher's series: the published source an observation is taken from.
#[derive(Clone, PartialEq, Eq)]
pub struct PublishedSeries {
    /// The publisher, by its name in the registry of publishers.
    pub publisher: crate::Key,
    /// The publisher's own identifier of the series.
    pub id: String,
}

/// What a declared operator parameter holds: a value the declaration states, or the listing
/// parameter that states it for each listing (a listing's observation instant, its reference
/// month).
#[derive(Clone, PartialEq, Eq)]
pub enum Bound {
    Value(ParamValue),
    FromListing(crate::Key),
    /// The listing and the issued constant must agree.
    Checked { parameter: crate::Key, expected: ParamValue },
    /// This binding requires the listing's own source to serve the edition
    /// cited by the operator. Source identity is evidence, not a fixing axis.
    Cited { parameter: crate::Key, source: crate::Key },
}

/// One thing the governing text applies to the series (a window, a statistic over it, a
/// difference over a lag, a vintage, a rounding, a unit, the result at the end of regulation
/// time, ...), by its name in the registry of operators, with its parameters by their names and
/// the passages that state it.
#[derive(Clone, PartialEq, Eq)]
pub struct DeclaredOperator {
    pub op: crate::Key,
    pub params: BTreeMap<crate::Key, Bound>,
    pub provenance: Vec<TermCitation>,
}

/// Which of a publisher's series an observation is of: the one the governing text names, or the
/// one each listing names in a parameter of its own, of the publisher the text names. A venue
/// that lists one family on several of a publisher's indices states each listing's index, and
/// one term reads them all, so a new index enters as the listing states it.
#[derive(Clone, PartialEq, Eq)]
pub enum SeriesBound {
    Stated(PublishedSeries),
    FromListing { publisher: crate::Key, parameter: crate::Key },
}

/// The observation a measured award pays on, as declared: the series, then each operator the
/// governing text applies to it, in order.
#[derive(Clone, PartialEq, Eq)]
pub struct ObservationTerm {
    pub series: SeriesBound,
    /// The passages that name the series.
    pub provenance: Vec<TermCitation>,
    pub operators: Vec<DeclaredOperator>,
}

/// One operator with every parameter filled, each in the canonical form its reader states it
/// in (an instant in UTC, a duration as a number of seconds, a unit by its dimension).
#[derive(Clone, PartialEq, Eq)]
pub struct Operator {
    pub op: crate::Key,
    pub params: BTreeMap<crate::Key, ParamValue>,
}

/// The observation a measured award pays on, filled for one listing: the series and each
/// operator applied to it, in order. Two claims, on one venue or on several, pay on one
/// observation exactly when their fixings are equal. Citations are not part of it, so two
/// venues citing their own texts for the same operator share it, and a difference in any
/// operator or parameter makes two observations.
#[derive(Clone, PartialEq, Eq)]
pub struct Fixing {
    pub series: PublishedSeries,
    pub operators: Vec<Operator>,
}

/// A parsed `operator/round` or `operator/round_half_up` fixing operator: decimal places and
/// tie-breaking rule delegated directly to pure `#![no_std]` [`exact::amount::NearestRule`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FixingRounding {
    pub places: u32,
    pub mode: exact::amount::NearestRule,
}

fn nearest_rule_rank(rule: exact::amount::NearestRule) -> u8 {
    match rule {
        exact::amount::NearestRule::TieOpen => 0,
        exact::amount::NearestRule::HalfUp => 1,
        // classified(wire_fact): canonical ordering rank for NearestRule::HalfEven.
        exact::amount::NearestRule::HalfEven => 2,
    }
}

impl std::fmt::Debug for FixingRounding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mode = match self.mode {
            exact::amount::NearestRule::TieOpen => "TieOpen",
            exact::amount::NearestRule::HalfUp => "HalfUp",
            exact::amount::NearestRule::HalfEven => "HalfEven",
        };
        f.debug_struct("FixingRounding")
            .field("places", &self.places)
            .field("mode", &mode)
            .finish()
    }
}

impl Ord for FixingRounding {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.places
            .cmp(&other.places)
            .then_with(|| nearest_rule_rank(self.mode).cmp(&nearest_rule_rank(other.mode)))
    }
}

impl PartialOrd for FixingRounding {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl FixingRounding {
    /// Parse an `operator/round` or `operator/round_half_up` operator; returns `Ok(None)` for any
    /// other operator.
    pub fn parse(op: &Operator) -> Result<Option<Self>, &'static str> {
        let round_op = (b"operator".to_vec(), b"round".to_vec());
        let round_half_up_op = (b"operator".to_vec(), b"round_half_up".to_vec());
        let is_half_up_shorthand = if op.op == round_op {
            false
        } else if op.op == round_half_up_op {
            true
        } else {
            return Ok(None);
        };
        let Some(ParamValue::Scalar { value }) = op.params.get(&(b"parameter".to_vec(), b"places".to_vec())) else {
            return Err("unsupported rounding parameters");
        };
        // classified(wire_fact): Decimal64's finest supported grid is 10^-18.
        let Some(places) = (0..=18u32).find(|n| Q::from_u64(u64::from(*n)) == *value) else {
            return Err("rounding places out of range");
        };
        if is_half_up_shorthand {
            if op.params.len() != 1 {
                return Err("unsupported rounding parameters");
            }
            return Ok(Some(Self {
                places,
                mode: exact::amount::NearestRule::HalfUp,
            }));
        }
        // classified(wire_fact): round operator takes exactly two parameters (places, mode).
        if op.params.len() != 2 {
            return Err("unsupported rounding parameters");
        }
        let Some(ParamValue::Quantity { quantity }) = op.params.get(&(b"parameter".to_vec(), b"mode".to_vec())) else {
            return Err("unsupported rounding parameters");
        };
        let mode = match quantity.id().code() {
            b"nearest" => exact::amount::NearestRule::TieOpen,
            b"half_up" => exact::amount::NearestRule::HalfUp,
            b"half_even" => exact::amount::NearestRule::HalfEven,
            _ => return Err("unsupported rounding parameters"),
        };
        Ok(Some(Self { places, mode }))
    }

    /// Split a fixing into its pre-rounding underlying operators and optional rounding operator.
    /// Monotone rounding commutes with `running_max`/`running_min`, so a rounding operator either
    /// last or directly before a terminal running extremum is separated from the raw statistic.
    pub fn split_fixing(fixing: &Fixing) -> Result<(Vec<Operator>, Option<Self>), &'static str> {
        let ops = &fixing.operators;
        let is_round = |op: &Operator| {
            op.op == (b"operator".to_vec(), b"round".to_vec())
                || op.op == (b"operator".to_vec(), b"round_half_up".to_vec())
        };
        let round_at = match ops.as_slice() {
            [.., last] if is_round(last) => Some(ops.len() - 1),
            [.., prev, last]
                if is_round(prev)
                    && (last.op == (b"operator".to_vec(), b"running_max".to_vec())
                        || last.op == (b"operator".to_vec(), b"running_min".to_vec())) =>
            {
                Some(ops.len() - 2)
            }
            _ => None,
        };
        let Some(at) = round_at else {
            return Ok((ops.clone(), None));
        };
        let rounding = Self::parse(&ops[at])?;
        let mut raw = Vec::with_capacity(ops.len() - 1);
        raw.extend_from_slice(&ops[..at]);
        raw.extend_from_slice(&ops[at + 1..]);
        Ok((raw, rounding))
    }

    /// Exact grid quantum `10^(-places)` from `exact::amount`.
    pub fn quantum(&self) -> PosQ {
        exact::amount::decimal_quantum(self.places)
    }

    /// Exact grid scale `10^places`.
    pub fn scale(&self) -> PosQ {
        PosQ::whole(self.quantum().denom().clone())
    }

    /// At an exact half-step tie above `below_floor`, whether the tie rounds upward.
    pub fn tie_excludes_below(&self, below_floor: &exact::num::Int) -> Option<bool> {
        self.mode.tie_excludes_below(below_floor)
    }

    /// Exact raw threshold where `r(x) < k` (`strict`) or `r(x) <= k` turns, and how ties resolve.
    pub fn boundary(&self, k: &Q, strict: bool) -> (Q, Option<bool>) {
        let exact::amount::RoundingBoundary { cut, tie_goes_up } =
            self.mode.boundary(&self.quantum(), k, strict);
        let tie = match tie_goes_up {
            Opt::Some { value } => Some(value),
            Opt::None => None,
        };
        (cut, tie)
    }

    /// Raw half-grid thresholds where `r(x)` can cross a knot `k`.
    pub fn pullback_knots(&self, k: &Q) -> (Q, Option<Q>) {
        let exact::amount::PullbackKnots { first, second } =
            exact::amount::NearestRule::pullback_knots(&self.quantum(), k);
        let other = match second {
            Opt::Some { value } => Some(value),
            Opt::None => None,
        };
        (first, other)
    }

    /// Exact rounded value(s) of `x` via `exact::amount::NearestRule::apply`.
    pub fn apply(&self, x: &Q) -> (Q, Option<Q>) {
        let exact::amount::RoundedValues { first, second } = self.mode.apply(&self.quantum(), x);
        let other = match second {
            Opt::Some { value } => Some(value),
            Opt::None => None,
        };
        (first, other)
    }

    /// Whether `stated` is an admissible rounded value of `raw`.
    pub fn agrees(&self, raw: &Q, stated: &Q) -> bool {
        self.mode.admits(&self.quantum(), raw, stated)
    }
}

fn binding<'a>(listing: &'a Listing, parameter: &crate::Key) -> Result<&'a ParamValue, &'static str> {
    let mut stated = listing.params.iter().filter(|p| {
        let id = p.quantity.id();
        id.registry() == parameter.0.as_slice() && id.code() == parameter.1.as_slice()
    });
    let first = stated.next().ok_or("unstated_observation_binding")?;
    if stated.any(|p| p.value != first.value) {
        return Err("conflicting_observation_binding");
    }
    Ok(&first.value)
}

impl ObservationTerm {
    /// Check the current URL publication before using any cached settlement
    /// proof. Retain the receipt that established the governing edition.
    pub(crate) fn governing_records(&self, view: &crate::View, listing: &Listing) -> Option<Vec<Mag>> {
        let mut records = Vec::new();
        for operator in &self.operators {
            for bound in operator.params.values() {
                let Bound::Cited { source, .. } = bound else { continue };
                let Ok(ParamValue::Source { source }) = binding(listing, source) else {
                    return None;
                };
                let revision = view.source_lineage(source)?.active()?;
                if !revision.has_body() || !operator.provenance.iter().any(|citation| {
                    citation.version.digest == revision.version.digest
                }) {
                    return None;
                }
                if !records.contains(&revision.record) {
                    records.push(revision.record.clone());
                }
            }
        }
        Some(records)
    }


    /// The fixing for `listing`: each binding filled from the parameter the listing states. A
    /// binding the listing does not state, or states twice differently, refuses the fixing.
    pub fn fix(&self, listing: &Listing) -> Result<Fixing, &'static str> {
        let operators = self
            .operators
            .iter()
            .map(|declared| {
                let params = declared
                    .params
                    .iter()
                    .map(|(name, bound)| {
                        let value = match bound {
                            Bound::Value(value) => value.clone(),
                            Bound::FromListing(parameter) | Bound::Cited { parameter, .. } => {
                                binding(listing, parameter)?.clone()
                            }
                            Bound::Checked { parameter, expected } => {
                                if binding(listing, parameter)? != expected {
                                    return Err("conflicting_issued_observation_binding");
                                }
                                expected.clone()
                            }
                        };
                        Ok((name.clone(), observation_value(value)))
                    })
                    .collect::<Result<BTreeMap<_, _>, _>>()?;
                Ok(Operator {
                    op: declared.op.clone(),
                    params,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let series = match &self.series {
            SeriesBound::Stated(series) => series.clone(),
            SeriesBound::FromListing { publisher, parameter } => {
                // The listing names the series as a symbol: its code is the publisher's own id.
                let ParamValue::Quantity { quantity } = binding(listing, parameter)? else {
                    return Err("nonsymbolic_observation_series");
                };
                let id = String::from_utf8(quantity.id().code().to_vec())
                    .map_err(|_| "nonsymbolic_observation_series")?;
                if id.is_empty() {
                    return Err("unstated_observation_binding");
                }
                PublishedSeries { publisher: publisher.clone(), id }
            }
        };
        Ok(Fixing { series, operators })
    }
}

/// What a measured award pays on.
#[derive(Clone, PartialEq, Eq)]
pub enum PaysOn {
    /// A published observation: claims, on one venue or on several, whose fixings are equal pay
    /// on one observation.
    Observation(Fixing),
    /// The value the listing's venue determines for this listing alone. No declared term ties it
    /// to any other listing's; which listings share it is the reader's finding.
    Determination(exact::name::Agreement),
}

#[derive(Clone, PartialEq, Eq)]
pub struct MeasuredAward {
    pub pays_on: PaysOn,
    pub domain: exact::certificate::UnderlyingDomain,
    pub upper: Option<Q>,
    pub normal: exact::payout::measured::Measured,
    pub payment_business_days: Option<u32>,
    pub delayed: Option<(u32, Q)>,
    pub determination: Option<(Q, Q)>,
    /// The legs it adds to `normal`: the award at a value is the sum of every leg's.
    pub further: Vec<exact::payout::measured::Measured>,
}

impl MeasuredAward {
    /// Every leg of the award, the first leg first.
    pub fn legs(&self) -> impl Iterator<Item = &exact::payout::measured::Measured> {
        std::iter::once(&self.normal).chain(&self.further)
    }

    /// One contract's award at `value`: the sum of its legs'.
    pub fn amount(&self, value: &Q) -> Q {
        self.legs().fold(Q::zero(), |sum, leg| sum.add(&leg.amount(value)))
    }

    /// Each value the award can pay: at each knot, inside each interval between consecutive
    /// knots, and beyond both ends. Only an award whose every leg is flat between knots has
    /// further legs.
    fn flat_amounts(&self) -> Vec<Q> {
        let mut knots: Vec<Q> = self.legs().map(|l| l.piece.start_knot.clone()).collect();
        knots.sort_by(|a, b| match a.compare(b) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => std::cmp::Ordering::Equal,
            Cmp::Greater => std::cmp::Ordering::Greater,
        });
        knots.dedup();
        let half = Q::from_u64_ratio(Sign::Pos, 1, PosMag::after(&Mag::one()));
        let mut points = Vec::new();
        for (i, k) in knots.iter().enumerate() {
            if i == 0 {
                points.push(k.sub(&Q::one()));
            }
            points.push(k.clone());
            points.push(match knots.get(i + 1) {
                Some(next) => k.add(next).mul(&half),
                None => k.add(&Q::one()),
            });
        }
        points.iter().map(|x| self.amount(x)).collect()
    }

    pub fn contains(&self, amount: &Q) -> bool {
        let paid = if self.further.is_empty() {
            matches!(exact::payout::measured::preimage(
                self.domain, std::slice::from_ref(&self.normal), std::slice::from_ref(amount)
            ), exact::opt::Opt::Some { .. })
        } else {
            self.flat_amounts().iter().any(|q| q == amount)
        };
        paid
            || self.delayed.as_ref().is_some_and(|(_, q)| q == amount)
            || self.determination.as_ref().is_some_and(|(lo, hi)| {
                amount.compare(lo) != Cmp::Less && amount.compare(hi) != Cmp::Greater
            })
    }
}

/// Parameters in the resolved listing that name each unit of account.
#[derive(Clone, PartialEq, Eq)]
pub struct ExchangeRule {
    pub base: String,
    pub fee: String,
    /// Product order increment for reserving the quote when the venue
    /// specifies no separate asset-level reserve grid.
    pub quote_increment: Option<String>,
}

/// Assets exchanged on a fill, not a mark, a cash award, or authority to
/// reuse the proceeds. Quantity is expressed in lots of `units` base.
#[derive(Clone, PartialEq, Eq)]
pub struct AssetExchange {
    pub base: Asset,
    pub quote: Asset,
    pub units: Q,
    pub fee_asset: Asset,
}

impl crate::View {
    /// A caller can carry a projected listing across cuts. Re-read every
    /// governing coordinate before applying it to current depth and cash.
    pub fn check_contract_listing(&self, listing: &Listing) -> Result<(), &'static str> {
        Self::compare_contract(listing, self.listing(&listing.agreement))
    }

    pub fn check_contract_listing_at(&self, listing: &Listing, at: &UtcInstant) -> Result<(), &'static str> {
        Self::compare_contract(listing, self.listing_at(&listing.agreement, at))
    }

    fn compare_contract(listing: &Listing, resolved: Option<Listing>) -> Result<(), &'static str> {
        let current = resolved.ok_or("retired_contract")?;
        if !current.obligations.is_empty()
            || current.obligations != listing.obligations
            || current.params != listing.params
            || current.records != listing.records
            || current.constituting_source != listing.constituting_source
            || current.legs != listing.legs
        {
            return Err("foreign_or_incomplete_contract");
        }
        Ok(())
    }
}

impl ContractSpecRule {
    /// Resolve the signed scale and native units before using the listing
    /// in either a public law or a private account's order calculation.
    pub fn award(&self, listing: &Listing) -> Result<Option<Box<MeasuredAward>>, &'static str> {
        use exact::certificate::{check_multi_basis_payoff_infimum, Verdict, WitnessKind};
        use exact::payout::measured::joint_basis;

        let Some(rule) = &self.measured else {
            return Ok(None);
        };
        let field = |key: &[u8]| {
            let mut entries = listing.params.iter()
                .filter(|p| p.quantity.id().code() == key).map(|p| &p.value);
            let first = entries.next().ok_or("missing_measurement_field")?;
            if entries.any(|p| p != first) {
                return Err("conflicting_measurement_field");
            }
            Ok(first)
        };
        let scalar = |key: &[u8]| {
            let ParamValue::Scalar { value } = field(key)? else {
                return Err("nonnumeric_measurement_field");
            };
            Ok(value)
        };
        let size = match &self.contract_size {
            Some(Q::Of { sign: Sign::Pos, size }) => size,
            Some(Q::Zero | Q::Of { sign: Sign::Neg, .. }) => {
                return Err("missing_measurement_multiplier");
            }
            None => match scalar(b"contract_size")? {
                Q::Of { sign: Sign::Pos, size } => size,
                Q::Zero | Q::Of { sign: Sign::Neg, .. } => {
                    return Err("missing_measurement_multiplier");
                }
            },
        };
        if let Some(registry) = &rule.unit_registry {
            let ParamValue::Quantity { quantity } = field(b"strike_unit")? else {
                return Err("missing_measurement_unit");
            };
            let unit = crate::scoped_key(quantity.id());
            let id = std::str::from_utf8(&unit.1)
                .map_err(|_| "invalid_underlier_identity")?
                .parse::<u64>().map_err(|_| "invalid_underlier_identity")?;
            if id == 0 || id.to_string().as_bytes() != unit.1 {
                return Err("invalid_underlier_identity");
            }
            if unit.0 != registry.as_bytes() || *scalar(b"underlying_conid")? != Q::from_u64(id) {
                return Err("inconsistent_measurement_unit");
            }
            if scalar(b"contract_size")? != &size.to_q() || scalar(b"price_magnifier")? != &Q::one() {
                return Err("conflicting_measurement_scale");
            }
        }
        // The listing's instant, period or vintage enters through the observation's bindings,
        // where its governing text states it; a trading close is not the observation.
        let pays_on = match &rule.observation {
            Some(observation) => PaysOn::Observation(observation.fix(listing)?),
            None => PaysOn::Determination(listing.agreement.clone()),
        };
        let knot = if rule.threshold.0 == b"const" {
            exact::decimal::read(&rule.threshold.1, exact::decimal::Exponents::None)
                .ok_or("nonnumeric_measurement_threshold")?
        } else {
            let mut stated = listing
                .params
                .iter()
                .filter(|p| crate::scoped_key(p.quantity.id()) == rule.threshold)
                .map(|p| &p.value);
            let first = stated.next().ok_or("missing_measurement_threshold")?;
            if stated.any(|value| value != first) {
                return Err("conflicting_measurement_threshold");
            }
            let ParamValue::Scalar { value } = first else {
                return Err("nonnumeric_measurement_threshold");
            };
            value.clone()
        };
        let normal = rule.shape.bind(&knot, &rule.scale, size);
        let mut further = Vec::with_capacity(rule.further.len());
        for leg in &rule.further {
            let mut stated = listing.params.iter()
                .filter(|p| crate::scoped_key(p.quantity.id()) == leg.threshold)
                .map(|p| &p.value);
            let first = stated.next().ok_or("missing_measurement_threshold")?;
            if stated.any(|value| value != first) {
                return Err("conflicting_measurement_threshold");
            }
            let ParamValue::Scalar { value } = first else {
                return Err("nonnumeric_measurement_threshold");
            };
            let bound = leg.shape.bind(value, &rule.scale, size);
            if !bound.left_slope.is_zero() || !bound.piece.slope.is_zero() {
                return Err("sloped_further_measurement_leg");
            }
            further.push(bound);
        }
        if !further.is_empty() && (!normal.left_slope.is_zero() || !normal.piece.slope.is_zero()) {
            return Err("sloped_further_measurement_leg");
        }
        let all: Vec<_> = std::iter::once(normal.clone()).chain(further.iter().cloned()).collect();
        let bound = |legs: &[exact::payout::measured::Measured]| check_multi_basis_payoff_infimum(&[joint_basis(rule.domain, legs)]);
        if !matches!(bound(&all),
            Verdict::Established { checked } if !checked.is_negative()) {
            return Err("negative_measurement_award");
        }
        let negated: Vec<_> = all.iter().map(|leg| leg.scale(&Q::one().neg())).collect();
        let full = match bound(&negated) {
            Verdict::Established { checked } => Some(checked.neg()),
            Verdict::Refuted { kind: WitnessKind::LeftTailRay | WitnessKind::RightTailRay, .. } => None,
            Verdict::Rejected { .. } | Verdict::Refuted { .. } => return Err("invalid_measurement_award"),
        };
        let outside = |q: &Q| q.is_negative() || full.as_ref().is_some_and(|f| q.compare(f) == Cmp::Greater);
        if ((self.full_payout.is_some() || self.is_binary) && self.full_payout != full)
            || self.short_unbounded != full.is_none()
            || self.exchange.is_some()
            || rule.delayed.as_ref().is_some_and(|(_, q)| outside(q))
            || rule.determination.as_ref().is_some_and(|(lo, hi)| {
                outside(lo) || outside(hi) || lo.compare(hi) == Cmp::Greater
            })
        {
            return Err("inconsistent_measurement_range");
        }
        Ok(Some(Box::new(MeasuredAward {
            pays_on,
            domain: rule.domain,
            upper: full,
            normal,
            further,
            payment_business_days: rule.payment_business_days,
            delayed: rule.delayed.clone(),
            determination: rule.determination.clone(),
        })))
    }

    /// Call on the active, uniquely scoped, cited specification. Only the
    /// agreement supplies asset identity; labels and book aliases do not.
    pub fn exchange(&self, listing: &Listing) -> Result<Option<AssetExchange>, &'static str> {
        let Some(rule) = &self.exchange else {
            return Ok(None);
        };
        if self.is_binary || self.short_unbounded {
            return Err("incompatible_delivery_class");
        }
        let units = self
            .contract_size
            .as_ref()
            .filter(|q| q.is_positive())
            .ok_or("missing_delivery_units")?;
        for p in &listing.params {
            if p.quantity.id().code() == b"contract_size"
                && !matches!(&p.value, ParamValue::Scalar {value} if value == units)
            {
                return Err("conflicting_delivery_units");
            }
        }
        let asset = |name: &[u8]| {
            let mut found = None;
            for p in &listing.params {
                if p.quantity.id().code() != name {
                    continue;
                }
                let ParamValue::Asset { asset } = &p.value else {
                    return Err("invalid_delivery_asset");
                };
                if asset.id().registry().is_empty()
                    || asset.id().code().is_empty()
                    || found.is_some_and(|prior| prior != asset)
                {
                    return Err("ambiguous_delivery_asset");
                }
                found = Some(asset);
            }
            found.cloned().ok_or("missing_delivery_asset")
        };
        let base = asset(rule.base.as_bytes())?;
        let quote = asset(b"quote_currency")?;
        if base == quote {
            return Err("identical_delivery_assets");
        }
        Ok(Some(AssetExchange {
            base,
            quote,
            units: units.clone(),
            fee_asset: asset(rule.fee.as_bytes())?,
        }))
    }
}

/// Wire transport protocol used to dispatch orders on an origin.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderTransport {
    /// Signed HTTP/1.1 over TLS (REST venues).
    Http1Tls,
    /// Persistent length-prefixed TCP protobuf session (IBKR TWS API v228).
    TwsProto,
}

/// One allowlisted venue order endpoint or protocol operation template (e.g. `POST /v1/orders`,
/// `DELETE /trade-api/v2/portfolio/events/orders/{id}`, or `TWS PlaceOrder` / `CancelOrder/{id}`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderEndpointRule {
    pub method: String,
    pub path: String,
    pub is_cancel: bool,
    pub allowed_query_keys: Vec<String>,
    /// How this endpoint cancels one order, as the venue documents it. Declared on the one
    /// endpoint the desk cancels a single order with; an endpoint without it is never written as
    /// a cancel, whatever else the venue classes as one (an amend, a group or quote command).
    pub cancel: Option<CancelForm>,
    pub quote: Option<Box<QuoteForm>>,
}

/// One bilateral contract stated by the endpoint. Both sides are maker
/// premiums internally. Some protocols express the short premium as the
/// ask on the long contract and size cash orders on that price axis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuoteForm {
    pub solicitation: String,
    pub receipt: String,
    pub long_bid: String,
    pub short_bid: String,
    pub rest: String,
    pub post_only: String,
    /// Whether the venue requires a maker-only quote. The field name above
    /// only describes how the instruction is sent.
    pub requires_post_only: bool,
    pub subaccount: Option<String>,
    pub leg_misses: Option<String>,
    pub short_as_ask: bool,
    pub cash_at_limit: bool,
    pub decimals: Option<u32>,
}

/// A single-order cancel as its venue documents it: the query pairs and the JSON body that go
/// with the endpoint's method and path. `{id}` in the path is the venue's identity of the order.
/// The order's own values enter by slot: a query value is a [`CancelValue`], and in the body a
/// slot is the object `{"$slot": "order_id"}` or `{"$slot": "listing"}`, which the encoder
/// replaces with that value as a string. Every other JSON value is sent as it is declared.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CancelForm {
    pub query: Vec<CancelQuery>,
    /// The body's JSON text with its slot objects; `None` sends no body.
    pub body: Option<String>,
}

/// One query pair of a [`CancelForm`], in the order the venue's request states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CancelQuery {
    pub key: String,
    pub value: CancelValue,
}

/// A value of a cancel: one the venue's document states, or one of the order being cancelled.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CancelValue {
    Literal(String),
    /// The venue's identity of the order.
    OrderId,
    /// The code of the order's listing, as its venue declares it.
    Listing,
}

/// The key of a body slot object, `{"$slot": name}`.
pub const CANCEL_SLOT_KEY: &str = "$slot";

impl CancelValue {
    /// The slot a body slot object names, by its whole name.
    pub fn slot(name: &str) -> Option<CancelValue> {
        match name {
            "order_id" => Some(CancelValue::OrderId),
            "listing" => Some(CancelValue::Listing),
            _ => None,
        }
    }
}

/// A quoted conversion between two ledgers of the same account. Each pair
/// names the source and target in request order. A quote binds one amount.
/// Only the account's settlement evidence can establish a change in cash.
#[derive(Clone, PartialEq, Eq)]
pub struct ConversionEndpointSpec {
    pub pairs: Vec<(String, String)>,
    pub quote_path: String,
    pub trade_path: String,
    pub source_field: String,
    pub target_field: String,
    pub amount_field: String,
    pub scope_registry: String,
    pub quote_status: String,
    pub quote_channel: String,
    pub commit_channel: String,
    pub status_channel: String,
}

/// A venue's request that moves the account's own cash between two of the scopes the venue keeps
/// it in (Kalshi: between two exchange shards). It is no order: nothing is bought, no reserve is
/// taken, and the account's total is the same before and after.
#[derive(Clone, PartialEq, Eq)]
pub struct TransferEndpointSpec {
    pub method: String,
    pub path: String,
    /// The registry the scopes are named in, as the venue's balance read attests them.
    pub scope_registry: String,
    /// The request body's JSON text with its slot objects (`{"$slot": name}`), each replaced by
    /// the transfer's own value; every other JSON value is sent as it is declared.
    pub body: String,
    /// What the body's amount counts per one unit of the asset (Kalshi: 10000, centicents of a
    /// dollar). The amount slot is the transfer's amount times this, a whole number.
    pub amount_per_unit: PosQ,
    pub asset: String,
    /// The channel the venue's reply to the request is recorded on.
    pub reply_channel: String,
    /// The walk that states every transfer the venue holds for the account.
    pub history_stream: String,
}

/// A venue's program that pays accounts for orders resting near the price, as its published rule
/// states it. Each program is an agreement of `program_registry` that names the market it pays
/// in and states its own figures; this term says which of the program's parameters is which and
/// the rule every program of the venue is scored by.
///
/// The rule: once every `snapshot_seconds` the venue reads the book, each snapshot weighted
/// alike. On each side it walks from the best price outward, adding resting size, until the
/// total reaches the program's target size; an order scores only if the walk reaches it, and a
/// side that never reaches the target scores nothing. The anchor price is the first level at
/// which the walked size reaches `anchor_share_of_target` of the target, or the best price.
/// An order at or better than the anchor scores its size, one behind it its size times the
/// discount factor to the power of the ticks behind. Each side's scores are divided by their
/// sum, so a side of a counted snapshot is shared out whole. Where `both_sides`, a snapshot
/// counts only when both sides reach the target; where the program states a maximum spread,
/// only when both do and each side's walk ends within that distance of the midpoint of the two.
/// A snapshot that does not count pays nobody, and its part of the reward is not shared out
/// among the others.
#[derive(Clone, PartialEq, Eq)]
pub struct RestingRewardSpec {
    pub program_registry: String,
    /// The program parameter and the value of it that marks a program this rule scores.
    pub applies: (String, String),
    /// The program parameter that names the market.
    pub market: String,
    pub asset: String,
    /// The program's reward over its period: the parameter, and how many of its count are one
    /// unit of the asset.
    pub reward: (String, PosQ),
    /// The parameters that state when the period starts and when it ends.
    pub start: String,
    pub end: String,
    /// Where a program names the kind of period it is and the venue's page states when each
    /// kind ends, a period that states no `end` ends as its kind does: the parameter that names
    /// the kind, each kind with its end, and the parameter that states when the program's event
    /// starts.
    pub period_kind: Option<String>,
    pub period_ends: Vec<(String, PeriodEnd)>,
    /// Where the venue's page states when a kind of period starts, a period of that kind pays
    /// from then, whatever `start` its program states; a kind not listed here starts at its
    /// program's `start`.
    pub period_starts: Vec<(String, PeriodStart)>,
    pub event_start: Option<String>,
    /// The parameter that states the target size, in contracts.
    pub target_size: String,
    /// The discount factor: the parameter, and how many of its count are a factor of one.
    pub discount_factor: (String, PosQ),
    /// The parameter that states the maximum spread, in price units, where a program has one.
    pub max_spread: Option<String>,
    /// The most one account is paid, where a program states it: the parameter and its count per
    /// unit of the asset.
    pub max_reward_per_account: Option<(String, PosQ)>,
    pub snapshot_seconds: PosQ,
    /// The share of the target at which the walk sets the anchor; none where the anchor is the
    /// best price.
    pub anchor_share_of_target: Option<PosQ>,
    pub both_sides: bool,
    /// The part of a counted snapshot's reward each side shares out, where the venue states it.
    pub side_share: Option<PosQ>,
    /// The least a program pays an account for a period; a smaller amount is not paid.
    pub minimum_payout: PosQ,
    /// The most business days after a period ends by which the venue states the reward is
    /// credited, where it states a bound.
    pub credited_within_business_days: Option<u64>,
}

/// When a reward period of one kind ends, as the venue's page states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PeriodEnd {
    /// At the first midnight in `zone` (an IANA zone name) after the period starts: a pool for
    /// one local day.
    LocalMidnight { zone: String },
    /// This many seconds before the program's event starts; zero is the start itself.
    BeforeEventStart { seconds: u64 },
    /// When the market settles.
    Settlement,
}

/// When a reward period of one kind starts, as the venue's page states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PeriodStart {
    /// At each midnight in `zone` (an IANA zone name): the pool is one local day's, and a new
    /// one starts with each day from the program's `start` on.
    LocalMidnight { zone: String },
    /// This many seconds before the program's event starts; zero is the start itself.
    BeforeEventStart { seconds: u64 },
}

/// A value of a transfer that enters its request body by slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransferSlot {
    /// The amount in the body's own count, a JSON integer.
    Amount,
    /// The code of the scope the cash leaves, a JSON integer.
    Source,
    /// The code of the scope the cash enters, a JSON integer.
    Destination,
    /// The identity the desk gives the transfer, a JSON string.
    ClientId,
}

impl TransferSlot {
    /// The slot a body slot object names, by its whole name.
    pub fn slot(name: &str) -> Option<TransferSlot> {
        match name {
            "amount" => Some(TransferSlot::Amount),
            "source" => Some(TransferSlot::Source),
            "destination" => Some(TransferSlot::Destination),
            "client_id" => Some(TransferSlot::ClientId),
            _ => None,
        }
    }
}

/// Declarative per-venue order transport, host, ack-recording channel, idempotency body keys, and
/// allowlisted submit/cancel endpoints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderEndpointConfig {
    pub transport: OrderTransport,
    pub default_host: String,
    pub ack_channel: Option<String>,
    pub idempotency_body_keys: Vec<String>,
    /// JSON key path inside an HTTP 2xx order-creation reply locating the venue's native order ID
    /// (e.g. `["order_id"]`, `["id"]`, `["success_response", "order_id"]`). Empty for transports
    /// whose order IDs are allocated locally (e.g. `tws_proto`).
    pub reply_order_id_path: Vec<String>,
    pub endpoints: Vec<OrderEndpointRule>,
}

/// Declarative per-origin published rate-limit quota parameters loaded from venue documentation
/// into [`crate::View`] and adapted dynamically by live venue headers and limit endpoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RateQuotaSpec {
    pub permits_per_sec: u32,
    pub burst: u32,
    pub cancel_reserve: u32,
}

/// Source-attributed shared-liquidity mirror-book equivalence rule.
///
/// Strictly distinct from complementary payoff structure (`A + B = F` / `Conduct.convert`):
/// complementary claims MAY have independent orderbooks, so [`crate::View`] NEVER deduplicates
/// books from payoff complementarity alone. Deduplication activates ONLY when a venue's governing
/// rulebook explicitly establishes that two listing books expose the SAME underlying matching-engine
/// order capacity (e.g. ForecastEx Rule 401(d) Inverse Pricing: a bid on `*_NO` at `p` is the
/// exact same resting order as an offer on `*_YES` at `full_payout - p`).
#[derive(Clone, PartialEq, Eq)]
pub struct SharedBookMirrorRule {
    pub canonical_suffix: String,
    pub mirror_suffix: String,
    pub full_payout: Q,
}

/// Publisher-declared account history scope. A completed recorded unfiltered request/response
/// chain under this law can establish inception coverage bound to a keeper attestation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CashHistorySpec {
    /// The private snapshot that starts an ordered roster/history traversal.
    pub balance_stream: Option<String>,
    /// The streams of the account's postings: its fills, transfers, settlements and the like.
    pub history_streams: Vec<String>,
    /// The exact endpoint path each named stream is walked at. Pagination controls may be
    /// appended to it; nothing else may.
    pub unfiltered_paths: BTreeMap<String, String>,
    /// The stream whose completed walk states the account's whole inventory of positions.
    pub position_inventory_stream: Option<String>,
}

/// Request priority tier declared on a feed endpoint (mapped directly onto `RateGovernor`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FeedPriority {
    LiveDiscovery,
    HistoryBackfill,
}

/// Which declared host on [`FeedManifestSpec`] a REST endpoint targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RestHostKind {
    Primary,
    Public,
}

/// Declarative pagination grammar for one REST endpoint (driven by the generic REST poller with
/// cycle-safe cursor tracking and zero arbitrary page cap).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PaginationSpec {
    Single,
    Cursor {
        cursor_param: String,
        cursor_field: String,
        limit: u32,
        /// Optional boolean EOF field (e.g. PMUS `"eof"`).
        eof_field: Option<String>,
        /// Optional boolean has-next guard (e.g. Coinbase `"has_next"`).
        has_next_field: Option<String>,
        /// The cursor the venue writes on the last page, where it writes one there instead of
        /// leaving the cursor out (Polymarket's CLOB writes `"LTE="`): no page follows it.
        end_cursor: Option<String>,
        /// If `true`, walk all pages once at startup (then page 1 incrementally); otherwise walk
        /// all pages every scheduled cycle.
        full_walk_once: bool,
        /// If `true`, stamp `FRAME_KIND_HISTORY_COMPLETE` on the final EOF page of an unbroken
        /// whole walk.
        stamp_complete: bool,
    },
    Offset {
        limit: usize,
        array_field: String,
        /// If `true`, walk all pages once at startup (then page 1 incrementally).
        full_walk_once: bool,
    },
    PageToken {
        token_param: String,
        token_field: String,
    },
    /// Traverse every wallet UUID extracted from `account_channel` using `path_template`
    /// (containing `{uuid}`) and nested cursor path (e.g. `["pagination", "next_starting_after"]`).
    PerAccountWallet {
        path_template: String,
        cursor_param: String,
        cursor_path: Vec<String>,
        limit: u32,
        stamp_complete: bool,
    },
}

/// Declarative symbol-list extractor feeding discovered tradable symbols from REST responses
/// directly into sharded WebSocket workers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymbolExtractSpec {
    /// Nested array of markets inside events: `events[].markets[].<field>` (e.g. Kalshi `ticker`,
    /// PMUS `slug`).
    NestedEventMarkets {
        events_field: String,
        markets_field: String,
        symbol_field: String,
    },
    /// Flat products array filtered by online/tradable status & optional quote currencies
    /// (e.g. Coinbase `SPOT` + `FUTURE`).
    OnlineProducts {
        array_field: String,
        symbol_field: String,
        status_field: String,
        online_value: String,
        disabled_field: Option<String>,
        allowed_quotes: Vec<String>,
        /// The member that states when a product expires, and how many of its count are one
        /// second since the Unix epoch (Deribit: `expiration_timestamp`, 1000), where the list
        /// states it. A stream can then subscribe only the products about to expire
        /// ([`WsStreamSpec::symbols_expiring_within_secs`]).
        expiry: Option<(String, u64)>,
    },
}

/// Resolve keys observed in earlier pages of this poll cycle. Each batch
/// has its own cursor and can be refreshed when the publisher revises it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeyQuery {
    pub parameter: String,
    pub batch_size: std::num::NonZeroUsize,
    /// When `true`, pass keys as repeated query parameters (`?p=k1&p=k2`) rather than a
    /// comma-joined value or path segment, including on `PaginationSpec::Single` endpoints.
    pub repeat_parameter: bool,
    pub inputs: Vec<KeyRows>,
    /// Live declarations nominate the parent or their own native key.
    /// Each reply must contain the actual child declaration.
    pub lifecycle: Option<LifecycleQuery>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LifecycleQuery {
    Parent { message: String, field: String },
    Symbol { unlisted_only: bool },
}

/// Declarative pair-key extractor from a nested object inside each input row:
/// formats `<lower(prefix_field.strip_prefix)><separator><value_field>`, skipping prefixes
/// in `exclude_prefixes` (e.g. PMUS `assetPriceTerms.asset` -> `"commodity:gold"`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeyPair {
    pub nested_array: Option<String>,
    pub object_path: Vec<String>,
    pub prefix_field: String,
    pub strip_prefix: String,
    pub value_field: String,
    pub separator: String,
    pub exclude_prefixes: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeyRows {
    pub channel: String,
    pub array: String,
    pub fields: Vec<String>,
    pub pair: Option<KeyPair>,
}

/// Declarative clock-bound relative query parameter appended to a REST endpoint request:
/// `parameter = now_unix_s - lookback_s` (or `initial_lookback_s` on the first poll of a run).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TimeWindowQuery {
    pub parameter: String,
    pub lookback_s: u64,
    pub initial_lookback_s: Option<u64>,
}

/// Declarative REST endpoint entry inside [`FeedManifestSpec`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RestEndpointSpec {
    pub channel: String,
    pub path: String,
    pub key_query: Option<KeyQuery>,
    pub time_window: Option<TimeWindowQuery>,
    pub host_kind: RestHostKind,
    pub require_auth: bool,
    pub auth_only: bool,
    pub priority: FeedPriority,
    pub pagination: PaginationSpec,
    /// Run when `cycle % every_n_cycles == phase_offset` (`1` = every cycle).
    pub every_n_cycles: u32,
    pub phase_offset: u32,
    /// Additional non-200 HTTP statuses explicitly licensed by publisher schema (e.g. `[403]`).
    pub accept_statuses: Vec<u16>,
    pub extract_governing_urls: bool,
    pub extract_symbols: Option<SymbolExtractSpec>,
    /// Extract wallet UUIDs from `accounts[].uuid` into the poller's wallet set.
    pub extract_wallet_uuids: bool,
    /// JSON path to an integer carrying a live sustained read rate-limit override (e.g.
    /// `["read", "refill_rate"]`), divided by `live_rate_limit_divisor` to yield requests/sec.
    pub live_rate_limit_path: Option<Vec<String>>,
    pub live_rate_limit_divisor: u32,
    /// When `true`, skip re-recording byte-identical catalog/discovery pages onto permanent
    /// storage if the page's SHA-256 matches the last recorded page for that endpoint/key.
    pub dedup_unchanged: bool,
    /// Optional endpoint-specific dedicated rate-limit bucket published by the venue (e.g.
    /// Kalshi `GET /portfolio/balance` is metered in its own 1 req/s bucket separate from the
    /// general read bucket). When `Some`, requests acquire from a dedicated bucket instead of
    /// drawing down the shared origin read quota.
    pub dedicated_quota: Option<RateQuotaSpec>,
    /// What a complete walk of this endpoint states the venue's whole set of, where its
    /// publisher says the list is complete (Kalshi's and Polymarket US's lists of open RFQs:
    /// "open rfq"). The fold closes every member of that set received before a walk began that
    /// a completed walk omits.
    pub states_whole_set: Option<String>,
}

/// The whole set a walk of a venue's open listings states ([`RestEndpointSpec::states_whole_set`]):
/// the endpoint's own set, whose members its pages state (`Op::OpenSet`).
pub const OPEN_LISTING: &str = "open listing";

/// Authentication mechanism for a WebSocket stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WsAuthMode {
    None,
    OptionalHeader,
    RequiredHeader,
    PerMessageJwt,
    RequiredPerMessageJwt,
}

/// How a stream subscribes: the venue's own messages as its source declares them, each a JSON
/// text with the places capture fills written as whole strings or one-member objects.
///
/// - `"$id"` is the connection's command number, `"$sid"` the number the venue gave the
///   subscription, `"$shard"` and `"$shards"` the connection's shard and how many there are.
/// - `"$topics"` is one message's topics and `"$symbols"` its symbols, as a list.
/// - `"$jwt"` is a fresh signed token. The member that holds it is sent and never recorded, and
///   is absent where the account signs none.
/// - `{"$authed": x}` is `x` on an authenticated connection and absent otherwise;
///   `{"$sharded": x}` is `x` on a stream of more than one shard and absent otherwise. A message
///   that is absent whole is not sent.
/// - `{"$join": separator, "parts": [...]}` is its parts, numbers written in decimal, joined.
///
/// `connect` is sent when the socket opens, in order: a message that holds `"$topics"` once for
/// every `chunk_size` of `fixed_topics`, any other once. Each chunk of newly discovered symbols
/// is then sent as every message of `symbols`, in order, where `"$topics"` is every one of
/// `symbol_topics` for every symbol of the chunk (`"$symbol"` filled in each) and `"$symbols"`
/// the chunk itself. Where the venue numbers a subscription (`numbered`), its replies are
/// matched to the command that asked, and `remove` takes symbols off it; where it does not, a
/// symbol set that shrinks reconnects. A frame the venue sends to refuse or end a subscription
/// (`refused`: the path of member names to a frame's kind, and the kinds that refuse) ends the
/// connection, which then starts again.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct WsSubscribe {
    pub connect: Vec<String>,
    pub fixed_topics: Vec<String>,
    pub symbols: Vec<String>,
    pub symbol_topics: Vec<String>,
    /// Whether the venue takes the symbol messages only on an authenticated connection.
    pub symbols_need_auth: bool,
    pub remove: Option<String>,
    pub numbered: Option<WsNumbered>,
    pub refused: Option<(Vec<String>, Vec<String>)>,
    /// The application keepalive the venue asks for: its text and the seconds between sends.
    pub keepalive: Option<(String, u64)>,
}

/// How a venue that numbers a subscription answers a command, each place a path of member names
/// into its reply. A reply whose `kind` is `opened` opens the subscription: it names the channel
/// (`opened_channel`: where, and the channel it must be) and the number the venue gave it
/// (`opened_number`). One whose kind is `amended` changes it: it names that number
/// (`amended_number`) and the whole list of symbols now subscribed (`roster`). `id` is the command
/// a reply answers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WsNumbered {
    pub id: Vec<String>,
    pub kind: Vec<String>,
    pub opened: String,
    pub opened_channel: (Vec<String>, String),
    pub opened_number: Vec<String>,
    pub amended: String,
    pub amended_number: Vec<String>,
    pub roster: Vec<String>,
}

/// Declarative WebSocket stream entry inside [`FeedManifestSpec`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WsStreamSpec {
    pub channel: String,
    pub default_hosts: Vec<String>,
    pub server_override_key: Option<String>,
    pub path: String,
    /// Optional RFC 6455 `Sec-WebSocket-Protocol` subprotocol to negotiate on handshake (e.g.
    /// `"kalshi.predictions.sbe.v1"` for zero-JSON SBE binary frames). Verified strictly on HTTP
    /// 101 response echo.
    pub subprotocol: Option<String>,
    pub auth_mode: WsAuthMode,
    pub shards: usize,
    pub chunk_size: usize,
    /// Optional per-connection symbol capacity ceiling published/enforced by the venue. When set,
    /// the generic WS connection pool dynamically scales connections to
    /// `max(shards, ceil(symbols / max_symbols_per_connection))` with zero fixed universe cap.
    pub max_symbols_per_connection: Option<usize>,
    /// Optional per-connection cumulative subscribe-message limit enforced by the venue (e.g.
    /// PMUS enforces 10 subscribe messages per WS connection). When incremental symbol discovery
    /// would exceed this budget due to prior partial chunks, the worker cleanly reconnects to
    /// consolidate into full `chunk_size` messages without ever triggering a venue error frame.
    pub max_subs_per_connection: Option<usize>,
    pub subscribe: WsSubscribe,
    /// Where set, the stream subscribes only the discovered symbols whose source states an
    /// expiry (`SymbolExtractSpec::OnlineProducts::expiry`) no later than this many seconds from
    /// now. A symbol whose expiry no source states is not subscribed by such a stream.
    pub symbols_expiring_within_secs: Option<u64>,
    /// Where this stream subscribes a different coordinate of the catalog,
    /// the walks that state it and how to read their symbols.
    pub symbol_source: Option<(Vec<String>, SymbolExtractSpec)>,
    pub uses_discovered_symbols: bool,
    /// When `true`, wait for REST discovery to populate at least one symbol for this shard before
    /// dialing the WebSocket connection (prevents idle disconnects on symbol-only endpoints).
    pub wait_for_symbols: bool,
}

/// Declarative contract-discovery and market-data query seed for a request-scoped brokerage
/// session (e.g. TWS protobuf). Zero hardcoded symbols or exchanges live in Rust!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractDiscoveryQuery {
    pub symbol: String,
    pub sec_type: String,
    pub exchange: String,
    pub currency: String,
    pub right: Option<String>,
    /// If `true`, on discovering an index/underlying contract, also expand option chain params
    /// and option contract details.
    pub expand_options: bool,
    /// Optional local_symbol suffix filter for L2 depth / `whatIf` preview (e.g. `"_YES"`).
    pub canonical_suffix_filter: Option<String>,
    pub subscribe_depth: bool,
    pub subscribe_top: bool,
    pub whatif_preview: bool,
    /// If `true`, assemble one read-only atomic 2-leg `BAG` spread `whatIfOrder` preview across
    /// two distinct strikes of the same expiry.
    pub whatif_bag_spread: bool,
}

/// Declarative session specification for a stateful request-scoped brokerage protocol (e.g. TWS).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BrokerageSessionSpec {
    pub channel: String,
    pub max_depth_subs: usize,
    pub max_top_subs: usize,
    pub market_data_type: u8,
    pub account_summary_tags: String,
    pub execution_lookback_days: i32,
    pub refresh_interval_secs: u64,
    pub discovery_queries: Vec<ContractDiscoveryQuery>,
}

/// Declarative protocol kind for an external public governing-document archive root (`B1` / `D1`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GoverningRootKind {
    /// Publisher report keyed by a calendar label. The range names labels
    /// to request, not the publication instant, timezone or settlement date.
    DailyDocuments { url_template: String, first_unix_day: u64 },
    /// Public HTTPS collection with publisher-provided JSON pointers (RFC 6901).
    /// Absence of a continuation field in the declaration means a single document index.
    JsonIndex {
        index_url: String,
        entries: String,
        link: String,
        continuation: Option<String>,
        document_prefix: String,
    },
    /// AWS S3 public `ListObjectsV2` XML bucket root (`https://<bucket_host>/?list-type=2...`),
    /// paginating `IsTruncated`/`NextContinuationToken` to EOF and enqueueing matching objects
    /// with RFC 3986 path encoding.
    S3ListV2 {
        bucket_host: String,
        prefix: String,
        allowed_suffixes: Vec<String>,
    },
    /// Polite, rate-governed HTML index crawl separating horizontal same-path pagination (depth 0
    /// to EOF) from vertical child link depth (`max_depth`), persisting each fetched index/detail
    /// page via `BlobStore` + `http/governing` (with HTTP conditional GET `304` + ordered revision
    /// lineage on content change) and enqueueing every attachment link matching
    /// `attachment_path_prefixes` (regardless of file extension/media type) or reached at
    /// `max_depth` with referring-page provenance. Fails closed on HTTP `403`/`429`.
    HtmlIndex {
        index_url: String,
        allowed_hosts: Vec<String>,
        allowed_path_prefixes: Vec<String>,
        attachment_path_prefixes: Vec<String>,
        max_depth: u8,
    },
}

/// Declarative governing-document archive root specification inside [`FeedManifestSpec`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoverningRootSpec {
    pub name: String,
    pub kind: GoverningRootKind,
    /// Recheck interval in poll cycles (`poll_interval_secs * every_n_cycles`; minimum 1).
    pub every_n_cycles: u64,
    /// Polite minimum pause in milliseconds between sequential page/index HTTP requests.
    pub min_interval_ms: u64,
}

/// Complete declarative venue feed & discovery manifest loaded from `rows/sources/<origin>.json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedManifestSpec {
    /// Shared across all unauthenticated control messages, separately from connection upgrades.
    pub unauthenticated_ws_messages_per_sec: Option<u32>,
    pub rest_host: Option<String>,
    pub public_rest_host: Option<String>,
    pub poll_interval_secs: u64,
    pub rest_endpoints: Vec<RestEndpointSpec>,
    pub ws_streams: Vec<WsStreamSpec>,
    pub brokerage_session: Option<BrokerageSessionSpec>,
    pub governing_roots: Vec<GoverningRootSpec>,
    pub ntp_servers: Vec<NtpServerSpec>,
}

/// An NTP server a recorder reads its clock offset from, inside [`FeedManifestSpec`]. The port
/// is the protocol's own.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NtpServerSpec {
    /// The channel the server's replies are recorded on.
    pub channel: String,
    pub host: String,
}

/// A listing selector and, for a subaccount, the exact keeper statement
/// that must name its role. Primary accounts use the authenticated identity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccountRoute {
    pub listings: TermScope,
    pub subaccount: Option<AccountRole>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccountRole {
    pub registry: String,
    pub code: String,
    pub field: String,
    pub value: String,
}

/// Either an authenticated remote host mapping, or the exact issuer entity
/// code on the retained statement for a currently managed account.
/// No account spelling, balance size or local port identifies a domain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapitalEnvironmentSpec {
    pub account_routes: Vec<AccountRoute>,
    pub statement_entity: Option<String>,
    pub hosts: BTreeMap<String, String>,
    pub domain: String,
}

/// Orthogonal MECE rule carried by one [`VenueTermRecord`].
#[derive(Clone, PartialEq, Eq)]
pub enum VenueTermRule {
    PostingFormula(PostingFormulaSpec),
    FeeFormula(FeeFormulaSpec),
    OrderFeeFold(OrderFeeFoldSpec),
    Rebate(RebateSpec),
    BalancePrecision { asset: String, quantum: PosQ },
    LeastFill { quantum: PosQ },
    PriceTick { quantum: PosQ },
    /// A separately published product schedule with its own scope and revisions.
    TradingClose {
        field: String,
        fixing_underlier: Option<String>,
    },
    ContractSpec(ContractSpecRule),
    OrderEndpoints(OrderEndpointConfig),
    RateQuota(RateQuotaSpec),
    SharedBookMirror(SharedBookMirrorRule),
    CashHistoryStreams(CashHistorySpec),
    FeedManifest(FeedManifestSpec),
    CapitalEnvironment(CapitalEnvironmentSpec),
    TransferEndpoint(TransferEndpointSpec),
    ConversionEndpoint(Box<ConversionEndpointSpec>),
    RestingReward(Box<RestingRewardSpec>),
}

/// A published posting law evaluated on named, independently recorded occurrence values.
/// The declaration's normal provenance, time window and listing scope govern applicability.
#[derive(Clone, PartialEq, Eq)]
pub struct PostingFormulaSpec {
    pub posting_kind: String,
    pub inputs: Vec<String>,
    pub expression: ScalarExpr<usize>,
}

/// One source-attributed, effective-dated venue term record folded into [`crate::View`].
#[derive(Clone, PartialEq, Eq)]
pub struct VenueTermRecord {
    pub id: String,
    pub origin: String,
    pub effective_from: Option<UtcInstant>,
    pub effective_until: Option<UtcInstant>,
    pub provenance: Vec<TermCitation>,
    pub why: String,
    pub scope: TermScope,
    pub rule: VenueTermRule,
}

impl VenueTermRecord {
    /// The contract and each independently cited step from publisher to fixing.
    pub fn contract_citations(&self) -> impl Iterator<Item = &TermCitation> {
        let observation = if let VenueTermRule::ContractSpec(spec) = &self.rule {
            spec.measured.as_ref()
                .and_then(|rule| rule.observation.as_ref())
        } else {
            None
        };
        self.provenance.iter().chain(observation.into_iter().flat_map(|term| {
            term.provenance.iter().chain(term.operators.iter().flat_map(|op| &op.provenance))
        }))
    }
}

/// Result of checking a `(method, target)` against a venue's active `OrderEndpoints` terms in `View`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EndpointDecision {
    AllowedSubmit,
    AllowedCancel,
    Denied,
}

/// Fully resolved, venue-agnostic economic and execution terms for one `(origin, account, listing)`
/// evaluated at a specific `UtcInstant`, combining live payload parameters with active document terms
/// from [`crate::View`].
#[derive(Clone, PartialEq, Eq)]
pub struct ResolvedVenueTerms {
    pub origin: String,
    pub is_binary: bool,
    pub short_unbounded: bool,
    pub admits_sell: bool,
    /// Absent for an uncapped cash award or physical delivery.
    pub full_payout: Option<Q>,
    pub measured: Option<Box<MeasuredAward>>,
    pub conditions: OrderConditions,
    pub contract_size: Q,
    pub least_fill: PosQ,
    /// One step every price the listing admits is a multiple of: the listing's price_tick.
    pub price_tick: PosQ,
    /// The venue's price bands, where the listing states them (Kalshi's price_ranges: "Use this
    /// to determine valid order prices rather than hardcoding a tick size"); none where it
    /// states one step for every price.
    pub price_bands: Vec<PriceBand>,
    pub balance_grid: PosQ,
    /// A missing or invalid rule excludes any mode capable of taking.
    pub taker_fee: Result<FeeSchedule, &'static str>,
    pub maker_fee: Option<FeeSchedule>,
    /// Failure of the active maker rule, relevant only to orders that can rest.
    pub maker_error: Option<&'static str>,
    pub order_fold: OrderFeeFoldSpec,
    pub taker_rebate: Option<RebateSpec>,
    pub flat_ticket_fee: Q,
    pub taker_rate: Q,
    pub maker_rate: Option<Q>,
    pub taker_trade_rounding: Option<(Rounding, PosQ)>,
    pub maker_trade_rounding: Option<(Rounding, PosQ)>,
    pub term_ids_used: Vec<String>,
    /// Selected formulas and rebates. All other dependencies are common.
    pub fee_term_roles: BTreeMap<String, TermRole>,
}

/// One band of a listing's price grid as the venue states it: prices from `start` through `end`
/// move in steps of `step`.
#[derive(Clone, PartialEq, Eq)]
pub struct PriceBand {
    pub start: Q,
    pub end: Q,
    pub step: PosQ,
}

impl ResolvedVenueTerms {
    /// The fee schedules a fill of `role` may have been charged by, each with its per-trade
    /// rounding: the taker's or the maker's, or, where the venue states no role, both.
    pub fn role_schedules(
        &self,
        role: Option<TermRole>,
    ) -> Vec<(&FeeSchedule, &Option<(Rounding, PosQ)>)> {
        let taker = self.taker_fee.iter()
            .map(|fee| (fee, &self.taker_trade_rounding));
        let maker = self
            .maker_fee
            .as_ref()
            .map(|fee| (fee, &self.maker_trade_rounding));
        match role {
            Some(TermRole::Taker) => taker.collect(),
            Some(TermRole::Maker) => maker.into_iter().collect(),
            None => taker.chain(maker).collect(),
        }
    }

    /// The step a price at `price` is held to: that of the band the venue states for it, where it
    /// states bands, and the listing's price_tick where it states none. A price no stated band
    /// holds has no step: it is off the grid.
    pub fn tick_at(&self, price: &Q) -> Option<PosQ> {
        if self.price_bands.is_empty() {
            return Some(self.price_tick.clone());
        }
        self.price_bands
            .iter()
            .find(|band| !price.sub(&band.start).is_negative() && !band.end.sub(price).is_negative())
            .map(|band| band.step.clone())
    }

    /// The finest step any price of the listing moves in: the least band step where the listing
    /// states bands, its price_tick where it states none. An order's fills can land in any band
    /// its limit reaches (a buy at 0.83 on a tapered market can fill at 0.095), so the grid of
    /// its fill prices, and with it the per-fill rounding in its worst-case debit, is this step.
    pub fn finest_tick(&self) -> PosQ {
        let mut finest = self.price_tick.clone();
        for band in &self.price_bands {
            if matches!(band.step.to_q().compare(&finest.to_q()), exact::num::Cmp::Less) {
                finest = band.step.clone();
            }
        }
        finest
    }

    fn reachable_fees(
        &self,
        immediate: bool,
        post_only: bool,
    ) -> Result<impl Iterator<Item = (TermRole, &FeeSchedule)> + Clone, &'static str> {
        if immediate && post_only {
            return Err("incompatible_execution_mode");
        }
        let taker = if post_only {
            None
        } else {
            Some((TermRole::Taker, self.taker_fee.as_ref().map_err(|&reason| reason)?))
        };
        let maker = if immediate {
            None
        } else {
            if let Some(error) = self.maker_error {
                return Err(error);
            }
            let schedule = self.maker_fee.as_ref().ok_or("missing_maker_fee_term")?;
            Some((TermRole::Maker, schedule))
        };
        Ok(taker.into_iter().chain(maker))
    }

    pub fn require_fees(&self, immediate: bool, post_only: bool) -> Result<(), &'static str> {
        self.reachable_fees(immediate, post_only).map(|_| ())
    }

    pub fn fee_schedules(
        &self,
        immediate: bool,
        post_only: bool,
    ) -> Result<Vec<FeeSchedule>, &'static str> {
        Ok(self
            .reachable_fees(immediate, post_only)?
            .map(|(_, schedule)| schedule.clone())
            .collect())
    }

    /// Keep common terms and the formulas and rebates used by this wire.
    pub fn reachable_term_ids(
        &self,
        immediate: bool,
        post_only: bool,
    ) -> Result<Vec<String>, &'static str> {
        let fees = self.reachable_fees(immediate, post_only)?;
        Ok(self
            .term_ids_used
            .iter()
            .filter(|id| {
                self.fee_term_roles
                    .get(*id)
                    .is_none_or(|required| fees.clone().any(|(role, _)| role == *required))
            })
            .cloned()
            .collect())
    }

    /// A physical delivery has no cash award. In particular the contract
    /// size alone cannot establish either a payoff or a collateral cap.
    pub fn cash_claim(&self) -> bool {
        self.is_binary || self.measured.is_some()
    }

    pub fn award_funding(&self) -> Result<exact::funding::AwardFunding, &'static str> {
        use exact::funding::AwardFunding;
        if self.is_binary {
            return Ok(AwardFunding::Complement { full: self.binary_unit()?.clone() });
        }
        let law = self.measured.as_ref().ok_or("missing_paid_award")?;
        if self.short_unbounded != law.upper.is_none()
            || law.upper != self.full_payout
            || !matches!(
                self.order_fold,
                OrderFeeFoldSpec::PerFill | OrderFeeFoldSpec::PerFillNetted
            )
        {
            return Err("incompatible_paid_award_terms");
        }
        Ok(AwardFunding::Premium { multiplier: self.contract_size.clone() })
    }

    /// Whether the venue nets quote-denominated spot-sale fees directly from fill proceeds.
    pub fn fee_netted(&self) -> bool {
        matches!(self.order_fold, OrderFeeFoldSpec::PerFillNetted)
    }

    /// Only complementary orders can be funded at F - price.
    pub fn binary_unit(&self) -> Result<&Q, &'static str> {
        self.full_payout.as_ref()
            .filter(|_| self.is_binary && !self.short_unbounded)
            .ok_or("missing_binary_unit")
    }

    pub fn fill_fee(&self, schedule: &FeeSchedule, lots: &Q, price: &Q) -> exact::opt::Opt<Q> {
        if self.is_binary {
            let Ok(full) = self.binary_unit() else {
                return exact::opt::Opt::None;
            };
            exact::fees::fill_fee(schedule, lots, price, full)
        } else {
            exact::funding::spot_fill_fee(schedule, lots, &self.contract_size, price)
        }
    }

    /// What a paid-in-full order on this listing holds from the moment it is sent, by
    /// `exact::funding::spot`'s law (refined in lean/SemArb/Realization/Spot.lean): the order
    /// counts the listing's contracts, each contract delivers `contract_size` units of base, a
    /// per-contract fee is charged on contracts and a notional one on the units delivered, and
    /// every least fill rounds up onto the balance grid. The order boundary and the desk both
    /// price an order by it.
    pub fn spot_reserve(
        &self,
        side: exact::schema::Side,
        quantity: &Q,
        limit: &Q,
        schedules: &[FeeSchedule],
        max_fill_price: &Opt<Q>,
    ) -> Opt<exact::funding::SpotReserve> {
        let order = exact::funding::OrderSpec {
            side,
            quantity: quantity.clone(),
            limit: limit.clone(),
            least_fill: self.least_fill.clone(),
            price_tick: self.price_tick.clone(),
        };
        exact::funding::spot_reserve(
            &order,
            &self.contract_size,
            schedules,
            &self.balance_grid,
            max_fill_price,
            self.fee_netted(),
        )
    }
}

/// Convert a nanosecond Unix UTC timestamp (`u64`) into an exact `UtcInstant`.
pub fn utc_from_wall_ns(wall_ns: u64) -> UtcInstant {
    let ticks = match PosMag::from_u64(wall_ns) {
        Some(pm) => Int::Of {
            sign: Sign::Pos,
            mag: pm,
        },
        None => Int::Zero,
    };
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", b"host_utc")),
        ticks,
        Precision::of(PosMag::one()),
    )
}

/// Exact half-open `[effective_from, effective_until)` activity check at `at`.
pub fn is_term_active_at(record: &VenueTermRecord, at: &UtcInstant) -> bool {
    let after_start = match &record.effective_from {
        None => true,
        Some(from) => !matches!(at.ticks_ns().compare(from.ticks_ns()), Cmp::Less),
    };
    let before_end = match &record.effective_until {
        None => true,
        Some(until) => matches!(at.ticks_ns().compare(until.ticks_ns()), Cmp::Less),
    };
    after_start && before_end
}

/// Check whether `scope` matches `(role, ctx)`, returning specificity (`when.len()`) on match.
pub fn scope_specificity(
    scope: &TermScope,
    role: Option<TermRole>,
    ctx: &BTreeMap<String, String>,
) -> Option<usize> {
    if scope.role != role {
        return None;
    }
    for cond in &scope.when {
        let actual = ctx.get(&cond.term)?;
        if !cond.values.iter().any(|v| v == actual) {
            return None;
        }
    }
    Some(scope.when.len())
}

/// Build the exact matching context from a resolved listing's symbolic parameters (quantities and
/// flags) plus explicit caller/order tags and `listing_code`.
pub fn build_term_context(
    listing_code: &str,
    listing: Option<&Listing>,
    extra_tags: &[(String, String)],
) -> BTreeMap<String, String> {
    matching_term_context(listing_code, listing, extra_tags, |_| true)
}

/// All symbolic scope fields in declaration order, including repeated names.
/// The last value of a name overrides earlier values and the default listing code.
pub fn symbolic_fields(listing: &Listing) -> impl DoubleEndedIterator<Item = (Cow<'_, str>, Cow<'_, str>)> {
    symbolic_fields_where(listing, |_| true)
}

fn symbolic_fields_where<'a>(
    listing: &'a Listing,
    accept: impl Fn(&str) -> bool + 'a,
) -> impl DoubleEndedIterator<Item = (Cow<'a, str>, Cow<'a, str>)> {
    listing.params.iter().filter_map(move |p| {
        let symbol = || {
            let key = String::from_utf8_lossy(p.quantity.id().code());
            accept(&key).then_some(key)
        };
        match &p.value {
            ParamValue::Quantity { quantity } => {
                Some((symbol()?, String::from_utf8_lossy(quantity.id().code())))
            }
            ParamValue::Flag { value } => {
                Some((symbol()?, Cow::Borrowed(if *value { "true" } else { "false" })))
            }
            ParamValue::Scalar { .. }
            | ParamValue::Instant { .. }
            | ParamValue::Asset { .. }
            | ParamValue::Legs { .. }
            | ParamValue::Agreement { .. }
            | ParamValue::Source { .. }
            | ParamValue::Inline { .. } => None,
        }
    })
}

/// Project the symbolic context onto the names actually used by a set of
/// predicates, retaining all occurrences in the original override order.
pub(crate) fn matching_term_context(
    listing_code: &str,
    listing: Option<&Listing>,
    extra_tags: &[(String, String)],
    accept: impl Fn(&str) -> bool,
) -> BTreeMap<String, String> {
    let mut ctx = BTreeMap::new();
    if accept("listing_code") {
        ctx.insert("listing_code".to_owned(), listing_code.to_owned());
    }
    if let Some(l) = listing {
        for (name, value) in symbolic_fields_where(l, &accept) {
            ctx.insert(name.into_owned(), value.into_owned());
        }
    }
    for (k, v) in extra_tags {
        if accept(k) {
            ctx.insert(k.clone(), v.clone());
        }
    }
    ctx
}

/// Maximum order-level rounding slack for a cumulative-cap fold (`quantum / 2` for half-rounding,
/// `quantum` for ceiling, `0` for floor).
pub fn cumulative_rounding_slack(rounding: Rounding, quantum: &PosQ) -> Q {
    match rounding {
        Rounding::HalfEven | Rounding::HalfUp => {
            let two = PosQ::whole(PosMag::from_u64(2).expect("2 != 0"));
            quantum.to_q().over(Sign::Pos, &two)
        }
        Rounding::Up => quantum.to_q(),
        Rounding::Down => Q::zero(),
    }
}

fn valid_id_segment(seg: &str) -> bool {
    !seg.is_empty()
        && seg != "."
        && seg != ".."
        && seg
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b == b'.')
}

fn target_has_forbidden_money_movement_segment(target: &str) -> bool {
    if target.is_empty()
        || target
            .bytes()
            .any(|b| matches!(b, b'\r' | b'\n' | b'?' | b'#' | b' ' | b'\t'))
    {
        return true;
    }
    if target.split('/').any(|s| s == "." || s == "..") {
        return true;
    }
    let lower = target.to_ascii_lowercase();
    for seg in lower.split(['/', '-', '_']) {
        if matches!(
            seg,
            "withdraw"
                | "withdrawal"
                | "withdrawals"
                | "transfer"
                | "transfers"
                | "deposit"
                | "deposits"
                | "payout"
                | "payouts"
                | "bank"
                | "ach"
                | "wire"
                | "wallet"
                | "wallets"
                | "send"
                | "crypto"
        ) {
            return true;
        }
    }
    false
}

fn valid_query_value(val: &str) -> bool {
    !val.is_empty()
        && val
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

/// Exact segment-by-segment match of a wire `target` path (and optional allowlisted query string)
/// against a declared [`OrderEndpointRule`] of an endpoint reached over `transport`. Rejects any
/// forbidden money-movement segment, path traversal, control char, or undeclared query parameter.
pub fn endpoint_rule_matches(
    rule: &OrderEndpointRule,
    target: &str,
    transport: OrderTransport,
) -> bool {
    if target
        .bytes()
        .any(|b| matches!(b, b'\r' | b'\n' | b'#' | b' ' | b'\t'))
    {
        return false;
    }
    let (path, query_opt) = match target.split_once('?') {
        Some((p, q)) => (p, Some(q)),
        None => (target, None),
    };
    if !endpoint_path_matches(&rule.path, path, transport) {
        return false;
    }
    if let Some(qs) = query_opt {
        if qs.is_empty() || rule.allowed_query_keys.is_empty() {
            return false;
        }
        for pair in qs.split('&') {
            let Some((k, v)) = pair.split_once('=') else {
                return false;
            };
            if !rule.allowed_query_keys.iter().any(|ak| ak == k) || !valid_query_value(v) {
                return false;
            }
        }
    }
    true
}

/// Exact segment-by-segment match of a wire `target` path against a declared `path_template`.
/// An `{id}` segment is what the transport addresses an order by: over HTTP a safe path segment,
/// over a broker session the broker's own identity (IBKR's `perm:<id>` or `api:<client>:<id>`),
/// any printable bytes but `/`.
pub fn endpoint_path_matches(template: &str, target: &str, transport: OrderTransport) -> bool {
    if target_has_forbidden_money_movement_segment(target) {
        return false;
    }
    let t_segs: Vec<&str> = template.split('/').collect();
    let a_segs: Vec<&str> = target.split('/').collect();
    if t_segs.len() != a_segs.len() {
        return false;
    }
    for (ts, asg) in t_segs.iter().zip(a_segs.iter()) {
        let is_param = ts.as_bytes().first() == Some(&b'{')
            && ts.as_bytes().last() == Some(&b'}')
            && ts.len() >= 3;
        if is_param {
            let addressable = match transport {
                OrderTransport::Http1Tls => valid_id_segment(asg),
                OrderTransport::TwsProto => {
                    !asg.is_empty() && asg.bytes().all(|b| b.is_ascii_graphic())
                }
            };
            if !addressable {
                return false;
            }
        } else if ts != asg {
            return false;
        }
    }
    true
}

/// Instantiated fee schedule alongside its resolved scalar rate, optional per-trade rounding, and
/// exact order-level rounding/ticket slack.
pub struct InstantiatedFee {
    pub schedule: FeeSchedule,
    pub rate: Q,
    pub trade_rounding: Option<(Rounding, PosQ)>,
    pub order_slack: Q,
}

fn instantiate_fee_component(
    formula: &FeeFormulaSpec,
    balance_grid: &PosQ,
    resolve_rate: &dyn Fn(&RateSource) -> Result<Q, &'static str>,
) -> Result<(FeeComponent, Q, Q), &'static str> {
    match formula {
        FeeFormulaSpec::Zero => Ok((FeeComponent::Zero, Q::zero(), Q::zero())),
        FeeFormulaSpec::Quadratic {
            rate,
            trade_rounding,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            if resolved.is_zero() {
                return Ok((FeeComponent::Zero, Q::zero(), Q::zero()));
            }
            let (r, q) = match trade_rounding {
                Some((r, q)) => (*r, q.clone()),
                None => (Rounding::Up, balance_grid.clone()),
            };
            Ok((
                FeeComponent::Quadratic {
                    rate: resolved.clone(),
                    rounding: r,
                    quantum: q,
                },
                resolved,
                Q::zero(),
            ))
        }
        FeeFormulaSpec::Notional {
            rate,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok((
                FeeComponent::Notional {
                    rate: resolved.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                resolved,
                Q::zero(),
            ))
        }
        FeeFormulaSpec::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok((
                FeeComponent::PerContract {
                    rate: resolved.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                resolved,
                Q::zero(),
            ))
        }
        FeeFormulaSpec::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() || min_fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok((
                FeeComponent::MinTicketPerContract {
                    rate: resolved.clone(),
                    min_fee: min_fee.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                resolved,
                min_fee.clone(),
            ))
        }
        FeeFormulaSpec::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() || min_fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok((
                FeeComponent::MinTicketNotional {
                    rate: resolved.clone(),
                    min_fee: min_fee.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                resolved,
                min_fee.clone(),
            ))
        }
        FeeFormulaSpec::FlatTicket { fee } => {
            if fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok((FeeComponent::FlatTicket { fee: fee.clone() }, fee.clone(), fee.clone()))
        }
        FeeFormulaSpec::Sum { .. } => Err("nested_composite_fee_formula"),
    }
}

/// Construct a `FeeSchedule` and its resolved scalar rate + optional trade rounding from a
/// [`FeeFormulaSpec`], [`OrderFeeFoldSpec`], `balance_grid`, and optional active [`RebateSpec`].
#[allow(clippy::too_many_arguments)]
pub fn instantiate_fee_schedule(
    formula: &FeeFormulaSpec,
    fold: &OrderFeeFoldSpec,
    balance_grid: &PosQ,
    rebate: Option<&RebateSpec>,
    resolve_rate: &dyn Fn(&RateSource) -> Result<Q, &'static str>,
) -> Result<InstantiatedFee, &'static str> {
    let rebate_rate = match rebate {
        Some(r) => r.rate.clone(),
        None => Q::zero(),
    };
    match formula {
        FeeFormulaSpec::Zero => Ok(InstantiatedFee {
            schedule: FeeSchedule::Zero,
            rate: Q::zero(),
            trade_rounding: None,
            order_slack: Q::zero(),
        }),
        FeeFormulaSpec::Quadratic {
            rate,
            trade_rounding,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            if resolved.is_zero() {
                return Ok(InstantiatedFee {
                    schedule: FeeSchedule::Zero,
                    rate: Q::zero(),
                    trade_rounding: trade_rounding.clone(),
                    order_slack: Q::zero(),
                });
            }
            match fold {
                OrderFeeFoldSpec::CumulativeCap {
                    rounding, quantum, ..
                } => {
                    let slack = cumulative_rounding_slack(*rounding, quantum);
                    Ok(InstantiatedFee {
                        schedule: FeeSchedule::QuadraticCumulative {
                            rate: resolved.clone(),
                            rounding: *rounding,
                            quantum: quantum.clone(),
                            rebate_rate,
                        },
                        rate: resolved,
                        trade_rounding: Some((*rounding, quantum.clone())),
                        order_slack: slack,
                    })
                }
                OrderFeeFoldSpec::FeeAccumulator => {
                    let Some((_, trade_q)) = trade_rounding else {
                        return Err("missing_venue_trade_quantum");
                    };
                    let slack = balance_grid.to_q().add(&trade_q.to_q());
                    Ok(InstantiatedFee {
                        schedule: FeeSchedule::QuadraticAccumulator {
                            rate: resolved.clone(),
                            trade_quantum: trade_q.clone(),
                            balance_precision: balance_grid.clone(),
                        },
                        rate: resolved,
                        trade_rounding: trade_rounding.clone(),
                        order_slack: slack,
                    })
                }
                OrderFeeFoldSpec::PerFill | OrderFeeFoldSpec::PerFillNetted => {
                    let (r, q) = match trade_rounding {
                        Some((r, q)) => (*r, q.clone()),
                        None => (Rounding::Up, balance_grid.clone()),
                    };
                    Ok(InstantiatedFee {
                        schedule: FeeSchedule::Quadratic {
                            rate: resolved.clone(),
                            rounding: r,
                            quantum: q.clone(),
                        },
                        rate: resolved,
                        trade_rounding: Some((r, q)),
                        order_slack: Q::zero(),
                    })
                }
            }
        }
        FeeFormulaSpec::Notional {
            rate,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::Notional {
                    rate: resolved.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                rate: resolved,
                trade_rounding: Some((*rounding, quantum.clone())),
                order_slack: Q::zero(),
            })
        }
        FeeFormulaSpec::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::PerContract {
                    rate: resolved.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                rate: resolved,
                trade_rounding: Some((*rounding, quantum.clone())),
                order_slack: Q::zero(),
            })
        }
        FeeFormulaSpec::MinTicketPerContract {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() || min_fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::MinTicketPerContract {
                    rate: resolved.clone(),
                    min_fee: min_fee.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                rate: resolved,
                trade_rounding: Some((*rounding, quantum.clone())),
                order_slack: min_fee.clone(),
            })
        }
        FeeFormulaSpec::MinTicketNotional {
            rate,
            min_fee,
            rounding,
            quantum,
        } => {
            let resolved = resolve_rate(rate)?;
            if resolved.is_negative() || min_fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::MinTicketNotional {
                    rate: resolved.clone(),
                    min_fee: min_fee.clone(),
                    rounding: *rounding,
                    quantum: quantum.clone(),
                },
                rate: resolved,
                trade_rounding: Some((*rounding, quantum.clone())),
                order_slack: min_fee.clone(),
            })
        }
        FeeFormulaSpec::FlatTicket { fee } => {
            if fee.is_negative() {
                return Err("invalid_venue_fee_rate");
            }
            Ok(InstantiatedFee {
                schedule: FeeSchedule::FlatTicket { fee: fee.clone() },
                rate: fee.clone(),
                trade_rounding: None,
                order_slack: fee.clone(),
            })
        }
        FeeFormulaSpec::Sum { parts, rounding } => {
            if !matches!(
                fold,
                OrderFeeFoldSpec::PerFill | OrderFeeFoldSpec::PerFillNetted
            ) {
                return Err("unsupported_composite_fee_fold");
            }
            if parts.is_empty() {
                return Err("empty_composite_fee_formula");
            }
            let mut compiled = Vec::with_capacity(parts.len());
            let mut total_rate = Q::zero();
            let mut total_slack = Q::zero();
            for part in parts {
                let (comp, rate, slack) =
                    instantiate_fee_component(part, balance_grid, resolve_rate)?;
                compiled.push(comp);
                total_rate = total_rate.add(&rate);
                total_slack = total_slack.add(&slack);
            }
            let outer = match rounding {
                Some((r, q)) => Opt::Some {
                    value: FeeRounding {
                        rounding: *r,
                        quantum: q.clone(),
                    },
                },
                None => Opt::None,
            };
            Ok(InstantiatedFee {
                schedule: FeeSchedule::Composite {
                    parts: compiled,
                    rounding: outer,
                },
                rate: total_rate,
                trade_rounding: rounding.clone(),
                order_slack: total_slack,
            })
        }
    }
}

/// Convert `Mag` to `u64` when small (utility for timestamp construction).
pub fn utc_instant_from_ns_i64(ns: i64) -> UtcInstant {
    let ticks = if ns == 0 {
        Int::Zero
    } else if ns > 0 {
        let m = u64::try_from(ns).expect("positive i64 fits u64");
        Int::Of {
            sign: Sign::Pos,
            mag: PosMag::from_u64(m).expect("non-zero"),
        }
    } else {
        let abs_u = ns.unsigned_abs();
        Int::Of {
            sign: Sign::Neg,
            mag: PosMag::from_u64(abs_u).expect("non-zero"),
        }
    };
    let _ = Mag::zero();
    UtcInstant::on(
        Clock::of(Scoped::of(b"clock", b"utc")),
        ticks,
        Precision::of(PosMag::one()),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    use exact::name::{Agreement, Quantity, Source};
    use exact::schema::{Digest, Param};

    /// A cancel addresses the order by what its transport names it by: a path segment over HTTP,
    /// the broker's own identity over a broker session, never a second segment.
    #[test]
    fn an_order_id_segment_is_what_its_transport_addresses_an_order_by() {
        let tws = OrderTransport::TwsProto;
        let http = OrderTransport::Http1Tls;
        assert!(endpoint_path_matches("CancelOrder/{id}", "CancelOrder/perm:1424935701", tws));
        assert!(endpoint_path_matches("CancelOrder/{id}", "CancelOrder/api:8720:1", tws));
        assert!(!endpoint_path_matches("CancelOrder/{id}", "CancelOrder/perm:1424935701", http));
        assert!(!endpoint_path_matches("CancelOrder/{id}", "CancelOrder/perm:1/2", tws));
        assert!(!endpoint_path_matches("CancelOrder/{id}", "CancelOrder/", tws));
        assert!(endpoint_path_matches("orders/{id}", "orders/01a23b8a-ff", http));
    }

    fn key(registry: &str, code: &str) -> crate::Key {
        (registry.as_bytes().to_vec(), code.as_bytes().to_vec())
    }

    fn listing(params: Vec<(&str, ParamValue)>) -> Listing {
        Listing {
            agreement: Agreement::of(Scoped::of(b"test market", b"listing")),
            constituting_source: Source::of(Scoped::of(b"test source", b"rulebook")),
            params: params
                .into_iter()
                .map(|(code, value)| Param {
                    quantity: Quantity::of(Scoped::of(b"term", code.as_bytes())),
                    value,
                })
                .collect(),
            legs: vec![],
            records: vec![],
            obligations: vec![],
        }
    }

    fn citation(document: &[u8], passage: &str) -> TermCitation {
        TermCitation {
            version: SourceVersion {
                source: Source::of(Scoped::of(b"governing-document", document)),
                // classified(wire_fact): a SHA-256 digest is 32 bytes
                digest: Digest::from_bytes(&[0; 32]).expect("32 bytes"),
            },
            file: String::from_utf8_lossy(document).into_owned(),
            from: passage.to_owned(),
            through: passage.to_owned(),
            cells: None,
        }
    }

    /// A venue's term for a statistic over a window ending at the listing's own instant, citing
    /// `document`.
    fn term(document: &[u8], statistic: &str) -> ObservationTerm {
        ObservationTerm {
            series: SeriesBound::Stated(PublishedSeries {
                publisher: key("publisher", "cfbenchmarks"),
                id: "BRTI".to_owned(),
            }),
            provenance: vec![citation(document, "CF Benchmarks' Bitcoin Real-Time Index")],
            operators: vec![
                DeclaredOperator {
                    op: key("operator", "window"),
                    params: BTreeMap::from([
                        (key("parameter", "end"), Bound::FromListing(key("term", "observed_at"))),
                        (
                            key("parameter", "seconds"),
                            Bound::Value(ParamValue::Scalar { value: Q::one() }),
                        ),
                    ]),
                    provenance: vec![citation(document, "the sixty seconds before")],
                },
                DeclaredOperator {
                    op: key("operator", statistic),
                    params: BTreeMap::new(),
                    provenance: vec![citation(document, statistic)],
                },
            ],
        }
    }

    /// One observation is one fixing whoever states it; a different operator or a different
    /// listing instant is a different observation; and a binding the listing leaves unstated,
    /// or states twice differently, is refused rather than filled.
    #[test]
    fn a_fixing_is_its_term_filled_for_the_listing() {
        let at = |ns| ParamValue::Instant { value: utc_from_wall_ns(ns) };
        let first = listing(vec![("observed_at", at(1))]);
        let later = listing(vec![("observed_at", at(u64::MAX))]);
        let mean = term(b"kalshi-rulebook", "mean");
        let fixed = mean.fix(&first).expect("bound");
        // Another venue's text for the same observation, cited to its own passages.
        assert!(term(b"pmus-rulebook", "mean").fix(&first) == Ok(fixed.clone()));
        // The same series and window, another statistic: another observation.
        assert!(term(b"pmus-rulebook", "trimmed_mean").fix(&first).expect("bound") != fixed);
        // The same term at another instant: another observation.
        assert!(mean.fix(&later).expect("bound") != fixed);
        assert!(matches!(
            mean.fix(&listing(vec![])),
            Err("unstated_observation_binding")
        ));
        assert!(matches!(
            mean.fix(&listing(vec![("observed_at", at(1)), ("observed_at", at(u64::MAX))])),
            Err("conflicting_observation_binding")
        ));
        // Stated twice alike is stated once.
        assert!(mean.fix(&listing(vec![("observed_at", at(1)), ("observed_at", at(1))])) == Ok(fixed.clone()));

        // A term whose listings name the index: the listing naming BRTI pays on the observation
        // the term naming BRTI states, and one naming another index on another observation.
        let index = |code: &str| ParamValue::Quantity {
            quantity: exact::name::Quantity::of(exact::name::Scoped::of(b"pmus index_symbol", code.as_bytes())),
        };
        let mut named = term(b"pmus-rulebook", "mean");
        named.series = SeriesBound::FromListing {
            publisher: key("publisher", "cfbenchmarks"),
            parameter: key("term", "index_symbol"),
        };
        let brti = listing(vec![("observed_at", at(1)), ("index_symbol", index("BRTI"))]);
        assert!(named.fix(&brti) == Ok(fixed.clone()));
        let eth = listing(vec![("observed_at", at(1)), ("index_symbol", index("ETHUSD_RTI"))]);
        assert!(named.fix(&eth).expect("bound").series.id == "ETHUSD_RTI");
        assert!(named.fix(&eth).expect("bound") != fixed);
        // Adversarial: unnamed, named twice differently, named as a number or as nothing.
        assert!(matches!(named.fix(&first), Err("unstated_observation_binding")));
        let twice = listing(vec![("observed_at", at(1)), ("index_symbol", index("BRTI")), ("index_symbol", index("ETHUSD_RTI"))]);
        assert!(matches!(named.fix(&twice), Err("conflicting_observation_binding")));
        let number = listing(vec![("observed_at", at(1)), ("index_symbol", ParamValue::Scalar { value: Q::one() })]);
        assert!(matches!(named.fix(&number), Err("nonsymbolic_observation_series")));
        let empty = listing(vec![("observed_at", at(1)), ("index_symbol", index(""))]);
        assert!(matches!(named.fix(&empty), Err("unstated_observation_binding")));
    }
}
