//! What a product pays, and what positions on its listings are paid in each world the facts allow.
//!
//! A product is what its listings share: what a listing settles on, and what each side of it is
//! paid. It is written once, as its terms state it (`ProductWritten`):
//!
//! - its parameters, by name: what a listing fills in (a threshold, a period, a deadline), which
//!   the venue's statement of the listing says on the tape;
//! - its constants, each an amount of an asset per contract, with the passages that state it;
//! - the asset its sides are paid in, per contract;
//! - its bases (`BasisWritten`), in their order of precedence: a listing is paid on the first basis
//!   whose condition (`When`) holds, and where none holds its payout is unresolved and no cash is
//!   owed. Each basis says what fixes the payout (`Fixes`), when the cash is owed once it is fixed
//!   (`Owed`), and the passages that state it;
//! - its forms (`FormWritten`): each a payout criterion a listing may name, as what the holder of
//!   each side is paid, each side its own expression over the settled value, the listing's
//!   parameters and the product's constants (`PayInput`).
//!
//! A condition is on facts of the world that any product may name, so two products that turn on
//! one fact read the same fact:
//!
//! - a quantity released: its party first states it for a period, at or before a deadline the
//!   listing names, or ever where it names none;
//! - a quantity unreleased: it does not;
//! - a listing reviewed: its venue exercises its power to determine the listing's outcome or what
//!   each side of it is paid.
//!
//! A basis fixes one of three things: the forms pay on the value its condition releases; the
//! forms pay on a value the terms fix by other means, which no expression here states; or the
//! origin determines what each side is paid, between a least and a most, the two sides summing to
//! what the terms say they sum to, where they say it.
//!
//! The law has two parts.
//!
//! - **Complement.** A form's sides are complements where holding both pays one total in every
//!   world, whatever the settled value and the parameters (`complement`). It is decided by cases:
//!   each comparison the sides choose by goes either way, and in every assignment of ways the two
//!   sides come to amounts that read only the product's constants. Where every assignment gives
//!   one total, the sides are complements, and that is the total. Where one gives another, or an
//!   amount that reads the world, they are not shown to be, and nothing more is said: an
//!   assignment no world realizes may be the one that differs.
//! - **Worlds.** For positions on listings, `worlds` gives every assignment of the facts they turn
//!   on that the facts allow (`World`). What positions are paid on together is an underlying
//!   (`Underlying`): the first release of one quantity by its party for one period, or one
//!   product's value fixed by other means for one period. A quantity is released at one instant
//!   or never, so the deadlines named of an underlying cut time into intervals: by the first,
//!   between each two, after the last, and never. Where a deadline is not said as an instant the
//!   deadlines cannot be put in order, and every combination of them met and missed is given, each
//!   with the release. Positions on one listing name one deadline at one parameter. For each
//!   listing that some position's product reviews on, whether it is reviewed. In each world each
//!   position is paid on its first basis whose condition holds, or is unresolved, and the world is
//!   cut into cells: per underlying paid on, the intervals its positions' thresholds cut, below
//!   the least, each threshold alone, between each two and above the greatest, so a threshold
//!   where a comparison is strict on one side and not on the other is a cell of its own. In each
//!   cell each position is paid an exact amount, its side of a listing's determination
//!   (`Determination`), or nothing yet; and positions held in any sizes are paid together from a
//!   least to a most, or not yet (`together`).

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::amount::{Inputs, ScalarExpr};
use crate::schema::{Citation, Code, FixBasis};
use crate::instant::UtcInstant;
use crate::num::{Cmp, Mag, PosMag, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::text::{same_bytes, Text};

pub mod measured;

/// What a side's amount reads.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PayInput {
    /// The value the listing settles on.
    Settled,
    /// A parameter of the listing, by its place among its product's.
    Param { at: usize },
    /// A constant of the product, by its place among its constants.
    Constant { at: usize },
}

/// Which of its party's statements of a quantity a basis is paid on.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Release {
    /// The first the party makes for the period. A revision of it is not read.
    First,
}

/// A quantity a condition turns on: what `party` states of `quantity` for the period the
/// listing's parameter at `period` names.
pub struct QuantityRef {
    pub party: Code,
    pub quantity: Code,
    pub period: usize,
}

/// When a basis applies: a condition on facts of the world.
pub enum When {
    /// The quantity is released: its party first states it for the period, at or before the
    /// instant the listing's parameter at `deadline` names, or ever where there is none.
    Released {
        of: QuantityRef,
        deadline: Opt<usize>,
    },
    /// The quantity is not released by the deadline, or ever where there is none.
    Unreleased {
        of: QuantityRef,
        deadline: Opt<usize>,
    },
    /// The listing's venue, `venue`, exercises its power to review the listing's outcome.
    Reviewed { venue: Code },
}

/// What fixes a listing's payout on a basis.
pub enum Fixes {
    /// The forms pay on the value the basis's condition releases, in `release`.
    Released { release: Release },
    /// The forms pay on a value the terms fix by means no expression here states.
    Open,
    /// The origin determines what each side is paid, from `least` to `most`, the two sides
    /// summing to `sum` where the terms say what they sum to. The forms do not pay.
    Pays {
        least: ScalarExpr<PayInput>,
        most: ScalarExpr<PayInput>,
        sum: Opt<ScalarExpr<PayInput>>,
    },
}

/// Which days a bound counts.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Days {
    Calendar,
    Business,
}

/// When the cash is owed once a basis fixes the payout.
#[derive(Clone, PartialEq, Eq)]
pub enum Owed {
    /// By the end of the day `after` days after the payout is fixed, days counted as `days` in
    /// the time zone `zone` (by its IANA name).
    ByEndOfDay { after: Mag, zone: Text, days: Days },
    /// The terms state no bound.
    Unbounded,
}

/// A basis a product's payout may be fixed on: its name among the bases a fix is said to be on,
/// when it applies, what fixes the payout, when the cash is owed, and the passages that state it.
pub struct BasisWritten {
    pub basis: FixBasis,
    pub when: When,
    pub fixes: Fixes,
    pub owed: Owed,
    pub passages: Vec<Citation>,
}

/// A constant of a product: its name, an amount of `asset` per contract, and the passages that
/// state it.
pub struct ConstantWritten {
    pub name: Text,
    pub value: Q,
    pub asset: Code,
    pub passages: Vec<Citation>,
}

/// A form of a product: a payout criterion a listing may name, by its name, as what the holder
/// of each side is paid per contract.
pub struct FormWritten {
    pub name: Text,
    pub yes: ScalarExpr<PayInput>,
    pub no: ScalarExpr<PayInput>,
}

/// A product as its terms state it: its code, its parameters by name, its constants, the asset
/// its sides are paid in, its bases in their order of precedence, its forms, and the passages
/// that state it.
pub struct ProductWritten {
    pub product: Code,
    pub params: Vec<Text>,
    pub constants: Vec<ConstantWritten>,
    pub asset: Code,
    pub bases: Vec<BasisWritten>,
    pub forms: Vec<FormWritten>,
    pub passages: Vec<Citation>,
}

/// The products in force: none said twice, and each as the rules of `first_fault` require.
pub struct Payouts {
    products: Vec<ProductWritten>,
}

/// A rule of what makes written products a set.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Rule {
    /// A product is said twice, or a parameter, a constant, a basis or a form of one.
    SaidTwice,
    /// A product, a constant or a basis cites no passage.
    Uncited,
    /// A product states no form.
    NoForm,
    /// A product's nominal basis is not paid on a released value, or it states none.
    NoNominalRelease,
    /// An amount, or a condition's period or deadline, reads a parameter or a constant its
    /// product does not state.
    PastItsInputs,
    /// A basis's payouts read the settled value, of which an origin's determination is no
    /// function.
    PayoutsReadTheSettled,
    /// A basis is paid on a released value and its condition releases none.
    ReleasedByNoRelease,
}

/// Where written products first break a rule: the product, or a part of it by the product's
/// place and its own, and the rule.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    Product {
        at: usize,
        rule: Rule,
    },
    Param {
        product: usize,
        at: usize,
        rule: Rule,
    },
    Constant {
        product: usize,
        at: usize,
        rule: Rule,
    },
    Basis {
        product: usize,
        at: usize,
        rule: Rule,
    },
    Form {
        product: usize,
        at: usize,
        rule: Rule,
    },
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

fn either(left: bool, right: bool) -> bool {
    if left {
        true
    } else {
        right
    }
}

fn same_code(left: &Code, right: &Code) -> bool {
    let registry = same_bytes(left.registry.bytes(), right.registry.bytes());
    let code = same_bytes(left.code.bytes(), right.code.bytes());
    both(registry, code)
}

/// The first place where something holds, as places are taken in order: the place found so far,
/// or this one where it holds here and none was found before.
fn first_place(found: Opt<usize>, here: bool, at: usize) -> Opt<usize> {
    match found {
        Opt::Some { value } => Opt::Some { value },
        Opt::None => {
            if here {
                Opt::Some { value: at }
            } else {
                Opt::None
            }
        }
    }
}

// What an amount reads.

fn gather_inputs(expr: &ScalarExpr<PayInput>, read: &mut Vec<PayInput>) {
    match expr {
        ScalarExpr::Const { value: _ } => {}
        ScalarExpr::Input { name } => read.push(*name),
        ScalarExpr::Add { a, b } => {
            gather_inputs(a, read);
            gather_inputs(b, read);
        }
        ScalarExpr::Mul { a, b } => {
            gather_inputs(a, read);
            gather_inputs(b, read);
        }
        ScalarExpr::Neg { a } => gather_inputs(a, read),
        ScalarExpr::DivOr { a, b, otherwise } => {
            gather_inputs(a, read);
            gather_inputs(b, read);
            gather_inputs(otherwise, read);
        }
        ScalarExpr::Least { a, b } => {
            gather_inputs(a, read);
            gather_inputs(b, read);
        }
        ScalarExpr::Greatest { a, b } => {
            gather_inputs(a, read);
            gather_inputs(b, read);
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            gather_inputs(a, read);
            gather_inputs(b, read);
            gather_inputs(when_le, read);
            gather_inputs(otherwise, read);
        }
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => gather_inputs(a, read),
    }
}

fn input_within(input: PayInput, params: usize, constants: usize) -> bool {
    match input {
        PayInput::Settled => true,
        PayInput::Param { at } => at < params,
        PayInput::Constant { at } => at < constants,
    }
}

/// Whether an amount reads only parameters and constants its product states.
fn reads_within(expr: &ScalarExpr<PayInput>, params: usize, constants: usize) -> bool {
    let mut read: Vec<PayInput> = Vec::new();
    gather_inputs(expr, &mut read);
    let mut within = true;
    let mut i: usize = 0;
    while i < read.len() {
        let this = input_within(read[i], params, constants);
        within = both(within, this);
        i += 1;
    }
    within
}

fn is_settled(input: PayInput) -> bool {
    match input {
        PayInput::Settled => true,
        PayInput::Param { at: _ } => false,
        PayInput::Constant { at: _ } => false,
    }
}

/// Whether an amount reads the settled value.
fn reads_settled(expr: &ScalarExpr<PayInput>) -> bool {
    let mut read: Vec<PayInput> = Vec::new();
    gather_inputs(expr, &mut read);
    let mut found = false;
    let mut i: usize = 0;
    while i < read.len() {
        let this = is_settled(read[i]);
        found = either(found, this);
        i += 1;
    }
    found
}

// What makes written products a set.

fn or_first(so_far: Option<Fault>, next: Option<Fault>) -> Option<Fault> {
    match so_far {
        Some(fault) => Some(fault),
        None => next,
    }
}

fn product_before(products: &[ProductWritten], before: usize, code: &Code) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_code(&products[j].product, code);
        found = either(found, same);
        j += 1;
    }
    found
}

fn param_before(params: &[Text], before: usize, name: &Text) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_bytes(params[j].bytes(), name.bytes());
        found = either(found, same);
        j += 1;
    }
    found
}

fn constant_before(constants: &[ConstantWritten], before: usize, name: &Text) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_bytes(constants[j].name.bytes(), name.bytes());
        found = either(found, same);
        j += 1;
    }
    found
}

fn basis_before(bases: &[BasisWritten], before: usize, basis: FixBasis) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = bases[j].basis == basis;
        found = either(found, same);
        j += 1;
    }
    found
}

fn form_before(forms: &[FormWritten], before: usize, name: &Text) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_bytes(forms[j].name.bytes(), name.bytes());
        found = either(found, same);
        j += 1;
    }
    found
}

/// Whether a basis is the nominal one and paid on a released value.
fn is_nominal_release(written: &BasisWritten) -> bool {
    match written.basis {
        FixBasis::Nominal => match &written.fixes {
            Fixes::Released { release: _ } => true,
            Fixes::Open => false,
            Fixes::Pays {
                least: _,
                most: _,
                sum: _,
            } => false,
        },
        FixBasis::Fallback => false,
        FixBasis::Review => false,
    }
}

fn has_nominal_release(bases: &[BasisWritten]) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < bases.len() {
        let this = is_nominal_release(&bases[i]);
        found = either(found, this);
        i += 1;
    }
    found
}

/// The rule a product itself breaks, where it breaks one.
fn product_rule(twice: bool, cited: bool, formed: bool, nominal: bool) -> Option<Rule> {
    if twice {
        Some(Rule::SaidTwice)
    } else if !cited {
        Some(Rule::Uncited)
    } else if !formed {
        Some(Rule::NoForm)
    } else if nominal {
        None
    } else {
        Some(Rule::NoNominalRelease)
    }
}

fn param_fault(written: &ProductWritten, product: usize, at: usize) -> Option<Fault> {
    if param_before(&written.params, at, &written.params[at]) {
        Some(Fault::Param {
            product,
            at,
            rule: Rule::SaidTwice,
        })
    } else {
        None
    }
}

fn constant_rule(twice: bool, cited: bool) -> Option<Rule> {
    if twice {
        Some(Rule::SaidTwice)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

fn constant_fault(written: &ProductWritten, product: usize, at: usize) -> Option<Fault> {
    let constant = &written.constants[at];
    let twice = constant_before(&written.constants, at, &constant.name);
    let cited = !constant.passages.is_empty();
    match constant_rule(twice, cited) {
        Some(rule) => Some(Fault::Constant { product, at, rule }),
        None => None,
    }
}

fn deadline_within(deadline: &Opt<usize>, params: usize) -> bool {
    match deadline {
        Opt::None => true,
        Opt::Some { value } => *value < params,
    }
}

/// Whether a condition reads only parameters its product states.
fn when_within(when: &When, params: usize) -> bool {
    match when {
        When::Released { of, deadline } => {
            let period = of.period < params;
            let by_then = deadline_within(deadline, params);
            both(period, by_then)
        }
        When::Unreleased { of, deadline } => {
            let period = of.period < params;
            let by_then = deadline_within(deadline, params);
            both(period, by_then)
        }
        When::Reviewed { venue: _ } => true,
    }
}

fn releases(when: &When) -> bool {
    match when {
        When::Released { of: _, deadline: _ } => true,
        When::Unreleased { of: _, deadline: _ } => false,
        When::Reviewed { venue: _ } => false,
    }
}

/// Whether an amount a determination states reads only its product's parameters and constants,
/// and not the settled value; none where it states no such amount.
fn determined_within(expr: &Opt<ScalarExpr<PayInput>>, params: usize, constants: usize) -> bool {
    match expr {
        Opt::None => true,
        Opt::Some { value } => reads_within(value, params, constants),
    }
}

fn determined_settled(expr: &Opt<ScalarExpr<PayInput>>) -> bool {
    match expr {
        Opt::None => false,
        Opt::Some { value } => reads_settled(value),
    }
}

/// The rule what a basis fixes breaks, where it breaks one.
fn fixes_rule(basis: &BasisWritten, params: usize, constants: usize) -> Option<Rule> {
    match &basis.fixes {
        Fixes::Released { release: _ } => {
            if releases(&basis.when) {
                None
            } else {
                Some(Rule::ReleasedByNoRelease)
            }
        }
        Fixes::Open => None,
        Fixes::Pays { least, most, sum } => {
            let least_within = reads_within(least, params, constants);
            let most_within = reads_within(most, params, constants);
            let sum_within = determined_within(sum, params, constants);
            let least_settled = reads_settled(least);
            let most_settled = reads_settled(most);
            let sum_settled = determined_settled(sum);
            if !both(least_within, both(most_within, sum_within)) {
                Some(Rule::PastItsInputs)
            } else if either(least_settled, either(most_settled, sum_settled)) {
                Some(Rule::PayoutsReadTheSettled)
            } else {
                None
            }
        }
    }
}

/// The rule a basis breaks, where it breaks one: it was said before, cites nothing, reads past its
/// product's inputs, or what it fixes breaks one.
fn basis_rule(twice: bool, cited: bool, within: bool, fixes: Option<Rule>) -> Option<Rule> {
    if twice {
        Some(Rule::SaidTwice)
    } else if !cited {
        Some(Rule::Uncited)
    } else if !within {
        Some(Rule::PastItsInputs)
    } else {
        fixes
    }
}

fn basis_fault(written: &ProductWritten, product: usize, at: usize) -> Option<Fault> {
    let basis = &written.bases[at];
    let twice = basis_before(&written.bases, at, basis.basis);
    let cited = !basis.passages.is_empty();
    let params = written.params.len();
    let within = when_within(&basis.when, params);
    let fixes = fixes_rule(basis, params, written.constants.len());
    match basis_rule(twice, cited, within, fixes) {
        Some(rule) => Some(Fault::Basis { product, at, rule }),
        None => None,
    }
}

/// The rule a form breaks, where it breaks one: it was said before, or reads past its product's
/// inputs.
fn form_rule(twice: bool, within: bool) -> Option<Rule> {
    if twice {
        Some(Rule::SaidTwice)
    } else if within {
        None
    } else {
        Some(Rule::PastItsInputs)
    }
}

fn form_fault(written: &ProductWritten, product: usize, at: usize) -> Option<Fault> {
    let form = &written.forms[at];
    let twice = form_before(&written.forms, at, &form.name);
    let params = written.params.len();
    let constants = written.constants.len();
    let yes_within = reads_within(&form.yes, params, constants);
    let no_within = reads_within(&form.no, params, constants);
    match form_rule(twice, both(yes_within, no_within)) {
        Some(rule) => Some(Fault::Form { product, at, rule }),
        None => None,
    }
}

/// The fault of the product at `at` itself, where it breaks a rule.
fn product_own_fault(at: usize, rule: Option<Rule>) -> Option<Fault> {
    match rule {
        Some(rule) => Some(Fault::Product { at, rule }),
        None => None,
    }
}

/// The first fault of the product at `at`: its own, then its parameters', its constants', its
/// bases' and its forms'.
fn product_fault(products: &[ProductWritten], at: usize) -> Option<Fault> {
    let written = &products[at];
    let twice = product_before(products, at, &written.product);
    let cited = !written.passages.is_empty();
    let formed = !written.forms.is_empty();
    let nominal = has_nominal_release(&written.bases);
    let mut found = product_own_fault(at, product_rule(twice, cited, formed, nominal));
    let mut i: usize = 0;
    while i < written.params.len() {
        found = or_first(found, param_fault(written, at, i));
        i += 1;
    }
    let mut j: usize = 0;
    while j < written.constants.len() {
        found = or_first(found, constant_fault(written, at, j));
        j += 1;
    }
    let mut k: usize = 0;
    while k < written.bases.len() {
        found = or_first(found, basis_fault(written, at, k));
        k += 1;
    }
    let mut l: usize = 0;
    while l < written.forms.len() {
        found = or_first(found, form_fault(written, at, l));
        l += 1;
    }
    found
}

/// The first product of written products that breaks a rule of what makes them a set, in their
/// order, each product's own rules before its parts'. None where they are a set.
pub fn first_fault(products: &[ProductWritten]) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut i: usize = 0;
    while i < products.len() {
        found = or_first(found, product_fault(products, i));
        i += 1;
    }
    found
}

/// These products as the products in force, where they are a set: where none breaks a rule
/// (`first_fault`).
pub fn in_force(products: Vec<ProductWritten>) -> Option<Payouts> {
    match first_fault(&products) {
        Some(_) => None,
        None => Some(Payouts { products }),
    }
}

impl Payouts {
    /// No products: no listing's payout is stated.
    pub fn none() -> Payouts {
        Payouts {
            products: Vec::new(),
        }
    }

    /// The products in force, in the order they were written.
    pub fn products(&self) -> &[ProductWritten] {
        &self.products
    }

    /// The product of this code, where one is in force.
    pub fn product(&self, code: &Code) -> Option<&ProductWritten> {
        let mut found: Opt<usize> = Opt::None;
        let mut i: usize = 0;
        while i < self.products.len() {
            let here = same_code(&self.products[i].product, code);
            found = first_place(found, here, i);
            i += 1;
        }
        product_at(&self.products, found)
    }
}

/// The product at a place among products, where a place was found. It stands outside
/// `impl Payouts`, since inside it the model Aeneas writes reads `none` as `Payouts::none`.
fn product_at(products: &[ProductWritten], found: Opt<usize>) -> Option<&ProductWritten> {
    match found {
        Opt::Some { value } => Some(&products[value]),
        Opt::None => None,
    }
}

// The law.

/// What the tape says of a listing's parameter: a number, a text (a period, as its venue writes
/// it), an instant (a deadline), or nothing.
#[derive(Clone, PartialEq, Eq)]
pub enum Said {
    Number { value: Q },
    Text { value: Text },
    Instant { at: UtcInstant },
    Unsaid,
}

/// The settled value, as the one input of an amount read in a world.
#[derive(Clone, Copy, PartialEq, Eq)]
struct TheSettled;

/// How a reading takes the settled value: as the one input of what it gives, or as an input it
/// may not read.
#[derive(Clone, Copy)]
enum Settling {
    Input,
    Barred,
}

/// How an amount is read in a world: the settled value as `settling` says, each parameter as the
/// number the listing says where it says one, and the product's constants.
struct Reading<'w> {
    settling: Settling,
    said: &'w [Said],
    constants: &'w [ConstantWritten],
}

/// The settled value at one point.
struct At {
    settled: Q,
}

impl Inputs<TheSettled> for At {
    fn value(&self, _input: &TheSettled) -> Q {
        self.settled.clone()
    }
}

fn number_said(said: &Said) -> Option<ScalarExpr<TheSettled>> {
    match said {
        Said::Number { value } => Some(ScalarExpr::Const {
            value: value.clone(),
        }),
        Said::Text { value: _ } => None,
        Said::Instant { at: _ } => None,
        Said::Unsaid => None,
    }
}

/// What an input is in a reading, where the reading has it.
fn input_read(input: PayInput, reading: &Reading) -> Option<ScalarExpr<TheSettled>> {
    match input {
        PayInput::Settled => match reading.settling {
            Settling::Input => Some(ScalarExpr::Input { name: TheSettled }),
            Settling::Barred => None,
        },
        PayInput::Param { at } => {
            if at < reading.said.len() {
                number_said(&reading.said[at])
            } else {
                None
            }
        }
        PayInput::Constant { at } => {
            if at < reading.constants.len() {
                Some(ScalarExpr::Const {
                    value: reading.constants[at].value.clone(),
                })
            } else {
                None
            }
        }
    }
}

/// Two parts read, where both are.
struct Two {
    a: ScalarExpr<TheSettled>,
    b: ScalarExpr<TheSettled>,
}

fn two(a: Option<ScalarExpr<TheSettled>>, b: Option<ScalarExpr<TheSettled>>) -> Option<Two> {
    match a {
        None => None,
        Some(a) => match b {
            None => None,
            Some(b) => Some(Two { a, b }),
        },
    }
}

/// Three parts read, where all are.
struct Three {
    a: ScalarExpr<TheSettled>,
    b: ScalarExpr<TheSettled>,
    c: ScalarExpr<TheSettled>,
}

fn three(
    a: Option<ScalarExpr<TheSettled>>,
    b: Option<ScalarExpr<TheSettled>>,
    c: Option<ScalarExpr<TheSettled>>,
) -> Option<Three> {
    match two(a, b) {
        None => None,
        Some(Two { a, b }) => match c {
            None => None,
            Some(c) => Some(Three { a, b, c }),
        },
    }
}

/// An amount as an expression of the settled value alone, in a reading: none where it reads an
/// input the reading does not have.
fn read_in(expr: &ScalarExpr<PayInput>, reading: &Reading) -> Option<ScalarExpr<TheSettled>> {
    match expr {
        ScalarExpr::Const { value } => Some(ScalarExpr::Const {
            value: value.clone(),
        }),
        ScalarExpr::Input { name } => input_read(*name, reading),
        ScalarExpr::Add { a, b } => match two(read_in(a, reading), read_in(b, reading)) {
            Some(Two { a, b }) => Some(ScalarExpr::Add {
                a: Box::new(a),
                b: Box::new(b),
            }),
            None => None,
        },
        ScalarExpr::Mul { a, b } => match two(read_in(a, reading), read_in(b, reading)) {
            Some(Two { a, b }) => Some(ScalarExpr::Mul {
                a: Box::new(a),
                b: Box::new(b),
            }),
            None => None,
        },
        ScalarExpr::Neg { a } => match read_in(a, reading) {
            Some(a) => Some(ScalarExpr::Neg { a: Box::new(a) }),
            None => None,
        },
        ScalarExpr::DivOr { a, b, otherwise } => match three(
            read_in(a, reading),
            read_in(b, reading),
            read_in(otherwise, reading),
        ) {
            Some(Three { a, b, c }) => Some(ScalarExpr::DivOr {
                a: Box::new(a),
                b: Box::new(b),
                otherwise: Box::new(c),
            }),
            None => None,
        },
        ScalarExpr::Least { a, b } => match two(read_in(a, reading), read_in(b, reading)) {
            Some(Two { a, b }) => Some(ScalarExpr::Least {
                a: Box::new(a),
                b: Box::new(b),
            }),
            None => None,
        },
        ScalarExpr::Greatest { a, b } => match two(read_in(a, reading), read_in(b, reading)) {
            Some(Two { a, b }) => Some(ScalarExpr::Greatest {
                a: Box::new(a),
                b: Box::new(b),
            }),
            None => None,
        },
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => match two(read_in(a, reading), read_in(b, reading)) {
            None => None,
            Some(Two { a, b }) => {
                match two(read_in(when_le, reading), read_in(otherwise, reading)) {
                    Some(Two {
                        a: when_le,
                        b: otherwise,
                    }) => Some(ScalarExpr::IfLe {
                        a: Box::new(a),
                        b: Box::new(b),
                        when_le: Box::new(when_le),
                        otherwise: Box::new(otherwise),
                    }),
                    None => None,
                }
            }
        },
        ScalarExpr::Round { mode, quantum, a } => match read_in(a, reading) {
            Some(a) => Some(ScalarExpr::Round {
                mode: *mode,
                quantum: quantum.clone(),
                a: Box::new(a),
            }),
            None => None,
        },
    }
}

/// What an amount comes to in a reading that bars the settled value, where the reading has every
/// input it reads. It reads no settled value, so it is the same at every point, and is taken at
/// zero.
fn paid(expr: &ScalarExpr<PayInput>, reading: &Reading) -> Option<Q> {
    match read_in(expr, reading) {
        Some(read) => Some(read.eval(&At { settled: Q::zero() })),
        None => None,
    }
}

/// A comparison a side chooses by: whether `a ≤ b`.
#[derive(Clone)]
struct Comparison {
    a: ScalarExpr<PayInput>,
    b: ScalarExpr<PayInput>,
}

fn is_comparison(c: &Comparison, a: &ScalarExpr<PayInput>, b: &ScalarExpr<PayInput>) -> bool {
    let same_a = c.a == *a;
    let same_b = c.b == *b;
    both(same_a, same_b)
}

fn gathered(found: &[Comparison], a: &ScalarExpr<PayInput>, b: &ScalarExpr<PayInput>) -> bool {
    let mut is = false;
    let mut i: usize = 0;
    while i < found.len() {
        let this = is_comparison(&found[i], a, b);
        is = either(is, this);
        i += 1;
    }
    is
}

/// The comparison of `a` with `b`, where it is not among those gathered.
fn new_comparison(
    found: &[Comparison],
    a: &ScalarExpr<PayInput>,
    b: &ScalarExpr<PayInput>,
) -> Opt<Comparison> {
    if gathered(found, a, b) {
        Opt::None
    } else {
        Opt::Some {
            value: Comparison {
                a: a.clone(),
                b: b.clone(),
            },
        }
    }
}

/// The comparisons gathered, with one more where there is one.
fn push_comparison(found: &mut Vec<Comparison>, new: Opt<Comparison>) {
    if let Opt::Some { value } = new {
        found.push(value);
    }
}

/// Every comparison an amount chooses by, each once: those of its choices, and not those inside
/// what a choice compares, which are part of what it compares.
fn gather(expr: &ScalarExpr<PayInput>, found: &mut Vec<Comparison>) {
    match expr {
        ScalarExpr::Const { value: _ } => {}
        ScalarExpr::Input { name: _ } => {}
        ScalarExpr::Add { a, b } => {
            gather(a, found);
            gather(b, found);
        }
        ScalarExpr::Mul { a, b } => {
            gather(a, found);
            gather(b, found);
        }
        ScalarExpr::Neg { a } => gather(a, found),
        ScalarExpr::DivOr { a, b, otherwise } => {
            gather(a, found);
            gather(b, found);
            gather(otherwise, found);
        }
        ScalarExpr::Least { a, b } => {
            gather(a, found);
            gather(b, found);
        }
        ScalarExpr::Greatest { a, b } => {
            gather(a, found);
            gather(b, found);
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            let new = new_comparison(found, a, b);
            push_comparison(found, new);
            gather(when_le, found);
            gather(otherwise, found);
        }
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => gather(a, found),
    }
}

/// A comparison and the way one assignment takes it: whether `a ≤ b`.
struct Assigned {
    a: ScalarExpr<PayInput>,
    b: ScalarExpr<PayInput>,
    le: bool,
}

/// The way an assignment takes a comparison, where it assigns one.
fn way_of(
    assigned: &[Assigned],
    a: &ScalarExpr<PayInput>,
    b: &ScalarExpr<PayInput>,
) -> Option<bool> {
    let mut found: Opt<usize> = Opt::None;
    let mut i: usize = 0;
    while i < assigned.len() {
        let same_a = assigned[i].a == *a;
        let same_b = assigned[i].b == *b;
        found = first_place(found, both(same_a, same_b), i);
        i += 1;
    }
    match found {
        Opt::Some { value } => Some(assigned[value].le),
        Opt::None => None,
    }
}

/// The most comparisons the law decides an amount by, and the most deadlines of one underlying it
/// leaves unordered. Their assignments number two to that power, and past it the law does not
/// read them all.
const MOST_COMPARISONS: usize = 12;

/// How many assignments there are of `count` comparisons, each either way: two to that power.
fn assignments(count: usize) -> usize {
    let mut number: usize = 1;
    let mut i: usize = 0;
    while i < count {
        number *= 2;
        i += 1;
    }
    number
}

/// The assignment numbered `n`: the comparison at each place is taken as `a ≤ b` where the bit of
/// `n` at that place is one.
fn assign(found: &[Comparison], n: usize) -> Vec<Assigned> {
    let mut assigned: Vec<Assigned> = Vec::new();
    let mut rest = n;
    let mut i: usize = 0;
    while i < found.len() {
        assigned.push(Assigned {
            a: found[i].a.clone(),
            b: found[i].b.clone(),
            le: rest % 2 == 1,
        });
        rest /= 2;
        i += 1;
    }
    assigned
}

/// An amount with each choice it makes by an assigned comparison made as the assignment takes
/// it.
fn chosen(expr: &ScalarExpr<PayInput>, assigned: &[Assigned]) -> ScalarExpr<PayInput> {
    match expr {
        ScalarExpr::Const { value } => ScalarExpr::Const {
            value: value.clone(),
        },
        ScalarExpr::Input { name } => ScalarExpr::Input { name: *name },
        ScalarExpr::Add { a, b } => ScalarExpr::Add {
            a: Box::new(chosen(a, assigned)),
            b: Box::new(chosen(b, assigned)),
        },
        ScalarExpr::Mul { a, b } => ScalarExpr::Mul {
            a: Box::new(chosen(a, assigned)),
            b: Box::new(chosen(b, assigned)),
        },
        ScalarExpr::Neg { a } => ScalarExpr::Neg {
            a: Box::new(chosen(a, assigned)),
        },
        ScalarExpr::DivOr { a, b, otherwise } => ScalarExpr::DivOr {
            a: Box::new(chosen(a, assigned)),
            b: Box::new(chosen(b, assigned)),
            otherwise: Box::new(chosen(otherwise, assigned)),
        },
        ScalarExpr::Least { a, b } => ScalarExpr::Least {
            a: Box::new(chosen(a, assigned)),
            b: Box::new(chosen(b, assigned)),
        },
        ScalarExpr::Greatest { a, b } => ScalarExpr::Greatest {
            a: Box::new(chosen(a, assigned)),
            b: Box::new(chosen(b, assigned)),
        },
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => match way_of(assigned, a, b) {
            Some(true) => chosen(when_le, assigned),
            Some(false) => chosen(otherwise, assigned),
            None => expr.clone(),
        },
        ScalarExpr::Round { mode, quantum, a } => ScalarExpr::Round {
            mode: *mode,
            quantum: quantum.clone(),
            a: Box::new(chosen(a, assigned)),
        },
    }
}

/// What a form's two sides together pay.
pub enum Complement {
    /// Holding both pays `total` in every world.
    Holds { total: Q },
    /// Not shown: in some assignment of the comparisons the sides choose by, they come to a total
    /// other than another assignment's, or to an amount that reads the settled value or a
    /// parameter; or they choose by more comparisons than the law reads.
    Unshown,
}

/// What a form's two sides together pay in every world, where it is one total: decided by cases
/// over every assignment of the comparisons they choose by, as the head of this module says.
pub fn complement(form: &FormWritten, constants: &[ConstantWritten]) -> Complement {
    let mut found: Vec<Comparison> = Vec::new();
    gather(&form.yes, &mut found);
    gather(&form.no, &mut found);
    if found.len() > MOST_COMPARISONS {
        Complement::Unshown
    } else {
        by_cases(form, constants, &found)
    }
}

/// What the assignments of a form's comparisons read so far come to together: none read yet,
/// one total, or not one total.
enum Totals {
    NoneYet,
    One { total: Q },
    NotOne,
}

/// What a form's two sides together pay under the assignment numbered `n` of its comparisons,
/// where both are read.
fn assignment_sum(
    form: &FormWritten,
    found: &[Comparison],
    n: usize,
    reading: &Reading,
) -> Option<Q> {
    let assigned = assign(found, n);
    let yes = paid(&chosen(&form.yes, &assigned), reading);
    let no = paid(&chosen(&form.no, &assigned), reading);
    match yes {
        None => None,
        Some(yes) => match no {
            None => None,
            Some(no) => Some(yes.add(&no)),
        },
    }
}

/// The totals once one more assignment's sum is read.
fn with_assignment(totals: Totals, sum: Option<Q>) -> Totals {
    match totals {
        Totals::NotOne => Totals::NotOne,
        Totals::NoneYet => match sum {
            Some(total) => Totals::One { total },
            None => Totals::NotOne,
        },
        Totals::One { total } => match sum {
            Some(sum) => match total.compare(&sum) {
                Cmp::Equal => Totals::One { total },
                Cmp::Less | Cmp::Greater => Totals::NotOne,
            },
            None => Totals::NotOne,
        },
    }
}

/// What a form's two sides together pay, decided by cases over every assignment of the
/// comparisons they choose by.
fn by_cases(form: &FormWritten, constants: &[ConstantWritten], found: &[Comparison]) -> Complement {
    let none_said: Vec<Said> = Vec::new();
    let reading = Reading {
        settling: Settling::Barred,
        said: &none_said,
        constants,
    };
    let count = assignments(found.len());
    let mut totals = Totals::NoneYet;
    let mut n: usize = 0;
    while n < count {
        let sum = assignment_sum(form, found, n, &reading);
        totals = with_assignment(totals, sum);
        n += 1;
    }
    match totals {
        Totals::One { total } => Complement::Holds { total },
        Totals::NoneYet | Totals::NotOne => Complement::Unshown,
    }
}

/// What each side of a listing is paid.
pub struct Sides {
    pub yes: Q,
    pub no: Q,
}

/// What each side of a listing of a product is paid where its form pays on `settled`: the form at
/// `form`, read with each parameter as the listing says it, by its place. None where there is no
/// form at `form`, or a side reads a parameter the listing does not say as a number.
pub fn pays(product: &ProductWritten, form: usize, said: &[Said], settled: &Q) -> Option<Sides> {
    if form < product.forms.len() {
        let written = &product.forms[form];
        let reading = Reading {
            settling: Settling::Input,
            said,
            constants: &product.constants,
        };
        let at = At {
            settled: settled.clone(),
        };
        match two(
            read_in(&written.yes, &reading),
            read_in(&written.no, &reading),
        ) {
            Some(Two { a, b }) => Some(Sides {
                yes: a.eval(&at),
                no: b.eval(&at),
            }),
            None => None,
        }
    } else {
        None
    }
}

/// Which side of a listing a position holds.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Held {
    Yes,
    No,
}

/// A position on a listing: the listing, as its venue names it; its product, by its place among
/// the products the positions are read with; the form the listing names, by its place among the
/// product's; the side held; and each of the product's parameters, by its place, as the tape says
/// it.
pub struct Position {
    pub listing: Code,
    pub product: usize,
    pub form: usize,
    pub held: Held,
    pub said: Vec<Said>,
}

/// One end of an interval of an underlying's value.
#[derive(Clone, PartialEq, Eq)]
pub enum End {
    /// No end: the interval goes on without bound.
    Unbounded,
    /// The interval comes up to this value and does not hold it.
    Open { value: Q },
    /// The interval holds this value.
    Closed { value: Q },
}

/// An interval of an underlying's value, from `low` to `high`.
#[derive(Clone, PartialEq, Eq)]
pub struct Interval {
    pub low: End,
    pub high: End,
}

/// What a listing's venue determines its sides are paid, in a world where it reviews it: each
/// side from `least` to `most`, the two summing to `sum` where the terms say what they sum to;
/// where they do not, each side's amount is determined apart.
#[derive(Clone)]
pub struct Determination {
    pub listing: Code,
    pub least: Q,
    pub most: Q,
    pub sum: Opt<Q>,
}

/// What a position is paid in a cell.
#[derive(Clone, PartialEq, Eq)]
pub enum Paid {
    /// This amount.
    Exact { value: Q },
    /// Its side of the determination at `at` among the world's.
    Determined { at: usize, held: Held },
    /// Nothing yet: no basis of its product applies, so its payout is not fixed and no cash is
    /// owed.
    Unresolved,
}

/// The basis a position is paid on in a world: its place among its product's bases, or none.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Fate {
    Basis { at: usize },
    Unresolved,
}

/// What an underlying is the value of.
#[derive(Clone)]
pub enum UnderlyingOf {
    /// One release of one quantity: what `party` first states of `quantity`.
    Release { party: Code, quantity: Code },
    /// One product's value fixed by other means on one basis.
    Fixed { product: Code, basis: FixBasis },
}

/// An underlying: one value positions are paid on together, what it is the value of, and the
/// period it is of.
#[derive(Clone)]
pub struct Underlying {
    pub of: UnderlyingOf,
    pub period: Text,
}

/// A deadline a listing names: the place of the first position on the listing that names it, and
/// the place of the parameter that says it. Positions on one listing name one deadline at one
/// parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Deadline {
    pub position: usize,
    pub param: usize,
}

/// A cell of a world: for each underlying some position is paid on, the interval its value is
/// in, in the order of the world's underlyings; and what each position is paid there.
pub struct Cell {
    pub intervals: Vec<Interval>,
    pub paid: Vec<Paid>,
}

/// One assignment of the facts the positions turn on, and what they are paid under it.
pub struct World {
    /// For each underlying: whether it is released ever. An underlying fixed by other means is
    /// released wherever it is paid on.
    pub ever: Vec<bool>,
    /// For each underlying, for each deadline named of it: whether it is released by it.
    pub by: Vec<Vec<bool>>,
    /// For each listing: whether it is reviewed.
    pub reviewed: Vec<bool>,
    /// For each position: the basis it is paid on.
    pub fates: Vec<Fate>,
    /// For each position: when its cash is owed once its payout is fixed, where it is paid on a
    /// basis.
    pub owed: Vec<Opt<Owed>>,
    /// The underlyings some position is paid on here, by their place among the worlds'.
    pub underlyings: Vec<usize>,
    /// What each reviewed listing's venue determines, where positions are paid on it.
    pub determinations: Vec<Determination>,
    pub cells: Vec<Cell>,
}

/// Every world the facts allow, and its cells; or that they are not shown: a period or a
/// parameter a payout reads that the tape does not say, a side that reads the settled value
/// otherwise than by comparing it, or more worlds or cells than the law reads.
pub enum Worlds {
    Shown {
        underlyings: Vec<Underlying>,
        deadlines: Vec<Vec<Deadline>>,
        listings: Vec<Code>,
        worlds: Vec<World>,
    },
    Unshown,
}

/// The most worlds, and the most cells of one world, the law reads.
const MOST_WORLDS: usize = 4096;
const MOST_CELLS: usize = 4096;

/// The amount a position's side is paid, where its form is there.
fn side_of<'p>(
    product: &'p ProductWritten,
    position: &Position,
) -> Option<&'p ScalarExpr<PayInput>> {
    if position.form < product.forms.len() {
        let form = &product.forms[position.form];
        match position.held {
            Held::Yes => Some(&form.yes),
            Held::No => Some(&form.no),
        }
    } else {
        None
    }
}

/// The period a position's listing names at a parameter, where the tape says it as a text.
fn period_of(position: &Position, param: usize) -> Option<Text> {
    if param < position.said.len() {
        match &position.said[param] {
            Said::Text { value } => Some(value.clone()),
            Said::Number { value: _ } => None,
            Said::Instant { at: _ } => None,
            Said::Unsaid => None,
        }
    } else {
        None
    }
}

/// The instant a position's listing names at a parameter, where the tape says it as one.
fn instant_of(position: &Position, param: usize) -> Option<UtcInstant> {
    if param < position.said.len() {
        match &position.said[param] {
            Said::Instant { at } => Some(at.clone()),
            Said::Number { value: _ } => None,
            Said::Text { value: _ } => None,
            Said::Unsaid => None,
        }
    } else {
        None
    }
}

fn is_underlying_of(underlying: &Underlying, of: &UnderlyingOf, period: &Text) -> bool {
    let at = same_bytes(underlying.period.bytes(), period.bytes());
    let same = match &underlying.of {
        UnderlyingOf::Release { party, quantity } => match of {
            UnderlyingOf::Release {
                party: other_party,
                quantity: other_quantity,
            } => {
                let of_party = same_code(party, other_party);
                let of_quantity = same_code(quantity, other_quantity);
                both(of_party, of_quantity)
            }
            UnderlyingOf::Fixed {
                product: _,
                basis: _,
            } => false,
        },
        UnderlyingOf::Fixed { product, basis } => match of {
            UnderlyingOf::Fixed {
                product: other_product,
                basis: other_basis,
            } => {
                let of_product = same_code(product, other_product);
                both(of_product, *basis == *other_basis)
            }
            UnderlyingOf::Release {
                party: _,
                quantity: _,
            } => false,
        },
    };
    both(same, at)
}

/// What the positions turn on, named once each: the underlyings and the deadlines named of each,
/// the listings and whether a position's product reviews on each, and each basis's condition and
/// the underlying it pays on, as those names say them.
struct Named {
    underlyings: Vec<Underlying>,
    deadlines: Vec<Vec<Deadline>>,
    listings: Vec<Code>,
    reviewable: Vec<bool>,
    listing_of: Vec<usize>,
    conditions: Vec<Vec<Resolved>>,
    pays_on: Vec<Vec<Opt<usize>>>,
}

/// A condition of a position's basis, as the facts of the worlds name it.
#[derive(Clone)]
enum Resolved {
    /// The underlying at `underlying` is released by its deadline at `by`, or ever where there
    /// is none.
    Released { underlying: usize, by: Opt<usize> },
    /// It is not.
    Unreleased { underlying: usize, by: Opt<usize> },
    /// The listing at `listing` is reviewed.
    Reviewed { listing: usize },
}

impl Named {
    /// The place of an underlying among those named, putting it last where it is new.
    fn underlying(&mut self, of: UnderlyingOf, period: Text) -> usize {
        let mut found: Opt<usize> = Opt::None;
        let mut i: usize = 0;
        while i < self.underlyings.len() {
            let here = is_underlying_of(&self.underlyings[i], &of, &period);
            found = first_place(found, here, i);
            i += 1;
        }
        match found {
            Opt::Some { value } => value,
            Opt::None => {
                self.underlyings.push(Underlying { of, period });
                self.deadlines.push(Vec::new());
                self.underlyings.len() - 1
            }
        }
    }

    /// The place of the deadline the position at `position` names at the parameter at `param`,
    /// among those named of an underlying, putting it last where it is new. Positions on one
    /// listing name one deadline at one parameter.
    fn deadline(&mut self, underlying: usize, position: usize, param: usize) -> usize {
        let listing = self.listing_of[position];
        match deadline_named(
            &self.deadlines[underlying],
            &self.listing_of,
            listing,
            param,
        ) {
            Opt::Some { value } => value,
            Opt::None => {
                self.deadlines[underlying].push(Deadline { position, param });
                self.deadlines[underlying].len() - 1
            }
        }
    }

    /// The place of a listing among those named, putting it last where it is new.
    fn listing(&mut self, listing: &Code) -> usize {
        let mut found: Opt<usize> = Opt::None;
        let mut i: usize = 0;
        while i < self.listings.len() {
            let here = same_code(&self.listings[i], listing);
            found = first_place(found, here, i);
            i += 1;
        }
        match found {
            Opt::Some { value } => value,
            Opt::None => {
                self.listings.push(listing.clone());
                self.reviewable.push(false);
                self.listings.len() - 1
            }
        }
    }
}

/// The place, among the deadlines named of an underlying, of the one the listing at `listing`
/// names at the parameter at `param`, where it is named.
fn deadline_named(
    named: &[Deadline],
    listing_of: &[usize],
    listing: usize,
    param: usize,
) -> Opt<usize> {
    let mut found: Opt<usize> = Opt::None;
    let mut i: usize = 0;
    while i < named.len() {
        let same_listing = listing_of[named[i].position] == listing;
        found = first_place(found, both(same_listing, named[i].param == param), i);
        i += 1;
    }
    found
}

fn release_of(of: &QuantityRef) -> UnderlyingOf {
    UnderlyingOf::Release {
        party: of.party.clone(),
        quantity: of.quantity.clone(),
    }
}

/// The underlying a condition on a release names, and the deadline it names of it, where the tape
/// says the period it turns on.
fn name_release(
    named: &mut Named,
    position: &Position,
    at: usize,
    of: &QuantityRef,
    deadline: &Opt<usize>,
) -> Option<(usize, Opt<usize>)> {
    match period_of(position, of.period) {
        None => None,
        Some(period) => {
            let underlying = named.underlying(release_of(of), period);
            let by = match deadline {
                Opt::None => Opt::None,
                Opt::Some { value } => Opt::Some {
                    value: named.deadline(underlying, at, *value),
                },
            };
            Some((underlying, by))
        }
    }
}

/// A condition of a position's basis as the facts name it, where the tape says the period it
/// turns on.
fn name_when(named: &mut Named, position: &Position, at: usize, when: &When) -> Option<Resolved> {
    match when {
        When::Released { of, deadline } => match name_release(named, position, at, of, deadline) {
            Some((underlying, by)) => Some(Resolved::Released { underlying, by }),
            None => None,
        },
        When::Unreleased { of, deadline } => {
            match name_release(named, position, at, of, deadline) {
                Some((underlying, by)) => Some(Resolved::Unreleased { underlying, by }),
                None => None,
            }
        }
        When::Reviewed { venue: _ } => {
            let listing = named.listing_of[at];
            named.reviewable[listing] = true;
            Some(Resolved::Reviewed { listing })
        }
    }
}

/// The period a basis's value is of: its condition's quantity's, or the listing's own where its
/// condition names no quantity.
fn period_for(position: &Position, when: &When) -> Option<Text> {
    match when {
        When::Released { of, deadline: _ } => period_of(position, of.period),
        When::Unreleased { of, deadline: _ } => period_of(position, of.period),
        When::Reviewed { venue: _ } => Some(position.listing.code.clone()),
    }
}

/// The underlying a basis pays on, where it pays on a value: its condition's release, or its
/// product's value fixed by other means for the period.
fn name_pays_on(
    named: &mut Named,
    position: &Position,
    product: &Code,
    basis: &BasisWritten,
    condition: &Resolved,
) -> Option<Opt<usize>> {
    match &basis.fixes {
        Fixes::Released { release: _ } => match condition {
            Resolved::Released { underlying, by: _ } => Some(Opt::Some { value: *underlying }),
            Resolved::Unreleased {
                underlying: _,
                by: _,
            } => None,
            Resolved::Reviewed { listing: _ } => None,
        },
        Fixes::Open => match period_for(position, &basis.when) {
            None => None,
            Some(period) => Some(Opt::Some {
                value: named.underlying(
                    UnderlyingOf::Fixed {
                        product: product.clone(),
                        basis: basis.basis,
                    },
                    period,
                ),
            }),
        },
        Fixes::Pays {
            least: _,
            most: _,
            sum: _,
        } => Some(Opt::None),
    }
}

/// A basis of a position as the facts name it: its condition, and the underlying it pays on where
/// it pays on one; none where the tape does not say what they turn on.
fn name_basis(
    named: &mut Named,
    position: &Position,
    at: usize,
    product: &Code,
    basis: &BasisWritten,
) -> Option<(Resolved, Opt<usize>)> {
    match name_when(named, position, at, &basis.when) {
        None => None,
        Some(resolved) => match name_pays_on(named, position, product, basis, &resolved) {
            Some(pays) => Some((resolved, pays)),
            None => None,
        },
    }
}

/// Each basis of the position at `at`, a position on a listing of `product`, as the facts name it,
/// where the tape says what each turns on.
fn name_bases(
    named: &mut Named,
    product: &ProductWritten,
    position: &Position,
    at: usize,
) -> Option<(Vec<Resolved>, Vec<Opt<usize>>)> {
    let mut conditions: Vec<Resolved> = Vec::new();
    let mut pays_on: Vec<Opt<usize>> = Vec::new();
    let mut said = true;
    let mut b: usize = 0;
    while b < product.bases.len() {
        match name_basis(named, position, at, &product.product, &product.bases[b]) {
            Some((condition, pays)) => {
                conditions.push(condition);
                pays_on.push(pays);
            }
            None => said = false,
        }
        b += 1;
    }
    if said {
        Some((conditions, pays_on))
    } else {
        None
    }
}

/// Whether each position names a product among `count` products.
fn products_known(count: usize, positions: &[Position]) -> bool {
    let mut known = true;
    let mut i: usize = 0;
    while i < positions.len() {
        let this = positions[i].product < count;
        known = both(known, this);
        i += 1;
    }
    known
}

/// What the positions turn on, named once each, where each names a product among `products` and
/// the tape says what each turns on.
fn name_all(products: &[ProductWritten], positions: &[Position]) -> Option<Named> {
    if products_known(products.len(), positions) {
        named_in(products, positions)
    } else {
        None
    }
}

fn named_in(products: &[ProductWritten], positions: &[Position]) -> Option<Named> {
    let mut named = Named {
        underlyings: Vec::new(),
        deadlines: Vec::new(),
        listings: Vec::new(),
        reviewable: Vec::new(),
        listing_of: Vec::new(),
        conditions: Vec::new(),
        pays_on: Vec::new(),
    };
    let mut i: usize = 0;
    while i < positions.len() {
        let listing = named.listing(&positions[i].listing);
        named.listing_of.push(listing);
        i += 1;
    }
    let mut said = true;
    let mut p: usize = 0;
    while p < positions.len() {
        match name_bases(
            &mut named,
            &products[positions[p].product],
            &positions[p],
            p,
        ) {
            Some((conditions, pays_on)) => {
                named.conditions.push(conditions);
                named.pays_on.push(pays_on);
            }
            None => said = false,
        }
        p += 1;
    }
    if said {
        Some(named)
    } else {
        None
    }
}

/// How the deadlines named of an underlying order its release: by their instants, each deadline
/// at the place of its instant among the distinct ones; or not at all, where one is not said as an
/// instant or two cannot be told apart in order.
enum Order {
    Sorted { place: Vec<usize>, distinct: usize },
    Unsorted,
}

/// The distinct instants so far, in order, with one more where it is new and can be told apart
/// from each: none where it cannot.
fn with_instant(sorted: &[UtcInstant], at: &UtcInstant) -> Option<Vec<UtcInstant>> {
    let mut out: Vec<UtcInstant> = Vec::new();
    let mut placed = false;
    let mut ordered = true;
    let mut i: usize = 0;
    while i < sorted.len() {
        if sorted[i] == *at {
            out.push(sorted[i].clone());
            placed = true;
        } else if sorted[i].strictly_before(at) {
            out.push(sorted[i].clone());
        } else if at.strictly_before(&sorted[i]) {
            if !placed {
                out.push(at.clone());
                placed = true;
            }
            out.push(sorted[i].clone());
        } else {
            ordered = false;
        }
        i += 1;
    }
    if !placed {
        out.push(at.clone());
    }
    if ordered {
        Some(out)
    } else {
        None
    }
}

fn place_among(sorted: &[UtcInstant], at: &UtcInstant) -> usize {
    let mut found: Opt<usize> = Opt::None;
    let mut i: usize = 0;
    while i < sorted.len() {
        let here = sorted[i] == *at;
        found = first_place(found, here, i);
        i += 1;
    }
    match found {
        Opt::Some { value } => value,
        Opt::None => sorted.len(),
    }
}

/// The instants of deadlines, where the tape says each as one.
fn instants_of(positions: &[Position], deadlines: &[Deadline]) -> Option<Vec<UtcInstant>> {
    let mut instants: Vec<UtcInstant> = Vec::new();
    let mut said = true;
    let mut i: usize = 0;
    while i < deadlines.len() {
        match instant_of(&positions[deadlines[i].position], deadlines[i].param) {
            Some(at) => instants.push(at),
            None => said = false,
        }
        i += 1;
    }
    if said {
        Some(instants)
    } else {
        None
    }
}

/// The distinct instants among these, in order, where each two can be told apart in order.
fn distinct_in_order(instants: &[UtcInstant]) -> Option<Vec<UtcInstant>> {
    let mut sorted: Vec<UtcInstant> = Vec::new();
    let mut ordered = true;
    let mut j: usize = 0;
    while j < instants.len() {
        match with_instant(&sorted, &instants[j]) {
            Some(more) => sorted = more,
            None => ordered = false,
        }
        j += 1;
    }
    if ordered {
        Some(sorted)
    } else {
        None
    }
}

/// The place of each instant among the distinct instants in order.
fn places_among(sorted: &[UtcInstant], instants: &[UtcInstant]) -> Vec<usize> {
    let mut place: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < instants.len() {
        place.push(place_among(sorted, &instants[k]));
        k += 1;
    }
    place
}

fn order_of(positions: &[Position], deadlines: &[Deadline]) -> Order {
    match instants_of(positions, deadlines) {
        None => Order::Unsorted,
        Some(instants) => match distinct_in_order(&instants) {
            None => Order::Unsorted,
            Some(sorted) => Order::Sorted {
                place: places_among(&sorted, &instants),
                distinct: sorted.len(),
            },
        },
    }
}

/// How many values an underlying's facts take. Released by the first of its ordered deadlines,
/// between each two, after the last, or never; with its deadlines unordered, never, or released
/// with each met or missed. An underlying fixed by other means has no facts.
fn underlying_radix(underlying: &Underlying, deadlines: usize, order: &Order) -> usize {
    match &underlying.of {
        UnderlyingOf::Fixed {
            product: _,
            basis: _,
        } => 1,
        UnderlyingOf::Release {
            party: _,
            quantity: _,
        } => match order {
            Order::Sorted { place: _, distinct } => distinct + 2,
            Order::Unsorted => assignments(deadlines) + 1,
        },
    }
}

/// The facts of one world.
struct Facts {
    ever: Vec<bool>,
    by: Vec<Vec<bool>>,
    reviewed: Vec<bool>,
}

/// An underlying's facts at one of its values.
fn underlying_facts(
    underlying: &Underlying,
    count: usize,
    order: &Order,
    value: usize,
) -> (bool, Vec<bool>) {
    let mut met: Vec<bool> = Vec::new();
    match &underlying.of {
        UnderlyingOf::Fixed {
            product: _,
            basis: _,
        } => (true, met),
        UnderlyingOf::Release {
            party: _,
            quantity: _,
        } => match order {
            Order::Sorted { place, distinct } => {
                let mut d: usize = 0;
                while d < count {
                    met.push(value <= place[d]);
                    d += 1;
                }
                (value <= *distinct, met)
            }
            Order::Unsorted => {
                let mut bits = if value == 0 { 0 } else { value - 1 };
                let mut d: usize = 0;
                while d < count {
                    met.push(both(value > 0, bits % 2 == 1));
                    bits /= 2;
                    d += 1;
                }
                (value > 0, met)
            }
        },
    }
}

/// The world numbered `n`: each underlying's facts, then each reviewable listing's review, as
/// digits of `n`.
fn facts_of(named: &Named, orders: &[Order], n: usize) -> Facts {
    let mut rest = n;
    let mut ever: Vec<bool> = Vec::new();
    let mut by: Vec<Vec<bool>> = Vec::new();
    let mut l: usize = 0;
    while l < named.underlyings.len() {
        let count = named.deadlines[l].len();
        let radix = underlying_radix(&named.underlyings[l], count, &orders[l]);
        let value = rest % radix;
        rest /= radix;
        let (released, met) = underlying_facts(&named.underlyings[l], count, &orders[l], value);
        ever.push(released);
        by.push(met);
        l += 1;
    }
    let mut reviewed: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < named.reviewable.len() {
        if named.reviewable[i] {
            reviewed.push(rest % 2 == 1);
            rest /= 2;
        } else {
            reviewed.push(false);
        }
        i += 1;
    }
    Facts { ever, by, reviewed }
}

/// How many worlds there are, where it is no more than the law reads.
fn world_count(named: &Named, orders: &[Order]) -> Option<usize> {
    let mut count: usize = 1;
    let mut within = true;
    let mut l: usize = 0;
    while l < named.underlyings.len() {
        let deadlines = named.deadlines[l].len();
        if both(within, deadlines <= MOST_COMPARISONS) {
            count *= underlying_radix(&named.underlyings[l], deadlines, &orders[l]);
            within = count <= MOST_WORLDS;
        } else {
            within = false;
        }
        l += 1;
    }
    let mut i: usize = 0;
    while i < named.reviewable.len() {
        if both(within, named.reviewable[i]) {
            count *= 2;
            within = count <= MOST_WORLDS;
        }
        i += 1;
    }
    if within {
        Some(count)
    } else {
        None
    }
}

fn released_in(facts: &Facts, underlying: usize, by: &Opt<usize>) -> bool {
    match by {
        Opt::None => facts.ever[underlying],
        Opt::Some { value } => facts.by[underlying][*value],
    }
}

fn holds(facts: &Facts, condition: &Resolved) -> bool {
    match condition {
        Resolved::Released { underlying, by } => released_in(facts, *underlying, by),
        Resolved::Unreleased { underlying, by } => !released_in(facts, *underlying, by),
        Resolved::Reviewed { listing } => facts.reviewed[*listing],
    }
}

/// The first basis of a position whose condition holds in a world.
fn fate_of(facts: &Facts, conditions: &[Resolved]) -> Fate {
    let mut found: Opt<usize> = Opt::None;
    let mut b: usize = 0;
    while b < conditions.len() {
        let here = holds(facts, &conditions[b]);
        found = first_place(found, here, b);
        b += 1;
    }
    match found {
        Opt::Some { value } => Fate::Basis { at: value },
        Opt::None => Fate::Unresolved,
    }
}

fn is_the_settled(expr: &ScalarExpr<TheSettled>) -> bool {
    match expr {
        ScalarExpr::Input { name: _ } => true,
        ScalarExpr::Const { value: _ } => false,
        ScalarExpr::Add { a: _, b: _ } => false,
        ScalarExpr::Mul { a: _, b: _ } => false,
        ScalarExpr::Neg { a: _ } => false,
        ScalarExpr::DivOr {
            a: _,
            b: _,
            otherwise: _,
        } => false,
        ScalarExpr::Least { a: _, b: _ } => false,
        ScalarExpr::Greatest { a: _, b: _ } => false,
        ScalarExpr::IfLe {
            a: _,
            b: _,
            when_le: _,
            otherwise: _,
        } => false,
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a: _,
        } => false,
    }
}

fn reads_the_settled(expr: &ScalarExpr<TheSettled>) -> bool {
    match expr {
        ScalarExpr::Input { name: _ } => true,
        ScalarExpr::Const { value: _ } => false,
        ScalarExpr::Add { a, b } => {
            let of_a = reads_the_settled(a);
            let of_b = reads_the_settled(b);
            either(of_a, of_b)
        }
        ScalarExpr::Mul { a, b } => {
            let of_a = reads_the_settled(a);
            let of_b = reads_the_settled(b);
            either(of_a, of_b)
        }
        ScalarExpr::Neg { a } => reads_the_settled(a),
        ScalarExpr::DivOr { a, b, otherwise } => {
            let of_a = reads_the_settled(a);
            let of_b = reads_the_settled(b);
            let of_otherwise = reads_the_settled(otherwise);
            either(of_a, either(of_b, of_otherwise))
        }
        ScalarExpr::Least { a, b } => {
            let of_a = reads_the_settled(a);
            let of_b = reads_the_settled(b);
            either(of_a, of_b)
        }
        ScalarExpr::Greatest { a, b } => {
            let of_a = reads_the_settled(a);
            let of_b = reads_the_settled(b);
            either(of_a, of_b)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            let of_a = reads_the_settled(a);
            let of_b = reads_the_settled(b);
            let of_when = reads_the_settled(when_le);
            let of_otherwise = reads_the_settled(otherwise);
            either(either(of_a, of_b), either(of_when, of_otherwise))
        }
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => reads_the_settled(a),
    }
}

/// Whether what a choice compares reads the settled value only as one side of it, whole, against
/// what reads it not; or reads it not at all.
fn compared_whole(a: &ScalarExpr<TheSettled>, b: &ScalarExpr<TheSettled>) -> bool {
    let a_is = is_the_settled(a);
    let b_is = is_the_settled(b);
    let a_reads = reads_the_settled(a);
    let b_reads = reads_the_settled(b);
    let neither = both(!a_reads, !b_reads);
    let a_alone = both(a_is, !b_reads);
    let b_alone = both(b_is, !a_reads);
    either(neither, either(a_alone, b_alone))
}

/// Whether an amount reads the settled value only where a choice compares it, whole, with what
/// reads it not. What it is paid is then the same between any two values it compares it with,
/// and changes only at those.
fn only_compared(expr: &ScalarExpr<TheSettled>) -> bool {
    match expr {
        ScalarExpr::Input { name: _ } => false,
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Add { a, b } => {
            let of_a = only_compared(a);
            let of_b = only_compared(b);
            both(of_a, of_b)
        }
        ScalarExpr::Mul { a, b } => {
            let of_a = only_compared(a);
            let of_b = only_compared(b);
            both(of_a, of_b)
        }
        ScalarExpr::Neg { a } => only_compared(a),
        ScalarExpr::DivOr { a, b, otherwise } => {
            let of_a = only_compared(a);
            let of_b = only_compared(b);
            let of_otherwise = only_compared(otherwise);
            both(of_a, both(of_b, of_otherwise))
        }
        ScalarExpr::Least { a, b } => {
            let of_a = only_compared(a);
            let of_b = only_compared(b);
            both(of_a, of_b)
        }
        ScalarExpr::Greatest { a, b } => {
            let of_a = only_compared(a);
            let of_b = only_compared(b);
            both(of_a, of_b)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            let whole = compared_whole(a, b);
            let of_when = only_compared(when_le);
            let of_otherwise = only_compared(otherwise);
            both(whole, both(of_when, of_otherwise))
        }
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => only_compared(a),
    }
}

/// The value a choice compares the settled value with, where it compares it whole, on one side,
/// with what reads it not on the other.
fn threshold_of(a: &ScalarExpr<TheSettled>, b: &ScalarExpr<TheSettled>) -> Opt<Q> {
    let nowhere = At { settled: Q::zero() };
    let a_alone = both(is_the_settled(a), !reads_the_settled(b));
    let b_alone = both(is_the_settled(b), !reads_the_settled(a));
    if a_alone {
        Opt::Some {
            value: b.eval(&nowhere),
        }
    } else if b_alone {
        Opt::Some {
            value: a.eval(&nowhere),
        }
    } else {
        Opt::None
    }
}

/// The thresholds found, with one more where there is one.
fn push_threshold(found: &mut Vec<Q>, value: Opt<Q>) {
    if let Opt::Some { value } = value {
        found.push(value);
    }
}

/// Every value an amount compares the settled value with, where it compares it whole with what
/// reads it not: the thresholds at which what it is paid may change.
fn thresholds(expr: &ScalarExpr<TheSettled>, found: &mut Vec<Q>) {
    match expr {
        ScalarExpr::Input { name: _ } => {}
        ScalarExpr::Const { value: _ } => {}
        ScalarExpr::Add { a, b } => {
            thresholds(a, found);
            thresholds(b, found);
        }
        ScalarExpr::Mul { a, b } => {
            thresholds(a, found);
            thresholds(b, found);
        }
        ScalarExpr::Neg { a } => thresholds(a, found),
        ScalarExpr::DivOr { a, b, otherwise } => {
            thresholds(a, found);
            thresholds(b, found);
            thresholds(otherwise, found);
        }
        ScalarExpr::Least { a, b } => {
            thresholds(a, found);
            thresholds(b, found);
        }
        ScalarExpr::Greatest { a, b } => {
            thresholds(a, found);
            thresholds(b, found);
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            push_threshold(found, threshold_of(a, b));
            thresholds(when_le, found);
            thresholds(otherwise, found);
        }
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => thresholds(a, found),
    }
}

/// Values in ascending order, each once, with one more where it is not among them.
fn with_value(sorted: &[Q], value: &Q) -> Vec<Q> {
    let mut out: Vec<Q> = Vec::new();
    let mut placed = false;
    let mut i: usize = 0;
    while i < sorted.len() {
        match sorted[i].compare(value) {
            Cmp::Less => out.push(sorted[i].clone()),
            Cmp::Equal => {
                out.push(sorted[i].clone());
                placed = true;
            }
            Cmp::Greater => {
                if !placed {
                    out.push(value.clone());
                    placed = true;
                }
                out.push(sorted[i].clone());
            }
        }
        i += 1;
    }
    if !placed {
        out.push(value.clone());
    }
    out
}

fn half() -> PosQ {
    PosQ::unit_fraction(PosMag::after(&Mag::one()))
}

/// An interval of an underlying, and a value in it where every amount that changes only at the
/// underlying's thresholds is what it is in the whole interval.
struct Cut {
    interval: Interval,
    point: Q,
}

/// Values in ascending order, each once.
fn ascending(found: &[Q]) -> Vec<Q> {
    let mut sorted: Vec<Q> = Vec::new();
    let mut i: usize = 0;
    while i < found.len() {
        sorted = with_value(&sorted, &found[i]);
        i += 1;
    }
    sorted
}

/// The intervals an underlying's thresholds cut it into, in order: below the least, each
/// threshold alone, between each two, and above the greatest; the whole line where there is none.
fn cuts(found: &[Q]) -> Vec<Cut> {
    let sorted = ascending(found);
    let mut out: Vec<Cut> = Vec::new();
    let mut j: usize = 0;
    while j < sorted.len() {
        if j == 0 {
            out.push(Cut {
                interval: Interval {
                    low: End::Unbounded,
                    high: End::Open {
                        value: sorted[0].clone(),
                    },
                },
                point: sorted[0].sub(&Q::one()),
            });
        }
        out.push(Cut {
            interval: Interval {
                low: End::Closed {
                    value: sorted[j].clone(),
                },
                high: End::Closed {
                    value: sorted[j].clone(),
                },
            },
            point: sorted[j].clone(),
        });
        if j + 1 < sorted.len() {
            out.push(Cut {
                interval: Interval {
                    low: End::Open {
                        value: sorted[j].clone(),
                    },
                    high: End::Open {
                        value: sorted[j + 1].clone(),
                    },
                },
                point: sorted[j].add(&sorted[j + 1]).scaled(Sign::Pos, &half()),
            });
        } else {
            out.push(Cut {
                interval: Interval {
                    low: End::Open {
                        value: sorted[j].clone(),
                    },
                    high: End::Unbounded,
                },
                point: sorted[j].add(&Q::one()),
            });
        }
        j += 1;
    }
    if sorted.is_empty() {
        out.push(Cut {
            interval: Interval {
                low: End::Unbounded,
                high: End::Unbounded,
            },
            point: Q::zero(),
        });
    }
    out
}

/// A position's side read with the settled value as its input, where its form is there and it
/// reads the settled value only by comparing it.
fn read_side(product: &ProductWritten, position: &Position) -> Option<ScalarExpr<TheSettled>> {
    match side_of(product, position) {
        None => None,
        Some(side) => {
            let reading = Reading {
                settling: Settling::Input,
                said: &position.said,
                constants: &product.constants,
            };
            match read_in(side, &reading) {
                None => None,
                Some(read) => {
                    if only_compared(&read) {
                        Some(read)
                    } else {
                        None
                    }
                }
            }
        }
    }
}

/// What a listing's venue determines on a basis, where its amounts are read.
fn determination_of(
    product: &ProductWritten,
    position: &Position,
    basis: &BasisWritten,
) -> Option<Determination> {
    let reading = Reading {
        settling: Settling::Barred,
        said: &position.said,
        constants: &product.constants,
    };
    match &basis.fixes {
        Fixes::Pays { least, most, sum } => {
            let least = match paid(least, &reading) {
                Some(value) => value,
                None => return None,
            };
            let most = match paid(most, &reading) {
                Some(value) => value,
                None => return None,
            };
            let sum = match sum {
                Opt::None => Opt::None,
                Opt::Some { value } => match paid(value, &reading) {
                    Some(value) => Opt::Some { value },
                    None => return None,
                },
            };
            Some(Determination {
                listing: position.listing.clone(),
                least,
                most,
                sum,
            })
        }
        Fixes::Released { release: _ } => None,
        Fixes::Open => None,
    }
}

/// The place of a listing's determination among a world's, putting it last where it is new.
fn determined(found: &mut Vec<Determination>, determination: Determination) -> usize {
    let mut place: Opt<usize> = Opt::None;
    let mut i: usize = 0;
    while i < found.len() {
        let here = same_code(&found[i].listing, &determination.listing);
        place = first_place(place, here, i);
        i += 1;
    }
    match place {
        Opt::Some { value } => value,
        Opt::None => {
            found.push(determination);
            found.len() - 1
        }
    }
}

/// The place of an underlying among those paid on in a world, putting it last where it is new.
fn paid_underlying(underlyings: &mut Vec<usize>, underlying: usize) -> usize {
    let mut place: Opt<usize> = Opt::None;
    let mut i: usize = 0;
    while i < underlyings.len() {
        let here = underlyings[i] == underlying;
        place = first_place(place, here, i);
        i += 1;
    }
    match place {
        Opt::Some { value } => value,
        Opt::None => {
            underlyings.push(underlying);
            underlyings.len() - 1
        }
    }
}

/// How a position is paid in a world: on an underlying's value, by its side read on it; on a
/// determination; or not yet.
enum Way {
    OnUnderlying {
        underlying: usize,
        side: ScalarExpr<TheSettled>,
    },
    Determined {
        at: usize,
    },
    Unresolved,
}

/// How the positions are paid in a world, and what that names: each position's basis, when its
/// cash is owed and how it is paid, and the underlyings and the determinations it is paid on.
struct Ways {
    fates: Vec<Fate>,
    owed: Vec<Opt<Owed>>,
    underlyings: Vec<usize>,
    determinations: Vec<Determination>,
    ways: Vec<Way>,
    /// Whether every position's way so far is read.
    read: bool,
}

/// How a position is paid, given the underlying its basis pays on where it pays on one, its side
/// read and its listing's determination where each is read; naming the underlying or the
/// determination it is paid on; none where what it is paid on is not read.
fn way_from(
    pays_on: Opt<usize>,
    side: Option<ScalarExpr<TheSettled>>,
    determination: Option<Determination>,
    underlyings: &mut Vec<usize>,
    determinations: &mut Vec<Determination>,
) -> Option<Way> {
    match pays_on {
        Opt::Some { value } => match side {
            Some(side) => Some(Way::OnUnderlying {
                underlying: paid_underlying(underlyings, value),
                side,
            }),
            None => None,
        },
        Opt::None => match determination {
            Some(found) => Some(Way::Determined {
                at: determined(determinations, found),
            }),
            None => None,
        },
    }
}

/// How the position at `p` is paid on its product's basis at `at`, naming the underlying or the
/// determination it is paid on; none where its side or its determination is not read.
fn way_on_basis(
    products: &[ProductWritten],
    positions: &[Position],
    named: &Named,
    p: usize,
    at: usize,
    underlyings: &mut Vec<usize>,
    determinations: &mut Vec<Determination>,
) -> Option<Way> {
    let product = &products[positions[p].product];
    let side = read_side(product, &positions[p]);
    let determination = determination_of(product, &positions[p], &product.bases[at]);
    way_from(
        named.pays_on[p][at].clone(),
        side,
        determination,
        underlyings,
        determinations,
    )
}

/// A way read, or a position unresolved where it is not.
fn way_or_unresolved(way: Option<Way>) -> Way {
    match way {
        Some(way) => way,
        None => Way::Unresolved,
    }
}

/// The ways read so far, with the position at `p` paid on its product's basis at `at`.
fn with_basis(
    mut so_far: Ways,
    products: &[ProductWritten],
    positions: &[Position],
    named: &Named,
    p: usize,
    at: usize,
) -> Ways {
    so_far.owed.push(Opt::Some {
        value: products[positions[p].product].bases[at].owed.clone(),
    });
    let way = way_on_basis(
        products,
        positions,
        named,
        p,
        at,
        &mut so_far.underlyings,
        &mut so_far.determinations,
    );
    so_far.read = both(so_far.read, way.is_some());
    so_far.ways.push(way_or_unresolved(way));
    so_far
}

/// The ways read so far, with the position at `p` as one world's facts pay it.
fn with_position(
    mut so_far: Ways,
    products: &[ProductWritten],
    positions: &[Position],
    named: &Named,
    facts: &Facts,
    p: usize,
) -> Ways {
    let fate = fate_of(facts, &named.conditions[p]);
    so_far.fates.push(fate);
    match fate {
        Fate::Unresolved => {
            so_far.owed.push(Opt::None);
            so_far.ways.push(Way::Unresolved);
            so_far
        }
        Fate::Basis { at } => with_basis(so_far, products, positions, named, p, at),
    }
}

/// How the positions are paid under one world's facts, where every position's way is read.
fn ways_of(
    products: &[ProductWritten],
    positions: &[Position],
    named: &Named,
    facts: &Facts,
) -> Option<Ways> {
    let mut so_far = Ways {
        fates: Vec::new(),
        owed: Vec::new(),
        underlyings: Vec::new(),
        determinations: Vec::new(),
        ways: Vec::new(),
        read: true,
    };
    let mut p: usize = 0;
    while p < positions.len() {
        so_far = with_position(so_far, products, positions, named, facts, p);
        p += 1;
    }
    if so_far.read {
        Some(so_far)
    } else {
        None
    }
}

/// The intervals each underlying a world pays on is cut into by the thresholds its positions
/// compare it with; none where the cells they make number more than the law reads.
fn cuts_of(underlyings: usize, ways: &[Way]) -> Option<Vec<Vec<Cut>>> {
    let mut found: Vec<Vec<Q>> = Vec::new();
    let mut l: usize = 0;
    while l < underlyings {
        found.push(Vec::new());
        l += 1;
    }
    let mut q: usize = 0;
    while q < ways.len() {
        match &ways[q] {
            Way::OnUnderlying { underlying, side } => thresholds(side, &mut found[*underlying]),
            Way::Determined { at: _ } => {}
            Way::Unresolved => {}
        }
        q += 1;
    }
    let mut cut: Vec<Vec<Cut>> = Vec::new();
    let mut count: usize = 1;
    let mut within = true;
    let mut m: usize = 0;
    while m < found.len() {
        let these = cuts(&found[m]);
        if within {
            count *= these.len();
            within = count <= MOST_CELLS;
        }
        cut.push(these);
        m += 1;
    }
    if within {
        Some(cut)
    } else {
        None
    }
}

/// What a position is paid by how it is paid, at the values a cell takes of the underlyings.
fn paid_by(way: &Way, held: Held, points: &[Q]) -> Paid {
    match way {
        Way::OnUnderlying { underlying, side } => Paid::Exact {
            value: side.eval(&At {
                settled: points[*underlying].clone(),
            }),
        },
        Way::Determined { at } => Paid::Determined { at: *at, held },
        Way::Unresolved => Paid::Unresolved,
    }
}

/// The cell numbered `n` of a world: each underlying's interval as the digits of `n` choose it,
/// and what each position is paid there.
fn cell_numbered(positions: &[Position], ways: &[Way], cut: &[Vec<Cut>], n: usize) -> Cell {
    let mut rest = n;
    let mut intervals: Vec<Interval> = Vec::new();
    let mut points: Vec<Q> = Vec::new();
    let mut c: usize = 0;
    while c < cut.len() {
        let which = rest % cut[c].len();
        rest /= cut[c].len();
        intervals.push(cut[c][which].interval.clone());
        points.push(cut[c][which].point.clone());
        c += 1;
    }
    let mut paid: Vec<Paid> = Vec::new();
    let mut r: usize = 0;
    while r < ways.len() {
        paid.push(paid_by(&ways[r], positions[r].held, &points));
        r += 1;
    }
    Cell { intervals, paid }
}

/// Every cell of a world: one for each choice of one interval of each underlying it pays on.
fn cells_of(positions: &[Position], ways: &[Way], cut: &[Vec<Cut>]) -> Vec<Cell> {
    let mut count: usize = 1;
    let mut m: usize = 0;
    while m < cut.len() {
        count *= cut[m].len();
        m += 1;
    }
    let mut cells: Vec<Cell> = Vec::new();
    let mut n: usize = 0;
    while n < count {
        cells.push(cell_numbered(positions, ways, cut, n));
        n += 1;
    }
    cells
}

/// What the positions are paid under one world's facts, where it is shown.
fn world_of(
    products: &[ProductWritten],
    positions: &[Position],
    named: &Named,
    facts: Facts,
) -> Option<World> {
    match ways_of(products, positions, named, &facts) {
        None => None,
        Some(ways) => match cuts_of(ways.underlyings.len(), &ways.ways) {
            None => None,
            Some(cut) => {
                let cells = cells_of(positions, &ways.ways, &cut);
                Some(World {
                    ever: facts.ever,
                    by: facts.by,
                    reviewed: facts.reviewed,
                    fates: ways.fates,
                    owed: ways.owed,
                    underlyings: ways.underlyings,
                    determinations: ways.determinations,
                    cells,
                })
            }
        },
    }
}

/// What the positions pay under the condition that their forms apply to one common settled
/// value. The cells range over every rational value. The caller still owes the establishment
/// of that condition, and any restriction on the value, under the governing bases.
pub fn on_shared_value(products: &[ProductWritten], positions: &[Position]) -> Option<Vec<Cell>> {
    let mut ways: Vec<Way> = Vec::new();
    let mut p: usize = 0;
    while p < positions.len() {
        let position = &positions[p];
        if position.product >= products.len() {
            return None;
        }
        let side = match read_side(&products[position.product], position) {
            Some(side) => side,
            None => return None,
        };
        ways.push(Way::OnUnderlying {
            underlying: 0,
            side,
        });
        p += 1;
    }
    let underlyings = if ways.is_empty() { 0 } else { 1 };
    match cuts_of(underlyings, &ways) {
        Some(cut) => Some(cells_of(positions, &ways, &cut)),
        None => None,
    }
}

/// How each underlying's deadlines order its release.
fn orders_of(positions: &[Position], named: &Named) -> Vec<Order> {
    let mut orders: Vec<Order> = Vec::new();
    let mut l: usize = 0;
    while l < named.underlyings.len() {
        orders.push(order_of(positions, &named.deadlines[l]));
        l += 1;
    }
    orders
}

/// Each of the `count` worlds, where every one is shown.
fn every_world(
    products: &[ProductWritten],
    positions: &[Position],
    named: &Named,
    orders: &[Order],
    count: usize,
) -> Option<Vec<World>> {
    let mut worlds: Vec<World> = Vec::new();
    let mut shown = true;
    let mut n: usize = 0;
    while n < count {
        match world_of(products, positions, named, facts_of(named, orders, n)) {
            Some(world) => worlds.push(world),
            None => shown = false,
        }
        n += 1;
    }
    if shown {
        Some(worlds)
    } else {
        None
    }
}

/// Every world the facts the positions turn on allow, and what the positions are paid in each,
/// cell by cell, as the head of this module says; or that they are not shown, which includes a
/// position naming no product among `products`.
pub fn worlds(products: &[ProductWritten], positions: &[Position]) -> Worlds {
    match name_all(products, positions) {
        None => Worlds::Unshown,
        Some(named) => {
            let orders = orders_of(positions, &named);
            match world_count(&named, &orders) {
                None => Worlds::Unshown,
                Some(count) => match every_world(products, positions, &named, &orders, count) {
                    None => Worlds::Unshown,
                    Some(every) => Worlds::Shown {
                        underlyings: named.underlyings,
                        deadlines: named.deadlines,
                        listings: named.listings,
                        worlds: every,
                    },
                },
            }
        }
    }
}

/// What positions are paid together in a cell, each held in its size, the number of contracts of
/// its side it holds (`together`).
#[derive(Clone, PartialEq, Eq)]
pub enum Together {
    /// From `least` to `most`, over every determination the cell's world allows.
    Within { least: Q, most: Q },
    /// Not yet: a position is unresolved there, so its payout is not fixed and no cash is owed.
    Unresolved,
    /// Not shown: the sizes are not one for each position, or a determination's sides cannot
    /// come to the sum its terms state with each side within its least and its most.
    Unshown,
}

/// The least and the most of an amount.
struct Span {
    least: Q,
    most: Q,
}

/// The least and the most `factor` times an amount from `low` to `high` comes to: at one of the
/// two ends.
fn ends(factor: &Q, low: &Q, high: &Q) -> Span {
    let at_low = factor.mul(low);
    let at_high = factor.mul(high);
    Span {
        least: at_low.min(&at_high),
        most: at_low.max(&at_high),
    }
}

/// The least and the most a listing's determination pays positions on it, `yes` contracts of its
/// yes side and `no` of its no side in all. Where its terms state what the two sides sum to, the
/// no side is paid that sum less what the yes side is paid, each side within the least and the
/// most, so the total is a linear function of the yes side's amount and is least and most at the
/// ends of its range; none where that range is empty. Where they state no sum, each side's amount
/// is determined apart, from the least to the most.
fn determined_range(determination: &Determination, yes: &Q, no: &Q) -> Option<Span> {
    match &determination.sum {
        Opt::None => match determination.least.compare(&determination.most) {
            Cmp::Greater => None,
            Cmp::Less | Cmp::Equal => {
                let of_yes = ends(yes, &determination.least, &determination.most);
                let of_no = ends(no, &determination.least, &determination.most);
                Some(Span {
                    least: of_yes.least.add(&of_no.least),
                    most: of_yes.most.add(&of_no.most),
                })
            }
        },
        Opt::Some { value: sum } => {
            let low = determination.least.max(&sum.sub(&determination.most));
            let high = determination.most.min(&sum.sub(&determination.least));
            match low.compare(&high) {
                Cmp::Greater => None,
                Cmp::Less | Cmp::Equal => {
                    let on_yes = ends(&yes.sub(no), &low, &high);
                    let of_no = no.mul(sum);
                    Some(Span {
                        least: on_yes.least.add(&of_no),
                        most: on_yes.most.add(&of_no),
                    })
                }
            }
        }
    }
}

/// What positions are paid together in a cell of a world whose determinations are
/// `determinations`, the position at each place held in the size at that place of `sizes`: an
/// exact amount times its size, and each determination's sides as `determined_range` says.
pub fn together(cell: &Cell, determinations: &[Determination], sizes: &[Q]) -> Together {
    if sizes.len() == cell.paid.len() {
        sized_together(cell, determinations, sizes)
    } else {
        Together::Unshown
    }
}

/// What positions held in sizes, one for each, are paid together in a cell: not shown where a
/// position is paid on a determination the world does not have, or a determination's range is
/// empty; else not yet where one is unresolved; else from the least to the most.
fn sized_together(cell: &Cell, determinations: &[Determination], sizes: &[Q]) -> Together {
    let mut exact = Q::zero();
    let mut yes: Vec<Q> = Vec::new();
    let mut no: Vec<Q> = Vec::new();
    let mut d: usize = 0;
    while d < determinations.len() {
        yes.push(Q::zero());
        no.push(Q::zero());
        d += 1;
    }
    let mut unshown = false;
    let mut unresolved = false;
    let mut p: usize = 0;
    while p < cell.paid.len() {
        match &cell.paid[p] {
            Paid::Exact { value } => exact = exact.add(&value.mul(&sizes[p])),
            Paid::Determined { at, held } => {
                if *at < determinations.len() {
                    match held {
                        Held::Yes => yes[*at] = yes[*at].add(&sizes[p]),
                        Held::No => no[*at] = no[*at].add(&sizes[p]),
                    }
                } else {
                    unshown = true;
                }
            }
            Paid::Unresolved => unresolved = true,
        }
        p += 1;
    }
    let mut least = exact.clone();
    let mut most = exact;
    let mut k: usize = 0;
    while k < determinations.len() {
        match determined_range(&determinations[k], &yes[k], &no[k]) {
            Some(span) => {
                least = least.add(&span.least);
                most = most.add(&span.most);
            }
            None => unshown = true,
        }
        k += 1;
    }
    if unshown {
        Together::Unshown
    } else if unresolved {
        Together::Unresolved
    } else {
        Together::Within { least, most }
    }
}

#[cfg(test)]
mod tests {
    //! The law on two products written as the terms of Kalshi's YOYCPI and ForecastEx's CPIY
    //! state them, and controls that break it.

    use super::{
        complement, first_fault, in_force, pays, together, worlds, BasisWritten, Cell, Complement,
        ConstantWritten, Days, Determination, Fate, Fault, Fixes, FormWritten, Held, Owed, Paid,
        PayInput, Position, ProductWritten, QuantityRef, Release, Rule, Said, Together, When,
        World, Worlds,
    };
    use crate::amount::ScalarExpr;
    use crate::decimal::{read, Exponents};
    use crate::instant::{Precision, UtcInstant};
    use crate::name::{Clock, Scoped};
    use crate::num::{Int, Mag, PosMag, Sign, Q};
    use crate::opt::Opt;
    use crate::schema::{ByteSpan, Citation, Code, Digest, FixBasis};
    use crate::text::Text;

    fn text(written: &str) -> Text {
        Text::from_bytes(written.as_bytes())
    }

    fn code(registry: &str, written: &str) -> Code {
        Code {
            registry: text(registry),
            code: text(written),
        }
    }

    fn decimal(written: &str) -> Q {
        read(written.as_bytes(), Exponents::None).expect("a test's number is a decimal")
    }

    fn cited() -> Vec<Citation> {
        vec![Citation {
            source: code("source", "a product's terms"),
            version: Digest::from_bytes(&[3u8; 32]).expect("32 bytes are a digest"),
            span: ByteSpan::of(Mag::zero(), Mag::from_u64(10)).expect("0 is not past 10"),
        }]
    }

    fn settled() -> Box<ScalarExpr<PayInput>> {
        Box::new(ScalarExpr::Input {
            name: PayInput::Settled,
        })
    }

    fn param(at: usize) -> Box<ScalarExpr<PayInput>> {
        Box::new(ScalarExpr::Input {
            name: PayInput::Param { at },
        })
    }

    /// The settlement value, the one constant of both products.
    fn dollar() -> Box<ScalarExpr<PayInput>> {
        Box::new(ScalarExpr::Input {
            name: PayInput::Constant { at: 0 },
        })
    }

    fn nothing() -> Box<ScalarExpr<PayInput>> {
        Box::new(ScalarExpr::Const { value: Q::zero() })
    }

    fn if_le(
        a: Box<ScalarExpr<PayInput>>,
        b: Box<ScalarExpr<PayInput>>,
        when_le: Box<ScalarExpr<PayInput>>,
        otherwise: Box<ScalarExpr<PayInput>>,
    ) -> ScalarExpr<PayInput> {
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        }
    }

    /// Above a threshold, strictly: yes is paid where the settled value is past it.
    fn above(threshold: usize) -> (ScalarExpr<PayInput>, ScalarExpr<PayInput>) {
        (
            if_le(settled(), param(threshold), nothing(), dollar()),
            if_le(settled(), param(threshold), dollar(), nothing()),
        )
    }

    fn form(name: &str, sides: (ScalarExpr<PayInput>, ScalarExpr<PayInput>)) -> FormWritten {
        FormWritten {
            name: text(name),
            yes: sides.0,
            no: sides.1,
        }
    }

    /// BLS's 12-month change of CPI-U for the month at the parameter `period`.
    fn cpi(period: usize) -> QuantityRef {
        QuantityRef {
            party: code("party", "bls"),
            quantity: code("bls 12-month percent change", "CUUR0000SA0"),
            period,
        }
    }

    fn end_of_day(after: u64, zone: &str) -> Owed {
        Owed::ByEndOfDay {
            after: Mag::from_u64(after),
            zone: text(zone),
            days: Days::Calendar,
        }
    }

    fn reviewed(venue: &str, sum: bool, owed: Owed) -> BasisWritten {
        let dollar_sum = ScalarExpr::Input {
            name: PayInput::Constant { at: 0 },
        };
        BasisWritten {
            basis: FixBasis::Review,
            when: When::Reviewed {
                venue: code("party", venue),
            },
            fixes: Fixes::Pays {
                least: ScalarExpr::Const { value: Q::zero() },
                most: ScalarExpr::Input {
                    name: PayInput::Constant { at: 0 },
                },
                sum: if sum {
                    Opt::Some { value: dollar_sum }
                } else {
                    Opt::None
                },
            },
            owed,
            passages: cited(),
        }
    }

    fn settlement_value() -> Vec<ConstantWritten> {
        vec![ConstantWritten {
            name: text("settlementValue"),
            value: decimal("1.00"),
            asset: code("asset", "USD"),
            passages: cited(),
        }]
    }

    /// Kalshi's YOYCPI: reviewed first, where the Settlement Value is allocated between the
    /// sides; then the first release by the latest expiration; then the value its formula gives
    /// where there is none. Parameters: percent (0), floor (1), cap (2), month (3), latest
    /// expiration (4).
    fn yoycpi() -> ProductWritten {
        let below = (
            if_le(param(0), settled(), nothing(), dollar()),
            if_le(param(0), settled(), dollar(), nothing()),
        );
        let between = (
            if_le(
                param(1),
                settled(),
                Box::new(if_le(settled(), param(2), dollar(), nothing())),
                nothing(),
            ),
            if_le(
                param(1),
                settled(),
                Box::new(if_le(settled(), param(2), nothing(), dollar())),
                dollar(),
            ),
        );
        ProductWritten {
            product: code("kalshi product", "YOYCPI"),
            params: vec![
                text("percent"),
                text("floor"),
                text("cap"),
                text("month"),
                text("latestExpiration"),
            ],
            constants: settlement_value(),
            asset: code("asset", "USD"),
            bases: vec![
                reviewed("kalshi", true, end_of_day(0, "America/New_York")),
                BasisWritten {
                    basis: FixBasis::Nominal,
                    when: When::Released {
                        of: cpi(3),
                        deadline: Opt::Some { value: 4 },
                    },
                    fixes: Fixes::Released {
                        release: Release::First,
                    },
                    owed: end_of_day(1, "America/New_York"),
                    passages: cited(),
                },
                BasisWritten {
                    basis: FixBasis::Fallback,
                    when: When::Unreleased {
                        of: cpi(3),
                        deadline: Opt::Some { value: 4 },
                    },
                    fixes: Fixes::Open,
                    owed: end_of_day(1, "America/New_York"),
                    passages: cited(),
                },
            ],
            forms: vec![
                form("above", above(0)),
                form("below", below),
                form("between", between),
            ],
            passages: cited(),
        }
    }

    /// ForecastEx's CPIY: reviewed first, its terms stating no sum of the sides; then the first
    /// release whenever it comes; nothing where neither holds. Parameters: threshold (0), month
    /// (1).
    fn cpiy(sides: (ScalarExpr<PayInput>, ScalarExpr<PayInput>)) -> ProductWritten {
        ProductWritten {
            product: code("forecastex product", "CPIY"),
            params: vec![text("threshold"), text("month")],
            constants: settlement_value(),
            asset: code("asset", "USD"),
            bases: vec![
                reviewed("forecastex", false, Owed::Unbounded),
                BasisWritten {
                    basis: FixBasis::Nominal,
                    when: When::Released {
                        of: cpi(1),
                        deadline: Opt::None,
                    },
                    fixes: Fixes::Released {
                        release: Release::First,
                    },
                    owed: end_of_day(1, "America/Chicago"),
                    passages: cited(),
                },
            ],
            forms: vec![form("above", sides)],
            passages: cited(),
        }
    }

    fn holds(complemented: Complement) -> Option<Q> {
        match complemented {
            Complement::Holds { total } => Some(total),
            Complement::Unshown => None,
        }
    }

    #[test]
    fn each_form_s_sides_pay_one_dollar_together_in_every_world() {
        let product = yoycpi();
        for written in &product.forms {
            assert!(holds(complement(written, &product.constants)) == Some(Q::one()));
        }
        assert!(holds(complement(&cpiy(above(0)).forms[0], &settlement_value())) == Some(Q::one()));
        // Control: a no that is also paid at the threshold, beside a yes paid only below it. Below
        // it both pay, two dollars, so the assignments disagree.
        let overlapping = form(
            "below, overlapping",
            (
                if_le(param(0), settled(), nothing(), dollar()),
                if_le(settled(), param(0), dollar(), nothing()),
            ),
        );
        assert!(holds(complement(&overlapping, &product.constants)).is_none());
    }

    fn number(written: &str) -> Said {
        Said::Number {
            value: decimal(written),
        }
    }

    fn words(written: &str) -> Said {
        Said::Text {
            value: text(written),
        }
    }

    /// An instant on a test clock, to the second, `seconds` after the epoch.
    fn instant(seconds: u64) -> Said {
        Said::Instant {
            at: UtcInstant::on(
                Clock::of(Scoped::of(b"clock", b"utc")),
                Int::of(
                    Sign::Pos,
                    Mag::from_u64(seconds).mul(&Mag::from_u64(1_000_000_000)),
                ),
                Precision::of(PosMag::from_u64(1_000_000_000).expect("a second is not zero")),
            ),
        }
    }

    #[test]
    fn a_settled_value_at_the_threshold_pays_no_on_both_products() {
        let at_threshold = decimal("3.7");
        let kalshi_said = [
            number("3.7"),
            Said::Unsaid,
            Said::Unsaid,
            words("2026-11"),
            instant(1_000),
        ];
        let kalshi =
            pays(&yoycpi(), 0, &kalshi_said, &at_threshold).expect("above reads the percent");
        assert!(kalshi.yes == Q::zero() && kalshi.no == Q::one());
        let forecastex = pays(
            &cpiy(above(0)),
            0,
            &[number("3.7"), words("2026-11")],
            &at_threshold,
        )
        .expect("above reads the threshold");
        assert!(forecastex.yes == Q::zero() && forecastex.no == Q::one());
        let past =
            pays(&yoycpi(), 0, &kalshi_said, &decimal("3.8")).expect("above reads the percent");
        assert!(past.yes == Q::one() && past.no == Q::zero());
        // A percent the listing does not say leaves what it pays unsaid.
        let unsaid = [
            Said::Unsaid,
            Said::Unsaid,
            Said::Unsaid,
            words("2026-11"),
            instant(1_000),
        ];
        assert!(pays(&yoycpi(), 0, &unsaid, &at_threshold).is_none());
    }

    fn kalshi_position(
        product: usize,
        listing: &str,
        held: Held,
        percent: &str,
        month: &str,
        deadline: Said,
    ) -> Position {
        Position {
            listing: code("kalshi market", listing),
            product,
            form: 0,
            held,
            said: vec![
                number(percent),
                Said::Unsaid,
                Said::Unsaid,
                words(month),
                deadline,
            ],
        }
    }

    fn forecastex_position(product: usize, held: Held, threshold: Said, month: &str) -> Position {
        Position {
            listing: code("forecastex contract", "CPIY_1126_3.7"),
            product,
            form: 0,
            held,
            said: vec![threshold, words(month)],
        }
    }

    /// The least and the most positions held one contract each are paid together across a
    /// world's cells; none where a position is unresolved in one, or a cell's total is not shown.
    fn total(world: &World) -> Option<(Q, Q)> {
        let sizes: Vec<Q> = world.fates.iter().map(|_| Q::one()).collect();
        let mut found: Option<(Q, Q)> = None;
        for cell in &world.cells {
            let (low, high) = match together(cell, &world.determinations, &sizes) {
                Together::Within { least, most } => (least, most),
                Together::Unresolved | Together::Unshown => return None,
            };
            found = Some(match found {
                None => (low, high),
                Some((least, most)) => (least.min(&low), most.max(&high)),
            });
        }
        found
    }

    fn shown(found: &Worlds) -> &[World] {
        match found {
            Worlds::Shown {
                underlyings: _,
                deadlines: _,
                listings: _,
                worlds,
            } => worlds,
            Worlds::Unshown => panic!("the worlds are not shown"),
        }
    }

    /// The world where every underlying is released by every deadline and no listing is
    /// reviewed.
    fn released_unreviewed(found: &[World]) -> &World {
        found
            .iter()
            .find(|world| {
                world.ever.iter().all(|ever| *ever)
                    && world.by.iter().all(|line| line.iter().all(|met| *met))
                    && world.reviewed.iter().all(|reviewed| !*reviewed)
            })
            .expect("a world where every month is released in time and no one reviews")
    }

    #[test]
    fn kalshi_yes_and_forecastex_no_pay_one_dollar_where_bls_releases_the_month_in_time() {
        let products = [yoycpi(), cpiy(above(0))];
        let yes = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::Yes,
            "3.7",
            "2026-11",
            instant(1_000),
        );
        let no = forecastex_position(1, Held::No, number("3.7"), "2026-11");
        let found = worlds(&products, &[yes, no]);
        let all = shown(&found);
        // One underlying, BLS's release for November, by Kalshi's deadline, after it, or never;
        // each of the two listings reviewed or not.
        assert_eq!(all.len(), 12);
        let in_time = released_unreviewed(all);
        assert!(
            in_time.fates[0] == Fate::Basis { at: 1 } && in_time.fates[1] == Fate::Basis { at: 1 }
        );
        assert_eq!(in_time.cells.len(), 3, "below 3.7, at it, and above it");
        assert!(total(in_time) == Some((Q::one(), Q::one())));
        assert!(
            in_time.owed[0]
                == (Opt::Some {
                    value: end_of_day(1, "America/New_York")
                })
        );
        // Released after Kalshi's deadline: Kalshi on its formula's value, an underlying of its
        // own; ForecastEx on the release.
        let late = all
            .iter()
            .find(|world| world.ever[0] && !world.by[0][0] && world.reviewed.iter().all(|r| !*r))
            .expect("a late release");
        assert!(late.fates[0] == Fate::Basis { at: 2 } && late.fates[1] == Fate::Basis { at: 1 });
        assert_eq!(
            late.underlyings.len(),
            2,
            "the release, and Kalshi's value by its formula"
        );
        assert!(total(late) == Some((Q::zero(), decimal("2"))));
        // Never released, no review: ForecastEx is unresolved, and owes nothing yet.
        let never = all
            .iter()
            .find(|world| !world.ever[0] && world.reviewed.iter().all(|r| !*r))
            .expect("no release");
        assert!(never.fates[1] == Fate::Unresolved);
        assert!(matches!(never.owed[1], Opt::None));
        assert!(total(never).is_none());
        // Kalshi on the release while ForecastEx is unresolved: no fact makes it, so no world has
        // it.
        assert!(!all
            .iter()
            .any(|world| world.fates[0] == Fate::Basis { at: 1 }
                && world.fates[1] == Fate::Unresolved));
    }

    #[test]
    fn both_sides_of_one_listing_share_its_review_and_its_formula() {
        let products = [yoycpi(), cpiy(above(0))];
        let yes = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::Yes,
            "3.7",
            "2026-11",
            instant(1_000),
        );
        let no = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::No,
            "3.7",
            "2026-11",
            instant(1_000),
        );
        let found = worlds(&products, &[yes, no]);
        let all = shown(&found);
        // One listing: reviewed or not, never one side without the other; and in every world the
        // two sides pay the settlement value together, review and formula included.
        assert_eq!(all.len(), 6);
        for world in all {
            assert!(world.fates[0] == world.fates[1]);
            assert!(total(world) == Some((Q::one(), Q::one())));
        }
        // Unsaid, the latest expiration is still one deadline of the one listing: the same six
        // worlds, each paying one dollar. Named once per position, it would be two deadlines that
        // can be met apart, and a world paying one side on the release and the other on the
        // formula.
        let yes_unsaid = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::Yes,
            "3.7",
            "2026-11",
            Said::Unsaid,
        );
        let no_unsaid = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::No,
            "3.7",
            "2026-11",
            Said::Unsaid,
        );
        let unsaid = worlds(&products, &[yes_unsaid, no_unsaid]);
        assert_eq!(shown(&unsaid).len(), 6);
        for world in shown(&unsaid) {
            assert!(total(world) == Some((Q::one(), Q::one())));
        }
        // Control: ForecastEx's review states no sum, so both sides of one of its listings,
        // reviewed, are paid from nothing to two dollars.
        let fx_yes = forecastex_position(1, Held::Yes, number("3.7"), "2026-11");
        let fx_no = forecastex_position(1, Held::No, number("3.7"), "2026-11");
        let fx = worlds(&products, &[fx_yes, fx_no]);
        let reviewed = shown(&fx)
            .iter()
            .find(|world| world.reviewed[0])
            .expect("the listing reviewed");
        assert!(total(reviewed) == Some((Q::zero(), decimal("2"))));
    }

    #[test]
    fn a_release_is_one_instant_so_deadlines_in_order_cut_time_once() {
        // Two Kalshi months of one product would name two underlyings; two listings of one month
        // with deadlines a day apart name one underlying and two deadlines. In order, released by
        // the first, between the two, after both, or never: four, where every combination met and
        // missed would give five.
        let products = [yoycpi()];
        let early = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::Yes,
            "3.7",
            "2026-11",
            instant(1_000),
        );
        let late = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.8",
            Held::No,
            "3.8",
            "2026-11",
            instant(90_000),
        );
        let found = worlds(&products, &[early, late]);
        let all = shown(&found);
        let unreviewed: Vec<&World> = all
            .iter()
            .filter(|world| world.reviewed.iter().all(|r| !*r))
            .collect();
        assert_eq!(unreviewed.len(), 4);
        assert!(!unreviewed
            .iter()
            .any(|world| world.by[0][0] && !world.by[0][1]));
        // Control: deadlines the tape has not said cannot be put in order, so every combination of
        // them met and missed is given.
        let early_unsaid = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::Yes,
            "3.7",
            "2026-11",
            Said::Unsaid,
        );
        let late_unsaid = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.8",
            Held::No,
            "3.8",
            "2026-11",
            Said::Unsaid,
        );
        let unordered = worlds(&products, &[early_unsaid, late_unsaid]);
        let unordered_unreviewed = shown(&unordered)
            .iter()
            .filter(|world| world.reviewed.iter().all(|r| !*r))
            .count();
        assert_eq!(unordered_unreviewed, 5);
    }

    #[test]
    fn the_comparator_and_the_tape_decide_the_cells() {
        // Control: ForecastEx's question asked "at least", so its no is paid only below 3.7. At a
        // print of 3.7 neither side is paid.
        let at_least = (
            if_le(param(0), settled(), dollar(), nothing()),
            if_le(param(0), settled(), nothing(), dollar()),
        );
        let products = [yoycpi(), cpiy(at_least), cpiy(above(0))];
        let yes = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::Yes,
            "3.7",
            "2026-11",
            instant(1_000),
        );
        let no = forecastex_position(1, Held::No, number("3.7"), "2026-11");
        let found = worlds(&products, &[yes, no]);
        assert!(total(released_unreviewed(shown(&found))) == Some((Q::zero(), Q::one())));
        // A threshold the tape has not said: not shown.
        let unsaid = forecastex_position(2, Held::No, Said::Unsaid, "2026-11");
        let kalshi_again = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::Yes,
            "3.7",
            "2026-11",
            instant(1_000),
        );
        assert!(matches!(
            worlds(&products, &[kalshi_again, unsaid]),
            Worlds::Unshown
        ));
        // Two months: two underlyings, each released or not on its own, so no cell pays both on
        // one value. And a position naming no product among those given: not shown.
        let stray = Position {
            listing: code("forecastex contract", "CPIY_1126_3.7"),
            product: 3,
            form: 0,
            held: Held::No,
            said: vec![number("3.7"), words("2026-11")],
        };
        assert!(matches!(worlds(&products, &[stray]), Worlds::Unshown));
        let october = forecastex_position(2, Held::No, number("3.7"), "2026-10");
        let kalshi_third = kalshi_position(
            0,
            "KXCPIYOY-26NOV-T3.7",
            Held::Yes,
            "3.7",
            "2026-11",
            instant(1_000),
        );
        let apart = worlds(&products, &[kalshi_third, october]);
        let both_released = released_unreviewed(shown(&apart));
        assert_eq!(both_released.underlyings.len(), 2);
        assert!(total(both_released) == Some((Q::zero(), decimal("2"))));
    }

    #[test]
    fn positions_are_paid_together_by_their_sizes_and_a_determination_s_stated_sum() {
        let allocated = Determination {
            listing: code("kalshi market", "KXCPIYOY-26NOV-T3.7"),
            least: Q::zero(),
            most: Q::one(),
            sum: Opt::Some { value: Q::one() },
        };
        let cell = Cell {
            intervals: Vec::new(),
            paid: vec![
                Paid::Determined {
                    at: 0,
                    held: Held::Yes,
                },
                Paid::Determined {
                    at: 0,
                    held: Held::No,
                },
                Paid::Exact {
                    value: decimal("0.25"),
                },
            ],
        };
        // Two yes and one no of one allocation of a dollar: the no side's dollar share plus the
        // yes side's, which is paid once more, from one to two dollars; and four contracts of a
        // quarter.
        let sizes = [decimal("2"), decimal("1"), decimal("4")];
        assert!(
            together(&cell, core::slice::from_ref(&allocated), &sizes)
                == Together::Within {
                    least: decimal("2"),
                    most: decimal("3")
                }
        );
        // Control: where the terms state no sum, each side is determined apart, three contracts
        // each from nothing to a dollar.
        let apart = Determination {
            sum: Opt::None,
            ..allocated.clone()
        };
        assert!(
            together(&cell, &[apart], &sizes)
                == Together::Within {
                    least: decimal("1"),
                    most: decimal("4")
                }
        );
        // A sum no allocation within the least and the most reaches is not shown.
        let unreachable = Determination {
            sum: Opt::Some {
                value: decimal("3"),
            },
            ..allocated.clone()
        };
        assert!(together(&cell, &[unreachable], &sizes) == Together::Unshown);
        // Sizes that are not one for each position are not shown, and a position not yet
        // resolved is paid nothing yet.
        assert!(
            together(&cell, core::slice::from_ref(&allocated), &sizes[..2]) == Together::Unshown
        );
        let pending = Cell {
            intervals: Vec::new(),
            paid: vec![Paid::Unresolved],
        };
        assert!(together(&pending, &[], &[Q::one()]) == Together::Unresolved);
    }

    fn fault_of(product: ProductWritten) -> Option<Fault> {
        first_fault(&[product])
    }

    #[test]
    fn products_that_break_a_rule_are_refused_at_their_first_fault() {
        assert!(fault_of(yoycpi()).is_none());
        assert!(in_force(vec![yoycpi(), cpiy(above(0))]).is_some());
        // Its nominal basis is not paid on a release.
        let mut no_release = yoycpi();
        no_release.bases[1].fixes = Fixes::Open;
        assert!(
            fault_of(no_release)
                == Some(Fault::Product {
                    at: 0,
                    rule: Rule::NoNominalRelease
                })
        );
        // A basis paid on a release its condition does not make.
        let mut unmade = yoycpi();
        unmade.bases[2].fixes = Fixes::Released {
            release: Release::First,
        };
        assert!(
            fault_of(unmade)
                == Some(Fault::Basis {
                    product: 0,
                    at: 2,
                    rule: Rule::ReleasedByNoRelease
                })
        );
        // A condition reads a deadline the product does not state.
        let mut past = yoycpi();
        past.bases[1].when = When::Released {
            of: cpi(3),
            deadline: Opt::Some { value: 9 },
        };
        assert!(
            fault_of(past)
                == Some(Fault::Basis {
                    product: 0,
                    at: 1,
                    rule: Rule::PastItsInputs
                })
        );
        // A form reads a parameter the product does not state.
        let mut past_form = yoycpi();
        past_form.forms[0].yes = if_le(settled(), param(9), nothing(), dollar());
        assert!(
            fault_of(past_form)
                == Some(Fault::Form {
                    product: 0,
                    at: 0,
                    rule: Rule::PastItsInputs
                })
        );
        // A basis cites nothing.
        let mut uncited = yoycpi();
        uncited.bases[2].passages = Vec::new();
        assert!(
            fault_of(uncited)
                == Some(Fault::Basis {
                    product: 0,
                    at: 2,
                    rule: Rule::Uncited
                })
        );
        // A review's sum reads the settled value.
        let mut reads_it = yoycpi();
        reads_it.bases[0].fixes = Fixes::Pays {
            least: ScalarExpr::Const { value: Q::zero() },
            most: ScalarExpr::Input {
                name: PayInput::Constant { at: 0 },
            },
            sum: Opt::Some {
                value: ScalarExpr::Input {
                    name: PayInput::Settled,
                },
            },
        };
        assert!(
            fault_of(reads_it)
                == Some(Fault::Basis {
                    product: 0,
                    at: 0,
                    rule: Rule::PayoutsReadTheSettled
                })
        );
        // A product said twice.
        assert!(
            first_fault(&[yoycpi(), yoycpi()])
                == Some(Fault::Product {
                    at: 1,
                    rule: Rule::SaidTwice
                })
        );
    }
}
