//! The entries a description can give, each stated once.
//!
//! An entry of the world's logs is given by a description through five things that must agree:
//! the slots a row fills (`description`), the check that every place those slots read exists
//! and the check that every number they give is of the dimension its part of the entry takes
//! (`row`), the building of the entry from what was bound (`establish`), and the entry itself
//! (`history`). Written out by hand they are five copies to keep true to one another. Here each
//! entry is one line of a table, and the first four are generated from it; the fifth is
//! held to it by the compiler, since the line's right side constructs the entry by its fields.
//!
//! A line reads: the template's variant, each of its slots with the kind of slot it is, and the
//! entry it builds from what the slots give.
//!
//! ```text
//! LevelNow { protocol: name(Protocol), side: side, price: price, qty: qty }
//!     => VenueEntry::LevelNow { protocol, side, price, qty };
//! ```
//!
//! A slot is not named for a module of this crate (`in_unit`, `posted`): in a generated arm a
//! slot's name is a local, and a local of a module's name hides the module in the model.
//!
//! A slot's kind says what fills it, what reading it gives, and whether the entry needs it.
//! An entry is given where every slot it needs is said. A kind beginning `opt_` is an optional
//! part: where the row fills none, or what it reads is not said, the part is none and the
//! entry stands.
//!
//! | Kind | Filled by | Gives |
//! |---|---|---|
//! | `name(K)` | a key binding or a stated code | the name of kind `K` |
//! | `opt_agreement`, `opt_interest`, `opt_role`, `opt_state` | the same, optionally | `Opt` of that name |
//! | `code`, `opt_code` | a key binding or a stated code | a writer's code for another entry |
//! | `side`, `flag`, `opt_flag`, `basis`, `opt_basis`, `count` | a binding or a stated symbol | the symbol |
//! | `text`, `opt_text` | a text binding or stated text | text |
//! | `instant`, `opt_instant` | an instant of the group | the instant |
//! | `unit` | stated dimensions, an asset by code or by key | a unit at a scale of one |
//! | `provision` | a source's name and a locator | a provision's identity |
//! | `target` | the balance, or an encumbrance for a purpose | where a posting lands |
//! | `version` | a source's name and a digest binding | a version of a source |
//! | `levels` | the elements of a list at which a condition holds | a side's levels |
//! | `opt_legs` | the elements of a list | what each leg delivered |
//! | `named` | a fixed list of names, each with a number | those of them that are said |
//! | `extent` | a stated extent | how far a book's statement reaches on each side |
//! | `params` | a fixed list of names, each with what it holds | those of them that are said |
//!
//! A number's kind is the dimension its part of the entry takes. Each is filled by an
//! expression over number bindings and gives a rational, and a row whose expression is of
//! another dimension is not a row.
//!
//! | Kind | The number is |
//! |---|---|
//! | `price` | a price of the entry's subject |
//! | `qty` | a quantity of the entry's subject |
//! | `amount(slot)`, `opt_amount(slot)` | an amount of the asset the name slot beside it gives |
//! | `valued(slot)` | in the unit the unit slot beside it states |
//! | `quantified(slot)` | of the quantity the name slot beside it gives |
//!
//! Within the list kinds: a level's price and quantity are the subject's; a leg's quantity is
//! an amount of the leg's instrument and its price is the price of that instrument; a named
//! number and a parameter's number are of the quantity each is named for.
//!
//! The tables are macros that hand their lines to another macro, so each use (`template_of`,
//! `placed_of`, `measured_of`, `built_of`) reads the same lines. The tables are exported, so
//! that a reader of descriptions from another notation, outside this crate, is one more thing
//! generated from the same lines and stops compiling at a line or a kind it does not have.

/// What a venue writes for a listing.
#[macro_export]
macro_rules! venue_entries {
    ($with:ident) => {
        $with! {
            VenueTemplate => VenueEntry, venue_entry_is_placed, venue_entry_of,
                venue_entry_is_measured;
            BookSnapshot { protocol: name(Protocol), bids: levels, asks: levels, extent: extent }
                => VenueEntry::BookSnapshot { protocol, bids, asks, extent };
            BookHidden { protocol: name(Protocol) } => VenueEntry::BookHidden { protocol };
            LevelNow { protocol: name(Protocol), side: side, price: price, qty: qty }
                => VenueEntry::LevelNow { protocol, side, price, qty };
            LevelChange { protocol: name(Protocol), side: side, price: price, by: qty }
                => VenueEntry::LevelChange { protocol, side, price, by };
            RowInserted {
                protocol: name(Protocol), side: side, position: count, price: price, qty: qty
            } => VenueEntry::RowInserted { protocol, side, position, price, qty };
            RowUpdated {
                protocol: name(Protocol), side: side, position: count, price: price, qty: qty
            } => VenueEntry::RowUpdated { protocol, side, position, price, qty };
            RowDeleted { protocol: name(Protocol), side: side, position: count }
                => VenueEntry::RowDeleted { protocol, side, position };
            RowsReset { protocol: name(Protocol) } => VenueEntry::RowsReset { protocol };
            Trade {
                protocol: name(Protocol), trade_id: code, aggressor_side: side, price: price,
                qty: qty, legs: opt_legs
            } => VenueEntry::Trade { protocol, trade_id, aggressor_side, price, qty, legs };
            Fill {
                interest: name(Interest), account: name(Agreement), liquidity_role: opt_role,
                trade_id: code, price: price, qty: qty, delivered_legs: opt_legs,
                spawned_interest: opt_interest
            } => VenueEntry::Fill {
                interest, account, liquidity_role, trade_id, price, qty, delivered_legs,
                spawned_interest
            };
            InterestStep {
                interest: name(Interest), protocol: name(Protocol), step: name(Step),
                account: opt_agreement, fields: named, deadline: opt_instant,
                causing_act: opt_code, spawned_interest: opt_interest
            } => VenueEntry::InterestStep {
                interest, protocol, step, account, fields, deadline, causing_act,
                spawned_interest
            };
            InterestState {
                interest: name(Interest), protocol: name(Protocol), state: name(State),
                account: opt_agreement, fields: named
            } => VenueEntry::InterestState { interest, protocol, state, account, fields };
            Alias { interest: name(Interest), alias: name(Interest) }
                => VenueEntry::Alias { interest, alias };
            Refusal { causing_act: code, code: text, reason: text }
                => VenueEntry::Refusal { causing_act, code, reason };
            // No slot reads legs yet: no row has a listing's legs to read. So the legs are not
            // said, which is not a listing of no legs.
            ListingTerms { params: params, trading_state: opt_state }
                => VenueEntry::ListingTerms { params, legs: Opt::None, trading_state };
            AgreementTerms { params: params } => VenueEntry::AgreementTerms { params };
            Attestation { projection: name(Quantity), value: quantified(projection) }
                => VenueEntry::Attestation { projection, value };
        }
    };
}

/// What a publisher writes of a quantity: a number in a unit, one of its codes, or an instant.
#[macro_export]
macro_rules! report_entries {
    ($with:ident) => {
        $with! {
            ReportTemplate => ReportEntry, report_is_placed, report_of, report_is_measured;
            Number { value: valued(in_unit), in_unit: unit, revises: opt_code }
                => ReportEntry { reported: Reported::Number { value, unit: in_unit }, revises };
            Code { code: code, revises: opt_code }
                => ReportEntry { reported: Reported::Code { code }, revises };
            Instant { at: instant, revises: opt_code }
                => ReportEntry { reported: Reported::Instant { at }, revises };
        }
    };
}

/// What the holder of a power writes when it exercises it.
#[macro_export]
macro_rules! exercise_entries {
    ($with:ident) => {
        $with! {
            ExerciseTemplate => ExerciseEntry, exercise_is_placed, exercise_of,
                exercise_is_measured;
            Fix {
                value: valued(in_unit), in_unit: unit, basis: opt_basis, preliminary: opt_flag,
                revises: opt_code, result_label: opt_text
            } => ExerciseEntry::Fix {
                value, unit: in_unit, basis, preliminary, revises, result_label
            };
            Halt { halted: flag } => ExerciseEntry::Halt { halted };
            Bust { trade_id: code, reason: text } => ExerciseEntry::Bust { trade_id, reason };
            // As a listing's terms: no slot reads legs yet, so the amendment does not speak of
            // them.
            Amend { updated_params: params }
                => ExerciseEntry::Amend { updated_params, updated_legs: Opt::None };
            Terminate { effective_at: instant } => ExerciseEntry::Terminate { effective_at };
        }
    };
}

/// What the keeper of an account writes.
#[macro_export]
macro_rules! keeper_entries {
    ($with:ident) => {
        $with! {
            KeeperTemplate => KeeperEntry, keeper_entry_is_placed, keeper_entry_of,
                keeper_entry_is_measured;
            Posting {
                term: provision, cause: code, asset: name(Asset), target: target,
                posted: amount(asset), resulting_balance: opt_amount(asset)
            } => KeeperEntry::Posting {
                term, cause, asset, target, amount: posted, resulting_balance
            };
            Attestation {
                projection: name(Quantity), asset: name(Asset), valuation_basis: name(Quantity),
                value: valued(in_unit), in_unit: unit, prospective_act: opt_code
            } => KeeperEntry::Attestation {
                projection, asset, valuation_basis, value, unit: in_unit, prospective_act
            };
        }
    };
}

/// What the issuer of a source writes that a message can establish.
#[macro_export]
macro_rules! issuer_entries {
    ($with:ident) => {
        $with! {
            IssuerTemplate => IssuerEntry, issuer_entry_is_placed, issuer_entry_of,
                issuer_entry_is_measured;
            VersionIssued { version: version, effective_at: instant }
                => IssuerEntry::VersionIssued { version, effective_at };
            Withdrawn { version: version, effective_at: instant }
                => IssuerEntry::Withdrawn { version, effective_at };
            Served { version: version } => IssuerEntry::Served { version };
        }
    };
}

/// What the parties to an agreement write, of the entries a message's slots can state.
#[macro_export]
macro_rules! parties_entries {
    ($with:ident) => {
        $with! {
            PartiesTemplate => PartiesEntry, parties_entry_is_placed, parties_entry_of,
                parties_entry_is_measured;
            RoleAssigned { role: name(Role), party: name(Party), effective_at: instant }
                => PartiesEntry::RoleAssigned { role, party, effective_at };
            Ended { effective_at: instant } => PartiesEntry::Ended { effective_at };
        }
    };
}

/// The type of slot a kind is filled by.
macro_rules! slot_type {
    (name) => { NameSlot };
    (opt_agreement) => { Opt<NameSlot> };
    (opt_interest) => { Opt<NameSlot> };
    (opt_role) => { Opt<NameSlot> };
    (code) => { CodeSlot };
    (opt_code) => { Opt<CodeSlot> };
    (price) => { NumberSlot };
    (qty) => { NumberSlot };
    (amount) => { NumberSlot };
    (opt_amount) => { Opt<NumberSlot> };
    (valued) => { NumberSlot };
    (quantified) => { NumberSlot };
    (side) => { SideSlot };
    (flag) => { FlagSlot };
    (opt_flag) => { Opt<FlagSlot> };
    (basis) => { BasisSlot };
    (opt_basis) => { Opt<BasisSlot> };
    (count) => { CountSlot };
    (text) => { TextSlot };
    (opt_text) => { Opt<TextSlot> };
    (instant) => { InstantAt };
    (opt_instant) => { Opt<InstantAt> };
    (unit) => { UnitSlot };
    (provision) => { ProvisionSlot };
    (target) => { TargetSlot };
    (version) => { VersionSlot };
    (levels) => { Levels };
    (opt_legs) => { Opt<Legs> };
    (named) => { Vec<NamedSlot> };
    (params) => { Vec<ParamSlot> };
    (opt_state) => { Opt<NameSlot> };
    (extent) => { ExtentSlot };
}

/// A table's template: one variant a line, each slot of the type its kind is filled by.
macro_rules! template_of {
    (
        $template:ident => $entry:ident, $placed:ident, $built:ident, $measured:ident;
        $( $variant:ident { $( $field:ident : $kind:ident $( ( $arg:ident ) )? ),* }
            => $done:expr ; )*
    ) => {
        /// An entry as slots: one variant for each line of its table in `table.rs`.
        #[allow(
            clippy::large_enum_variant,
            reason = "a description is built once and read by reference"
        )]
        pub enum $template {
            $( $variant { $( $field : slot_type!($kind) ),* } ),*
        }
    };
}

/// Whether every place a slot of a kind reads is a place. `$here` is the counts of the group
/// the output is given in, with those of its lists, and `$env` those of it and the groups
/// around it.
macro_rules! slot_is_placed {
    (name, $slot:ident, $here:ident, $env:ident) => {
        name_is_placed($slot, $env)
    };
    (opt_agreement, $slot:ident, $here:ident, $env:ident) => {
        optional_name_is_placed($slot, $env)
    };
    (opt_interest, $slot:ident, $here:ident, $env:ident) => {
        optional_name_is_placed($slot, $env)
    };
    (opt_role, $slot:ident, $here:ident, $env:ident) => {
        optional_name_is_placed($slot, $env)
    };
    (code, $slot:ident, $here:ident, $env:ident) => {
        code_is_placed($slot, $env)
    };
    (opt_code, $slot:ident, $here:ident, $env:ident) => {
        optional_code_is_placed($slot, $env)
    };
    (price, $slot:ident, $here:ident, $env:ident) => {
        number_is_placed($slot, $env)
    };
    (qty, $slot:ident, $here:ident, $env:ident) => {
        number_is_placed($slot, $env)
    };
    (amount, $slot:ident, $here:ident, $env:ident) => {
        number_is_placed($slot, $env)
    };
    (opt_amount, $slot:ident, $here:ident, $env:ident) => {
        optional_number_is_placed($slot, $env)
    };
    (valued, $slot:ident, $here:ident, $env:ident) => {
        number_is_placed($slot, $env)
    };
    (quantified, $slot:ident, $here:ident, $env:ident) => {
        number_is_placed($slot, $env)
    };
    (side, $slot:ident, $here:ident, $env:ident) => {
        side_is_placed($slot, $env)
    };
    (flag, $slot:ident, $here:ident, $env:ident) => {
        flag_is_placed($slot, $env)
    };
    (opt_flag, $slot:ident, $here:ident, $env:ident) => {
        optional_flag_is_placed($slot, $env)
    };
    (basis, $slot:ident, $here:ident, $env:ident) => {
        basis_is_placed($slot, $env)
    };
    (opt_basis, $slot:ident, $here:ident, $env:ident) => {
        optional_basis_is_placed($slot, $env)
    };
    (count, $slot:ident, $here:ident, $env:ident) => {
        count_is_placed($slot, $env)
    };
    (text, $slot:ident, $here:ident, $env:ident) => {
        text_is_placed($slot, $env)
    };
    (opt_text, $slot:ident, $here:ident, $env:ident) => {
        optional_text_is_placed($slot, $env)
    };
    (instant, $slot:ident, $here:ident, $env:ident) => {
        is_instant($env, *$slot)
    };
    (opt_instant, $slot:ident, $here:ident, $env:ident) => {
        optional_instant_is_placed($slot, $env)
    };
    (unit, $slot:ident, $here:ident, $env:ident) => {
        unit_is_placed($slot, $env)
    };
    (provision, $slot:ident, $here:ident, $env:ident) => {
        provision_is_placed($slot, $env)
    };
    (target, $slot:ident, $here:ident, $env:ident) => {
        target_is_placed($slot, $env)
    };
    (version, $slot:ident, $here:ident, $env:ident) => {
        version_is_placed($slot, $env)
    };
    (levels, $slot:ident, $here:ident, $env:ident) => {
        levels_are_placed($slot, $here, $env)
    };
    (opt_legs, $slot:ident, $here:ident, $env:ident) => {
        optional_legs_are_placed($slot, $here, $env)
    };
    (named, $slot:ident, $here:ident, $env:ident) => {
        named_are_placed($slot, $env)
    };
    (params, $slot:ident, $here:ident, $env:ident) => {
        params_are_placed($slot, $env)
    };
    (opt_state, $slot:ident, $here:ident, $env:ident) => {
        optional_name_is_placed($slot, $env)
    };
    (extent, $slot:ident, $here:ident, $env:ident) => {
        true
    };
}

/// A table's check: every place each slot of an entry reads is a place.
macro_rules! placed_of {
    (
        $template:ident => $entry:ident, $placed:ident, $built:ident, $measured:ident;
        $( $variant:ident { $( $field:ident : $kind:ident $( ( $arg:ident ) )? ),* }
            => $done:expr ; )*
    ) => {
        // One signature for every table: a table none of whose slots is a list does not
        // read the group's lists.
        #[allow(unused_variables)]
        fn $placed(entry: &$template, here: &Counted, env: &[Counts]) -> bool {
            match entry {
                $( $template::$variant { $( $field ),* } => {
                    let all = true;
                    $(
                        let placed = slot_is_placed!($kind, $field, here, env);
                        let all = both(all, placed);
                    )*
                    all
                } )*
            }
        }
    };
}

/// Whether a slot of a kind gives a number of the dimension its part of the entry takes. A
/// kind that gives no number has nothing to hold to, and each says so here: a kind with no arm
/// does not compile, so a new kind of number cannot go unmeasured. `$root` is the row's root
/// group with what its numbers are in, and `$path` the chain of lists to the group the output
/// is given in.
macro_rules! slot_is_measured {
    (price, $slot:ident, $root:ident, $path:ident) => {
        number_is_a_price($slot, $root, $path)
    };
    (qty, $slot:ident, $root:ident, $path:ident) => {
        number_is_a_quantity($slot, $root, $path)
    };
    (amount ( $of:ident ), $slot:ident, $root:ident, $path:ident) => {
        amount_is_of($slot, $of, $root, $path)
    };
    (opt_amount ( $of:ident ), $slot:ident, $root:ident, $path:ident) => {
        optional_amount_is_of($slot, $of, $root, $path)
    };
    (valued ( $of:ident ), $slot:ident, $root:ident, $path:ident) => {
        number_is_in_unit($slot, $of, $root, $path)
    };
    (quantified ( $of:ident ), $slot:ident, $root:ident, $path:ident) => {
        number_is_of_quantity($slot, $of, $root, $path)
    };
    (levels, $slot:ident, $root:ident, $path:ident) => {
        levels_are_measured($slot, $root, $path)
    };
    (opt_legs, $slot:ident, $root:ident, $path:ident) => {
        optional_legs_are_measured($slot, $root, $path)
    };
    (named, $slot:ident, $root:ident, $path:ident) => {
        named_are_measured($slot, $root, $path)
    };
    (params, $slot:ident, $root:ident, $path:ident) => {
        params_are_measured($slot, $root, $path)
    };
    (name ( $kind:ident ), $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_agreement, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_interest, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_role, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_state, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (code, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_code, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (side, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (flag, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_flag, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (basis, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_basis, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (count, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (text, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_text, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (instant, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (opt_instant, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (unit, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (provision, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (target, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (version, $slot:ident, $root:ident, $path:ident) => {
        true
    };
    (extent, $slot:ident, $root:ident, $path:ident) => {
        true
    };
}

/// A table's second check: every number each slot of an entry gives is of the dimension that
/// part of the entry takes.
macro_rules! measured_of {
    (
        $template:ident => $entry:ident, $placed:ident, $built:ident, $measured:ident;
        $( $variant:ident { $( $field:ident : $kind:ident $( ( $arg:ident ) )? ),* }
            => $done:expr ; )*
    ) => {
        // One signature for every table: a table none of whose slots is a number reads
        // neither the row's numbers nor the chain to its group.
        #[allow(unused_variables)]
        fn $measured(entry: &$template, root: &Counted, path: &[usize]) -> bool {
            match entry {
                $( $template::$variant { $( $field ),* } => {
                    let all = true;
                    $(
                        let measured =
                            slot_is_measured!($kind $( ( $arg ) )?, $field, root, path);
                        let all = both(all, measured);
                    )*
                    all
                } )*
            }
        }
    };
}

/// An entry built from its slots, one at a time: a slot the entry needs that is not said
/// leaves it not given, and an optional slot gives its part or none.
macro_rules! said_all {
    ( $env:ident, $own:ident ; $done:expr ; ) => { Some($done) };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : name ( $kind:ident ) , $($rest:tt)* ) => {
        match code_of_name($field, $env) {
            None => None,
            Some(code) => {
                let $field = $kind::of(code);
                said_all!($env, $own ; $done ; $($rest)*)
            }
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_agreement , $($rest:tt)* ) => {{
        let $field = optional_agreement_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_interest , $($rest:tt)* ) => {{
        let $field = optional_interest_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_role , $($rest:tt)* ) => {{
        let $field = optional_role_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : code , $($rest:tt)* ) => {
        match code_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_code , $($rest:tt)* ) => {{
        let $field = optional_code_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : price , $($rest:tt)* ) => {
        match number_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : qty , $($rest:tt)* ) => {
        match number_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : amount ( $of:ident ) , $($rest:tt)* ) => {
        match number_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_amount ( $of:ident ) , $($rest:tt)* ) => {{
        let $field = optional_number_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : valued ( $of:ident ) , $($rest:tt)* ) => {
        match number_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : quantified ( $of:ident ) , $($rest:tt)* ) => {
        match number_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : side , $($rest:tt)* ) => {
        match side_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : flag , $($rest:tt)* ) => {
        match flag_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_flag , $($rest:tt)* ) => {{
        let $field = optional_flag_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : basis , $($rest:tt)* ) => {
        match basis_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_basis , $($rest:tt)* ) => {{
        let $field = optional_basis_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : count , $($rest:tt)* ) => {
        match count_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : text , $($rest:tt)* ) => {
        match text_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_text , $($rest:tt)* ) => {{
        let $field = optional_text_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : instant , $($rest:tt)* ) => {
        match instant_at($env, *$field) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_instant , $($rest:tt)* ) => {{
        let $field = optional_instant_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : unit , $($rest:tt)* ) => {
        match unit_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : provision , $($rest:tt)* ) => {
        match provision_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : target , $($rest:tt)* ) => {
        match target_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : version , $($rest:tt)* ) => {
        match version_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : levels , $($rest:tt)* ) => {
        match levels_of($field, $env, $own) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_legs , $($rest:tt)* ) => {{
        let $field = optional_legs_of($field, $env, $own);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : named , $($rest:tt)* ) => {{
        let $field = named_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : params , $($rest:tt)* ) => {{
        let $field = params_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_state , $($rest:tt)* ) => {{
        let $field = optional_state_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : extent , $($rest:tt)* ) => {{
        let $field = extent_of($field);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
}

/// A table's builder: the entry a template gives over what a group and those around it bind,
/// where every slot it needs is said.
macro_rules! built_of {
    (
        $template:ident => $entry:ident, $placed:ident, $built:ident, $measured:ident;
        $( $variant:ident { $( $field:ident : $kind:ident $( ( $arg:ident ) )? ),* }
            => $done:expr ; )*
    ) => {
        // One signature for every table: a table none of whose slots is a list does not
        // read the group's own lists.
        #[allow(unused_variables)]
        fn $built(entry: &$template, env: &[Values], own: &Scope) -> Option<$entry> {
            match entry {
                $( $template::$variant { $( $field ),* } => {
                    said_all!(env, own ; $done ; $( $field : $kind $( ( $arg ) )? , )* )
                } )*
            }
        }
    };
}
