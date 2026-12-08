//! The entries a description can give, each stated once.
//!
//! An entry of the world's logs is given by a description through four things that must agree:
//! the slots a row fills (`description`), the check that every place those slots read exists
//! (`row`), the building of the entry from what was bound (`establish`), and the entry itself
//! (`history`). Written out by hand they are four copies to keep true to one another. Here each
//! entry is one line of a table, and the first three are generated from it; the fourth is
//! held to it by the compiler, since the line's right side constructs the entry by its fields.
//!
//! A line reads: the template's variant, each of its slots with the kind of slot it is, and the
//! entry it builds from what the slots give.
//!
//! ```text
//! LevelNow { protocol: name(Protocol), side: side, price: number, qty: number }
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
//! | `opt_agreement`, `opt_interest` | the same, optionally | `Opt` of that name |
//! | `code`, `opt_code` | a key binding or a stated code | a writer's code for another entry |
//! | `number`, `opt_number` | an expression over number bindings | a rational |
//! | `side`, `flag`, `opt_flag`, `basis`, `count` | a binding or a stated symbol | the symbol |
//! | `text`, `opt_text` | a text binding or stated text | text |
//! | `instant`, `opt_instant` | an instant of the group | the instant |
//! | `unit` | stated dimensions, an asset by code or by key | a unit at a scale of one |
//! | `provision` | a source's name and a locator | a provision's identity |
//! | `target` | the balance, or an encumbrance for a purpose | where a posting lands |
//! | `version` | a source's name and a digest binding | a version of a source |
//! | `levels` | the elements of a list at which a condition holds | a side's levels |
//! | `opt_legs` | the elements of a list | what each leg delivered |
//! | `named` | a fixed list of names, each with a number | those of them that are said |
//! | `params` | a fixed list of names, each with what it holds | those of them that are said |
//! | `opt_state` | a key binding or a stated code, optionally | `Opt` of a state's name |
//!
//! The tables are macros that hand their lines to another macro, so each use (`template_of`,
//! `placed_of`, `built_of`) reads the same lines.

/// What a venue writes for a listing.
macro_rules! venue_entries {
    ($with:ident) => {
        $with! {
            VenueTemplate => VenueEntry, venue_entry_is_placed, venue_entry_of;
            BookSnapshot { protocol: name(Protocol), bids: levels, asks: levels }
                => VenueEntry::BookSnapshot { protocol, bids, asks };
            LevelNow { protocol: name(Protocol), side: side, price: number, qty: number }
                => VenueEntry::LevelNow { protocol, side, price, qty };
            LevelChange { protocol: name(Protocol), side: side, price: number, by: number }
                => VenueEntry::LevelChange { protocol, side, price, by };
            RowInserted {
                protocol: name(Protocol), side: side, position: count, price: number, qty: number
            } => VenueEntry::RowInserted { protocol, side, position, price, qty };
            RowUpdated {
                protocol: name(Protocol), side: side, position: count, price: number, qty: number
            } => VenueEntry::RowUpdated { protocol, side, position, price, qty };
            RowDeleted { protocol: name(Protocol), side: side, position: count }
                => VenueEntry::RowDeleted { protocol, side, position };
            Trade {
                protocol: name(Protocol), trade_id: code, aggressor_side: side, price: number,
                qty: number, legs: opt_legs
            } => VenueEntry::Trade { protocol, trade_id, aggressor_side, price, qty, legs };
            Fill {
                interest: name(Interest), account: name(Agreement), liquidity_role: opt_role,
                trade_id: code, price: number, qty: number, delivered_legs: opt_legs,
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
            Refusal { causing_act: code, code: text, reason: text }
                => VenueEntry::Refusal { causing_act, code, reason };
            // No line reads legs yet: no row has a listing's legs to read.
            ListingTerms { params: params, trading_state: opt_state }
                => VenueEntry::ListingTerms { params, legs: Vec::new(), trading_state };
            Attestation { projection: name(Quantity), value: number }
                => VenueEntry::Attestation { projection, value };
        }
    };
}

/// What a publisher writes of a quantity: a number in a unit, one of its codes, or an instant.
macro_rules! report_entries {
    ($with:ident) => {
        $with! {
            ReportTemplate => ReportEntry, report_is_placed, report_of;
            Number { value: number, in_unit: unit, revises: opt_code }
                => ReportEntry { reported: Reported::Number { value, unit: in_unit }, revises };
            Code { code: code, revises: opt_code }
                => ReportEntry { reported: Reported::Code { code }, revises };
            Instant { at: instant, revises: opt_code }
                => ReportEntry { reported: Reported::Instant { at }, revises };
        }
    };
}

/// What the holder of a power writes when it exercises it.
macro_rules! exercise_entries {
    ($with:ident) => {
        $with! {
            ExerciseTemplate => ExerciseEntry, exercise_is_placed, exercise_of;
            Fix {
                value: number, in_unit: unit, basis: basis, preliminary: opt_flag,
                revises: opt_code, result_label: opt_text
            } => ExerciseEntry::Fix {
                value, unit: in_unit, basis, preliminary, revises, result_label
            };
            Halt { halted: flag } => ExerciseEntry::Halt { halted };
            Bust { trade_id: code, reason: text } => ExerciseEntry::Bust { trade_id, reason };
            Amend { updated_params: params }
                => ExerciseEntry::Amend { updated_params, updated_legs: Vec::new() };
            Terminate { effective_at: instant } => ExerciseEntry::Terminate { effective_at };
        }
    };
}

/// What the keeper of an account writes.
macro_rules! keeper_entries {
    ($with:ident) => {
        $with! {
            KeeperTemplate => KeeperEntry, keeper_entry_is_placed, keeper_entry_of;
            Posting {
                term: provision, cause: code, asset: name(Asset), target: target,
                posted: number, resulting_balance: opt_number
            } => KeeperEntry::Posting {
                term, cause, asset, target, amount: posted, resulting_balance
            };
            Attestation {
                projection: name(Quantity), asset: name(Asset), valuation_basis: name(Quantity),
                value: number, in_unit: unit, prospective_act: opt_code
            } => KeeperEntry::Attestation {
                projection, asset, valuation_basis, value, unit: in_unit, prospective_act
            };
        }
    };
}

/// What the issuer of a source writes that a message can establish.
macro_rules! issuer_entries {
    ($with:ident) => {
        $with! {
            IssuerTemplate => IssuerEntry, issuer_entry_is_placed, issuer_entry_of;
            VersionIssued { version: version, effective_at: instant }
                => IssuerEntry::VersionIssued { version, effective_at };
            Withdrawn { version: version, effective_at: instant }
                => IssuerEntry::Withdrawn { version, effective_at };
        }
    };
}

/// What the parties to an agreement write, of the entries a message's slots can state.
macro_rules! parties_entries {
    ($with:ident) => {
        $with! {
            PartiesTemplate => PartiesEntry, parties_entry_is_placed, parties_entry_of;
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
    (number) => { NumberSlot };
    (opt_number) => { Opt<NumberSlot> };
    (side) => { SideSlot };
    (flag) => { FlagSlot };
    (opt_flag) => { Opt<FlagSlot> };
    (basis) => { BasisSlot };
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
}

/// A table's template: one variant a line, each slot of the type its kind is filled by.
macro_rules! template_of {
    (
        $template:ident => $entry:ident, $placed:ident, $built:ident;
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
    (number, $slot:ident, $here:ident, $env:ident) => {
        number_is_placed($slot, $env)
    };
    (opt_number, $slot:ident, $here:ident, $env:ident) => {
        optional_number_is_placed($slot, $env)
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
}

/// A table's check: every place each slot of an entry reads is a place.
macro_rules! placed_of {
    (
        $template:ident => $entry:ident, $placed:ident, $built:ident;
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
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : number , $($rest:tt)* ) => {
        match number_of($field, $env) {
            None => None,
            Some($field) => said_all!($env, $own ; $done ; $($rest)*),
        }
    };
    ( $env:ident, $own:ident ; $done:expr ; $field:ident : opt_number , $($rest:tt)* ) => {{
        let $field = optional_number_of($field, $env);
        said_all!($env, $own ; $done ; $($rest)*)
    }};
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
}

/// A table's builder: the entry a template gives over what a group and those around it bind,
/// where every slot it needs is said.
macro_rules! built_of {
    (
        $template:ident => $entry:ident, $placed:ident, $built:ident;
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
