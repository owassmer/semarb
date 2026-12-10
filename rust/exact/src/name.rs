//! Names.
//!
//! A name is what a writer calls a thing: a registry, and a code within it. That pair of byte
//! strings is the whole of a name's identity, as `Schema.lean`'s `ScopedName` has it, and a name
//! here holds exactly that. Two names are the same name when their bytes are, wherever and
//! whenever each was read, so a name means the same in every view, after every restart and under
//! any order of arrival.
//!
//! What the types give and withhold:
//!
//! - **One type to a kind.** A party is not an asset, though the bytes may be equal.
//! - **A name has equality and nothing else.** No order, no arithmetic, no literal form. A name is
//!   constructed by codecs and views from the publisher's registry and code bytes; exact laws never
//!   inspect those bytes, so every kernel judgment is invariant under any global renaming.
//! - **A kind nothing gives has no constructor.** Every kind of the schema has its type. A kind
//!   has a constructor once something in this crate gives a name of it (`constructors!`), so of
//!   a kind that is not there yet, no name exists.
//! - **The bytes behind a name can be read back**, for a person and for an encoder. No law reads
//!   them: what the kernel decides is the same under any renaming of every name at once.

use crate::text::Text;

/// A code in its registry: a writer's own identifier for a thing.
#[derive(Clone, PartialEq, Eq)]
pub struct Scoped {
    registry: Text,
    code: Text,
}

impl Scoped {
    pub fn of(registry: &[u8], code: &[u8]) -> Scoped {
        Scoped {
            registry: Text::from_bytes(registry),
            code: Text::from_bytes(code),
        }
    }

    /// The registry: the scope within which its writer's codes are distinct.
    pub fn registry(&self) -> &[u8] {
        self.registry.bytes()
    }

    pub fn code(&self) -> &[u8] {
        self.code.bytes()
    }
}

/// The kinds of thing the schema names, each with its type. One for each of `Schema.lean`'s
/// `Kind`.
macro_rules! kinds {
    ($( $(#[$about:meta])* $name:ident; )+) => {
        $(
            $(#[$about])*
            #[derive(Clone, PartialEq, Eq)]
            pub struct $name {
                id: Scoped,
            }

            impl $name {
                /// What the name is, in its writer's own registry and code.
                pub fn id(&self) -> &Scoped {
                    &self.id
                }
            }
        )+
    };
}

/// The one way a name of a kind is made, for each kind that something in this crate gives.
macro_rules! constructors {
    ($( $name:ident ),+ $(,)?) => {
        $(
            impl $name {
                pub fn of(id: Scoped) -> $name {
                    $name { id }
                }
            }
        )+
    };
}

kinds! {
    /// One who can hold a role: a legal person, or a mechanism a source governs.
    Party;
    /// A document or feed with an issuer, of which versions are read.
    Source;
    /// An agreement: an account, a listing, a rail, a pool, a mandate.
    Agreement;
    /// A role a party fills under an agreement.
    Role;
    /// A thing balances are counted in.
    Asset;
    /// A clock a source or a host reads.
    Clock;
    /// A protocol of steps between states.
    Protocol;
    /// A state of a protocol.
    State;
    /// A step of a protocol.
    Step;
    /// An interest standing under a protocol: an order, a quote, a request.
    Interest;
    /// One occurrence in a mechanism's log, as its writer keys it.
    Occurrence;
    /// A quantity a publisher reports, or a term or a field states.
    Quantity;
    /// Instruments a keeper's rule treats jointly.
    MarginGroup;
    /// A registry, as the one who issues its codes is named.
    Registry;
}

// An occurrence, a margin group and a registry are given by nothing yet: no entry that holds
// one has a line in `table.rs`.
constructors!(
    Party, Source, Agreement, Role, Asset, Clock, Protocol, State, Step, Interest, Quantity
);

#[cfg(test)]
mod tests {
    //! A name is its bytes, whole.

    use super::{Asset, Scoped};

    fn asset(registry: &str, code: &str) -> Asset {
        Asset::of(Scoped::of(registry.as_bytes(), code.as_bytes()))
    }

    /// Two readings of one registry and code are one name, with no table between them.
    #[test]
    fn a_name_read_twice_is_one_name() {
        assert!(asset("iso4217", "USD") == asset("iso4217", "USD"));
    }

    #[test]
    fn a_code_is_a_name_only_in_its_registry() {
        assert!(asset("iso4217", "USD") != asset("kalshi", "USD"));
        assert!(asset("iso4217", "USD") != asset("iso4217", "USDC"));
        assert!(asset("iso4217", "USD") != asset("iso4217", "usd"));
        // The pair is two byte strings, not their concatenation.
        assert!(asset("ab", "c") != asset("a", "bc"));
    }

    #[test]
    fn the_bytes_are_read_back_as_written() {
        let name = asset("iso4217", "USD");
        assert_eq!(name.id().registry(), b"iso4217");
        assert_eq!(name.id().code(), b"USD");
    }
}
