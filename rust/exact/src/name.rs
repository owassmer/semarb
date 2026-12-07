//! Names.
//!
//! A name is what a writer calls a thing: a registry, and a code within it. The kernel holds a
//! name as the position of its first appearance among the names of its kind, so a table indexed
//! by a name is a vector, and two names are compared in one step.
//!
//! What the types give and withhold:
//!
//! - **A name has equality and nothing else.** No order, no arithmetic, no literal form. Nothing
//!   outside this crate can make one from bytes, so no code outside it can test a name against a
//!   name it wrote down. A name is obtained from the rows or from the view.
//! - **One name to a kind, a registry and a code.** `Names` only grows, and a name once given
//!   keeps its meaning.
//! - **The bytes behind a name can be read back**, for a person and for an encoder. No law reads
//!   them: what the kernel decides is the same under any renaming of every name at once.
//!
//! In Lean a name of kind `k` is `Name k`, a `ScopedName`. The abstraction of a name here is the
//! scoped name `Names` holds at its index. What is to be proved of `Names`: the map from names to
//! scoped names is injective, and `intern` leaves every earlier name's scoped name as it was.

use alloc::vec::Vec;

use crate::num::Cmp;

/// Bytes a writer wrote: a registry's name, a code. They are not text to the kernel, which
/// compares them and reads nothing in them.
#[derive(Clone, PartialEq, Eq)]
pub struct Text {
    bytes: Vec<u8>,
}

impl Text {
    pub fn from_bytes(bytes: &[u8]) -> Text {
        let mut held: Vec<u8> = Vec::new();
        let mut i: usize = 0;
        while i < bytes.len() {
            held.push(bytes[i]);
            i += 1;
        }
        Text { bytes: held }
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// The order of two byte strings: by the first byte at which they differ, and a proper prefix
/// before what it is a prefix of. It is the order `Names` searches by; it says nothing of the
/// things named.
fn order_of_bytes(left: &[u8], right: &[u8]) -> Cmp {
    let mut i: usize = 0;
    while i < left.len() && i < right.len() {
        if left[i] < right[i] {
            return Cmp::Less;
        }
        if left[i] > right[i] {
            return Cmp::Greater;
        }
        i += 1;
    }
    if left.len() < right.len() {
        Cmp::Less
    } else if left.len() > right.len() {
        Cmp::Greater
    } else {
        Cmp::Equal
    }
}

/// A registry: the scope within which a writer's codes are distinct.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Registry {
    index: usize,
}

/// A code in its registry, as `Names` holds it.
#[derive(Clone, PartialEq, Eq)]
pub struct Scoped {
    registry: Registry,
    code: Text,
}

impl Scoped {
    pub fn registry(&self) -> Registry {
        self.registry
    }

    pub fn code(&self) -> &[u8] {
        self.code.bytes()
    }
}

/// The order of a held name against a registry and a code: by registry index, then by code. Like
/// `order_of_bytes` it is the order searched by and says nothing of the things named.
fn order_of_scoped(held: &Scoped, registry: Registry, code: &[u8]) -> Cmp {
    if held.registry.index < registry.index {
        return Cmp::Less;
    }
    if held.registry.index > registry.index {
        return Cmp::Greater;
    }
    order_of_bytes(held.code.bytes(), code)
}

/// Where a key stands among the keys held, in the order they are searched by.
enum Place {
    /// It is held, at this index.
    Held { index: usize },
    /// It is not held, and would stand at this position of the order.
    Before { position: usize },
}

/// Put `index` at `position` of `order`, moving what stood from there on one place along.
fn insert_at(order: &mut Vec<usize>, position: usize, index: usize) {
    order.push(index);
    let mut i: usize = order.len() - 1;
    while i > position {
        let moved = order[i - 1];
        order[i] = moved;
        i -= 1;
    }
    order[position] = index;
}

/// The registries named so far. `held[i]` is registry `i`'s name; `order` lists the indices of
/// `held` by ascending name, so a name is found by bisection.
struct Registries {
    held: Vec<Text>,
    order: Vec<usize>,
}

impl Registries {
    fn empty() -> Registries {
        Registries {
            held: Vec::new(),
            order: Vec::new(),
        }
    }

    fn place(&self, name: &[u8]) -> Place {
        let mut low: usize = 0;
        let mut high: usize = self.order.len();
        while low < high {
            let middle = low + (high - low) / 2;
            let index = self.order[middle];
            match order_of_bytes(self.held[index].bytes(), name) {
                Cmp::Less => low = middle + 1,
                Cmp::Greater => high = middle,
                Cmp::Equal => return Place::Held { index },
            }
        }
        Place::Before { position: low }
    }

    fn intern(&mut self, name: &[u8]) -> usize {
        match self.place(name) {
            Place::Held { index } => index,
            Place::Before { position } => {
                let index = self.held.len();
                self.held.push(Text::from_bytes(name));
                insert_at(&mut self.order, position, index);
                index
            }
        }
    }
}

/// The names of one kind given so far. `held[i]` is what name `i` is; `order` lists the indices
/// of `held` by ascending registry index and then code.
struct Book {
    held: Vec<Scoped>,
    order: Vec<usize>,
}

impl Book {
    fn empty() -> Book {
        Book {
            held: Vec::new(),
            order: Vec::new(),
        }
    }

    fn place(&self, registry: Registry, code: &[u8]) -> Place {
        let mut low: usize = 0;
        let mut high: usize = self.order.len();
        while low < high {
            let middle = low + (high - low) / 2;
            let index = self.order[middle];
            match order_of_scoped(&self.held[index], registry, code) {
                Cmp::Less => low = middle + 1,
                Cmp::Greater => high = middle,
                Cmp::Equal => return Place::Held { index },
            }
        }
        Place::Before { position: low }
    }

    fn intern(&mut self, registry: Registry, code: &[u8]) -> usize {
        match self.place(registry, code) {
            Place::Held { index } => index,
            Place::Before { position } => {
                let index = self.held.len();
                self.held.push(Scoped {
                    registry,
                    code: Text::from_bytes(code),
                });
                insert_at(&mut self.order, position, index);
                index
            }
        }
    }

    fn scoped(&self, index: usize) -> Option<&Scoped> {
        if index < self.held.len() {
            Some(&self.held[index])
        } else {
            None
        }
    }
}

/// The kinds of thing the schema names, each with its type, its book in `Names`, the function
/// that gives a name (this crate's alone) and the function that reads one back.
macro_rules! kinds {
    ($( $(#[$about:meta])* $name:ident, $book:ident, $intern:ident, $scoped:ident; )+) => {
        $(
            $(#[$about])*
            #[derive(Clone, Copy, PartialEq, Eq)]
            pub struct $name {
                index: usize,
            }

            impl $name {
                /// Where a table indexed by this kind of name holds this one's row.
                pub(crate) fn index(self) -> usize {
                    self.index
                }
            }
        )+

        /// Every name given so far, by kind.
        pub struct Names {
            registries: Registries,
            $( $book: Book, )+
        }

        impl Names {
            /// No registry and no name.
            pub fn empty() -> Names {
                Names {
                    registries: Registries::empty(),
                    $( $book: Book::empty(), )+
                }
            }

            /// The registry of this name, given now if it is new.
            pub(crate) fn registry(&mut self, name: &[u8]) -> Registry {
                Registry {
                    index: self.registries.intern(name),
                }
            }

            /// A registry's name as its writer wrote it, where this `Names` gave that registry.
            pub fn registry_name(&self, registry: Registry) -> Option<&[u8]> {
                if registry.index < self.registries.held.len() {
                    Some(self.registries.held[registry.index].bytes())
                } else {
                    None
                }
            }

            $(
                /// The name of this code in this registry, given now if it is new.
                pub(crate) fn $intern(&mut self, registry: Registry, code: &[u8]) -> $name {
                    $name {
                        index: self.$book.intern(registry, code),
                    }
                }

                /// What a name is, in its writer's own registry and code, where this `Names`
                /// gave that name.
                pub fn $scoped(&self, name: $name) -> Option<&Scoped> {
                    self.$book.scoped(name.index)
                }
            )+
        }
    };
}

kinds! {
    /// One who can hold a role: a legal person, or a mechanism a source governs.
    Party, parties, party, party_scoped;
    /// A document or feed with an issuer, of which versions are read.
    Source, sources, source, source_scoped;
    /// An agreement: an account, a listing, a rail, a pool, a mandate.
    Agreement, agreements, agreement, agreement_scoped;
    /// A role a party fills under an agreement.
    Role, roles, role, role_scoped;
    /// A thing balances are counted in.
    Asset, assets, asset, asset_scoped;
    /// A clock a source or a host reads.
    Clock, clocks, clock, clock_scoped;
    /// A protocol of steps between states.
    Protocol, protocols, protocol, protocol_scoped;
    /// A state of a protocol.
    State, states, state, state_scoped;
    /// A step of a protocol.
    Step, steps, step, step_scoped;
    /// An interest standing under a protocol: an order, a quote, a request.
    Interest, interests, interest, interest_scoped;
    /// One occurrence in a mechanism's log, as its writer keys it.
    Occurrence, occurrences, occurrence, occurrence_scoped;
    /// A quantity a publisher reports.
    Quantity, quantities, quantity, quantity_scoped;
    /// Instruments a keeper's rule treats jointly.
    MarginGroup, margin_groups, margin_group, margin_group_scoped;
}
