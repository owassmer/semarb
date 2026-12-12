//! The settlement instrument (`docs/ACCEPTANCE.md` D4): every listing a venue has settled, its
//! compiled payout program evaluated in the exact kernel on the value the venue stated, held
//! against the venue's own fix.
//!
//! The reader under test is a function from a listing's rulebook and its closure to a program, so
//! one instrument scores every reader version. Its verdicts are derived state: the same view, the
//! same corpus and the same reader give the same verdicts.
//!
//! The settled universe is every listing the venue has fixed or declared finalized, so a venue
//! that settles a listing without stating its payout is still counted.
//!
//! A verdict evaluates the program's settled input on the figure the venue stated, so it holds as
//! far as that figure measures what the program reads. That identity is the reader's to establish
//! (D3), and it does not hold by default: Kalshi states one margin per spread event, the winner's,
//! for the markets on both teams, while each clause reads its own team's signed margin.

use std::collections::BTreeMap;

use exact::name::Agreement;
use exact::num::{Cmp, Q};
use exact::payout::{self, ProductWritten, Said};
use view::{LifecycleKind, LifecycleRecord, Listing, PayoutFix, View};

use crate::corpus::{Closure, Corpus, Rulebook};

/// A listing's compiled payout: its product, the form the listing names among the product's, and
/// what the listing says of each of the product's parameters, by place.
pub struct ListingProgram {
    pub product: ProductWritten,
    pub form: usize,
    pub said: Vec<Said>,
}

/// What the venue has said of one settled listing: its fix, its finalization, or both.
pub struct Settlement<'v> {
    pub listing: &'v Agreement,
    pub fix: Option<&'v PayoutFix>,
    pub finalized: Option<&'v LifecycleRecord>,
}

/// How a venue's settlement of a listing stands against the reader. Each settled listing has
/// exactly one.
pub enum Verdict {
    /// The venue's fix is preliminary and it has not declared the listing finalized.
    Preliminary,
    /// The venue declared the listing finalized and stated no payout for it.
    FinalizedUnpaid,
    /// The venue settled a listing it never declared to this view.
    Undeclared,
    /// The reader gives the listing no program.
    Uncompiled,
    /// The venue states the value it settled on as text, or states none, so the program's
    /// numeric reading has no input the venue gave.
    StatedNoNumber,
    /// The program pays the YES side exactly the fix's value on the value the venue stated.
    Reproduced,
    /// The program pays the YES side another amount on the value the venue stated, or reads a
    /// parameter the listing does not state as a number (`paid` is `None`).
    Departs { paid: Option<Q> },
}

fn key(agreement: &Agreement) -> (Vec<u8>, Vec<u8>) {
    let id = agreement.id();
    (id.registry().to_vec(), id.code().to_vec())
}

/// Every listing the venue has fixed or declared finalized, once each, in name order.
pub fn settlements(view: &View) -> Vec<Settlement<'_>> {
    let mut found: BTreeMap<(Vec<u8>, Vec<u8>), Settlement<'_>> = BTreeMap::new();
    for fix in view.payout_fixes().values() {
        found
            .entry(key(&fix.listing))
            .or_insert(Settlement {
                listing: &fix.listing,
                fix: None,
                finalized: None,
            })
            .fix = Some(fix);
    }
    for record in view.lifecycle_signals().values().flatten() {
        if record.kind == LifecycleKind::Finalized {
            found
                .entry(key(&record.target))
                .or_insert(Settlement {
                    listing: &record.target,
                    fix: None,
                    finalized: None,
                })
                .finalized = Some(record);
        }
    }
    found.into_values().collect()
}

fn against_fix(program: &ListingProgram, fix: &PayoutFix) -> Verdict {
    let Some(stated) = fix
        .stated_underlying
        .as_ref()
        .and_then(|s| s.value.as_ref())
    else {
        return Verdict::StatedNoNumber;
    };
    match payout::pays(&program.product, program.form, &program.said, stated) {
        Some(sides) if sides.yes.compare(&fix.value) == Cmp::Equal => Verdict::Reproduced,
        Some(sides) => Verdict::Departs {
            paid: Some(sides.yes),
        },
        None => Verdict::Departs { paid: None },
    }
}

/// Hold every settled listing in `view` against the program `compile` gives it, and hand each
/// settlement, its listing where declared, and its verdict to `each`.
pub fn judge(
    view: &View,
    corpus: &Corpus,
    mut compile: impl FnMut(&Rulebook<'_>, &Closure<'_>) -> Option<ListingProgram>,
    mut each: impl FnMut(&Settlement<'_>, Option<&Listing>, Verdict),
) {
    for settlement in settlements(view) {
        let Some(book) = Rulebook::listing(view, settlement.listing) else {
            each(&settlement, None, Verdict::Undeclared);
            continue;
        };
        let verdict = match (settlement.fix, settlement.finalized) {
            (None, _) => Verdict::FinalizedUnpaid,
            (Some(fix), None) if fix.preliminary => Verdict::Preliminary,
            (Some(fix), _) => match compile(&book, &book.close(corpus)) {
                None => Verdict::Uncompiled,
                Some(program) => against_fix(&program, fix),
            },
        };
        each(&settlement, Some(&book.listing), verdict);
    }
}
