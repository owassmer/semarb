//! The typed program seam into the exact joint settlement relation. Each interpretation uses
//! one world for every position, including the shared graded determinations of its listings.

use exact::name::{Agreement, Source};
use exact::num::Mag;
use exact::payout::{self, Cell, Position, ProductWritten, World, Worlds};
use exact::schema::{Passage, SourceVersion};
use view::{ObligationKind, View};

use crate::corpus::{Corpus, DocumentError, Rulebook, SourceEvidence};
use crate::relation::{self, Projection, Support};

pub struct ListingEvidence {
    pub listing: Agreement,
    pub records: Vec<Mag>,
    pub obligations: Vec<ObligationKind>,
}

/// One of the programs the governing passages admit. `positions` are in scope order, using
/// publisher-scoped identifiers. Reusing a listing for both sides keeps the same identity.
pub struct Program<'a> {
    pub products: &'a [ProductWritten],
    pub positions: &'a [Position],
}

pub struct Interpretation {
    pub cash: Worlds,
    pub passages: Vec<Passage>,
}

/// The conditional cash relation at the shared view. Each interpretation remains individually
/// addressable for credal weighting and for a witness against an observed settlement.
pub struct JointSettlement {
    pub cut: Mag,
    pub listings: Vec<ListingEvidence>,
    pub interpretations: Vec<Interpretation>,
    pub sources_owed: Vec<Source>,
    pub sources_disputed: Vec<Source>,
    pub served: Vec<SourceEvidence>,
    pub unread: Vec<SourceVersion>,
}

pub enum Fault {
    Listing { at: usize },
    PositionScope,
    Program(payout::Fault),
    Scope(DocumentError),
    Passage(DocumentError),
    Uncited,
    NoInterpretation,
}

impl JointSettlement {
    pub fn read<'program>(
        view: &View,
        scope: &[Agreement],
        corpus: &Corpus,
        programs: impl IntoIterator<Item = Program<'program>>,
    ) -> Result<Self, Fault> {
        let books = scope
            .iter()
            .enumerate()
            .map(|(at, agreement)| Rulebook::listing(view, agreement).ok_or(Fault::Listing { at }))
            .collect::<Result<Vec<_>, Fault>>()?;
        let sources = corpus.close_listings(view, &books).map_err(Fault::Scope)?;
        let mut interpretations = Vec::new();
        for program in programs {
            let aligned = program.positions.len() == scope.len()
                && program
                    .positions
                    .iter()
                    .zip(scope)
                    .all(|(position, listing)| {
                        position.listing.registry.is(listing.id().registry())
                            && position.listing.code.is(listing.id().code())
                    });
            if !aligned {
                return Err(Fault::PositionScope);
            }
            if let Some(fault) = payout::first_fault(program.products) {
                return Err(Fault::Program(fault));
            }
            let mut passages = Vec::new();
            for product in program.products {
                let citations = product
                    .passages
                    .iter()
                    .chain(
                        product
                            .constants
                            .iter()
                            .flat_map(|constant| &constant.passages),
                    )
                    .chain(product.bases.iter().flat_map(|basis| &basis.passages));
                for citation in citations {
                    let passage = sources.passage_of(citation).map_err(Fault::Passage)?;
                    if !passages.iter().any(|known| known == &passage) {
                        passages.push(passage);
                    }
                }
            }
            if passages.is_empty() {
                return Err(Fault::Uncited);
            }
            interpretations.push(Interpretation {
                cash: payout::worlds(program.products, program.positions),
                passages,
            });
        }
        if interpretations.is_empty() {
            return Err(Fault::NoInterpretation);
        }
        let sources_owed = sources.owed;
        let sources_disputed = sources.disputed;
        let served = sources.served;
        let unread = sources
            .unread
            .iter()
            .map(|document| document.version().clone())
            .collect();
        Ok(Self {
            cut: view.cut(),
            listings: books
                .into_iter()
                .map(|book| ListingEvidence {
                    listing: book.listing.agreement,
                    records: book.listing.records,
                    obligations: book.listing.obligations,
                })
                .collect(),
            interpretations,
            sources_owed,
            sources_disputed,
            served,
            unread,
        })
    }

    /// Derive the two predicates' joint support from their shared condition in every compiled
    /// interpretation. A missing cell reading remains open rather than excluding that outcome.
    /// Each included cell supplies both truth values in that same cell.
    pub fn project(
        &self,
        mut in_condition: impl FnMut(&World, &Cell) -> Option<bool>,
        mut predicates: impl FnMut(&World, &Cell) -> Option<(bool, bool)>,
    ) -> Option<Projection> {
        let mut supports = Vec::with_capacity(self.interpretations.len());
        for interpretation in &self.interpretations {
            let Worlds::Shown { worlds, .. } = &interpretation.cash else {
                return None;
            };
            let mut cells = Vec::new();
            for world in worlds {
                for cell in &world.cells {
                    if in_condition(world, cell)? {
                        let (a, b) = predicates(world, cell)?;
                        cells.push(relation::Cell::of(a, b));
                    }
                }
            }
            supports.push(Support::of(cells));
        }
        relation::project(supports)
    }
}
