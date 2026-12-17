//! `reading`'s integration tests, one test binary. Each file here was its own binary, and
//! each compiled and linked every generic it used again; as modules of one crate they share
//! one compile. nextest still runs every test in its own process. A file added here is a
//! test only once it is declared below, and xtask's checks refuse a file that is not.

mod archive;
mod citations_locate;
mod determination;
mod family;
mod formula;
mod induce;
mod live;
mod outcome;
mod pdf_geometry;
mod reader_depth;
mod root;
mod rules_and_pdfs;
mod semantic;
mod semantic_index;
mod supervision;
