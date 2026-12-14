//! `codec`'s integration tests, one test binary. Each file here was its own binary, and
//! each compiled and linked every generic it used again; as modules of one crate they share
//! one compile. nextest still runs every test in its own process. A file added here is a
//! test only once it is declared below, and xtask's checks refuse a file that is not.

mod agreement_terms;
mod coinbase_cde_fees;
mod coinbase_fee_tiers;
mod contract_authority;
mod declared_messages;
mod denomination;
mod deribit_messages;
mod incentive_messages;
mod kalshi_balances;
mod mirror_sources;
mod native_currency;
mod okx_messages;
mod planes;
mod pmus_market_types;
mod polymarket_intl_messages;
mod recorded_declarations;
mod relays;
mod source_documents;
mod statement;
mod superseded;
