//! Original keeper statements, independently scoped from live account observations.
//!
//! The source tree is retained without a closed list of financial sections. A customized
//! report's presence establishes the reported rows and period; it does not establish that
//! the issuer included every transaction type, account, instrument, or earlier period.

use std::sync::Arc;

use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset};
use exact::num::Q;
use exact::schema::SourceVersion;
use exact::unit::UnitSpec;

use crate::{Stamp, View};

#[derive(Clone, PartialEq, Eq)]
pub struct StatementSpan {
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, PartialEq, Eq)]
pub struct StatementName {
    pub local: String,
    pub prefix: Option<String>,
    pub namespace: Option<String>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct StatementAttribute {
    pub name: StatementName,
    pub value: String,
}

/// XML's own node categories. Unrecognized issuer sections remain ordinary elements.
#[derive(Clone, PartialEq, Eq)]
pub enum StatementNodeKind {
    Element {
        name: StatementName,
        attributes: Vec<StatementAttribute>,
        namespaces: Vec<(String, String)>,
    },
    Characters(String),
    Whitespace(String),
    CData(String),
    Comment(String),
    ProcessingInstruction {
        name: String,
        data: Option<String>,
    },
    Declaration {
        version: String,
        encoding: String,
        standalone: Option<bool>,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub struct StatementNode {
    pub parent: Option<usize>,
    pub span: StatementSpan,
    pub kind: StatementNodeKind,
}

impl StatementNode {
    pub fn name(&self) -> Option<&StatementName> {
        if let StatementNodeKind::Element { name, .. } = &self.kind {
            Some(name)
        } else {
            None
        }
    }

    pub fn attribute(&self, key: &str) -> Option<&str> {
        let StatementNodeKind::Element { attributes, .. } = &self.kind else {
            return None;
        };
        attributes
            .iter()
            .find(|attribute| attribute.name.local == key && attribute.name.namespace.is_none())
            .map(|attribute| attribute.value.as_str())
    }
}

/// A source's written clock remains available when its timezone is not specified.
/// The receipt clock never substitutes for an unknown statement or transaction clock.
#[derive(Clone, PartialEq, Eq)]
pub struct StatementClock {
    pub written: String,
    pub instant: Option<UtcInstant>,
}

/// A numeric native field with its explicitly stated unit. Its row, column, account,
/// reporting period, and raw lexical value remain available through the source node.
/// There is no conversion between a report's base-currency summary and native cash here.
#[derive(Clone, PartialEq, Eq)]
pub struct StatementQuantity {
    pub node: usize,
    pub attribute: String,
    pub value: Q,
    pub unit: UnitSpec,
}

#[derive(Clone, PartialEq, Eq)]
pub struct KeeperStatement {
    pub record_id: String,
    pub source: SourceVersion,
    pub account: Agreement,
    pub query_name: Option<String>,
    pub report_type: Option<String>,
    pub from_date: Option<String>,
    pub to_date: Option<String>,
    pub generated_at: Option<StatementClock>,
    /// An explicit issuer value only. Account identifiers and endpoint aliases do not supply it.
    pub environment: Option<String>,
    pub query_node: usize,
    pub statement_node: usize,
    pub nodes: Arc<[StatementNode]>,
    pub quantities: Vec<StatementQuantity>,
}

impl KeeperStatement {
    /// Every original descendant, including unrecognized financial sections and text nodes.
    pub fn rows(&self) -> Result<impl Iterator<Item = (usize, &StatementNode)>, &'static str> {
        let span = &self
            .nodes
            .get(self.statement_node)
            .ok_or("statement root is outside retained source index")?
            .span;
        Ok(self.nodes.iter().enumerate().filter(move |(index, node)| {
            *index != self.statement_node
                && node.span.start >= span.start
                && node.span.end <= span.end
        }))
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct StatementRecord {
    pub statement: KeeperStatement,
    pub cut: u64,
    pub stamp: Stamp,
}

/// One issuer cash-ledger row. This states what the issuer posted, with its original
/// transaction category and written clock. It does not supply an independent transfer/fee
/// cause, a starting balance, or the scope of the customized statement that contained it.
#[derive(Clone, PartialEq, Eq)]
pub struct StatementCashTransaction {
    pub transaction_id: String,
    pub posting_id: String,
    pub statement_id: String,
    pub source: SourceVersion,
    pub node: usize,
    pub account: Agreement,
    pub asset: Asset,
    pub amount: Q,
    pub transaction_type: String,
    pub description: Option<String>,
    pub date_time: Option<StatementClock>,
}

impl StatementCashTransaction {
    pub(crate) fn same_native_transaction(&self, other: &Self) -> bool {
        self.transaction_id == other.transaction_id && self.posting_id == other.posting_id
            && self.account == other.account && self.asset == other.asset && self.amount == other.amount
            && self.transaction_type == other.transaction_type && self.description == other.description
            && self.date_time == other.date_time
    }
}

impl View {
    pub fn account_statements(
        &self,
        origin: &str,
        account: &str,
    ) -> impl Iterator<Item = &StatementRecord> {
        self.account_statements
            .get(&(origin.to_owned(), account.to_owned()))
            .into_iter()
            .flat_map(|records| records.iter())
    }

    /// Receipt identity is immutable. A revised issuer document is another observation,
    /// while exact redelivery does not move the original observation to a later cut.
    pub(crate) fn record_account_statement(
        &mut self,
        origin: &str,
        account: &str,
        statement: &KeeperStatement,
        cut: u64,
        stamp: Stamp,
    ) {
        let records = self
            .account_statements
            .entry((origin.to_owned(), account.to_owned()))
            .or_default();
        if !records.iter().any(|record| record.statement == *statement) {
            records.push(StatementRecord {
                statement: statement.clone(),
                cut,
                stamp,
            });
        }
    }
}
