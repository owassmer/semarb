//! Positive syntax-tree canonical-realization auditor (`xtask audit-ast`).
//!
//! Enforces Meta-Law #2/#3 and room rulings #2120/#2130 across all non-test workspace source files
//! (`rust/<crate>/src/**/*.rs`, excluding `#[cfg(test)]` items and `xtask`):
//! 1. `name_proxy`: comparing or matching domain-identity expressions (`origin`, `channel`,
//!    `venue`, `param`, `ticker`, `symbol`, `asset`, `currency`, `series`, `account`, `product`,
//!    `role`, `feed`, `host`, `registry`, `publisher`, `code`, `name`) against string/byte literals
//!    outside explicitly cited wire-protocol classifications.
//! 2. `unclassified_number`: numeric constants, `Duration::from_*`, `.min`/`.max`/`.clamp` literal
//!    bounds, bounded queue/channel capacities, and literal threshold comparisons outside `{0, 1}`
//!    unless explicitly annotated with `// classified(<category>): <citation>` where `<category>` is
//!    one of `wire_fact`, `venue_cited`, `measured_machine`, `objective_output`, `estimated_band`.
//! 3. `lint_evasion`: hand-rolled substring/prefix loops (`.windows(..).any(..)` or helper fns),
//!    default-smuggling `match` arms equivalent to banned `unwrap_or`, and unauthorized
//!    `#[allow(clippy::...)]` suppressions.
//! 4. `pipeline_ignorance`: resting pipeline-ignorance enum variants (`Wanted`, `Owed`, `Unread`,
//!    `Unestablished`, `Unshown`, `Unfetched`, `PendingFetch`).
//!
//! Remaining legacy violations are tracked monotonically in `rust/xtask/remaining_violations.json`
//! (named honestly for what it is, never an allowlist), keyed by `(file, rule)` with explicit owner
//! attribution. Any new violation or count increase fails CI immediately; `--shrink` only removes
//! or lowers counts and deletes the file automatically once zero violations remain.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use proc_macro2::LineColumn;
use serde_json::{json, Value};
use syn::spanned::Spanned as _;
use syn::visit::{self, Visit};
use syn::{
    Attribute, BinOp, Expr, ExprBinary, ExprCall, ExprLit, ExprMatch, ExprMethodCall, ItemConst,
    ItemEnum, ItemFn, ItemImpl, ItemMod, ItemStatic, Lit, Pat, PatLit, PatOr, PatTupleStruct,
    UnOp,
};

/// Domain-identity identifiers whose string/byte spelling must never select behavior.
const DOMAIN_IDENTITY_NAMES: &[&str] = &[
    "origin",
    "channel",
    "venue",
    "publisher",
    "registry",
    "param",
    "parameter",
    "ticker",
    "symbol",
    "asset",
    "currency",
    "series",
    "account",
    "product",
    "role",
    "feed",
    "host",
];

/// Resting pipeline-ignorance enum variant names forbidden by Meta-Law #3.
const PIPELINE_IGNORANCE_VARIANTS: &[&str] = &[
    "Wanted",
    "Owed",
    "Unread",
    "Unestablished",
    "Unshown",
    "Unfetched",
    "PendingFetch",
];

/// Positive classification categories from room ruling #2130.
const VALID_CATEGORIES: &[&str] = &[
    "wire_fact",
    "venue_cited",
    "measured_machine",
    "objective_output",
    "estimated_band",
];

/// Only these clippy lints may be locally suppressed in non-test code.
const ALLOWED_CLIPPY_ALLOWS: &[&str] = &[
    "clippy::too_many_arguments",
    "clippy::type_complexity",
];

/// Hand-rolled substring/prefix helper names that evade `clippy.toml`.
const EVASION_FN_NAMES: &[&str] = &[
    "bytes_contain",
    "contains_bytes",
    "starts_with_bytes",
    "ends_with_bytes",
    "slice_contains",
    "str_contains",
];

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    pub file: String,
    pub line: usize,
    pub rule: &'static str,
    pub owner: &'static str,
    pub detail: String,
}

fn path_starts_with_segments(rel: &str, prefix: &str) -> bool {
    let rb = rel.as_bytes();
    let pb = prefix.as_bytes();
    rb.len() >= pb.len() && &rb[..pb.len()] == pb
}

/// Deterministic owner attribution matching the current workspace split.
pub fn owner_of(rel_path: &str) -> &'static str {
    if path_starts_with_segments(rel_path, "rust/capture/src/governing")
        || path_starts_with_segments(rel_path, "rust/reading/training/corpus/")
    {
        return "montuno";
    }
    if path_starts_with_segments(rel_path, "rust/capture/src/orders")
        || rel_path == "rust/capture/src/decisions.rs"
        || rel_path == "rust/tape/src/record.rs"
        || rel_path == "rust/tape/src/store.rs"
        || rel_path == "rust/tape/src/retention.rs"
        || path_starts_with_segments(rel_path, "rust/wire/")
        || rel_path == "rust/codec/src/order_wire.rs"
        || path_starts_with_segments(rel_path, "rust/exact/")
    {
        return "avior";
    }
    if path_starts_with_segments(rel_path, "rust/capture/")
        || path_starts_with_segments(rel_path, "rust/tape/")
        || rel_path == "rust/intake/src/bus.rs"
        || rel_path == "rust/intake/src/book_lane.rs"
        || rel_path == "rust/intake/src/fold.rs"
        || path_starts_with_segments(rel_path, "rust/view/")
    {
        return "liesma";
    }
    if path_starts_with_segments(rel_path, "rust/codec/") {
        return "ukdah";
    }
    if path_starts_with_segments(rel_path, "rust/reading/")
        || path_starts_with_segments(rel_path, "rust/judge/")
    {
        return "marohu";
    }
    if path_starts_with_segments(rel_path, "rust/latent/")
        || path_starts_with_segments(rel_path, "rust/desk/src/bin/zstar-state")
        || rel_path == "rust/desk/src/markout/latency.rs"
    {
        return "homam";
    }
    if path_starts_with_segments(rel_path, "rust/desk/")
        || path_starts_with_segments(rel_path, "rust/proposer/")
        || path_starts_with_segments(rel_path, "rust/intake/")
    {
        return "xihe";
    }
    if path_starts_with_segments(rel_path, "rust/evidence/") {
        return "asuusiha";
    }
    "unassigned"
}

fn has_cfg_test_attr(attrs: &[Attribute]) -> bool {
    for attr in attrs {
        if attr.path().is_ident("test") {
            return true;
        }
        if attr.path().is_ident("cfg") {
            let mut is_test = false;
            let _ = attr.parse_nested_meta(|meta| {
                if meta.path.is_ident("test") {
                    is_test = true;
                }
                Ok(())
            });
            if is_test {
                return true;
            }
        }
    }
    false
}

/// Parse a `// classified(<category>): <citation>` comment on a source line.
fn line_has_valid_classification(line: &str) -> bool {
    let trimmed = line.trim();
    let comment_bytes = b"//";
    let mut after_comment: Option<&str> = None;
    let tb = trimmed.as_bytes();
    let mut idx = 0usize;
    while idx + 1 < tb.len() {
        if &tb[idx..idx + 2] == comment_bytes {
            after_comment = Some(trimmed[idx + 2..].trim());
            break;
        }
        idx += 1;
    }
    let Some(rest) = after_comment else {
        return false;
    };
    let prefix = b"classified(";
    let rb = rest.as_bytes();
    if rb.len() <= prefix.len() || &rb[..prefix.len()] != prefix {
        return false;
    }
    let inner = &rest[prefix.len()..];
    let mut close_pos = None;
    for (i, b) in inner.bytes().enumerate() {
        if b == b')' {
            close_pos = Some(i);
            break;
        }
    }
    let Some(close) = close_pos else {
        return false;
    };
    let category = inner[..close].trim();
    if !VALID_CATEGORIES.contains(&category) {
        return false;
    }
    let tail = inner[close + 1..].trim();
    let tail_b = tail.as_bytes();
    if tail_b.is_empty() || tail_b[0] != b':' {
        return false;
    }
    !tail[1..].trim().is_empty()
}

fn is_line_classified(lines: &[&str], line_1based: usize) -> bool {
    if line_1based == 0 || line_1based > lines.len() {
        return false;
    }
    if line_has_valid_classification(lines[line_1based - 1]) {
        return true;
    }
    if line_1based >= 2 && line_has_valid_classification(lines[line_1based - 2]) {
        return true;
    }
    false
}

/// Returns `Some(display)` when `lit` is a numeric literal strictly outside the free list `{0, 1}`.
fn non_free_numeric_literal(lit: &Lit) -> Option<String> {
    if let Lit::Int(li) = lit {
        let digits = li.base10_digits();
        if digits == "0" || digits == "1" {
            return None;
        }
        return Some(li.to_string());
    }
    if let Lit::Float(lf) = lit {
        let digits = lf.base10_digits();
        if digits == "0.0" || digits == "1.0" || digits == "0." || digits == "1." {
            return None;
        }
        return Some(lf.to_string());
    }
    None
}

fn expr_non_free_number(expr: &Expr) -> Option<String> {
    if let Expr::Lit(ExprLit { lit, .. }) = expr {
        return non_free_numeric_literal(lit);
    }
    if let Expr::Unary(u) = expr {
        if let UnOp::Neg(_) = u.op {
            return expr_non_free_number(&u.expr).map(|s| format!("-{s}"));
        }
    }
    if let Expr::Group(g) = expr {
        return expr_non_free_number(&g.expr);
    }
    if let Expr::Paren(p) = expr {
        return expr_non_free_number(&p.expr);
    }
    None
}

fn expr_is_str_or_byte_lit(expr: &Expr) -> Option<String> {
    if let Expr::Lit(ExprLit { lit, .. }) = expr {
        if let Lit::Str(ls) = lit {
            if !ls.value().is_empty() {
                return Some(format!("{:?}", ls.value()));
            }
        }
        if let Lit::ByteStr(lbs) = lit {
            if !lbs.value().is_empty() {
                return Some(format!("b{:?}", String::from_utf8_lossy(&lbs.value())));
            }
        }
    }
    if let Expr::Reference(r) = expr {
        return expr_is_str_or_byte_lit(&r.expr);
    }
    if let Expr::Group(g) = expr {
        return expr_is_str_or_byte_lit(&g.expr);
    }
    if let Expr::Paren(p) = expr {
        return expr_is_str_or_byte_lit(&p.expr);
    }
    None
}

/// Extract a trailing domain-identity name from an expression (e.g. `frame.origin.as_str()` -> `"origin"`).
fn expr_domain_identity(expr: &Expr) -> Option<String> {
    if let Expr::Path(p) = expr {
        if let Some(last) = p.path.segments.last() {
            let s = last.ident.to_string();
            if DOMAIN_IDENTITY_NAMES.contains(&s.as_str()) {
                return Some(s);
            }
        }
        return None;
    }
    if let Expr::Field(f) = expr {
        if let syn::Member::Named(ident) = &f.member {
            let s = ident.to_string();
            if DOMAIN_IDENTITY_NAMES.contains(&s.as_str()) {
                return Some(s);
            }
        }
        return None;
    }
    if let Expr::MethodCall(mc) = expr {
        let m = mc.method.to_string();
        if DOMAIN_IDENTITY_NAMES.contains(&m.as_str()) {
            return Some(m);
        }
        if m == "as_str"
            || m == "as_bytes"
            || m == "trim"
            || m == "to_ascii_lowercase"
            || m == "to_lowercase"
            || m == "as_deref"
            || m == "deref"
        {
            return expr_domain_identity(&mc.receiver);
        }
        return None;
    }
    if let Expr::Reference(r) = expr {
        return expr_domain_identity(&r.expr);
    }
    if let Expr::Unary(u) = expr {
        if let UnOp::Deref(_) = u.op {
            return expr_domain_identity(&u.expr);
        }
        return None;
    }
    if let Expr::Paren(p) = expr {
        return expr_domain_identity(&p.expr);
    }
    if let Expr::Group(g) = expr {
        return expr_domain_identity(&g.expr);
    }
    None
}

fn pat_string_literals(pat: &Pat, out: &mut Vec<String>) {
    if let Pat::Lit(PatLit { lit, .. }) = pat {
        if let Lit::Str(ls) = lit {
            if !ls.value().is_empty() {
                out.push(format!("{:?}", ls.value()));
            }
        }
        if let Lit::ByteStr(lbs) = lit {
            if !lbs.value().is_empty() {
                out.push(format!("b{:?}", String::from_utf8_lossy(&lbs.value())));
            }
        }
        return;
    }
    if let Pat::Or(PatOr { cases, .. }) = pat {
        for c in cases {
            pat_string_literals(c, out);
        }
        return;
    }
    if let Pat::TupleStruct(PatTupleStruct { elems, .. }) = pat {
        for e in elems {
            pat_string_literals(e, out);
        }
        return;
    }
    if let Pat::Tuple(t) = pat {
        for e in &t.elems {
            pat_string_literals(e, out);
        }
        return;
    }
    if let Pat::Reference(r) = pat {
        pat_string_literals(&r.pat, out);
    }
}

fn pat_is_variant(pat: &Pat, name: &str) -> bool {
    if let Pat::Ident(pi) = pat {
        return pi.ident == name;
    }
    if let Pat::Path(pp) = pat {
        return pp.path.segments.last().is_some_and(|s| s.ident == name);
    }
    if let Pat::TupleStruct(pts) = pat {
        return pts.path.segments.last().is_some_and(|s| s.ident == name);
    }
    false
}

fn is_single_ident_body(expr: &Expr) -> bool {
    if let Expr::Path(p) = expr {
        return p.path.get_ident().is_some();
    }
    if let Expr::Block(b) = expr {
        if b.block.stmts.len() == 1 {
            if let syn::Stmt::Expr(inner, None) = &b.block.stmts[0] {
                return is_single_ident_body(inner);
            }
        }
    }
    false
}

fn is_default_smuggle_body(expr: &Expr) -> bool {
    if let Expr::Lit(_) = expr {
        return true;
    }
    if let Expr::Call(c) = expr {
        if let Expr::Path(p) = &*c.func {
            if let Some(last) = p.path.segments.last() {
                let s = last.ident.to_string();
                if s == "default" || s == "zero" || s == "new" {
                    return c.args.is_empty();
                }
            }
        }
    }
    if let Expr::Block(b) = expr {
        if b.block.stmts.len() == 1 {
            if let syn::Stmt::Expr(inner, None) = &b.block.stmts[0] {
                return is_default_smuggle_body(inner);
            }
        }
    }
    false
}

struct FileAuditor<'a> {
    rel_path: &'a str,
    owner: &'static str,
    lines: Vec<&'a str>,
    findings: Vec<Finding>,
}

impl<'a> FileAuditor<'a> {
    fn new(rel_path: &'a str, src: &'a str) -> Self {
        Self {
            rel_path,
            owner: owner_of(rel_path),
            lines: src.lines().collect(),
            findings: Vec::new(),
        }
    }

    fn record(&mut self, line: usize, rule: &'static str, detail: String) {
        self.findings.push(Finding {
            file: self.rel_path.to_owned(),
            line,
            rule,
            owner: self.owner,
            detail,
        });
    }

    fn audit_attrs(&mut self, attrs: &[Attribute]) {
        for attr in attrs {
            if !attr.path().is_ident("allow") {
                continue;
            }
            let pos: LineColumn = attr.span().start();
            let line = pos.line;
            let _ = attr.parse_nested_meta(|meta| {
                let path_str = meta
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                let segs: Vec<&str> = path_str.split("::").collect();
                if segs.first() == Some(&"clippy")
                    && !ALLOWED_CLIPPY_ALLOWS.contains(&path_str.as_str())
                    && !is_line_classified(&self.lines, line)
                {
                    self.record(
                        line,
                        "lint_evasion",
                        format!("unauthorized #[allow({path_str})]"),
                    );
                }
                Ok(())
            });
        }
    }
}

struct ConstNumCollector<'a> {
    found: &'a mut Vec<(usize, String)>,
}

impl<'ast> Visit<'ast> for ConstNumCollector<'_> {
    fn visit_expr_lit(&mut self, node: &'ast ExprLit) {
        if let Some(val) = non_free_numeric_literal(&node.lit) {
            self.found.push((node.span().start().line, val));
        }
    }
}

impl<'ast> Visit<'ast> for FileAuditor<'_> {
    fn visit_item_mod(&mut self, node: &'ast ItemMod) {
        if has_cfg_test_attr(&node.attrs) {
            return;
        }
        self.audit_attrs(&node.attrs);
        visit::visit_item_mod(self, node);
    }

    fn visit_item_fn(&mut self, node: &'ast ItemFn) {
        if has_cfg_test_attr(&node.attrs) {
            return;
        }
        self.audit_attrs(&node.attrs);
        let fn_name = node.sig.ident.to_string();
        if EVASION_FN_NAMES.contains(&fn_name.as_str()) {
            let line = node.sig.ident.span().start().line;
            self.record(
                line,
                "lint_evasion",
                format!("hand-rolled clippy evasion helper `fn {fn_name}`"),
            );
        }
        visit::visit_item_fn(self, node);
    }

    fn visit_item_impl(&mut self, node: &'ast ItemImpl) {
        if has_cfg_test_attr(&node.attrs) {
            return;
        }
        self.audit_attrs(&node.attrs);
        visit::visit_item_impl(self, node);
    }

    fn visit_item_enum(&mut self, node: &'ast ItemEnum) {
        if has_cfg_test_attr(&node.attrs) {
            return;
        }
        self.audit_attrs(&node.attrs);
        for v in &node.variants {
            let vname = v.ident.to_string();
            if PIPELINE_IGNORANCE_VARIANTS.contains(&vname.as_str()) {
                let line = v.ident.span().start().line;
                if !is_line_classified(&self.lines, line) {
                    self.record(
                        line,
                        "pipeline_ignorance",
                        format!("enum {}::{vname} (Meta-Law #3 resting state)", node.ident),
                    );
                }
            }
        }
        visit::visit_item_enum(self, node);
    }

    fn visit_item_const(&mut self, node: &'ast ItemConst) {
        if has_cfg_test_attr(&node.attrs) {
            return;
        }
        self.audit_attrs(&node.attrs);
        let item_line = node.span().start().line;
        if !is_line_classified(&self.lines, item_line) {
            let mut nums = Vec::new();
            let mut collector = ConstNumCollector { found: &mut nums };
            collector.visit_expr(&node.expr);
            if let Some((_, first)) = nums.first() {
                self.record(
                    item_line,
                    "unclassified_number",
                    format!("unclassified const `{}` literal `{first}`", node.ident),
                );
            }
        }
        visit::visit_item_const(self, node);
    }

    fn visit_item_static(&mut self, node: &'ast ItemStatic) {
        if has_cfg_test_attr(&node.attrs) {
            return;
        }
        self.audit_attrs(&node.attrs);
        let item_line = node.span().start().line;
        if !is_line_classified(&self.lines, item_line) {
            let mut nums = Vec::new();
            let mut collector = ConstNumCollector { found: &mut nums };
            collector.visit_expr(&node.expr);
            if let Some((_, first)) = nums.first() {
                self.record(
                    item_line,
                    "unclassified_number",
                    format!("unclassified static `{}` literal `{first}`", node.ident),
                );
            }
        }
        visit::visit_item_static(self, node);
    }

    fn visit_expr_binary(&mut self, node: &'ast ExprBinary) {
        let line = node.span().start().line;
        if let BinOp::Eq(_) | BinOp::Ne(_) = node.op {
            if !is_line_classified(&self.lines, line) {
                if let (Some(id), Some(lit)) = (
                    expr_domain_identity(&node.left),
                    expr_is_str_or_byte_lit(&node.right),
                ) {
                    self.record(line, "name_proxy", format!("`{id}` compared to literal {lit}"));
                } else if let (Some(lit), Some(id)) = (
                    expr_is_str_or_byte_lit(&node.left),
                    expr_domain_identity(&node.right),
                ) {
                    self.record(line, "name_proxy", format!("`{id}` compared to literal {lit}"));
                }
            }
        }
        if let BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) = node.op {
            if !is_line_classified(&self.lines, line) {
                if let Some(num) = expr_non_free_number(&node.right) {
                    self.record(
                        line,
                        "unclassified_number",
                        format!("threshold comparison against unclassified literal `{num}`"),
                    );
                } else if let Some(num) = expr_non_free_number(&node.left) {
                    self.record(
                        line,
                        "unclassified_number",
                        format!("threshold comparison against unclassified literal `{num}`"),
                    );
                }
            }
        }
        visit::visit_expr_binary(self, node);
    }

    fn visit_expr_match(&mut self, node: &'ast ExprMatch) {
        let line = node.span().start().line;
        if !is_line_classified(&self.lines, line) {
            if let Some(id) = expr_domain_identity(&node.expr) {
                let mut lits = Vec::new();
                for arm in &node.arms {
                    pat_string_literals(&arm.pat, &mut lits);
                }
                if !lits.is_empty() {
                    let preview = if lits.len() > 3 {
                        format!("{}, {} (+{} more)", lits[0], lits[1], lits.len() - 2)
                    } else {
                        lits.join(", ")
                    };
                    self.record(
                        line,
                        "name_proxy",
                        format!("match on `{id}` against literal(s) {preview}"),
                    );
                }
            }
            // Detect default-smuggling `match opt { Some(v) => v, None => <literal> }` (or Ok/Err)
            if node.arms.len() == 2 && node.arms.iter().all(|a| a.guard.is_none()) {
                let a0 = &node.arms[0];
                let a1 = &node.arms[1];
                let some_none = (pat_is_variant(&a0.pat, "Some")
                    && is_single_ident_body(&a0.body)
                    && pat_is_variant(&a1.pat, "None")
                    && is_default_smuggle_body(&a1.body))
                    || (pat_is_variant(&a1.pat, "Some")
                        && is_single_ident_body(&a1.body)
                        && pat_is_variant(&a0.pat, "None")
                        && is_default_smuggle_body(&a0.body));
                let ok_err = (pat_is_variant(&a0.pat, "Ok")
                    && is_single_ident_body(&a0.body)
                    && pat_is_variant(&a1.pat, "Err")
                    && is_default_smuggle_body(&a1.body))
                    || (pat_is_variant(&a1.pat, "Ok")
                        && is_single_ident_body(&a1.body)
                        && pat_is_variant(&a0.pat, "Err")
                        && is_default_smuggle_body(&a0.body));
                if some_none || ok_err {
                    self.record(
                        line,
                        "lint_evasion",
                        "match arm smuggles a default value (equivalent to banned unwrap_or)"
                            .to_owned(),
                    );
                }
            }
        }
        visit::visit_expr_match(self, node);
    }

    fn visit_expr_call(&mut self, node: &'ast ExprCall) {
        let line = node.span().start().line;
        if !is_line_classified(&self.lines, line) {
            if let Expr::Path(p) = &*node.func {
                let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                let last = segs.last().map(String::as_str);
                let prev = if segs.len() >= 2 {
                    Some(segs[segs.len() - 2].as_str())
                } else {
                    None
                };
                let is_duration = prev == Some("Duration")
                    && matches!(
                        last,
                        Some(
                            "from_secs"
                                | "from_millis"
                                | "from_micros"
                                | "from_nanos"
                                | "from_secs_f64"
                                | "from_secs_f32"
                        )
                    );
                let is_queue_cap = matches!(last, Some("sync_channel" | "bounded"));
                if is_duration || is_queue_cap {
                    for arg in &node.args {
                        if let Some(num) = expr_non_free_number(arg) {
                            let kind = if is_duration {
                                "Duration literal"
                            } else {
                                "bounded channel/queue capacity"
                            };
                            self.record(
                                line,
                                "unclassified_number",
                                format!("{kind} `{num}` without classification"),
                            );
                        }
                    }
                }
            }
        }
        visit::visit_expr_call(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
        let line = node.span().start().line;
        let method = node.method.to_string();
        if !is_line_classified(&self.lines, line) {
            // Detect `.windows(n).any(...)` hand-rolled substring/prefix loop
            if method == "any" {
                if let Expr::MethodCall(inner) = &*node.receiver {
                    if inner.method == "windows" {
                        self.record(
                            line,
                            "lint_evasion",
                            "hand-rolled `.windows(..).any(..)` byte/slice scan".to_owned(),
                        );
                    }
                }
            }
            // Detect `.min(lit)` / `.max(lit)` / `.clamp(lit, lit)` numeric caps
            if method == "min" || method == "max" || method == "clamp" {
                for arg in &node.args {
                    if let Some(num) = expr_non_free_number(arg) {
                        self.record(
                            line,
                            "unclassified_number",
                            format!("`.{method}({num})` cap/clamp without classification"),
                        );
                    }
                }
            }
        }
        visit::visit_expr_method_call(self, node);
    }
}

pub fn audit_source_text(rel_path: &str, src: &str) -> Result<Vec<Finding>, String> {
    let parsed = syn::parse_file(src)
        .map_err(|err| format!("failed to parse {rel_path} as Rust AST: {err}"))?;
    let mut auditor = FileAuditor::new(rel_path, src);
    auditor.audit_attrs(&parsed.attrs);
    auditor.visit_file(&parsed);
    auditor.findings.sort();
    Ok(auditor.findings)
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.is_dir() {
        return Ok(());
    }
    let entries =
        fs::read_dir(dir).map_err(|err| format!("failed to read {}: {err}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|err| format!("dir entry error: {err}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    Ok(())
}

fn extract_quoted_strings(slice: &str, out: &mut Vec<String>, in_array: &mut bool) {
    let bytes = slice.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            i += 1;
            let start = i;
            while i < bytes.len() && bytes[i] != b'"' {
                i += 1;
            }
            if i < bytes.len() {
                out.push(slice[start..i].to_owned());
                i += 1;
            }
        } else if bytes[i] == b']' {
            *in_array = false;
            return;
        } else {
            i += 1;
        }
    }
}

/// Parse `[workspace]` `members = [...]` from `rust/Cargo.toml` so every workspace member
/// (including nested crates like `reading/training/corpus` and any crate added tomorrow) is
/// audited automatically on day zero without a closed crate list.
fn parse_workspace_members(cargo_toml: &str) -> Result<Vec<String>, String> {
    let mut in_workspace = false;
    let mut in_members = false;
    let mut found_members = false;
    let mut members: Vec<String> = Vec::new();
    for raw_line in cargo_toml.lines() {
        let mut in_quote = false;
        let mut comment_pos: Option<usize> = None;
        for (idx, b) in raw_line.bytes().enumerate() {
            if b == b'"' {
                in_quote = !in_quote;
            } else if b == b'#' && !in_quote {
                comment_pos = Some(idx);
                break;
            }
        }
        let line = match comment_pos {
            Some(pos) => raw_line[..pos].trim(),
            None => raw_line.trim(),
        };
        if line.is_empty() {
            continue;
        }
        if !in_members {
            let lb = line.as_bytes();
            if lb.first() == Some(&b'[') && lb.last() == Some(&b']') {
                in_workspace = line == "[workspace]";
                continue;
            }
            if !in_workspace {
                continue;
            }
            let Some(eq_pos) = line.bytes().position(|b| b == b'=') else {
                continue;
            };
            if line[..eq_pos].trim() != "members" {
                continue;
            }
            let rhs = line[eq_pos + 1..].trim();
            let Some(open_pos) = rhs.bytes().position(|b| b == b'[') else {
                return Err("rust/Cargo.toml `[workspace]` `members` is not an array".to_owned());
            };
            found_members = true;
            in_members = true;
            extract_quoted_strings(&rhs[open_pos + 1..], &mut members, &mut in_members);
        } else {
            extract_quoted_strings(line, &mut members, &mut in_members);
        }
    }
    if !found_members {
        return Err("rust/Cargo.toml missing `[workspace]` `members` array".to_owned());
    }
    if in_members {
        return Err("rust/Cargo.toml `[workspace]` `members` array was not terminated".to_owned());
    }
    Ok(members)
}

pub fn scan_workspace(repo_root: &Path) -> Result<(usize, Vec<Finding>), String> {
    let rust_dir = repo_root.join("rust");
    let manifest_path = rust_dir.join("Cargo.toml");
    let manifest = fs::read_to_string(&manifest_path)
        .map_err(|err| format!("failed to read {}: {err}", manifest_path.display()))?;
    let members = parse_workspace_members(&manifest)?;
    let mut files = Vec::new();
    for member in members {
        if member == "xtask" {
            continue;
        }
        collect_rs_files(&rust_dir.join(&member).join("src"), &mut files)?;
    }
    files.sort();
    let mut all_findings = Vec::new();
    for file in &files {
        let rel = file
            .strip_prefix(repo_root)
            .map_err(|err| format!("strip_prefix error: {err}"))?
            .to_string_lossy()
            .into_owned();
        let src = fs::read_to_string(file)
            .map_err(|err| format!("failed to read {}: {err}", file.display()))?;
        let mut found = audit_source_text(&rel, &src)?;
        all_findings.append(&mut found);
    }
    all_findings.sort();
    Ok((files.len(), all_findings))
}

pub fn remaining_violations_path(repo_root: &Path) -> PathBuf {
    repo_root
        .join("rust")
        .join("xtask")
        .join("remaining_violations.json")
}

type ViolationMap = BTreeMap<(String, String), (String, usize)>;

fn aggregate_counts(findings: &[Finding]) -> ViolationMap {
    let mut map: ViolationMap = BTreeMap::new();
    for f in findings {
        let key = (f.file.clone(), f.rule.to_owned());
        match map.get_mut(&key) {
            Some(slot) => slot.1 += 1,
            None => {
                map.insert(key, (f.owner.to_owned(), 1));
            }
        }
    }
    map
}

fn render_remaining_json(counts: &ViolationMap) -> Value {
    let mut by_owner: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_rule: BTreeMap<String, usize> = BTreeMap::new();
    let mut total = 0usize;
    let mut entries = Vec::with_capacity(counts.len());
    for ((file, rule), (owner, count)) in counts {
        total += *count;
        *by_owner.entry(owner.clone()).or_insert(0) += *count;
        *by_rule.entry(rule.clone()).or_insert(0) += *count;
        entries.push(json!({
            "file": file,
            "rule": rule,
            "owner": owner,
            "count": count
        }));
    }
    json!({
        "description": "Remaining canonical-realization proxy violations tracked monotonically toward zero. Entries may only be reduced or removed; delete this file when empty.",
        "total_remaining": total,
        "by_owner": by_owner,
        "by_rule": by_rule,
        "entries": entries
    })
}

fn load_remaining_map(path: &Path) -> Result<ViolationMap, String> {
    let raw = fs::read_to_string(path)
        .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
    let val: Value = serde_json::from_str(&raw)
        .map_err(|err| format!("failed to parse {}: {err}", path.display()))?;
    let Some(entries) = val.get("entries").and_then(Value::as_array) else {
        return Err(format!("{} missing `entries` array", path.display()));
    };
    let mut map = BTreeMap::new();
    for entry in entries {
        let Some(file) = entry.get("file").and_then(Value::as_str) else {
            return Err("remaining_violations entry missing `file`".to_owned());
        };
        let Some(rule) = entry.get("rule").and_then(Value::as_str) else {
            return Err("remaining_violations entry missing `rule`".to_owned());
        };
        let Some(owner) = entry.get("owner").and_then(Value::as_str) else {
            return Err("remaining_violations entry missing `owner`".to_owned());
        };
        let Some(count_u64) = entry.get("count").and_then(Value::as_u64) else {
            return Err("remaining_violations entry missing `count`".to_owned());
        };
        let count = usize::try_from(count_u64)
            .map_err(|err| format!("remaining_violations count overflow: {err}"))?;
        if count == 0 {
            return Err(format!(
                "remaining_violations has zero-count entry for {file} ({rule}); remove it"
            ));
        }
        map.insert((file.to_owned(), rule.to_owned()), (owner.to_owned(), count));
    }
    Ok(map)
}

pub enum AuditMode {
    Check,
    Shrink,
    InitRemaining,
}

pub fn run_audit(repo_root: &Path, mode: AuditMode) -> Result<Value, String> {
    let (files_scanned, findings) = scan_workspace(repo_root)?;
    let actual_counts = aggregate_counts(&findings);
    let rem_path = remaining_violations_path(repo_root);

    let mut by_owner: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_rule: BTreeMap<String, usize> = BTreeMap::new();
    for f in &findings {
        *by_owner.entry(f.owner.to_owned()).or_insert(0) += 1;
        *by_rule.entry(f.rule.to_owned()).or_insert(0) += 1;
    }

    match mode {
        AuditMode::InitRemaining => {
            if actual_counts.is_empty() {
                if rem_path.exists() {
                    let _ = fs::remove_file(&rem_path);
                }
            } else {
                let doc = render_remaining_json(&actual_counts);
                let text = serde_json::to_string_pretty(&doc)
                    .map_err(|err| format!("json error: {err}"))?;
                fs::write(&rem_path, format!("{text}\n"))
                    .map_err(|err| format!("failed to write {}: {err}", rem_path.display()))?;
            }
            return Ok(json!({
                "action": "audit-ast-init",
                "files_scanned": files_scanned,
                "total_remaining": findings.len(),
                "by_owner": by_owner,
                "by_rule": by_rule,
                "remaining_file": rem_path.display().to_string()
            }));
        }
        AuditMode::Shrink => {
            let baseline = if rem_path.is_file() {
                load_remaining_map(&rem_path)?
            } else {
                BTreeMap::new()
            };
            // Strictly monotonic: only decrease counts or delete zeroed entries; never increase/add!
            let mut shrunk: BTreeMap<(String, String), (String, usize)> = BTreeMap::new();
            let mut reduced = 0usize;
            for (key, (owner, base_count)) in &baseline {
                let act = actual_counts.get(key).map(|(_, c)| *c);
                match act {
                    Some(c) if c < *base_count => {
                        reduced += *base_count - c;
                        shrunk.insert(key.clone(), (owner.clone(), c));
                    }
                    Some(_) => {
                        shrunk.insert(key.clone(), (owner.clone(), *base_count));
                    }
                    None => {
                        reduced += *base_count;
                    }
                }
            }
            if shrunk.is_empty() {
                if rem_path.exists() {
                    fs::remove_file(&rem_path).map_err(|err| {
                        format!("failed to delete empty {}: {err}", rem_path.display())
                    })?;
                }
            } else {
                let doc = render_remaining_json(&shrunk);
                let text = serde_json::to_string_pretty(&doc)
                    .map_err(|err| format!("json error: {err}"))?;
                fs::write(&rem_path, format!("{text}\n"))
                    .map_err(|err| format!("failed to write {}: {err}", rem_path.display()))?;
            }
            return Ok(json!({
                "action": "audit-ast-shrink",
                "files_scanned": files_scanned,
                "reduced": reduced,
                "total_remaining": findings.len(),
                "by_owner": by_owner,
                "by_rule": by_rule,
                "remaining_file_deleted": shrunk.is_empty()
            }));
        }
        AuditMode::Check => {}
    }

    let remaining_file_present = rem_path.is_file();
    let baseline = if remaining_file_present {
        load_remaining_map(&rem_path)?
    } else {
        BTreeMap::new()
    };

    let mut regressions: Vec<String> = Vec::new();
    let mut bad_keys: BTreeSet<(String, String)> = BTreeSet::new();
    for (key, (owner, act_count)) in &actual_counts {
        let mut allowed = 0usize;
        if let Some((_, c)) = baseline.get(key) {
            allowed = *c;
        }
        if *act_count > allowed {
            bad_keys.insert(key.clone());
            regressions.push(format!(
                "{} [{}] (owner={owner}): {act_count} violation(s) exceeds remaining tracker ({allowed})",
                key.0, key.1
            ));
        }
    }

    let mut shrinkable_total = 0usize;
    for (key, (_, base_count)) in &baseline {
        let mut act = 0usize;
        if let Some((_, c)) = actual_counts.get(key) {
            act = *c;
        }
        if act < *base_count {
            shrinkable_total += *base_count - act;
        }
    }

    if !bad_keys.is_empty() {
        let mut msg = String::from(
            "canonical-realization AST audit failed (new or increased proxy/unclassified violations):\n",
        );
        for line in &regressions {
            msg.push_str("  - ");
            msg.push_str(line);
            msg.push('\n');
        }
        msg.push_str("Offending locations:\n");
        let mut shown = 0usize;
        for f in &findings {
            let key = (f.file.clone(), f.rule.to_owned());
            if bad_keys.contains(&key) {
                msg.push_str(&format!(
                    "  {}:{} [{}] ({}): {}\n",
                    f.file, f.line, f.rule, f.owner, f.detail
                ));
                shown += 1;
                if shown >= 50 {
                    msg.push_str("  ... (additional findings omitted)\n");
                    break;
                }
            }
        }
        return Err(msg);
    }

    Ok(json!({
        "files_scanned": files_scanned,
        "total_remaining": findings.len(),
        "by_owner": by_owner,
        "by_rule": by_rule,
        "shrinkable": shrinkable_total,
        "remaining_file_present": remaining_file_present
    }))
}

#[cfg(test)]
mod tests {
    use super::{audit_source_text, owner_of};

    #[test]
    fn catches_name_proxies_unclassified_numbers_evasions_and_pipeline_ignorance() {
        let bad_src = r#"
            const TAU_SLOW_S: f64 = 3600.0;
            const HALF: u64 = 2;
            const ZERO_OK: u64 = 0;
            const ONE_OK: u64 = 1;
            // classified(wire_fact): Kalshi API frame header magic byte
            const WIRE_TAG: u8 = 42;

            enum State {
                Ready,
                Wanted,
            }

            #[allow(clippy::disallowed_methods)]
            fn bytes_contain(h: &[u8], n: &[u8]) -> bool {
                h.windows(n.len()).any(|w| w == n)
            }

            fn bad_dispatch(origin: &str, param: &str, opt: Option<u64>, x: u64) -> u64 {
                if origin == "kalshi" {
                    let _ = std::time::Duration::from_secs(30);
                }
                let _ = match param {
                    "full_payout" | "notional value" => 1,
                    _ => 0,
                };
                let v = match opt {
                    Some(v) => v,
                    None => 50,
                };
                if x > 100 {
                    return v.min(500);
                }
                v
            }

            #[cfg(test)]
            mod tests {
                const TEST_CONST_ALLOWED: u64 = 9999;
                fn fixture(origin: &str) -> bool { origin == "kalshi" }
            }
        "#;
        let findings = audit_source_text("rust/desk/src/example.rs", bad_src).expect("parse");
        let rules: Vec<&str> = findings.iter().map(|f| f.rule).collect();
        assert!(rules.contains(&"name_proxy"), "must catch origin/param string dispatch: {findings:?}");
        assert!(rules.contains(&"unclassified_number"), "must catch 3600, 2, 30s, 100, 500: {findings:?}");
        assert!(rules.contains(&"lint_evasion"), "must catch allow/bytes_contain/windows.any/match-default: {findings:?}");
        assert!(rules.contains(&"pipeline_ignorance"), "must catch enum Wanted: {findings:?}");

        // ZERO_OK (0), ONE_OK (1), WIRE_TAG (classified), and #[cfg(test)] must NOT be flagged.
        assert!(!findings.iter().any(|f| f.detail == "unclassified const `ZERO_OK` literal `0`"));
        assert!(!findings.iter().any(|f| f.detail == "unclassified const `ONE_OK` literal `1`"));
        assert!(!findings.iter().any(|f| f.detail == "unclassified const `WIRE_TAG` literal `42`"));
        assert!(!findings.iter().any(|f| f.detail == "unclassified const `TEST_CONST_ALLOWED` literal `9999`"));
        // `2` IS flagged (free list is 0 and 1 only).
        assert!(findings.iter().any(|f| f.detail == "unclassified const `HALF` literal `2`"));
    }

    #[test]
    fn clean_classified_code_produces_zero_findings() {
        let clean = r#"
            const ZERO: u64 = 0;
            const ONE: u64 = 1;
            // classified(wire_fact): SHA-256 digest length per FIPS 180-4
            const SHA256_LEN: usize = 32;

            #[allow(clippy::too_many_arguments)]
            pub fn ok(a: u64, b: u64) -> u64 {
                if a == 0 || b == 1 {
                    return a;
                }
                // classified(measured_machine): measured per-socket ring slack
                let _d = std::time::Duration::from_millis(5);
                b
            }
        "#;
        let findings = audit_source_text("rust/view/src/clean.rs", clean).expect("parse");
        assert!(findings.is_empty(), "expected zero findings, got: {findings:?}");
        assert_eq!(owner_of("rust/view/src/clean.rs"), "liesma");
        assert_eq!(owner_of("rust/codec/src/kalshi.rs"), "ukdah");
        assert_eq!(owner_of("rust/codec/src/order_wire.rs"), "avior");
        assert_eq!(owner_of("rust/latent/src/world.rs"), "homam");
        assert_eq!(owner_of("rust/reading/src/outcome.rs"), "marohu");
        assert_eq!(owner_of("rust/reading/training/corpus/src/civil.rs"), "montuno");
        assert_eq!(owner_of("rust/capture/src/governing.rs"), "montuno");
        assert_eq!(owner_of("rust/desk/src/decide.rs"), "xihe");
    }

    #[test]
    fn workspace_member_discovery_handles_nested_crates_without_closed_list() {
        let manifest = r#"
[workspace]
resolver = "2"
members = [
    "exact",
    "reading/training/corpus", # nested member
    "xtask",
]
exclude = ["xtask/controls/std_in_noos"]
"#;
        let members = super::parse_workspace_members(manifest).expect("parse members");
        assert_eq!(members, vec!["exact", "reading/training/corpus", "xtask"]);
        assert!(super::parse_workspace_members("[workspace]\nresolver = \"2\"\n").is_err());
        assert!(super::parse_workspace_members("[workspace]\nmembers = [\"exact\"\n").is_err());
    }
}
