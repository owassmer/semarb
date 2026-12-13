//! Geometric XY-cut reading-order reconstruction over positioned PDF glyphs.
//!
//! Raw PDF content-stream order (`PlainTextOutput`) frequently interleaves columns on
//! multi-column rulebooks, fact sheets, and filings (e.g. left-column line 1 followed by
//! right-column line 1). Using the exact 2D glyph coordinates (`transform[4..6]`, `advance`,
//! `font_size`) already captured during the single page walk in `pdf.rs`, this module:
//! 1. Computes each non-whitespace glyph's visual bounding box in PDF user coordinates
//!    (`x` left-to-right, `y` bottom-to-top).
//! 2. Recursively partitions the page via geometric XY-cut: full-width horizontal bands
//!    first (preserving full-width titles/headers above columns and footers below), then
//!    full-height vertical gutters (splitting multi-column regions left-to-right only when
//!    both sides carry multi-line blocks, preventing false splits on inline table cells).
//! 3. Groups each leaf block into baseline-aligned lines sorted top-to-bottom and
//!    left-to-right, emitting an immutable SHA-256 text-layer digest plus explicit
//!    diagnostics (`has_text_layer`, `columns`, `blocks`, `stream_order_diverged`).

use exact::schema::Digest;
use sha2::{Digest as _, Sha256};

use crate::pdf::Layout;

/// Geometrically reconstructed text layer and layout diagnostics for one PDF page.
#[derive(Clone, PartialEq, Eq)]
pub struct GeometricPage {
    pub number: u32,
    pub text: String,
    pub digest: Digest,
    /// Number of vertical column splits detected across the page (1 for single-column).
    pub columns: usize,
    /// Number of leaf layout blocks emitted in reading order.
    pub blocks: usize,
    /// False when the page carries zero non-whitespace glyphs (e.g. a scanned image page).
    pub has_text_layer: bool,
    /// True when geometric reading-order tokens diverge from raw content-stream order.
    pub stream_order_diverged: bool,
}

#[derive(Clone)]
struct BoxedGlyph<'a> {
    text: &'a str,
    x0: f64,
    x1: f64,
    y0: f64,
    y1: f64,
    baseline_y: f64,
    size: f64,
    stream_index: usize,
}

fn layer_digest(text: &str) -> Digest {
    let bytes: [u8; 32] = Sha256::digest(text.as_bytes()).into();
    Digest::from_bytes(&bytes).expect("SHA-256 has 32 bytes")
}

fn glyph_boxes<'a>(raw_text: &'a str, layout: &Layout) -> Vec<BoxedGlyph<'a>> {
    let mut out = Vec::with_capacity(layout.glyphs.len());
    for (idx, g) in layout.glyphs.iter().enumerate() {
        let Some(slice) = raw_text.get(g.bytes.clone()) else {
            continue;
        };
        if slice.trim().is_empty() {
            continue;
        }
        let [m11, m12, m21, m22, tx, ty] = g.transform;
        if !tx.is_finite() || !ty.is_finite() {
            continue;
        }
        let scale_x = m11.hypot(m12);
        let scale_y = m21.hypot(m22);
        let area_scale = (scale_x * scale_y).sqrt();
        // classified(wire_fact): degenerate PDF font matrix guard (ISO 32000 §9.4.4)
        let eff_scale = if area_scale > 1e-6 {
            area_scale
        } else {
            scale_x.max(scale_y)
        };
        // classified(wire_fact): minimum 1pt PDF user-space glyph box floor
        let size = (g.font_size.abs() * eff_scale).max(1.0);
        // Exact match to pdf-extract's PlainTextOutput advance calculation (`width * transformed_font_size`).
        let width = (g.advance.abs() * size).max(size * 0.05);
        let x0 = tx;
        let x1 = tx + width;
        let y0 = ty;
        let y1 = ty + size;
        out.push(BoxedGlyph {
            text: slice,
            x0,
            x1,
            y0,
            y1,
            baseline_y: ty,
            size,
            stream_index: idx,
        });
    }
    out
}

fn median_size(glyphs: &[BoxedGlyph<'_>]) -> f64 {
    if glyphs.is_empty() {
        return 10.0;
    }
    let mut sizes: Vec<f64> = glyphs.iter().map(|g| g.size).collect();
    sizes.sort_by(f64::total_cmp);
    sizes[sizes.len() / 2]
}

fn distinct_line_count(glyphs: &[BoxedGlyph<'_>], tol: f64) -> usize {
    if glyphs.is_empty() {
        return 0;
    }
    let mut ys: Vec<f64> = glyphs.iter().map(|g| g.baseline_y).collect();
    ys.sort_by(|a, b| b.total_cmp(a));
    let mut count = 1usize;
    let mut last = ys[0];
    for y in ys.into_iter().skip(1) {
        if (last - y).abs() > tol {
            count += 1;
            last = y;
        }
    }
    count
}

/// Find the widest empty vertical gutter separating left and right sub-regions when both
/// sides hold at least two distinct text lines (multi-column layout, not single-line gaps).
fn find_vertical_gutter(glyphs: &[BoxedGlyph<'_>], med: f64) -> Option<f64> {
    // classified(wire_fact): two columns of at least two lines require at least four glyphs
    if glyphs.len() < 4 {
        return None;
    }
    let mut intervals: Vec<(f64, f64)> = glyphs.iter().map(|g| (g.x0, g.x1)).collect();
    intervals.sort_by(|a, b| a.0.total_cmp(&b.0));

    let mut merged: Vec<(f64, f64)> = Vec::new();
    for (s, e) in intervals {
        match merged.last_mut() {
            Some(last) if s <= last.1 => {
                if e > last.1 {
                    last.1 = e;
                }
            }
            Some(_) | None => merged.push((s, e)),
        }
    }
    // classified(wire_fact): a gutter requires at least two disjoint x-intervals
    if merged.len() < 2 {
        return None;
    }

    let min_gutter = med * 1.4;
    let line_tol = med * 0.45;
    let mut best: Option<(f64, f64)> = None;
    for pair in merged.windows(2) {
        let gap = pair[1].0 - pair[0].1;
        if gap < min_gutter {
            continue;
        }
        let split_x = 0.5 * (pair[0].1 + pair[1].0);
        let left: Vec<BoxedGlyph<'_>> = glyphs
            .iter()
            .filter(|g| 0.5 * (g.x0 + g.x1) < split_x)
            .cloned()
            .collect();
        let right: Vec<BoxedGlyph<'_>> = glyphs
            .iter()
            .filter(|g| 0.5 * (g.x0 + g.x1) >= split_x)
            .cloned()
            .collect();
        // classified(wire_fact): multi-column body requires at least two text lines on each side
        if distinct_line_count(&left, line_tol) >= 2
            // classified(wire_fact): multi-column body requires at least two text lines on each side
            && distinct_line_count(&right, line_tol) >= 2
            && best.is_none_or(|(best_gap, _)| gap > best_gap)
        {
            best = Some((gap, split_x));
        }
    }
    best.map(|(_, x)| x)
}

/// Find the widest full-width horizontal band gap separating upper and lower regions.
fn find_horizontal_cut(glyphs: &[BoxedGlyph<'_>], med: f64) -> Option<f64> {
    // classified(wire_fact): splitting into two vertical bands requires at least two glyphs
    if glyphs.len() < 2 {
        return None;
    }
    // Sort top-to-bottom (higher y1 first).
    let mut intervals: Vec<(f64, f64)> = glyphs.iter().map(|g| (g.y0, g.y1)).collect();
    intervals.sort_by(|a, b| b.1.total_cmp(&a.1));

    let mut merged: Vec<(f64, f64)> = Vec::new();
    for (y0, y1) in intervals {
        match merged.last_mut() {
            Some(last) if y1 >= last.0 => {
                if y0 < last.0 {
                    last.0 = y0;
                }
            }
            Some(_) | None => merged.push((y0, y1)),
        }
    }
    // classified(wire_fact): a band gap requires at least two disjoint y-intervals
    if merged.len() < 2 {
        return None;
    }

    let min_gap = med * 1.4;
    let mut best: Option<(f64, f64)> = None;
    for pair in merged.windows(2) {
        // pair[0] is above pair[1], so gap = pair[0].0 - pair[1].1
        let gap = pair[0].0 - pair[1].1;
        if gap >= min_gap && best.is_none_or(|(best_gap, _)| gap > best_gap) {
            best = Some((gap, 0.5 * (pair[0].0 + pair[1].1)));
        }
    }
    best.map(|(_, y)| y)
}

fn xy_cut<'a>(
    glyphs: Vec<BoxedGlyph<'a>>,
    depth: usize,
    blocks: &mut Vec<Vec<BoxedGlyph<'a>>>,
    max_columns: &mut usize,
) {
    if glyphs.is_empty() {
        return;
    }
    // classified(measured_machine): stack-safety bound on recursive XY-cut tree depth
    if depth >= 16 {
        blocks.push(glyphs);
        return;
    }
    let med = median_size(&glyphs);
    // Try full-width horizontal cuts first so full-width headers/titles stay above columns.
    if let Some(split_y) = find_horizontal_cut(&glyphs, med) {
        let (upper, lower): (Vec<_>, Vec<_>) = glyphs
            .iter()
            .cloned()
            .partition(|g| 0.5 * (g.y0 + g.y1) >= split_y);
        if !upper.is_empty() && !lower.is_empty() {
            xy_cut(upper, depth + 1, blocks, max_columns);
            xy_cut(lower, depth + 1, blocks, max_columns);
            return;
        }
    }
    // Then split full-height vertical gutters left-to-right.
    if let Some(split_x) = find_vertical_gutter(&glyphs, med) {
        let (left, right): (Vec<_>, Vec<_>) = glyphs
            .iter()
            .cloned()
            .partition(|g| 0.5 * (g.x0 + g.x1) < split_x);
        if !left.is_empty() && !right.is_empty() {
            // classified(wire_fact): a vertical gutter establishes at least two columns
            *max_columns = (*max_columns).max(2);
            xy_cut(left, depth + 1, blocks, max_columns);
            xy_cut(right, depth + 1, blocks, max_columns);
            return;
        }
    }
    blocks.push(glyphs);
}

fn render_block(mut glyphs: Vec<BoxedGlyph<'_>>) -> String {
    if glyphs.is_empty() {
        return String::new();
    }
    let med = median_size(&glyphs);
    let line_tol = med * 0.45;

    // Group into baseline-aligned lines top-to-bottom.
    glyphs.sort_by(|a, b| {
        b.baseline_y
            .total_cmp(&a.baseline_y)
            .then_with(|| a.x0.total_cmp(&b.x0))
            .then_with(|| a.stream_index.cmp(&b.stream_index))
    });

    let mut lines: Vec<(f64, Vec<BoxedGlyph<'_>>)> = Vec::new();
    for g in glyphs {
        match lines.last_mut() {
            Some((y_ref, line)) if (*y_ref - g.baseline_y).abs() <= line_tol => {
                line.push(g);
            }
            Some(_) | None => {
                let y = g.baseline_y;
                lines.push((y, vec![g]));
            }
        }
    }

    let mut rendered_lines = Vec::with_capacity(lines.len());
    for (_, mut line) in lines {
        line.sort_by(|a, b| {
            a.x0.total_cmp(&b.x0)
                .then_with(|| a.stream_index.cmp(&b.stream_index))
        });
        let mut s = String::new();
        let mut prev_x1: Option<f64> = None;
        let mut prev_size = med;
        let mut prev_stream: Option<usize> = None;
        for g in line {
            if let Some(last_x1) = prev_x1 {
                let space_thresh = prev_size.min(g.size) * 0.12;
                // Insert a space either on geometric inter-glyph gap (matching PlainTextOutput's
                // 0.10–0.12 em threshold) OR when an explicit whitespace glyph sat between them.
                let skipped_ws = prev_stream.is_some_and(|s| g.stream_index > s + 1);
                let needs_space = (g.x0 - last_x1 > space_thresh)
                    || (skipped_ws && g.x0 - last_x1 > -(prev_size * 0.1));
                let ends_ws = s.chars().last().is_some_and(char::is_whitespace);
                let starts_ws = g.text.chars().next().is_some_and(char::is_whitespace);
                if needs_space && !ends_ws && !starts_ws {
                    s.push(' ');
                }
            }
            s.push_str(g.text);
            prev_x1 = Some(g.x1);
            prev_size = g.size;
            prev_stream = Some(g.stream_index);
        }
        let trimmed = s.trim();
        if !trimmed.is_empty() {
            rendered_lines.push(trimmed.to_owned());
        }
    }
    rendered_lines.join("\n")
}

/// Reconstruct one PDF page's text layer in geometric XY-cut reading order from its
/// captured glyph coordinates and compare against the raw content-stream layer.
pub fn reconstruct_page(raw_text: &str, layout: &Layout) -> GeometricPage {
    let glyphs = glyph_boxes(raw_text, layout);
    if glyphs.is_empty() {
        let text = String::new();
        return GeometricPage {
            number: layout.number,
            digest: layer_digest(&text),
            text,
            columns: 0,
            blocks: 0,
            has_text_layer: false,
            stream_order_diverged: false,
        };
    }

    let mut blocks = Vec::new();
    let mut columns = 1usize;
    xy_cut(glyphs, 0, &mut blocks, &mut columns);

    let mut parts = Vec::with_capacity(blocks.len());
    for block in blocks {
        let rendered = render_block(block);
        if !rendered.is_empty() {
            parts.push(rendered);
        }
    }
    let block_count = parts.len();
    let text = parts.join("\n\n");
    let stream_order_diverged = !text.split_whitespace().eq(raw_text.split_whitespace());

    GeometricPage {
        number: layout.number,
        digest: layer_digest(&text),
        text,
        columns,
        blocks: block_count,
        has_text_layer: true,
        stream_order_diverged,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pdf::Glyph;

    fn make_glyph(raw: &mut String, word: &str, x: f64, y: f64, size: f64) -> Glyph {
        let start = raw.len();
        raw.push_str(word);
        let end = raw.len();
        raw.push(' ');
        let char_count = u16::try_from(word.len()).expect("word len");
        Glyph {
            bytes: start..end,
            transform: [1.0, 0.0, 0.0, 1.0, x, y],
            // `advance` is in em-fractions (multiplied by `font_size` in user space).
            advance: f64::from(char_count) * 0.55,
            spacing: 0.0,
            font_size: size,
        }
    }

    #[test]
    fn xy_cut_unscrambles_interleaved_two_column_stream_and_flags_divergence() {
        // Simulate a 2-column PDF whose raw content stream emits Left-Line-1, Right-Line-1,
        // Left-Line-2, Right-Line-2 (the exact failure mode that broke pdftotext on 27/38 pages).
        let mut raw = String::new();
        let glyphs = vec![
            // Full-width title at top (y = 750)
            make_glyph(&mut raw, "RULEBOOK", 200.0, 750.0, 14.0),
            // Interleaved two columns below a horizontal band gap (y = 700, 684, 668)
            make_glyph(&mut raw, "LeftOne", 50.0, 700.0, 10.0),
            make_glyph(&mut raw, "RightOne", 350.0, 700.0, 10.0),
            make_glyph(&mut raw, "LeftTwo", 50.0, 684.0, 10.0),
            make_glyph(&mut raw, "RightTwo", 350.0, 684.0, 10.0),
            make_glyph(&mut raw, "LeftThree", 50.0, 668.0, 10.0),
            make_glyph(&mut raw, "RightThree", 350.0, 668.0, 10.0),
        ];
        let layout = Layout {
            number: 1,
            media_box: [0.0, 0.0, 612.0, 792.0],
            art_box: None,
            glyphs,
            drawings: Vec::new(),
        };
        let geo = reconstruct_page(&raw, &layout);
        assert!(geo.has_text_layer);
        assert_eq!(geo.columns, 2);
        assert!(geo.stream_order_diverged);
        let tokens: Vec<&str> = geo.text.split_whitespace().collect();
        assert_eq!(
            tokens,
            vec![
                "RULEBOOK",
                "LeftOne",
                "LeftTwo",
                "LeftThree",
                "RightOne",
                "RightTwo",
                "RightThree",
            ]
        );
    }

    #[test]
    fn scanned_page_without_glyphs_is_explicitly_flagged() {
        let layout = Layout {
            number: 1,
            media_box: [0.0, 0.0, 612.0, 792.0],
            art_box: None,
            glyphs: Vec::new(),
            drawings: Vec::new(),
        };
        let geo = reconstruct_page("", &layout);
        assert!(!geo.has_text_layer);
        assert_eq!(geo.columns, 0);
        assert_eq!(geo.blocks, 0);
        assert!(geo.text.is_empty());
    }
}
