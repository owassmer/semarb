//! Positioned PDF text. Keep every glyph's text range and transform alongside the text layer
//! from the same page walk. A page failure fails the walk, not just the suffix after the page.

pub mod geometry;

use std::cell::RefCell;
use std::fmt::{self, Write};
use std::ops::Range;
use std::rc::Rc;

use pdf_extract::{
    ColorSpace, ConvertToFmt, MediaBox, OutputDev, OutputError, Path, PathOp, PlainTextOutput,
    Transform,
};

pub struct Glyph {
    /// Byte range of the decoded glyph (which may be a ligature) in the page's text layer.
    pub bytes: Range<usize>,
    /// PDF text rendering transform, in the source page's user coordinates.
    pub transform: [f64; 6],
    pub advance: f64,
    pub spacing: f64,
    pub font_size: f64,
}

pub enum Paint {
    Stroke,
    Fill,
}

/// Vector marks are part of the reading surface (for example, a table's ruling lines).
pub struct Drawing {
    pub after_glyphs: usize,
    pub transform: [f64; 6],
    pub paint: Paint,
    pub operations: Vec<PathOp>,
}

pub struct Layout {
    pub number: u32,
    /// Lower-left and upper-right corners in page user coordinates.
    pub media_box: [f64; 4],
    pub art_box: Option<(f64, f64, f64, f64)>,
    pub glyphs: Vec<Glyph>,
    pub drawings: Vec<Drawing>,
}

pub(crate) struct Page {
    pub text: String,
    pub layout: Layout,
}

#[derive(Clone, Default)]
struct Sink(Rc<RefCell<String>>);

impl Write for Sink {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.borrow_mut().push_str(text);
        Ok(())
    }
}

impl ConvertToFmt for Sink {
    type Writer = Self;
    fn convert(self) -> Self {
        self
    }
}

struct Collector {
    pages: Vec<Page>,
    sink: Sink,
    writer: PlainTextOutput<Sink>,
    active: Option<Layout>,
}

fn order_fault() -> OutputError {
    OutputError::IoError(std::io::Error::new(
        std::io::ErrorKind::InvalidData,
        "invalid PDF page callback order",
    ))
}

fn matrix(trm: &Transform) -> [f64; 6] {
    [trm.m11, trm.m12, trm.m21, trm.m22, trm.m31, trm.m32]
}

impl Collector {
    fn drawing(
        &mut self,
        transform: &Transform,
        paint: Paint,
        path: &Path,
    ) -> Result<(), OutputError> {
        let page = self.active.as_mut().ok_or_else(order_fault)?;
        let operations = path
            .ops
            .iter()
            .map(|op| match *op {
                PathOp::MoveTo(x, y) => PathOp::MoveTo(x, y),
                PathOp::LineTo(x, y) => PathOp::LineTo(x, y),
                PathOp::CurveTo(a, b, c, d, e, f) => PathOp::CurveTo(a, b, c, d, e, f),
                PathOp::Rect(x, y, w, h) => PathOp::Rect(x, y, w, h),
                PathOp::Close => PathOp::Close,
            })
            .collect();
        page.drawings.push(Drawing {
            after_glyphs: page.glyphs.len(),
            transform: matrix(transform),
            paint,
            operations,
        });
        Ok(())
    }
}

impl OutputDev for Collector {
    fn begin_page(
        &mut self,
        number: u32,
        media: &MediaBox,
        art_box: Option<(f64, f64, f64, f64)>,
    ) -> Result<(), OutputError> {
        if self.active.is_some() {
            return Err(order_fault());
        }
        // The stream text layer retains page boundaries; the separate geometry is obtained from
        // the same glyph callbacks and can be used to build document layout without re-decoding.
        self.writer = PlainTextOutput::new(self.sink.clone());
        self.writer.begin_page(number, media, art_box)?;
        self.active = Some(Layout {
            number,
            media_box: [media.llx, media.lly, media.urx, media.ury],
            art_box,
            glyphs: Vec::new(),
            drawings: Vec::new(),
        });
        Ok(())
    }

    fn end_page(&mut self) -> Result<(), OutputError> {
        let layout = self.active.take().ok_or_else(order_fault)?;
        self.writer.end_page()?;
        let text = std::mem::take(&mut *self.sink.0.borrow_mut());
        self.pages.push(Page { text, layout });
        Ok(())
    }

    fn output_character(
        &mut self,
        transform: &Transform,
        advance: f64,
        spacing: f64,
        font_size: f64,
        text: &str,
    ) -> Result<(), OutputError> {
        let active = self.active.as_mut().ok_or_else(order_fault)?;
        self.writer
            .output_character(transform, advance, spacing, font_size, text)?;
        let end = self.sink.0.borrow().len();
        active.glyphs.push(Glyph {
            bytes: end.checked_sub(text.len()).ok_or_else(order_fault)?..end,
            transform: matrix(transform),
            advance,
            spacing,
            font_size,
        });
        Ok(())
    }

    fn begin_word(&mut self) -> Result<(), OutputError> {
        self.writer.begin_word()
    }
    fn end_word(&mut self) -> Result<(), OutputError> {
        self.writer.end_word()
    }
    fn end_line(&mut self) -> Result<(), OutputError> {
        self.writer.end_line()
    }
    fn stroke(
        &mut self,
        ctm: &Transform,
        _: &ColorSpace,
        _: &[f64],
        path: &Path,
    ) -> Result<(), OutputError> {
        self.drawing(ctm, Paint::Stroke, path)
    }
    fn fill(
        &mut self,
        ctm: &Transform,
        _: &ColorSpace,
        _: &[f64],
        path: &Path,
    ) -> Result<(), OutputError> {
        self.drawing(ctm, Paint::Fill, path)
    }
}

pub(crate) fn pages(bytes: &[u8]) -> Result<Vec<Page>, OutputError> {
    let mut doc = pdf_extract::Document::load_mem(bytes)?;
    let sink = Sink::default();
    let mut collected = Collector {
        writer: PlainTextOutput::new(sink.clone()),
        sink,
        pages: Vec::new(),
        active: None,
    };
    // The upstream operator decoder unwraps failures (malformed content streams and missing
    // resources). Treat that as a document failure; never return the prefix already collected.
    let walked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        if doc.is_encrypted() {
            pdf_extract::output_doc_encrypted(&mut doc, &mut collected, "")
        } else {
            pdf_extract::output_doc(&doc, &mut collected)
        }
    }));
    match walked {
        Ok(result) => result?,
        Err(panic) => {
            let detail = match (panic.downcast_ref::<String>(), panic.downcast_ref::<&str>()) {
                (Some(text), _) => text.as_str(),
                (None, Some(text)) => text,
                (None, None) => "non-text panic",
            };
            return Err(OutputError::IoError(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("PDF operator decoder aborted: {detail}"),
            )));
        }
    }
    let expected = doc.get_pages();
    if collected.active.is_some()
        || collected.pages.is_empty()
        || collected.pages.len() != expected.len()
        || collected
            .pages
            .iter()
            .zip(expected.keys())
            .any(|(page, &number)| page.layout.number != number)
    {
        return Err(order_fault());
    }
    Ok(collected.pages)
}
