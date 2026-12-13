//! Observations are immutable and carry no parameter-dependent tensors. A late
//! label can therefore train the *current* reader without seeing a later book,
//! source revision or balance. The temporal filter is indexed by subject, not
//! by the order of unrelated events in a batch.
use crate::{
    encode,
    number::{count_of, float_of, float_of_usize, integer, rational, since},
    Subject,
};
use exact::{
    name::Agreement,
    num::{Mag, Q},
    schema::{BookLevel, ParamValue, SourceVersion},
};
use reading::{
    corpus::{Corpus, Document, Rulebook},
    processor::Processor,
    source_text::SourceText,
};
use std::{
    collections::BTreeMap,
    sync::{Arc, Weak},
};
use view::{scoped_key, Key, Stamp, Transition, View};

pub fn value(q: &Q) -> Result<f32, String> {
    let [zero, negative, log] = rational(q);
    if zero == 1. {
        return Ok(0.);
    }
    let v = (log * 32.).exp2();
    if !v.is_finite() || v == 0. {
        return Err("rational outside model range".into());
    }
    Ok(if negative == 1. { -v } else { v })
}
const CHANNELS: usize = 4; // bid, offer, terms, legs. Source bytes go through the Reader.
pub(super) const F: usize = encode::KINDS + encode::WIDTH + CHANNELS * (1 + encode::MEMBER);
type Features = [f32; F];
fn vector(row: encode::Encoded) -> Features {
    let mut x = [0.; F];
    x[row.kind.index()] = 1.;
    let sets = encode::KINDS + encode::WIDTH;
    x[encode::KINDS..sets].copy_from_slice(&row.row);
    // Members form multisets. Sort the summands, never the event stream.
    let mut members = row.members;
    members.retain(|m| !matches!(m.set, encode::Set::Content));
    members.sort_unstable_by(|a, b| {
        a.at.iter()
            .zip(&b.at)
            .fold(std::cmp::Ordering::Equal, |ord, (x, y)| {
                ord.then_with(|| x.total_cmp(y))
            })
    });
    let mut n = [0; CHANNELS];
    for m in members {
        let i = m.set.index();
        n[i] += 1;
        let begin = sets + i * (encode::MEMBER + 1) + 1;
        for (v, y) in x[begin..].iter_mut().zip(m.at) {
            *v += y;
        }
    }
    for (group, count) in x[sets..]
        .as_chunks_mut::<{ encode::MEMBER + 1 }>()
        .0
        .iter_mut()
        .zip(n)
    {
        group[0] = count_of(count);
        if count > 0 {
            for y in &mut group[1..] {
                *y /= float_of_usize(count)
            }
        }
    }
    x
}

// Sum by IEEE exponent. Signed mantissas are integers, so replacing a
// subject never accumulates roundoff or leaves a cancelled contribution.
// Each observation reads occupied bins in canonical exponent order.
#[derive(Default)]
struct Sum(BTreeMap<i32, i128>);
impl Sum {
    fn update(&mut self, x: f32, sign: i128) {
        if x == 0. {
            return;
        }
        let bits = x.abs().to_bits();
        let field = bits >> 23;
        let exponent = i32::try_from(field.max(1)).expect("exponent byte") - 127 - 23;
        let mantissa = i128::from((bits & 0x7fffff) | if field == 0 { 0 } else { 1 << 23 });
        let m = self.0.entry(exponent).or_default();
        *m += if x < 0. {
            -sign * mantissa
        } else {
            sign * mantissa
        };
        if *m == 0 {
            self.0.remove(&exponent);
        }
    }
    fn mean(&self, n: usize) -> f32 {
        use burn::tensor::ElementConversion;
        let mut value = 0.;
        for (e, m) in &self.0 {
            let bytes = m.unsigned_abs().to_le_bytes();
            let mut a = 0f64;
            for b in bytes.into_iter().rev() {
                a = a * 256. + f64::from(b);
            }
            value += if *m < 0 { -a } else { a } * 2f64.powi(*e);
        }
        (value / f64::from(float_of_usize(n))).elem::<f32>()
    }
}
struct Track {
    wall: u64,
    latest: Features,
    previous: Features,
    mean: Features,
    variance: Features,
    samples: u64,
}
type BlobLoader = Box<dyn Fn(&[u8; 32]) -> Result<Vec<u8>, String> + Send>;
#[derive(Default)]
pub struct History {
    loader: Option<BlobLoader>,
    stamp: Option<Stamp>,
    next: u64,
    tracks: BTreeMap<Vec<u8>, Track>,
    sum: Vec<Sum>,
    public: usize,
    sources: BTreeMap<Vec<u8>, Weak<Vec<u32>>>,
}
#[derive(Clone)]
pub struct Text {
    pub version: SourceVersion,
    pub tokens: Arc<Vec<u32>>,
}
#[derive(Clone)]
pub struct Observation {
    pub cut: u64,
    pub at: Stamp,
    pub listing: Key,
    pub origin: String,
    pub book_seq: Option<u64>,
    pub sources: Vec<Text>,
    pub missing_sources: usize,
    pub bid: Option<f32>,
    pub ask: Option<f32>,
    /// Public award bound in quotation units, never an observed grade.
    pub payout_limit: Option<f32>,
    pub(super) history: Arc<[Features; 7]>,
    pub(super) own: Arc<Features>,
    pub(super) touch: [f32; TOUCH],
}
pub(super) const TOUCH: usize = 24;
impl Observation {
    pub fn midpoint(&self) -> Option<f32> {
        Some(self.bid? * 0.5 + self.ask? * 0.5)
    }
    pub fn scale(&self) -> f32 {
        match (self.bid, self.ask) {
            (Some(x), Some(y)) => x.abs().max(y.abs()),
            (Some(x), None) | (None, Some(x)) => x.abs(),
            (None, None) => 0.,
        }
        .max(1.)
    }
}
fn level(out: &mut [f32], side: Option<&BookLevel>) -> Result<Option<f32>, String> {
    let Some(v) = side else { return Ok(None) };
    out[0] = 1.;
    out[1..4].copy_from_slice(&rational(&v.price));
    out[4..7].copy_from_slice(&rational(&v.qty));
    Ok(Some(value(&v.price)?))
}
impl History {
    pub fn with_blobs(
        load: impl Fn(&[u8; 32]) -> Result<Vec<u8>, String> + Send + 'static,
    ) -> Self {
        Self {
            loader: Some(Box::new(load)),
            ..Self::default()
        }
    }
    pub fn reset(&mut self, next: u64) {
        *self = Self {
            next,
            loader: self.loader.take(),
            ..Self::default()
        }
    }
    pub fn advance(&mut self, view: &View, transition: &Transition) -> Result<(), String> {
        let seq = transition.cut;
        let stamp = transition.stamp;
        if self.next != seq || seq.checked_add(1) != Some(view.cut_u64()) {
            return Err("non-contiguous observation or future view".into());
        }
        if self.sum.is_empty() {
            self.sum.resize_with(F, Sum::default);
        }
        let now = Mag::from_u64(stamp.wall_ns);
        for event in transition.events() {
            for subject in Subject::of_event(event) {
                let key = subject.key();
                let old = self.tracks.get(&key);
                let dt = old.map(|prev| since(&now, &Mag::from_u64(prev.wall)));
                let encoded = encode::numeric(event, &subject, stamp, dt.as_ref(), view)
                    .map_err(|e| format!("event layout {} overflow", e.kind.index()))?
                    .ok_or("private event has no predictive coordinates")?;
                let latest = vector(encoded);
                // Prefix moments and the ordered innovation; no fixed decay
                // implies that an observation expires after N ticks or seconds.
                let mut mean = latest;
                let mut variance = [0.; F];
                let mut previous = [0.; F];
                let mut samples = 1;
                if let Some(prev) = old {
                    samples += prev.samples;
                    previous = prev.latest;
                    let n = float_of(samples);
                    for i in 0..F {
                        let change = latest[i] - prev.mean[i];
                        mean[i] = prev.mean[i] + change / n;
                        variance[i] = prev.variance[i]
                            + (change * (latest[i] - mean[i]) - prev.variance[i]) / n;
                    }
                } else if subject.is_world() {
                    self.public += 1;
                }
                if subject.is_world() {
                    for (i, x) in self.sum.iter_mut().enumerate() {
                        if let Some(t) = old {
                            x.update(t.mean[i], -1);
                        }
                        x.update(mean[i], 1);
                    }
                }
                self.tracks.insert(
                    key,
                    Track {
                        wall: stamp.wall_ns,
                        latest,
                        previous,
                        mean,
                        variance,
                        samples,
                    },
                );
            }
        }
        self.next = view.cut_u64();
        self.stamp = Some(stamp);
        Ok(())
    }
    fn text(&mut self, doc: &Document, processor: &Processor) -> Result<Text, String> {
        let version = doc.version().clone();
        let id = version.digest.bytes().to_vec();
        if let Some(tokens) = self.sources.get(&id).and_then(Weak::upgrade) {
            return Ok(Text { version, tokens });
        }
        let text = SourceText::read(doc).map_err(|e| e.to_string())?;
        let mut ids = Vec::new();
        for page in 1..=text.page_count() {
            ids.extend(processor.raw_ids(text.page(page).ok_or("missing source page")?)?);
        }
        let tokens = Arc::new(ids);
        self.sources.insert(id, Arc::downgrade(&tokens));
        Ok(Text { version, tokens })
    }
    pub fn observe(
        &mut self,
        view: &View,
        processor: &Processor,
        at: Stamp,
        origin: &str,
        listing: &Agreement,
        book_seq: Option<u64>,
    ) -> Result<Observation, String> {
        let cut = self.next.checked_sub(1).ok_or("empty history")?;
        if self.stamp != Some(at)
            || view.cut_u64() != self.next
            || book_seq.is_some_and(|v| v > cut)
        {
            return Err("observation cut mismatch".into());
        }
        let mut touch = [0.; TOUCH];
        let mut bid = None;
        let mut ask = None;
        if let Some(seq) = book_seq {
            let (b, a, when) = if let Some(b) = view.book(origin, listing).filter(|b| b.cut == seq)
            {
                (b.bids.first(), b.asks.first(), b.updated_at)
            } else if let Some(t) = view.top_quote(origin, listing).filter(|t| t.cut == seq) {
                (t.bids.first(), t.asks.first(), t.updated_at)
            } else {
                return Err("foreign book version".into());
            };
            bid = level(&mut touch[..7], b)?;
            ask = level(&mut touch[7..14], a)?;
            touch[14] = 1.;
            touch[15..18].copy_from_slice(&integer(&since(
                &Mag::from_u64(at.wall_ns),
                &Mag::from_u64(when.wall_ns),
            )));
        }
        let mut history = [[0.; F]; 7];
        if let Some(t) = self.tracks.get(&Subject::Agreement(listing.clone()).key()) {
            history[0] = t.latest;
            history[1] = t.mean;
            history[5] = t.previous;
            history[6] = t.variance;
        }
        if self.public > 0 {
            for (x, y) in history[2].iter_mut().zip(&self.sum) {
                *x = y.mean(self.public);
            }
        }
        let own = match self
            .tracks
            .get(&Subject::Intervention(listing.clone()).key())
        {
            Some(t) => t.latest,
            None => [0.; F],
        };
        let mut sources = Vec::new();
        let mut missing_sources = 0;
        if let Some(book) = Rulebook::listing(view, listing) {
            let mut related = Vec::new();
            for p in &book.listing.params {
                if let ParamValue::Agreement { agreement } = &p.value {
                    related.push(Subject::Agreement(agreement.clone()).key());
                }
                if let ParamValue::Source { source } = &p.value {
                    related.push(Subject::Source(source.clone()).key());
                }
            }
            related.sort();
            related.dedup();
            let mut n = 0;
            for k in related {
                if let Some(t) = self.tracks.get(&k) {
                    n += 1;
                    for (x, v) in history[3].iter_mut().zip(t.mean) {
                        *x += v;
                    }
                }
            }
            if n > 0 {
                for x in &mut history[3] {
                    *x /= float_of_usize(n)
                }
            }
            history[4] = vector(
                encode::numeric_declaration(
                    &book.listing.params,
                    &book.listing.legs,
                    &Subject::Agreement(listing.clone()),
                    None,
                    Some(&Mag::from_u64(at.wall_ns)),
                )
                .map_err(|_| "terms overflow")?,
            );
            let corpus = Corpus::default();
            let closure = book.close(&corpus);
            missing_sources = closure.disputed.len();
            for doc in closure.documents {
                sources.push(self.text(doc, processor)?);
            }
            for source in closure.owed {
                if let Some(r) = view
                    .source_lineage(&source)
                    .filter(|s| !s.has_conflict())
                    .and_then(|s| s.active())
                    .filter(|r| r.observed_cut <= cut)
                {
                    let bytes: Option<Arc<[u8]>> = if let Some(body) = &r.body {
                        Some(Arc::from(body.bytes()))
                    } else if r.body_stored {
                        let load = self
                            .loader
                            .as_ref()
                            .ok_or("stored source requires blob reader")?;
                        let digest = r
                            .version
                            .digest
                            .bytes()
                            .try_into()
                            .map_err(|_| "source digest length")?;
                        Some(Arc::from(load(digest)?))
                    } else {
                        None
                    };
                    if let Some(bytes) = bytes {
                        if r.body_len
                            .is_some_and(|n| usize::try_from(n) != Ok(bytes.len()))
                        {
                            return Err("wrong source length".into());
                        }
                        let doc = Document::of(r.version.clone(), bytes)
                            .map_err(|e| format!("source digest: {e:?}"))?;
                        sources.push(self.text(&doc, processor)?);
                        continue;
                    }
                }
                missing_sources += 1;
            }
            touch[18] = 1.;
            touch[19] = count_of(book.listing.obligations.len());
        }
        sources.sort_by(|a, b| a.version.digest.bytes().cmp(b.version.digest.bytes()));
        sources.dedup_by(|a, b| a.version == b.version);
        touch[20] = count_of(sources.len());
        touch[21] = count_of(missing_sources);
        let phase =
            float_of(at.wall_ns % 86_400_000_000_000) / 86_400_000_000_000. * std::f32::consts::TAU;
        touch[22] = phase.sin();
        touch[23] = phase.cos();
        Ok(Observation {
            cut,
            at,
            origin: origin.to_owned(),
            listing: scoped_key(listing.id()),
            book_seq,
            sources,
            missing_sources,
            bid,
            ask,
            payout_limit: None,
            history: Arc::new(history),
            own: Arc::new(own),
            touch,
        })
    }
}
