//! The decision reader owns the intervening market reads and empirical
//! updates. The ledger owner supplies the view at exactly the same chain.
//! Keep these parts paired without serializing a second ledger in strategy.
use super::{
    empirical, format_ratio, jump, market, parse_ratio, prediction, Follower, Ledger, SeedEvidence,
    SeedSource, SleeveLedger, Tally,
};
#[cfg(test)]
use super::{Meaning, TapeReader};
use intake::{bus::join::Heads, execution::IssuanceReceipt, ops};
#[cfg(test)]
use intake::{bus::join::Replica, Plane};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::{self, BufReader, Read, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    path::Path,
    sync::mpsc,
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};
use tape::blob::BlobStore;
use view::encoding::{decode_all, Encoded};

#[path = "attachment/pages.rs"]
mod pages;
#[cfg(test)]
use pages::Writer;
use pages::{ChannelWriter, Digest, Reader};

const FORM: &str = "semarb/decision-attachment/5";
// classified(measured_machine): minimum wall-clock spacing (30 min) between periodic background checkpoints so ext4 fsync bursts never starve hot-path pricing; shutdown/handoff always checkpoints immediately
const CHECKPOINT_INTERVAL: Duration = Duration::from_secs(1800);
// classified(measured_machine): bounded channel depth for pipelined 64 MiB checkpoint pages (<= 320 MiB peak in-flight memory)
const PIPELINE_DEPTH: usize = 4;

enum StreamMsg {
    Control(Vec<u8>),
    Market(Vec<u8>),
    Prediction(Vec<u8>),
    Commit(Box<RootShell>),
}

struct RootShell {
    heads: Heads,
    identity: Identity,
    source: SeedSource,
    empirical: String,
    issued: Option<IssuanceReceipt>,
    semantic_next: u64,
    parent_through_ns: Option<u64>,
}

#[derive(Serialize, Deserialize, PartialEq, Eq)]
struct Identity {
    form: String,
    prediction: String,
    epoch: Digest,
    code: Digest,
    ledger: Digest,
    meaning: Digest,
    full_observations: bool,
}

#[derive(Serialize, Deserialize)]
struct Root {
    heads: Heads,
    identity: Identity,
    source: SeedSource,
    empirical: String,
    issued: Option<IssuanceReceipt>,
    semantic_next: u64,
    parent_through_ns: Option<u64>,
    control: Vec<Digest>,
    market: Vec<Digest>,
    prediction: Vec<Digest>,
}

impl Root {
    fn pages(&self) -> impl Iterator<Item = &Digest> {
        self.control.iter().chain(&self.market).chain(&self.prediction)
    }
}

#[derive(Serialize, Deserialize)]
struct Control {
    feed: market::Retained,
    // The Began receipt precedes this attachment. A staged grant may be
    // activated immediately on the first step after the saved prefix.
    policy_run: (u64, u64),
    sleeves: SleeveLedger,
    gaps: Vec<(u64, u64)>,
    opening: Vec<((String, String), String)>,
    first_ns: Option<String>,
}

impl Control {
    fn ledger(&self) -> Result<Ledger, String> {
        let mut ledger = Ledger::default();
        for (key, amount) in &self.opening {
            let value = parse_ratio(amount)?;
            if format_ratio(&value) != *amount || ledger.opening.insert(key.clone(), value).is_some() {
                return Err("invalid opening equity in decision attachment".into());
            }
        }
        ledger.first_ns = self.first_ns.as_deref().map(parse_ratio).transpose()?;
        if ledger.opening.is_empty() != ledger.first_ns.is_none() {
            return Err("opening equity and opening clock disagree".into());
        }
        Ok(ledger)
    }
}

#[cfg(test)]
struct Frozen {
    heads: Heads,
    source: SeedSource,
    semantic_next: u64,
    parent_through_ns: Option<u64>,
    control: Control,
    market: view::Market,
    outcomes: view::state::JointOutcomes,
    prediction: prediction::Frozen,
}

#[cfg(test)]
impl Frozen {
    fn pin(
        follower: &Follower,
        tally: &Tally,
        feed: &market::Feed,
        ledger: &Ledger,
    ) -> Result<Self, String> {
        let cut = tally.cut;
        let retained = feed.retain()?;
        let policy_run = tally.policy_run.ok_or("decision checkpoint outside a policy run")?;
        if cut == 0 || tally.checkpoint.is_some() || follower.view().cut_u64() != cut
            || policy_run.0 >= cut || policy_run.1 != retained.position().0
            || tally.prediction.next() != cut || tally.semantic_next > cut
            || tally.prediction.market_cursor() != Some(retained.position())
        {
            return Err("unpaired receipt, market or prediction at decision checkpoint".into());
        }
        let heads = follower.heads();
        if tally.heads != Some(heads) || heads.next() != cut {
            return Err("decision checkpoint has different publication heads".into());
        }
        Ok(Self {
            heads,
            source: SeedSource {
                first_ns: tally.first_ns,
                through_ns: tally.through_ns,
                cut,
                chain: follower.chain().ok_or("unverified ledger prefix")?,
                market: Some(retained.position()),
                parent: tally.seed_digest,
            },
            semantic_next: tally.semantic_next,
            parent_through_ns: tally.parent_through_ns,
            control: Control {
                feed: retained,
                policy_run,
                sleeves: tally.sleeves.clone(),
                gaps: tally.gaps.clone(),
                opening: ledger.opening.iter().map(|(k, q)| (k.clone(), format_ratio(q))).collect(),
                first_ns: ledger.first_ns.as_ref().map(format_ratio),
            },
            market: follower.folded().market.clone(),
            outcomes: follower.view().joint_outcomes()?,
            prediction: tally.prediction.freeze(),
        })
    }
}

#[derive(Clone)]
struct Storage {
    store: BlobStore,
    epoch: Digest,
    code: Digest,
}

fn invalid(e: impl std::fmt::Display) -> String {
    format!("decision attachment: {e}")
}

fn reclaim_unreferenced_blobs(root: &Path, keep: &BTreeSet<String>) -> io::Result<()> {
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(prefix) = name.to_str() else { continue };
        if prefix.len() != 2 || !prefix.bytes().all(|b| b.is_ascii_hexdigit()) {
            continue;
        }
        let path = entry.path();
        if !entry.file_type()?.is_dir() {
            continue;
        }
        for blob in fs::read_dir(&path)? {
            let blob = blob?;
            let blob_name = blob.file_name();
            let Some(hex) = blob_name.to_str() else { continue };
            if !keep.contains(hex) {
                match fs::remove_file(blob.path()) {
                    Ok(()) => {}
                    Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                    Err(err) => return Err(err),
                }
            }
        }
    }
    Ok(())
}

impl Storage {
    fn open(tape: &Path, epoch: Digest) -> Result<Self, String> {
        let directory = tape.join("decision-attachment");
        fs::DirBuilder::new().mode(0o700).recursive(true).create(&directory).map_err(invalid)?;
        let (code, _) = tape::sha256::hash_file(&std::env::current_exe().map_err(invalid)?)
            .map_err(invalid)?;
        Ok(Self {
            store: BlobStore::new(directory),
            epoch,
            code,
        })
    }

    fn identity(&self, full_observations: bool) -> Identity {
        Identity {
            form: FORM.into(),
            prediction: prediction::State::CHECKPOINT_SCHEMA.into(),
            epoch: self.epoch,
            code: self.code,
            ledger: ops::identity(),
            meaning: reading::semantic::wire::form(),
            full_observations,
        }
    }

    fn head(&self) -> Result<Option<(Digest, Root)>, String> {
        let bytes = match fs::read(self.store.root().join("current")) {
            Ok(bytes) => bytes,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(invalid(error)),
        };
        let id: Digest = bytes.try_into().map_err(|_| invalid("torn root reference"))?;
        let root = serde_json::from_slice(&self.store.get_verified(&id).map_err(invalid)?)
            .map_err(invalid)?;
        Ok(Some((id, root)))
    }

    /// Stream live checkpoint state directly in bounded `64 MiB` pages onto the
    /// off-thread `desk-checkpoint` worker without deep-cloning `view::Market`,
    /// `JointOutcomes`, or `prediction::State` (eliminating both the `+8.87 GB`
    /// checkpoint clone OOM spike and fold-thread SHA-256/`fsync` stalls).
    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    fn stream_live(
        &self,
        follower: &Follower,
        tally: &Tally,
        feed: &market::Feed,
        ledger: &Ledger,
        full_observations: bool,
        empirical: String,
        issued: Option<IssuanceReceipt>,
    ) -> Result<JoinHandle<Result<(), String>>, String> {
        self.stream_live_parts(
            follower,
            tally,
            CheckpointSource {
                feed,
                market: &follower.folded().market,
                prediction: &tally.prediction,
                ledger,
                full_observations,
                empirical,
                issued,
            },
        )
    }

    fn stream_live_parts(
        &self,
        follower: &Follower,
        tally: &Tally,
        parts: CheckpointSource<'_>,
    ) -> Result<JoinHandle<Result<(), String>>, String> {
        let cut = tally.cut;
        let retained = parts.feed.retain()?;
        let policy_run = tally
            .policy_run
            .ok_or("decision checkpoint outside a policy run")?;
        if cut == 0
            || tally.checkpoint.is_some()
            || follower.view().cut_u64() != cut
            || policy_run.0 >= cut
            || policy_run.1 != retained.position().0
            || parts.prediction.next() != cut
            || tally.semantic_next > cut
            || parts.prediction.market_cursor() != Some(retained.position())
        {
            return Err("unpaired receipt, market or prediction at decision checkpoint".into());
        }
        let heads = follower.heads();
        if tally.heads != Some(heads) || heads.next() != cut {
            return Err("decision checkpoint has different publication heads".into());
        }
        let source = SeedSource {
            first_ns: tally.first_ns,
            through_ns: tally.through_ns,
            cut,
            chain: follower.chain().ok_or("unverified ledger prefix")?,
            market: Some(retained.position()),
            parent: tally.seed_digest,
        };
        let control_data = Control {
            feed: retained,
            policy_run,
            sleeves: tally.sleeves.clone(),
            gaps: tally.gaps.clone(),
            opening: parts
                .ledger
                .opening
                .iter()
                .map(|(k, q)| (k.clone(), format_ratio(q)))
                .collect(),
            first_ns: parts.ledger.first_ns.as_ref().map(format_ratio),
        };
        let shell = RootShell {
            heads,
            identity: self.identity(parts.full_observations),
            source,
            empirical: parts.empirical,
            issued: parts.issued,
            semantic_next: tally.semantic_next,
            parent_through_ns: tally.parent_through_ns,
        };
        let (tx, rx) = mpsc::sync_channel::<StreamMsg>(PIPELINE_DEPTH);
        let storage = self.clone();
        let handle = thread::Builder::new()
            .name("desk-checkpoint".into())
            .spawn(move || storage.persist_stream(rx))
            .map_err(invalid)?;

        let stream_result = (|| -> Result<(), String> {
            let mut control = ChannelWriter::new(&tx, StreamMsg::Control);
            serde_json::to_writer(&mut control, &control_data).map_err(invalid)?;
            control.finish().map_err(invalid)?;
            drop(control_data);

            let mut market = ChannelWriter::new(&tx, StreamMsg::Market);
            {
                let mut bytes = Vec::new();
                parts.market.encode(&mut bytes);
                market.write_all(&bytes).map_err(invalid)?;
            }
            {
                let outcomes = follower.view().joint_outcomes()?;
                let mut bytes = Vec::new();
                outcomes.encode(&mut bytes);
                drop(outcomes);
                market.write_all(&bytes).map_err(invalid)?;
            }
            market.finish().map_err(invalid)?;

            let mut prediction = ChannelWriter::new(&tx, StreamMsg::Prediction);
            parts.prediction.write_checkpoint(&mut prediction)?;
            prediction.finish().map_err(invalid)?;

            tx.send(StreamMsg::Commit(Box::new(shell)))
                .map_err(|_| invalid("checkpoint writer stopped"))?;
            Ok(())
        })();
        drop(tx);
        if let Err(stream_err) = stream_result {
            if let Ok(Err(worker_err)) = handle.join() {
                return Err(worker_err);
            }
            return Err(stream_err);
        }
        Ok(handle)
    }

    fn persist_stream(&self, rx: mpsc::Receiver<StreamMsg>) -> Result<(), String> {
        let started = Instant::now();
        let mut control = Vec::new();
        let mut market = Vec::new();
        let mut prediction = Vec::new();
        for msg in rx {
            match msg {
                StreamMsg::Control(bytes) => {
                    let compressed = pages::compress_page(&bytes).map_err(invalid)?;
                    control.push(self.store.put_staged(&compressed).map_err(invalid)?);
                }
                StreamMsg::Market(bytes) => {
                    let compressed = pages::compress_page(&bytes).map_err(invalid)?;
                    market.push(self.store.put_staged(&compressed).map_err(invalid)?);
                }
                StreamMsg::Prediction(bytes) => {
                    let compressed = pages::compress_page(&bytes).map_err(invalid)?;
                    prediction.push(self.store.put_staged(&compressed).map_err(invalid)?);
                }
                StreamMsg::Commit(shell) => {
                    let shell = *shell;
                    let cut = shell.source.cut;
                    let all_pages: Vec<Digest> = control
                        .iter()
                        .chain(&market)
                        .chain(&prediction)
                        .copied()
                        .collect();
                    let page_count = all_pages.len();
                    self.store.sync_staged(&all_pages).map_err(invalid)?;
                    let root = Root {
                        heads: shell.heads,
                        identity: shell.identity,
                        source: shell.source,
                        empirical: shell.empirical,
                        issued: shell.issued,
                        semantic_next: shell.semantic_next,
                        parent_through_ns: shell.parent_through_ns,
                        control,
                        market,
                        prediction,
                    };
                    self.commit_root(root)?;
                    eprintln!(
                        "decide checkpoint: cut={cut} pages={page_count} persist_secs={:.3}",
                        started.elapsed().as_secs_f64()
                    );
                    return Ok(());
                }
            }
        }
        Err(invalid("checkpoint stream closed before commit"))
    }

    fn commit_root(&self, root: Root) -> Result<(), String> {
        let id = self
            .store
            .put(&serde_json::to_vec(&root).map_err(invalid)?)
            .map_err(invalid)?;
        let dir = self.store.root();
        let staging = dir.join("next");
        let mut out = OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .mode(0o600)
            .open(&staging)
            .map_err(invalid)?;
        out.write_all(&id)
            .and_then(|()| out.sync_all())
            .map_err(invalid)?;
        // Readers pin the old head through verification. Only this off-core
        // writer can wait for them, never a valuation or an order.
        let fence = File::open(dir).map_err(invalid)?;
        fence.lock().map_err(invalid)?;
        let _old = self.head()?;
        fs::rename(staging, dir.join("current")).map_err(invalid)?;
        fence.sync_all().map_err(invalid)?;
        // Sweep every blob page in the attachment store not referenced by the
        // new root, reclaiming both superseded roots and any orphaned pages
        // left behind by a previous OOM or crash-interrupted write.
        let keep: BTreeSet<String> = root
            .pages()
            .copied()
            .chain([id])
            .map(|digest| tape::blob::digest_hex(&digest))
            .collect();
        reclaim_unreferenced_blobs(dir, &keep).map_err(invalid)?;
        Ok(())
    }

    #[cfg(test)]
    fn write(
        &self,
        frozen: Frozen,
        full_observations: bool,
        empirical: String,
        issued: Option<IssuanceReceipt>,
    ) -> Result<(), String> {
        let mut control = Writer::new(&self.store);
        serde_json::to_writer(&mut control, &frozen.control).map_err(invalid)?;
        let control = control.finish().map_err(invalid)?;
        drop(frozen.control);
        let mut market = Writer::new(&self.store);
        {
            let mut bytes = Vec::new();
            frozen.market.encode(&mut bytes);
            drop(frozen.market);
            market.write_all(&bytes).map_err(invalid)?;
        }
        {
            let mut bytes = Vec::new();
            frozen.outcomes.encode(&mut bytes);
            drop(frozen.outcomes);
            market.write_all(&bytes).map_err(invalid)?;
        }
        let market = market.finish().map_err(invalid)?;
        let mut prediction = Writer::new(&self.store);
        frozen.prediction.write_checkpoint(&mut prediction)?;
        drop(frozen.prediction);
        let root = Root {
            heads: frozen.heads,
            identity: self.identity(full_observations),
            source: frozen.source,
            empirical,
            issued,
            semantic_next: frozen.semantic_next,
            parent_through_ns: frozen.parent_through_ns,
            control,
            market,
            prediction: prediction.finish().map_err(invalid)?,
        };
        self.commit_root(root)
    }

    /// decide's own state as its last decision left it: prediction, attribution, policy run and
    /// opening equity into `tally`, the market feed attached to the cells as they are now, and
    /// what the planes' join needs of it ([`jump::Carried`]). The planes themselves come from
    /// their stores at the newest frontier ([`jump::land`]), never from this root's receipt.
    fn restore(
        &self,
        ring: &Path,
        writer: u64,
        full_observations: bool,
        tally: &mut Tally,
        seed: Option<&SeedEvidence>,
        current: Option<&IssuanceReceipt>,
    ) -> Result<Option<(market::Feed, Ledger, jump::Carried)>, String> {
        let fence = File::open(self.store.root()).map_err(invalid)?;
        fence.lock_shared().map_err(invalid)?;
        let Some((_, root)) = self.head()? else { return Ok(None) };
        let source = root.source;
        let expected = self.identity(full_observations);
        if root.identity.epoch != expected.epoch
            || root.identity.ledger != expected.ledger
            || root.identity.full_observations != expected.full_observations
            || source.cut == 0 || source.first_ns > source.through_ns
            || root.semantic_next > source.cut
            || root.parent_through_ns.is_some_and(|at| at >= source.first_ns)
        {
            return Err(invalid("wrong recording, release, forms, clock or empirical parent"));
        }
        if root.heads.next() != source.cut || root.heads.chain() != source.chain {
            return Err(invalid("unlinked catalog and custody checkpoint"));
        }
        // The confirmation and compact counts can become durable before
        // this writer publishes its root. Never pair a prior full image
        // with a later decision. Recovery verifies the recorded reads.
        // An in-place release upgrade on the same recording (whether capture
        // restarted onto a new writer run, or `release.py desk` / selective
        // `upgrade` swapped decide/catalog while capture stayed live) cannot
        // reuse the prior binary's attachment; re-land cleanly from the ring.
        if source.market.is_some_and(|(run, _)| run != writer) || root.identity != expected {
            return Ok(None);
        }
        // Custody may have issued decisions after this root. Their custody
        // facts reach the restored state through the catalog and custody
        // steps after the root; their market reads are not replayed. The
        // statistical observations that spanned them are interrupted.
        let later = root.issued.as_ref() != current;
        if later && !current.is_some_and(|head| root.issued.as_ref().is_none_or(|prior| prior.seq < head.seq)) {
            return Err(invalid("custody issuance conflicts with the saved decision"));
        }
        // A newer empirical seed than the root's comes from decisions after it.
        // With no decision issued at all, a different seed is another history.
        if Some(&root.empirical) != seed.map(|s| &s.digest) && current.is_none() {
            return Err(invalid("empirical checkpoint differs from its attachment"));
        }
        let control: Control = serde_json::from_reader(BufReader::new(
            Reader::new(&self.store, &root.control),
        )).map_err(invalid)?;
        let ledger = control.ledger()?;
        let (epoch, run) = control.policy_run;
        if epoch >= source.cut || run != control.feed.position().0 || run != writer {
            return Err(invalid("policy run differs from the retained publisher"));
        }
        let prediction = prediction::State::read_checkpoint(Reader::new(&self.store, &root.prediction))?;
        if prediction.next() != source.cut || prediction.market_cursor() != source.market
            || source.market != Some(control.feed.position())
        {
            return Err(invalid("prediction does not pair with market and ledger"));
        }
        let (market, outcomes) = {
            let mut bytes = Vec::new();
            Reader::new(&self.store, &root.market).read_to_end(&mut bytes).map_err(invalid)?;
            decode_all::<(view::Market, view::state::JointOutcomes)>(&bytes)
                .map_err(|e| invalid(format!("{e:?}")))?
        };
        // The books are read as the cells hold them now. Recorded market
        // history serves offline replay and audit, never this restart.
        let resumed = control.feed.position();
        let feed = control.feed.attach(ring, source.cut)?;
        tally.heads = Some(root.heads);
        tally.reset_market = true;
        tally.semantic_next = root.semantic_next;
        // No change before the root's cut was taken here: a publication priced from covers them.
        tally.changes.clear();
        tally.floor = source.cut;
        tally.prediction = prediction;
        // Market reads after the root are not replayed. Only when the cells
        // have moved past it do the observations that spanned it stop.
        if (feed.source.run(), feed.source.position()) != resumed {
            tally.prediction.interrupt();
        }
        tally.policy_run = Some(control.policy_run);
        tally.sleeves = control.sleeves;
        tally.gaps = control.gaps;
        tally.seed_digest = source.parent;
        tally.first_ns = source.first_ns;
        tally.through_ns = source.through_ns;
        tally.parent_through_ns = root.parent_through_ns;
        tally.checkpoint = None;
        tally.cut = source.cut;
        let carried = jump::Carried { heads: root.heads, attributed: source.cut, market, outcomes };
        Ok(Some((feed, ledger, carried)))
    }
}

struct CheckpointSource<'a> {
    feed: &'a market::Feed,
    market: &'a view::Market,
    prediction: &'a prediction::State,
    ledger: &'a Ledger,
    full_observations: bool,
    empirical: String,
    issued: Option<IssuanceReceipt>,
}

pub(super) struct Attachment {
    storage: Storage,
    writer: Option<JoinHandle<Result<(), String>>>,
    pending: Option<(String, IssuanceReceipt)>,
    last_written: Option<Instant>,
}

impl Attachment {
    pub(super) fn open(tape: &Path, epoch: Digest) -> Result<Self, String> {
        Ok(Self {
            storage: Storage::open(tape, epoch)?,
            writer: None,
            pending: None,
            last_written: None,
        })
    }

    pub(super) fn restore(
        &self,
        ring: &Path,
        follower: &Follower,
        tally: &mut Tally,
        current: Option<&IssuanceReceipt>,
    ) -> Result<Option<(market::Feed, Ledger, jump::Carried)>, String> {
        let seed = tally.checkpoint.take();
        let restored = self.storage.restore(
            ring,
            follower.writer(),
            follower.full_observations(),
            tally,
            seed.as_ref().map(|c| &c.seed),
            current,
        )?;
        if restored.is_none() {
            tally.checkpoint = seed;
        }
        Ok(restored)
    }

    pub(super) fn acknowledge(&mut self, digest: String, issued: IssuanceReceipt) {
        self.pending = Some((digest, issued));
    }

    pub(super) fn maintain_empirical(
        &mut self,
        follower: &Follower,
        tally: &Tally,
        empirical: &empirical::Handle,
        ledger: &Ledger,
        force: bool,
    ) -> Result<(), String> {
        if self.writer.as_ref().is_some_and(|writer| !writer.is_finished()) {
            return Ok(());
        }
        if let Some(writer) = self.writer.take() {
            writer.join().map_err(|_| invalid("writer stopped"))??;
            self.last_written = Some(Instant::now());
        }
        let due = force
            || self
                .last_written
                .is_none_or(|since| since.elapsed() >= CHECKPOINT_INTERVAL);
        if due {
            if let Some((seed, issued)) = self.pending.take() {
                let started = Instant::now();
                let handle = empirical.with_checkpoint_state(|feed, emp_market, prediction| {
                    self.storage.stream_live_parts(
                        follower,
                        tally,
                        CheckpointSource {
                            feed,
                            market: emp_market,
                            prediction,
                            ledger,
                            full_observations: follower.full_observations(),
                            empirical: seed,
                            issued: Some(issued),
                        },
                    )
                })?;
                eprintln!(
                    "decide checkpoint: cut={} stream_secs={:.3}",
                    tally.cut,
                    started.elapsed().as_secs_f64()
                );
                if force {
                    handle.join().map_err(|_| invalid("writer stopped"))??;
                    self.last_written = Some(Instant::now());
                } else {
                    self.writer = Some(handle);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
pub(super) fn verify_recorded_attachment(
    tape: &Path,
    ring: &Path,
    follower: &Follower,
    tally: &Tally,
    feed: &market::Feed,
) -> Result<(Follower, Tally, market::Feed), String> {
    use intake::bus::join::Publishers;
    let mut raw = TapeReader::open(tape).map_err(invalid)?;
    let blobs = raw.blob_store();
    let mut source = Publishers::new(blobs.clone());
    let store = |plane| ops::Store::open_dir(&ops::plane_dir(tape, &ops::identity(), plane), 0).map_err(invalid);
    let mut catalog = store(Plane::Catalog)?;
    let mut custody = store(Plane::Custody)?;
    let heads = follower.heads();
    // Each store checkpoints at its plane's first step and stores every step after it, so an
    // opening carries the replica through the stored steps to wherever it is asked.
    let (mut steps, mut catalog_steps) = (Vec::new(), Vec::new());
    while raw.next_seq().0 < tally.cut {
        let env = raw.read_next().map_err(invalid)?.ok_or("missing recorded receipt")?;
        if let Some(rows) = source.take(&env).map_err(invalid)? {
            let is_catalog = rows.catalog.is_some();
            for (row, store, publisher) in [
                (rows.catalog, &mut catalog, &source.catalog),
                (rows.custody, &mut custody, &source.custody),
            ] {
                if let Some(row) = row {
                    let count = ops::Counted::of(publisher.fold().count(), &row.step.receipt);
                    let first = store.next() == 0;
                    store.append(&row, count).map_err(invalid)?;
                    if first {
                        let snapshot = publisher.snapshot().map_err(|_| invalid("missing test publisher session"))?;
                        store.checkpoint(&publisher.chain(), &snapshot).map_err(invalid)?;
                    }
                }
            }
            steps.push(env.seq.0);
            if is_catalog {
                catalog_steps.push(env.seq.0);
            }
        }
    }
    // Both stores prove every receipt before the follower's cut.
    for (store, publisher) in [(&mut catalog, &source.catalog), (&mut custody, &source.custody)] {
        let mut carried = Vec::new();
        publisher.fold().carried(&mut carried).map_err(|_| invalid("missing test publisher session"))?;
        assert_eq!(publisher.taken(), tally.cut);
        store.carry_through(&publisher.chain(), &carried, publisher.taken()).map_err(invalid)?;
    }
    assert_eq!(source.heads(), heads);
    assert_eq!(Some(source.chain()), follower.chain());
    let mut compiler = super::Compiler::default().with_bodies(Some(desk::tape_bodies(blobs.clone())));
    let now = follower.view().current_utc().ok_or("missing test clock")?;
    let bankroll = super::BankrollState::from_view(follower.folded(), &mut compiler, super::numeraire(), &now)?;
    let mut ledger = Ledger::default();
    ledger.note(&super::account_equity(follower.view(), &bankroll), &now.ticks_ns().to_q());
    let seed = super::snapshot_seed_evidence(tally, source.chain());
    let storage = Storage::open(tape, desk::catalog::Documents::at(tape)?.epoch(tape)?)?;
    let save = |state| storage.write(state, follower.full_observations(), seed.digest.clone(), None);
    let pin = || Frozen::pin(follower, tally, feed, &ledger);
    let (epoch, run) = tally.policy_run.ok_or("no recorded policy run")?;
    let owner = intake::execution::PolicyOwner { epoch, run, tape: desk::source_epoch(tape)? };
    // A reader standing just after the catalog's second step lands at the stores' frontier past
    // it, across nearly every declaration of the recording: the state the follower reached by
    // taking every step, with what it crossed stated, and every index a crossed declaration
    // would have built read from that state instead.
    {
        let at = *catalog_steps.get(1).ok_or("a recording with fewer than two catalog steps")? + 1;
        assert!(at < tally.cut, "nothing past the second catalog step to cross");
        let mut early = Tally::new(Meaning::subscribe(tape)?)?;
        let mut prefix = [0; 32];
        let replica = super::advance_replica_forward(
            tape, Replica::new(blobs.clone()), at, &mut early, &mut prefix, |_, _| Ok(()),
        )?;
        let stood = replica.heads();
        let view::Folded { view, market } = replica.into_folded();
        let carried = |heads: Heads| -> Result<jump::Carried, String> {
            Ok(jump::Carried { heads, attributed: stood.next(), market: market.clone(), outcomes: view.joint_outcomes()? })
        };
        // Adversarial: a catalog head the store links differently is another history.
        let mut forged = stood;
        forged.catalog.chain[0] ^= 1;
        assert!(jump::land(tape, ring, &blobs, &mut early, carried(forged)?, &owner, false).is_err());
        let (landed, crossed) = jump::land(tape, ring, &blobs, &mut early, carried(stood)?, &owner, false)?;
        assert_eq!(crossed, Some((stood.next(), tally.cut)));
        assert_eq!(landed.heads(), heads);
        assert_eq!(landed.chain(), follower.chain());
        let (mut joined, mut jumped) = (Vec::new(), Vec::new());
        follower.view().encode(&mut joined);
        landed.view().encode(&mut jumped);
        assert!(joined == jumped, "the jump and the followed fold differ");
        assert_eq!((early.cut, early.prediction.next()), (tally.cut, tally.cut));
        assert_eq!(early.gaps.last(), Some(&(stood.next(), tally.cut)));
        assert_eq!(early.policy_run, tally.policy_run);
        assert_eq!(early.sleeves.digest(), tally.sleeves.digest());
        // Observation indexes every listing the landed state declares, crossed or not (this
        // recording declares none; outcome::tests covers a recording that does).
        let listings: Vec<_> = landed.view().resolved_listings().collect();
        for listing in &listings {
            let key = view::scoped_key(listing.agreement.id());
            assert!(early.prediction.obs.indexes_listing(&key), "a crossed declaration is unindexed");
        }
        // Rewards holds the programs, and refuses the ones it refuses, as the followed tally did
        // from the declarations themselves.
        let declared = |state: &Tally| -> (usize, std::collections::BTreeMap<String, u64>) {
            let rewards = &state.prediction.rewards;
            (rewards.held_programs().len(), rewards.refusal_counts())
        };
        assert!(declared(tally) != (0, std::collections::BTreeMap::new()), "the recording declares no reward program");
        assert!(
            early.prediction.rewards.held_programs() == tally.prediction.rewards.held_programs()
                && declared(&early) == declared(tally),
            "the reward programs read from the state differ from the declared ones"
        );
    }
    let restore = |from: &Storage| {
        let live = Follower::attach(ring, Replica::new(blobs.clone())).map_err(invalid)?;
        let mut state = Tally::new(Meaning::subscribe(tape)?)?;
        let (attached, opening, carried) = from
            .restore(ring, live.writer(), live.full_observations(), &mut state, Some(&seed), None)?
            .ok_or_else(|| invalid("no test attachment"))?;
        // At the root's own frontier nothing is crossed: the stores hold what decide followed.
        let (next, crossed) = jump::land(tape, ring, &blobs, &mut state, carried, &owner, false)?;
        assert_eq!(crossed, None);
        assert!(opening.opening == ledger.opening && opening.first_ns == ledger.first_ns);
        assert_eq!(state.cut, tally.cut);
        assert_eq!(state.policy_run, tally.policy_run);
        assert!(state.policy_run.is_some());
        assert_eq!(next.chain(), follower.chain());
        assert_eq!(next.heads(), follower.heads());
        let mut joined = Vec::new();
        let mut restored = Vec::new();
        follower.view().encode(&mut joined);
        next.view().encode(&mut restored);
        assert!(joined == restored, "checkpoint and live joined views differ");
        assert_eq!(state.evidence_digest(), tally.evidence_digest());
        let mut before = Vec::new();
        let mut after = Vec::new();
        follower.folded().market.encode(&mut before);
        next.folded().market.encode(&mut after);
        assert_eq!(before, after);
        Ok::<_, String>((next, state, attached))
    };
    let mut wrong = pin()?;
    wrong.source.chain[0] ^= 1;
    save(wrong)?;
    // A restart needs no recorded market history, so no root holds any.
    assert!(!tape.join("market-publications").join(format!("{:016x}", feed.source.run())).join("holds").exists());
    assert!(restore(&storage).is_err());
    let mut foreign = pin()?;
    foreign.control.policy_run.1 ^= 1;
    save(foreign)?;
    assert!(restore(&storage).is_err());
    let mut future = pin()?;
    future.control.policy_run.0 = tally.cut;
    save(future)?;
    assert!(restore(&storage).is_err());
    // Resume on either side of a switch. In neither case does a second
    // Began receipt precede the next publication from the same writer.
    {
        use intake::{bus::Receipt, execution::{GrantReady, PolicyBinding, PolicyCursor, PolicyOwner}};
        let (epoch, run) = tally.policy_run.ok_or("no recorded policy run")?;
        let owner = PolicyOwner { epoch, run, tape: desk::source_epoch(tape)? };
        let mut cursor = PolicyCursor::new(owner.clone());
        let stage = |cursor: &PolicyCursor, client: &str, digest| Receipt::StagedDecision {
            cursor: Box::new(cursor.clone()), digest, clients: vec![client.into()],
            orders: serde_json::json!([null, [{"column":0,"kind":"Cancel"}],
                [{"alternative":0,"client_order_id":client,"pin":null}]]).to_string(),
        };
        let resume = |sleeves: &SleeveLedger| {
            let mut frozen = pin()?;
            frozen.control.sleeves = sleeves.clone();
            save(frozen)?;
            let next = Follower::attach(ring, Replica::new(blobs.clone())).map_err(invalid)?;
            let mut state = Tally::new(Meaning::subscribe(tape)?)?;
            storage
                .restore(ring, next.writer(), next.full_observations(), &mut state, Some(&seed), None)?
                .ok_or("missing attachment")?;
            assert_eq!(state.sleeves.digest(), sleeves.digest());
            Ok::<_, String>(state)
        };
        let seq = tally.cut - 2;
        let digest = source.chain();
        let mut sleeves = tally.sleeves.clone();
        sleeves.observe_receipt(&stage(&cursor, "first", digest), seq, tally.policy_run)?;
        let grant = GrantReady {
            binding: PolicyBinding::successor(&owner, cursor.policy(), digest)?,
            seq, through: seq + 1, orders: 1, ready: vec!["first".into()], failed: Default::default(),
        };
        let activation = Receipt::of(&grant.activation()?);
        let mut state = resume(&sleeves)?;
        state.sleeves.observe_receipt(&activation, seq + 1, state.policy_run)?;
        cursor.commit(seq, digest, false)?;
        let mut active = resume(&state.sleeves)?;
        assert!(active.sleeves.observe_receipt(&activation, tally.cut, active.policy_run).is_err());
        active.sleeves.observe_receipt(&stage(&cursor, "next", [1; 32]), tally.cut, active.policy_run)?;
    }
    save(pin()?)?;
    // Zero-clone pipelined streaming parity control: `stream_live` must produce
    // the exact same Root digest and page digests as `Frozen::pin` + `write`.
    let (frozen_id, _) = storage.head()?.expect("frozen root");
    storage
        .stream_live(
            follower,
            tally,
            feed,
            &ledger,
            follower.full_observations(),
            seed.digest.clone(),
            None,
        )?
        .join()
        .map_err(|_| invalid("writer stopped"))??;
    let (streamed_id, _) = storage.head()?.expect("streamed root");
    assert_eq!(
        streamed_id, frozen_id,
        "zero-clone pipelined stream_live must produce byte-identical Root and page digests"
    );
    // Orphan-blob reclamation control: stray pages left behind by an OOM-killed
    // prior write must be removed on the next committed attachment while every
    // referenced page survives.
    let orphan = storage.store.put(b"orphaned-checkpoint-page").map_err(invalid)?;
    let orphan_path = storage.store.path_for(&orphan);
    assert!(orphan_path.exists());
    save(pin()?)?;
    assert!(!orphan_path.exists(), "orphaned unreferenced page must be reclaimed");
    let mut other = storage.clone();
    other.epoch[0] ^= 1;
    assert!(restore(&other).is_err());
    // In-place release upgrade on the same recording (both same-writer `decide`-only
    // upgrades / `release.py desk` warm handoffs AND restarted-capture upgrades):
    // a different `decide` binary digest (`code`) cleanly returns `Ok(None)` so the
    // new release re-lands instead of crash-looping, while a foreign recording
    // (`epoch`) or changed `full_observations` mode is still rejected.
    other = storage.clone();
    other.code[0] ^= 1;
    {
        let live = Follower::attach(ring, Replica::new(blobs.clone())).map_err(invalid)?;
        let mut state = Tally::new(Meaning::subscribe(tape)?)?;
        let same_writer = other.restore(
            ring,
            live.writer(),
            live.full_observations(),
            &mut state,
            Some(&seed),
            None,
        )?;
        assert!(
            same_writer.is_none(),
            "upgraded decide binary on same capture writer must fall back to Ok(None)"
        );
        let upgraded_writer = live.writer().wrapping_add(1);
        let restored = other.restore(
            ring,
            upgraded_writer,
            live.full_observations(),
            &mut state,
            Some(&seed),
            None,
        )?;
        assert!(
            restored.is_none(),
            "upgraded decide release with a restarted capture writer must fall back to Ok(None)"
        );
        assert!(
            other
                .restore(
                    ring,
                    live.writer(),
                    !live.full_observations(),
                    &mut state,
                    Some(&seed),
                    None,
                )
                .is_err(),
            "mismatched observation mode must still error"
        );
        let mut wrong_epoch = other.clone();
        wrong_epoch.epoch[0] ^= 1;
        assert!(
            wrong_epoch
                .restore(
                    ring,
                    upgraded_writer,
                    live.full_observations(),
                    &mut state,
                    Some(&seed),
                    None,
                )
                .is_err(),
            "wrong recording epoch must still error even when capture writer changed"
        );
    }
    let (_, root) = storage.head()?.expect("saved root");
    let page = storage.store.path_for(&root.prediction[0]);
    let mut bytes = fs::read(&page).map_err(invalid)?;
    bytes[0] ^= 1;
    fs::write(&page, bytes).map_err(invalid)?;
    assert!(restore(&storage).is_err());
    save(pin()?)?;
    fs::write(storage.store.root().join("next"), b"torn").map_err(invalid)?;
    restore(&storage)
}
