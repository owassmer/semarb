//! decide stands at the newest receipt frontier the two plane stores prove complete. A restart
//! and a reader the rings lapped come here alike: each plane opens from its store's newest
//! checkpoint, the two join there, and decide's own state crosses the receipts it did not take,
//! stating them. Nothing recorded is replayed, and no crossing is refused for what it held:
//! custody's own steps since its checkpoint reach the order attribution as they are opened.
use super::{Follower, Heads, Meaning, Replica, Tally, TermClock};
use intake::{
    bus::{join::Head, Receipt},
    execution::PolicyOwner,
    ops, Plane,
};
use std::{
    path::{Path, PathBuf},
    thread,
    time::{Duration, Instant},
};
use tape::blob::BlobStore;
use view::{state::JointOutcomes, Folded, View};

// How long a lapped reader waits for the stores to prove a frontier past it.
// classified(measured_machine): checkpoint units run every 30 s; four of them is a stalled store
const STORES_STALLED: Duration = Duration::from_secs(120);
// How long a store may take to write the last step a restarted reader had taken.
// classified(measured_machine): capture appends each step to its store as it publishes it
const STORE_WRITING: Duration = Duration::from_secs(5);
// How often decide asks the stores whether they can stand it nearer the present.
// classified(measured_machine): a store's carried mark is one small file read
pub(super) const ASK_EVERY: Duration = Duration::from_secs(1);
// How far decide's ledger clock may trail the present before it stands at the stores' frontier.
// classified(estimated_band): book evidence holds 2 s for an immediate order and 5 s resting; twice the longer
pub(super) const BEHIND: Duration = Duration::from_secs(10);
// How often a waiting reader asks the stores again.
// classified(measured_machine): a store records its carried frontier at most every few seconds
const ASK_AGAIN: Duration = Duration::from_millis(20);

/// What decide holds of its own beside the two planes.
pub(super) struct Carried {
    /// Where its ledger state stands: each plane's head.
    pub heads: Heads,
    /// The receipt from which custody's steps reach its order attribution.
    pub attributed: u64,
    pub market: view::Market,
    pub outcomes: JointOutcomes,
}

impl Carried {
    /// Nothing taken yet. The order attribution stands at `attributed`, where a seed of this
    /// recording left it.
    pub(super) fn genesis(attributed: u64) -> Self {
        Self {
            heads: Heads::default(),
            attributed,
            market: view::Market::default(),
            outcomes: JointOutcomes::default(),
        }
    }

    /// The state a lapped follower holds, taken out of it.
    pub(super) fn taken(follower: &mut Follower) -> Result<Self, String> {
        let heads = follower.heads();
        let Folded { view, market } = follower.take_replica().into_folded();
        let outcomes = view.joint_outcomes()?;
        Ok(Self { heads, attributed: heads.next(), market, outcomes })
    }
}

/// The last landing: how long it took, and when and where decide has followed from since.
pub(super) struct Landed {
    pub took: Duration,
    pub at: Instant,
    pub cut: u64,
}

impl Landed {
    /// Whether standing at `frontier` from `cut` beats following to it: decide has followed for
    /// at least as long as its last landing took, and the frontier leads it by more receipts than
    /// it took in that much time. A landing never chases one before it, and one that would land
    /// no nearer than following would get decide is not made.
    pub fn beaten_by(&self, frontier: u64, cut: u64) -> bool {
        let followed_for = self.at.elapsed();
        let (Some(lead), Some(followed)) = (frontier.checked_sub(cut), cut.checked_sub(self.cut)) else {
            return false;
        };
        followed_for >= self.took
            && u128::from(lead) * followed_for.as_nanos() > u128::from(followed) * self.took.as_nanos()
    }
}

/// Stand at the newest frontier the stores prove, from `carried`: the follower there, and the
/// receipts crossed without taking them, none where the stores' frontier was decide's own. A
/// reader the rings lapped (`lapped`) waits for the stores to prove a frontier past it rather
/// than land where it was.
pub(super) fn land(
    tape: &Path,
    ring: &Path,
    blobs: &BlobStore,
    tally: &mut Tally,
    carried: Carried,
    owner: &PolicyOwner,
    lapped: bool,
) -> Result<(Follower, Option<(u64, u64)>), String> {
    let (catalog_dir, custody_dir) = stores(tape);
    let from = carried.heads.next();
    let asked = Instant::now();
    let landing = Instant::now();
    // Each try reads the stores afresh: a checkpointer that keeps only its newest checkpoint can
    // replace the one a frontier was chosen by before it is opened.
    let (frontier, catalog, custody) = loop {
        let target = match frontier(tape)?.filter(|covered| *covered > from) {
            Some(covered) => Some(covered),
            // decide's own frontier opens where each store holds a checkpoint before its head.
            None if !lapped
                && (from == 0
                    || opens(&catalog_dir, carried.heads.catalog.next)?
                        && opens(&custody_dir, carried.heads.custody.next)?) =>
            {
                Some(from)
            }
            None => None,
        };
        if target == Some(0) {
            // Nothing is published yet: the follower takes every step from the first.
            let follower = Follower::attach(ring, Replica::new(blobs.clone())).map_err(|e| format!("ring: {e}"))?;
            return Ok((follower, None));
        }
        if let Some(frontier) = target {
            // Both planes read their checkpoints at once, before either can be replaced, and
            // decode side by side. The attribution custody's steps reach is kept only if both open.
            let mut policy_run = tally.policy_run;
            let mut sleeves = tally.sleeves.clone();
            let attributed = carried.attributed;
            let (catalog, custody) = thread::scope(|scope| {
                let custody = scope.spawn(|| {
                    open(&custody_dir, blobs, carried.heads.custody, from, frontier, |replica, applied| {
                        let cut = applied.outcome.cut;
                        if cut < attributed {
                            return Ok(());
                        }
                        if let Receipt::Began { run_id, .. } = &applied.receipt {
                            policy_run = Some((cut, *run_id));
                        } else if matches!(applied.receipt, Receipt::Stopped { .. }) {
                            policy_run = None;
                        } else if policy_run.is_none() {
                            if cut > owner.epoch {
                                policy_run = Some((owner.epoch, owner.run));
                            } else if cut < owner.epoch {
                                // A custody checkpoint predating the current capture restart can
                                // replay tail receipts of the prior capture run before reaching
                                // `Receipt::Began` at `owner.epoch`. Recover that prior run from
                                // the verified custody receipt rather than substituting the new
                                // post-restart `owner` (which would falsely reject with
                                // `invalid_activation_receipt`).
                                match &applied.receipt {
                                    Receipt::StagedDecision { cursor, .. }
                                        if cursor.owner.epoch < owner.epoch =>
                                    {
                                        policy_run = Some((cursor.owner.epoch, cursor.owner.run));
                                    }
                                    Receipt::GrantActivation { payload } => {
                                        if let Ok(ack) = serde_json::from_slice::<intake::execution::GrantReady>(payload) {
                                            if ack.binding.owner.epoch < owner.epoch {
                                                policy_run = Some((ack.binding.owner.epoch, ack.binding.owner.run));
                                            }
                                        }
                                    }
                                    Receipt::Began { .. }
                                    | Receipt::Frame { .. }
                                    | Receipt::OrderIntent
                                    | Receipt::OrderOutcome
                                    | Receipt::Forecast
                                    | Receipt::StagedDecision { .. }
                                    | Receipt::RetainedDecision
                                    | Receipt::RejectedDecision { .. }
                                    | Receipt::Word
                                    | Receipt::Stopped { .. }
                                    | Receipt::EconomicDecision => {}
                                }
                            }
                        }
                        sleeves.observe_receipt(&applied.receipt, cut, policy_run)?;
                        sleeves.observe_step(replica.view(), &applied.outcome);
                        Ok(())
                    })
                });
                let catalog = open(&catalog_dir, blobs, carried.heads.catalog, from, frontier, |_, _| Ok(()));
                (catalog, custody.join())
            });
            let custody = custody.map_err(|_| "the custody store's opening panicked".to_owned())?;
            if let (Some(catalog), Some(custody)) = (catalog?, custody?) {
                tally.policy_run = policy_run;
                tally.sleeves = sleeves;
                break (frontier, catalog, custody);
            }
        }
        if asked.elapsed() > STORES_STALLED {
            return Err(format!(
                "the stores hold no checkpoint to stand decide at {from} or past it after {STORES_STALLED:?}"
            ));
        }
        thread::sleep(ASK_AGAIN);
    };
    let heads = Heads { catalog: head(&catalog)?, custody: head(&custody)? };
    let to = heads.next();
    let crossed = (heads != carried.heads).then_some((from, to));
    // A Began in the span custody's checkpoint covers was not seen; the WAL's owner is it.
    if crossed.is_some() && (from..to).contains(&owner.epoch) {
        tally.policy_run = Some((owner.epoch, owner.run));
    }
    let ops::Opened { replica: catalog, links: catalog_links, .. } = catalog;
    let ops::Opened { replica: custody, links: custody_links, .. } = custody;
    let (catalog, custody) = (catalog.into_folded().view, custody.into_folded().view);
    let (outcomes, unordered) = JointOutcomes::across(&catalog, &custody, &carried.outcomes, from)?;
    let view = View::from_planes(catalog, custody, outcomes)?;
    tally.term_clock = TermClock::at(&view);
    if let Some(stamp) = view.last_stamp() {
        tally.through_ns = tally.through_ns.max(stamp.wall_ns);
    }
    let joined = Replica::opened(
        Folded { view, market: carried.market },
        blobs.clone(),
        heads,
        &catalog_links,
        &custody_links,
    )
    .map_err(|e| format!("join the opened planes: {e}"))?;
    let follower = Follower::attach(ring, joined).map_err(|e| format!("ring: {e}"))?;
    tally.heads = Some(heads);
    if let Some((from, to)) = crossed {
        if !tally.prediction_offloaded {
            tally.prediction.jump(to, follower.folded())?;
        }
        tally.gaps.push((from, to));
        tally.reset_market = true;
        tally.semantic_next = tally.semantic_next.max(to);
        // The changes of meaning across the crossed receipts were never taken: a publication
        // priced from covers them.
        tally.changes.clear();
        tally.floor = tally.floor.max(to);
        eprintln!(
            "decide live: crossed receipts {from}..{to} to the stores' frontier {frontier} in {:.1}s \
             ({unordered} held outcomes whose last statement the planes did not order)",
            landing.elapsed().as_secs_f64()
        );
    }
    tally.cut = to;
    if let Meaning::Catalog(subscription) = &mut tally.meaning {
        if crossed.is_some() {
            subscription.jumped(&catalog_links, to, heads.catalog.chain)?;
        } else {
            subscription.observe(to, heads.catalog.chain);
        }
    }
    Ok((follower, crossed))
}

/// The two plane stores of `tape`.
fn stores(tape: &Path) -> (PathBuf, PathBuf) {
    let identity = ops::identity();
    (ops::plane_dir(tape, &identity, Plane::Catalog), ops::plane_dir(tape, &identity, Plane::Custody))
}

/// The newest frontier decide's state can stand at from the stores: the one both prove complete,
/// where each holds a full checkpoint before it to open from. None until both do.
pub(super) fn frontier(tape: &Path) -> Result<Option<u64>, String> {
    let (catalog, custody) = stores(tape);
    // A store replaces its carried mark as it carries; one replaced while read proves nothing now.
    let proven = |dir: &Path| match ops::covered(dir) {
        Ok(covered) => Ok(covered),
        Err(why) if moved_on(&why) => Ok(None),
        Err(why) => Err(format!("{}: {why}", dir.display())),
    };
    let (Some(catalog_covered), Some(custody_covered)) = (proven(&catalog)?, proven(&custody)?) else {
        return Ok(None);
    };
    let joint = catalog_covered.min(custody_covered);
    Ok((opens(&catalog, joint)? && opens(&custody, joint)?).then_some(joint))
}

/// Whether the store `dir` holds a full checkpoint before `frontier`.
fn opens(dir: &Path, frontier: u64) -> Result<bool, String> {
    ops::opens_through(dir, frontier).map_err(|e| format!("{}: {e:?}", dir.display()))
}

/// One plane's history through `frontier`, or None where the store holds no checkpoint before it
/// now. Where that is the carried state's own frontier (`from`), the store's chain through the
/// carried head must be the carried one: the store holds what decide followed, though it may take
/// a moment to write the last of it. Past it, every stored step before the frontier is read, and a
/// carried head the opening passes through must be the one the store links.
fn open(
    dir: &Path,
    blobs: &BlobStore,
    carried: Head,
    from: u64,
    frontier: u64,
    visit: impl FnMut(&intake::bus::Replica, &intake::bus::Applied) -> Result<(), String>,
) -> Result<Option<ops::Opened>, String> {
    let opened = if frontier == from {
        let at = carried.next.checked_sub(1).ok_or_else(|| format!("{} has no carried head", dir.display()))?;
        let asked = Instant::now();
        loop {
            match ops::open_at(dir, Some(blobs.clone()), at, Some(&carried.chain)) {
                Err(why) if asked.elapsed() <= STORE_WRITING && moved_on(&why) => thread::sleep(ASK_AGAIN),
                opened => break moved(opened)?,
            }
        }
    } else {
        moved(ops::open_through(dir, Some(blobs.clone()), frontier, visit))?
    };
    let Some(opened) = opened else { return Ok(None) };
    if opened.links.iter().any(|&(next, chain)| next == carried.next && chain != carried.chain) {
        return Err(format!("{} and decide's state are two histories at {}", dir.display(), carried.next));
    }
    Ok(Some(opened))
}

/// Whether an opening failed only because the store moved on from what it read: a checkpoint
/// replaced and the steps after it pruned, or the last step not yet written.
fn moved_on(why: &ops::RestoreError) -> bool {
    match why {
        ops::RestoreError::Short(_) => true,
        ops::RestoreError::Io(err) => err.kind() == std::io::ErrorKind::NotFound,
        ops::RestoreError::Malformed(_) | ops::RestoreError::Diverged(_) => false,
    }
}

/// An opening, with one the store moved on from counted as nothing to open now.
fn moved(opened: Result<Option<ops::Opened>, ops::RestoreError>) -> Result<Option<ops::Opened>, String> {
    match opened {
        Ok(opened) => Ok(opened),
        Err(why) if moved_on(&why) => Ok(None),
        Err(why) => Err(format!("{why}")),
    }
}

fn head(opened: &ops::Opened) -> Result<Head, String> {
    let chain = opened.replica.chain().ok_or("an opened plane without its chain")?;
    Ok(Head { next: opened.replica.next(), chain })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A landing is made only where it lands nearer than following would: never sooner after the
    /// last one than that one took, never short of what following covers in a landing's time,
    /// and never at a frontier behind decide.
    #[test]
    fn a_landing_is_made_only_where_it_beats_following() {
        let ago = |seconds| Instant::now().checked_sub(Duration::from_secs(seconds)).expect("a past instant");
        // The last landing took 60 s; since, decide followed 1,000 receipts in 120 s, so following
        // covers 500 in a landing's time.
        let landed = Landed { took: Duration::from_secs(60), at: ago(120), cut: 10_000 };
        assert!(landed.beaten_by(11_600, 11_000), "a lead of 600 beats the 500 following covers");
        assert!(!landed.beaten_by(11_400, 11_000), "a lead of 400 lands no nearer than following");
        assert!(!landed.beaten_by(10_500, 11_000), "a frontier behind decide");
        let fresh = Landed { took: Duration::from_secs(60), at: ago(30), cut: 10_000 };
        assert!(!fresh.beaten_by(1_000_000, 10_100), "a landing chased another before it had followed");
    }
}
