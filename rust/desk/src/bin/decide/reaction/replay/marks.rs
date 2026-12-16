//! The two publishers can mark sockets well ahead of the reader's ledger.
//! Decode the public endings and maintenance epochs independently of that
//! ledger. A scheduled mark changes the cells at its recorded delivery.
use super::{Arc, BTreeMap, Cells, Envelope, Made, Publishers, VecDeque};
use intake::{lane::{publish_marks, ListingEnds, Mark}, Fold, Plane};
use view::{Event, Op};

pub(super) struct Marks {
    catalog: ListingEnds,
    custody: Fold,
    origins: view::Lane,
    cells: Arc<Cells>,
    pending: BTreeMap<u64, VecDeque<(Made, Vec<Mark>)>>,
}

impl Marks {
    pub(super) fn new(publisher: &Publishers, cells: Arc<Cells>) -> Self {
        Self {
            catalog: ListingEnds::default(),
            custody: Fold::custody().for_plane(Plane::Custody),
            origins: view::Lane::of(view::Market::default(), publisher.custody.view()),
            cells,
            pending: BTreeMap::new(),
        }
    }

    pub(super) fn decode(&mut self, env: &Envelope, scheduled: bool) -> Result<(), String> {
        let made = Made {
            receipt: env.seq.0,
            stream_id: 0,
            wall_ns: env.stamp.wall_ns,
            monotonic_ns: env.stamp.monotonic_ns,
        };
        if self.custody.reads(env) {
            let step = self.custody.take_projected(env, |event| matches!(event, Event::Maintenance { .. }));
            let mut items = Vec::new();
            for op in &step.transition.ops {
                if let Op::Apply { event: Event::Maintenance { .. }, .. } = op {
                    self.origins.apply_op(step.cut, step.stamp, op);
                }
            }
            for op in &step.transition.ops {
                if let Op::Apply { event: Event::Maintenance { origin, active }, .. } = op {
                    items.push(Mark::Origin(origin.clone(), self.origins.origin(origin).epoch, *active));
                }
            }
            self.stage(made, items, scheduled)?;
        }
        let items = self.catalog.take(env).into_iter().map(Mark::End).collect();
        self.stage(made, items, scheduled)
    }

    fn stage(&mut self, made: Made, items: Vec<Mark>, scheduled: bool) -> Result<(), String> {
        if items.is_empty() {
            return Ok(());
        }
        if scheduled {
            self.pending.entry(made.receipt).or_default().push_back((made, items));
            Ok(())
        } else {
            // An ending without an allocated descriptor has no change row.
            // Keep its effect on later allocations without inventing a run.
            publish_marks(&self.cells, made, items).map_err(|e| e.to_string())
        }
    }

    pub(super) fn release(&mut self, receipt: u64) -> Result<(), String> {
        if let Some(queue) = self.pending.get_mut(&receipt) {
            let (made, items) = queue.pop_front().ok_or("empty market mark batch")?;
            publish_marks(&self.cells, made, items).map_err(|e| e.to_string())?;
            if queue.is_empty() {
                self.pending.remove(&receipt);
            }
        }
        Ok(())
    }
}
