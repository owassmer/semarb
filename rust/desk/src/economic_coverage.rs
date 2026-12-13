//! Account for the implicit intervention family without constructing its
//! power set. A physical book contributes one skip and one choice per
//! live ticket; multiply those counts, not the probabilities of fills.
use super::*;

#[test]
fn retired_authority_removes_only_its_own_ticket_sets() -> Result<(), String> {
    use crate::settlement::observation::Program;
    use view::Event;
    let original = crate::economic::interval::controls::original(true);
    let stamp = original.last_stamp().ok_or("no time")?;
    let spec = json!({"schema":3,"role":"joint","first_ns":stamp.wall_ns,"period_ns":60000000000_u64,"width_ns":5000000000_u64,"cadence_ns":60000000000_u64,"windows_per_period":1,"risk":"1/20","floor":"1/2","contamination":"1/20","learning_rate":0.001,"claims":[],"payouts":[],"group":{"native":true,"unit":["asset","USD"],"buy":true,"lots":1,"condition":"limit_ioc"},"portfolio":{"estimator_sha256":vec![4u8;32],"horizon_ns":600000000000_u64,"orders":[],"groups":[],"scenarios":[]}});
    let plan = Program::parse(&serde_json::to_vec(&spec).unwrap())?;
    let mut sweep = spec.clone();
    sweep["group"]["sweep"] = json!(true);
    let sweep = Program::parse(&serde_json::to_vec(&sweep).unwrap())?;
    let inspected = plan.inspect_rolling(&original)?;
    let domain: NativeDomain = serde_json::from_value(inspected["domain"].clone())
        .map_err(|e| format!("{e}: {inspected}"))?;
    let menu: PublicMenu = serde_json::from_value(inspected["menu"].clone()).unwrap();
    assert_eq!(menu.orders.len(), 4);
    let mut changed = original.clone();
    let target = domain
        .claims()
        .find(|c| c.id().code() == b"UHATL_121326_55_YES")
        .ok_or("no 55 authority")?;
    let book = original.book("ibkr", &target).unwrap();
    let replacement = Event::BookSnapshot {
        origin: "ibkr".into(),
        listing: target,
        stream_id: book.stream_id,
        extent: exact::schema::BookExtent::Full,
        bids: book.bids.iter().cloned().collect(),
        asks: book.asks.iter().cloned().collect(),
        sequence: None,
    };
    changed.apply(changed.cut_u64(), stamp, &replacement);
    for (current, n) in [(&original, "8"), (&changed, "2")] {
        let mut row = json!({});
        let mut family = Family::new(&original, &domain, Some(&menu), true, false, &mut row)?;
        family.refresh(&original, current, &domain, &menu, &mut row)?;
        let mut visits = Vec::new();
        while let Some(batch) = family.next(|_, _, _| Ok(None))? {
            if let Batch::Joint(legs, _) = batch {
                visits.push(legs);
            }
        }
        if n == "2" {
            assert!(visits.is_empty());
            for (i, o) in menu.orders.iter().enumerate() {
                assert_eq!(family.live(&[i]).is_ok(), o.book_seq != book.cut);
            }
        } else {
            assert_eq!(visits.len() + menu.alternatives.len(), 8);
        }
        family.finish(&mut row)?;
        assert_eq!(row["family"]["coverage"]["current"], n);
    }
    // The same four original Atlanta quotes on controlled depth. Count
    // physical books independently: 16 YES + 14 NO on 54, 35 YES + 14 NO
    // on 55. Either orientation excludes its mirror. An order carries a
    // whole quantity, not one independent instruction per lot.
    let inspected = sweep.inspect_rolling(&original)?;
    let menu: PublicMenu = serde_json::from_value(inspected["menu"].clone()).unwrap();
    let domain: NativeDomain = serde_json::from_value(inspected["domain"].clone()).unwrap();
    let claims = domain.claims().collect::<Vec<_>>();
    let mut a = vec![vec![]];
    let mut b = vec![vec![]];
    for (i, t) in menu.orders.iter().enumerate() {
        let (group, max) = match claims[t.claim].id().code() {
            b"UHATL_121326_54_YES" => (&mut a, 16),
            b"UHATL_121326_54_NO" => (&mut a, 14),
            b"UHATL_121326_55_YES" => (&mut b, 35),
            b"UHATL_121326_55_NO" => (&mut b, 14),
            _ => return Err("foreign control contract".into()),
        };
        assert_eq!(t.quantity, max.to_string());
        for q in 1..=max {
            group.push(vec![(i, q.to_string())]);
        }
    }
    for (current, retired) in [(&original, false), (&changed, true)] {
        let mut expected = BTreeSet::new();
        for x in &a {
            for y in &b {
                if retired && !y.is_empty() {
                    continue;
                }
                let mut pair = x.clone();
                pair.extend_from_slice(y);
                pair.sort();
                if !pair.is_empty() {
                    assert!(expected.insert(pair));
                }
            }
        }
        assert_eq!(expected.len(), if retired { 30 } else { 1549 });
        let mut row = json!({});
        let mut f = Family::new(&original, &domain, Some(&menu), true, true, &mut row)?;
        f.refresh(&original, current, &domain, &menu, &mut row)?;
        let mut actual = Vec::new();
        while let Some(batch) = f.next(|_, _, _| Ok(None))? {
            match batch {
                Batch::Declared => {
                    for ids in &menu.alternatives {
                        if f.live(ids).is_ok() {
                            actual.push(
                                ids.iter()
                                    .map(|&i| (i, menu.orders[i].quantity.clone()))
                                    .collect::<Vec<_>>(),
                            );
                        }
                    }
                }
                Batch::Joint(ids, q) => {
                    actual.push(ids.into_iter().zip(q.iter().map(ratio)).collect())
                }
            }
        }
        let unique = |v: &[Vec<(usize, String)>]| {
            v.len() == expected.len() && v.iter().cloned().collect::<BTreeSet<_>>() == expected
        };
        assert!(unique(&actual));
        f.finish(&mut row)?;
        // Feed the actual quantity vectors to the independent production
        // partition checker. Replace one non-seed point by another while
        // preserving the counter; counting rows alone would accept this.
        if !retired {
            let encode = |points: &[Vec<(usize, String)>]| {
                json!(points
                    .iter()
                    .map(|v| {
                        let (ids, amounts): (Vec<_>, Vec<_>) = v.iter().cloned().unzip();
                        json!({"legs":ids,"quantities":amounts,"refused":"coverage control"})
                    })
                    .collect::<Vec<_>>())
            };
            row["alternatives"] = encode(&actual);
            super::super::diagnosis::explain(&mut row)?;
            let last = actual.len() - 1;
            actual[last] = actual[last - 1].clone();
            assert!(!unique(&actual));
            row["alternatives"] = encode(&actual);
            assert!(super::super::diagnosis::explain(&mut row).is_err());
        }
        assert_eq!(
            row["family"]["coverage"]["current"],
            expected.len().to_string()
        );
        let mut bad = menu.clone();
        bad.orders[0].quantity = "1/2".into();
        assert!(Family::new(&original, &domain, Some(&bad), true, true, &mut row).is_err());
    }
    Ok(())
}

fn count(n: usize) -> Result<Q, String> {
    Ok(Q::from_u64(
        u64::try_from(n).map_err(|_| "ticket count overflow")?,
    ))
}

impl Family {
    /// The family keeps its original indices forever. A replacement book
    /// (even at the same price) is not evidence for the retired action.
    pub(in crate::economic::policy) fn refresh(
        &mut self,
        original: &View,
        current: &View,
        domain: &NativeDomain,
        menu: &PublicMenu,
        row: &mut Value,
    ) -> Result<(), String> {
        let claims = domain.claims().collect::<Vec<_>>();
        let then = original.current_utc().ok_or("no issue clock")?;
        let now = current.current_utc().ok_or("no current market clock")?;
        for (i, o) in menu.orders.iter().enumerate() {
            let claim = claims.get(o.claim).ok_or("foreign issue claim")?;
            let prior = original
                .execution_book(&o.origin, claim, &then)
                .ok_or("missing original book")?;
            let reason = match current.execution_book(&o.origin, claim, &now) {
                None => "book retired",
                Some(b) if b.authority.cut != o.book_seq => "book replaced",
                Some(b)
                    if b.authority.listing != prior.authority.listing
                        || b.mirror != prior.mirror
                        || b.authority.epoch != prior.authority.epoch
                        || b.authority.stream_id != prior.authority.stream_id =>
                {
                    "physical authority changed"
                }
                Some(_) => continue,
            };
            self.retired.insert(i, reason.into());
            row["family"]["orders"][i]["refused"] = json!(reason);
        }
        Ok(())
    }
    pub(in crate::economic::policy) fn live(&self, legs: &[usize]) -> Result<(), String> {
        for i in legs {
            if *i >= self.book.len() {
                return Err("unknown registered leg".into());
            }
            if let Some(why) = self.retired.get(i) {
                return Err(format!("ticket {i}: {why}"));
            }
        }
        Ok(())
    }
    fn choices(&self, available: &[usize]) -> Result<Q, String> {
        let mut counts = BTreeMap::new();
        for i in available {
            let total = counts.entry(self.book[*i]).or_insert_with(Q::one);
            *total = total.add(&self.grid[*i].lots);
        }
        Ok(counts
            .into_values()
            .fold(Q::one(), |product, n| product.mul(&n)))
    }
    /// Optional coordinates are those in this branch, excluding every book
    /// already selected. An upper bound can cover declared seeds, including
    /// singletons, but these have already been processed by the main pass.
    pub(super) fn unseeded(
        &self,
        selected: &[usize],
        optional: &[usize],
        spans: &[Span],
    ) -> Result<Q, String> {
        if spans.len() != selected.len()
            || selected.iter().zip(spans).any(|(&i, s)| {
                s.total != self.grid[i].lots
                    || !s.lo.is_positive()
                    || s.hi.sub(&s.lo).is_negative()
                    || s.total.sub(&s.hi).is_negative()
            })
        {
            return Err("malformed ticket interval".into());
        }
        let maximal = spans.iter().all(|s| s.hi == s.total);
        let seeds = self
            .seeds
            .iter()
            .filter(|seed| {
                maximal
                    && seed.get(..selected.len()) == Some(selected)
                    && seed[selected.len()..]
                        .iter()
                        .all(|x| optional.binary_search(x).is_ok())
            })
            .count();
        let mut n = spans
            .iter()
            .fold(self.choices(optional)?, |a, s| a.mul(&s.count()))
            .sub(&count(seeds)?);
        if selected.is_empty() {
            n = n.sub(&Q::one());
        }
        if n.is_negative() {
            return Err("overlapping declared tickets".into());
        }
        Ok(n)
    }
    pub(in crate::economic::policy) fn finish(self, row: &mut Value) -> Result<(), String> {
        if self.book.is_empty() {
            return Ok(());
        }
        if self.declared
            || !self.stack.is_empty()
            || !self.used.is_empty()
            || !self.selected.is_empty()
        {
            return Err("unfinished portfolio family".into());
        }
        let all = (0..self.book.len()).collect::<Vec<_>>();
        let current = all
            .iter()
            .copied()
            .filter(|i| !self.retired.contains_key(i))
            .collect::<Vec<_>>();
        let original = self.choices(&all)?.sub(&Q::one());
        let active = self.choices(&current)?.sub(&Q::one());
        let declared = count(self.seeds.iter().filter(|s| self.live(s).is_ok()).count())?;
        let unavailable = if self.transfer {
            Q::zero()
        } else {
            active.sub(&declared)
        };
        let covered = declared
            .add(&unavailable)
            .add(&self.visited)
            .add(&self.bounded);
        if covered != active || unavailable.is_negative() {
            return Err("portfolio family coverage mismatch".into());
        }
        row["family"]["coverage"] = json!({"scope":"issued quantity vectors, one ticket per canonical book; visited includes explicit pricing refusals, not proof of profitability", "original":ratio(&original), "retired":ratio(&original.sub(&active)), "current":ratio(&active), "declared":ratio(&declared),"additional_visited":ratio(&self.visited),"additional_bounded":ratio(&self.bounded),"additional_without_transfer":ratio(&unavailable)});
        if !self.exclusions.is_empty() {
            row["family"]["exclusions"] = json!(self.exclusions);
        }
        Ok(())
    }
}
