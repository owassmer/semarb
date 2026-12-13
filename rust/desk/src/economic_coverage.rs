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
    verify_passive_registration(&original, &spec)?;
    let mut sweep = spec.clone();
    sweep["group"]["sweep"] = json!(true);
    let sweep = Program::parse(&serde_json::to_vec(&sweep).unwrap())?;
    let fixed = plan.registration()?.ok_or("missing recorded conditions")?;
    let inspected = plan.inspect_rolling(&original)?;
    let domain: NativeDomain = serde_json::from_value(inspected["domain"].clone())
        .map_err(|e| format!("{e}: {inspected}"))?;
    let menu: PublicMenu = serde_json::from_value(inspected["menu"].clone()).unwrap();
    assert_eq!(menu.orders.len(), 4);
    let ordinary = serde_json::from_value(inspected["ordinary_grades"].clone()).unwrap();
    let surface = crate::economic::surface::at(
        &original, &domain, &menu, &ordinary, (fixed, 600_000_000_000), Some("0"), Some("1/2"),
    )?;
    assert_eq!(surface["cut"], original.cut_u64());
    assert_eq!(surface["orders"].as_array().unwrap().len(), menu.orders.len());
    for (i, order) in menu.orders.iter().enumerate() {
        let price = &surface["orders"][i];
        assert_eq!(price["lot"], "1", "{price}");
        assert_eq!(price["book"], order.book_seq);
        let first = &price["points"][0];
        assert_eq!(first["partition_charge_and_rounding"], "1/100");
        let cash = Q::from_u64(50);
        let debit = number(first["debit"].as_str().unwrap())?;
        let surface = proposer::growth::surface::Surface::price(
            &cash, &debit, &Q::zero(), &[Q::one(), Q::zero(), Q::one()],
        ).map_err(|e| e.to_string())?;
        let second = Q::one();
        let (lo,hi) = surface.steps[0].boundary.clone().ok_or("no profitable payout")?;
        assert!(surface.steps.len()==1 && lo.is_positive() && hi.sub(&second).is_negative());
        let down = surface.rate(&[lo], &second).unwrap();
        let up = surface.rate(&[hi], &second).unwrap();
        assert!(!down.upper.is_positive() && !up.lower.is_negative());
        assert!(surface.rate(&[Q::from_u64(2)], &second).is_err());
        assert!(surface.rate(&[Q::one()], &Q::zero()).is_err());
        assert!(proposer::growth::surface::Surface::price(
            &debit, &debit, &Q::zero(), &[Q::one()],
        ).is_err());
        let draw = proposer::growth::surface::Surface::price(
            &cash, &debit, &second.sub(&debit), &[Q::one()],
        ).unwrap();
        assert!(draw.steps[0].boundary.is_none());
        assert!(!draw.rate(&[Q::one()],&second).unwrap().lower.is_positive());
        let axis = &first["perfect_recovery_price"];
        assert_eq!(axis["last_strict"]["limit"], "49/50");
        assert_eq!(axis["first_non_strict"]["limit"], "99/100");
        let credits = price["credit_per_unit_by_grade"].as_array().unwrap();
        for (payout, credit) in domain.payouts()?.iter().zip(credits) {
            assert_eq!(credit, &json!(ratio(&payout[order.claim])));
        }
    }
    for (seed, ids) in surface["seeds"].as_array().unwrap().iter().zip(&menu.alternatives) {
        assert_eq!(seed["orders"], json!(ids));
        assert!(seed["surface"]["debit"].is_string(), "{seed}");
    }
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
    let after = crate::economic::surface::at(
        &changed, &domain, &menu, &ordinary, (fixed, 600_000_000_000), Some("0"), Some("1/2"),
    )?;
    assert_ne!(surface["market_sha256"], after["market_sha256"]);
    assert!(after["orders"].as_array().unwrap().iter().any(|r| r["requires"].is_string()));
    assert!(after["orders"].as_array().unwrap().iter().any(|r| r["points"].is_array()));
    for (current, n) in [(&original, "8"), (&changed, "2")] {
        let mut row = json!({});
        let mut family = Family::new(&original, &domain, Some((&menu, fixed)), true, &mut row)?;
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
    crate::economic::surface::check_recorded(&original, &changed, &domain, &menu)?;
    let closed = |v: &View, m: &PublicMenu| {
        crate::economic::surface::sweep(&original, v, &domain, m, "0")
    };
    let mutations: [fn(&mut PublicMenu); 5] = [
        |m| m.orders[0].quantity = "999999".into(),
        |m| m.orders[0].limit = "0.005".into(),
        |m| m.orders[0].book_seq += 1,
        |m| m.alternatives.push(vec![0]),
        |m| {
            let i = m.orders.len();
            m.orders.push(m.orders[0].clone());
            m.alternatives.insert(i, vec![i]);
        },
    ];
    for mutate in mutations {
        let mut forged = menu.clone();
        mutate(&mut forged);
        assert!(closed(&original, &forged).is_err());
    }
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
        let bound = closed(current, &menu)?;
        assert_eq!(bound["physical_books"], 2);
        let receipt = &bound["coverage"];
        assert_eq!(receipt["original"], "1549");
        assert_eq!(receipt["current"], expected.len().to_string());
        assert_eq!(receipt["retired"], (1549 - expected.len()).to_string());
        let covered = |key: &str| number(receipt[key].as_str().expect("count"));
        assert!(covered("additional_bounded")?.add(&covered("declared_bounded")?) == covered("current")?);
        let mut row = json!({});
        let mut f = Family::new(&original, &domain, Some((&menu, Registration::SWEEP)), true, &mut row)?;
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
        assert!(Family::new(&original, &domain, Some((&bad, Registration::SWEEP)), true, &mut row).is_err());
    }
    Ok(())
}

#[cfg(test)]
fn verify_passive_registration(original: &View, spec: &Value) -> Result<(), String> {
    use crate::settlement::observation::Program;
    use intake::admission::LimitMode;
    let mut passive = spec.clone();
    passive["group"]["sweep"] = json!(true);
    passive["group"]["condition"] = json!("limit_post_only");
    passive["group"]["lots"] = json!(37);
    passive["portfolio"]["rest_until_ns"] = json!(30_000_000_000_u64);
    let parse = |plan: &Value| Program::parse(&serde_json::to_vec(plan).unwrap());
    let program = parse(&passive)?;
    let rule = program.registration()?.ok_or("missing passive rule")?;
    assert_eq!(rule.mode, LimitMode::POST_ONLY);
    let inspected = program.inspect_rolling(original)?;
    let domain: NativeDomain = serde_json::from_value(inspected["domain"].clone())
        .map_err(|e| format!("{e}: {inspected}"))?;
    let menu: PublicMenu = serde_json::from_value(inspected["menu"].clone()).unwrap();
    crate::settlement::response::check_roster_evidence(
        &passive["portfolio"], original, &domain, &menu, "limit_post_only",
    )?;
    let at = original.current_utc().ok_or("missing test clock")?;
    let frontier = Frontier::at(original)?;
    let binder = Binder::new(original, &frontier)?;
    let mut exceeded = false;
    for order in &menu.orders {
        assert!(order.buy);
        let id = domain.claims().nth(order.claim).unwrap();
        let book = original.execution_book(&order.origin, &id, &at).unwrap();
        let (bid, waiting) = book.touch(Side::Buy).unwrap();
        let (ask, _) = book.touch(Side::Sell).unwrap();
        let limit = number(&order.limit)?;
        assert!(!limit.sub(&bid).is_positive() && ask.sub(&limit).is_positive());
        let quantity = number(&order.quantity)?;
        assert!(quantity == Q::from_u64(37));
        exceeded |= quantity.sub(&waiting).is_positive();
        let mut request = Request {
            listing: scoped_key(id.id()), origin: order.origin.clone(),
            side: Side::Buy, quantity, limit,
        };
        let one = std::slice::from_ref(&request);
        assert!(binder.bind(one).is_err());
        let resting = binder.roster(one, rule.mode)?;
        assert_eq!(resting.books, [order.book_seq]);
        assert_eq!(resting.receipt["orders"][0]["undisplayed"], "37");
        request.limit = ask;
        assert!(binder.roster(&[request], rule.mode).is_err());
    }
    assert!(exceeded, "queue size became a ceiling on the posted size");
    let price = |menu: &PublicMenu| crate::economic::surface::sweep_for(
        original, original, &domain, menu, rule, "0", None,
    );
    let report = price(&menu)?;
    // Each mirrored pair exposes two distinct passive sides. Both can
    // coexist with no self-cross: 38 choices (including skip) per side.
    assert_eq!(report["physical_books"], 2);
    assert_eq!(report["coverage"]["original"], (38_u64.pow(4) - 1).to_string());
    let mut shifted = menu.clone();
    shifted.orders[0].quantity = "36".into();
    assert!(price(&shifted).is_err());
    let mut crossing = menu;
    crossing.orders[0].limit = "1".into();
    assert!(price(&crossing).is_err());
    passive["group"]["condition"] = json!("limit_ioc");
    assert!(parse(&passive).is_err());
    passive["group"]["condition"] = json!("limit_gtc");
    passive["portfolio"]["rest_until_ns"] = passive["portfolio"]["horizon_ns"].clone();
    assert!(parse(&passive).is_err());
    Ok(())
}

#[test]
fn one_prospective_family_across_measurement_dates() -> Result<(), String> {
    use crate::settlement::observation::Program;
    let view = crate::economic::interval::controls::atlanta(true, true);
    let stamp = view.last_stamp().ok_or("no time")?;
    let plan = |schema, sweep| {
        let raw = json!({"schema":schema,"role":"events","first_ns":stamp.wall_ns,"period_ns":60000000000_u64,"width_ns":5000000000_u64,"cadence_ns":60000000000_u64,"windows_per_period":1,"risk":"1/20","floor":"1/2","contamination":"1/20","learning_rate":0.001,"claims":[],"payouts":[],"group":{"native":true,"sweep":sweep,"unit":["asset","USD"],"buy":true,"lots":1,"condition":"limit_ioc"},"portfolio":{"estimator_sha256":vec![4u8;32],"horizon_ns":600000000000_u64,"orders":[],"groups":[],"scenarios":[]}});
        Program::parse(&serde_json::to_vec(&raw).unwrap())
    };
    assert!(plan(4, false).is_err());
    let old = plan(3, true)?.inspect_rolling(&view)?;
    let new = plan(4, true)?.inspect_rolling(&view)?;
    let active = |row: &Value| {
        row["cohorts"].as_array().unwrap().iter()
            .filter(|c| c["tickets"].as_u64().unwrap() > 0).count()
    };
    assert_eq!(active(&old), 2, "{} {}", old["cohorts"], old["census"]);
    assert_eq!(active(&new), 1, "{} {}", new["cohorts"], new["candidates"]);
    // Ordinary seed attempts can conflict differently. Compare actual
    // membership and support, not the number of rejected seed attempts.
    for field in ["candidates", "eligible", "refused", "with_order", "without_order", "joint_refused"] {
        assert_eq!(new["census"][field], old["census"][field]);
    }
    let domain: NativeDomain = serde_json::from_value(new["domain"].clone()).unwrap();
    let menu: PublicMenu = serde_json::from_value(new["menu"].clone()).unwrap();
    assert_eq!(menu.orders.len(), 6);
    crate::settlement::response::check_roster_evidence(
        &json!({"estimator_sha256":vec![4u8;32],"horizon_ns":600_000_000_000_u64,
            "orders":[], "groups":[], "scenarios":[]}),
        &view, &domain, &menu, "limit_ioc",
    )?;
    // Neither measurement can identify the other day's outcome. Compare
    // payout vectors, not row counts: the two mirrors always sum to one.
    let claims = domain.claims().collect::<Vec<_>>();
    let index = |code: &[u8]| claims.iter().position(|id| id.id().code() == code).unwrap();
    let cols = [index(b"UHATL_121226_54_YES"),index(b"UHATL_121326_54_YES"),index(b"UHATL_121326_55_YES")];
    let values = domain.payouts()?;
    let mut outcomes = BTreeSet::new();
    for grade in new["ordinary_grades"].as_array().unwrap() {
        let row = &values[usize::try_from(grade.as_u64().unwrap()).unwrap()];
        outcomes.insert(cols.map(|j| row[j].is_positive()));
    }
    let expected = [false,true].into_iter().flat_map(|a| [[a,false,false],[a,true,false],[a,true,true]]).collect::<BTreeSet<_>>();
    assert_eq!(outcomes,expected);
    let mut report = json!({});
    let mut f = Family::new(&view,&domain,Some((&menu,Registration::SWEEP)),true,&mut report)?;
    f.refresh(&view,&view,&domain,&menu,&mut report)?;
    let mut crossed = false;
    while let Some(batch) = f.next(|_,_,_| Ok(None))? {
        if let Batch::Joint(ids, qty) = batch {
            let keys = ids.iter().map(|&i| menu.orders[i].claim).collect::<BTreeSet<_>>();
            if keys == BTreeSet::from([cols[0],cols[1]]) && qty.iter().all(|q| q == &Q::one()) {
                crossed = true;
            }
        }
    }
    assert!(crossed);
    f.finish(&mut report)?;
    // One skip or two orientations of the additional one-lot book.
    assert_eq!(report["family"]["coverage"]["current"], "4649");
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
        let claims = menu.members(domain).collect::<Vec<_>>();
        let claim_count = domain.claims().count();
        let mut status = BTreeMap::new();
        for (i, o) in menu.orders.iter().enumerate() {
            let key = (o.claim, o.origin.as_str(), o.book_seq);
            let result = status.entry(key).or_insert_with(|| {
                let claim = claims.get(o.claim).ok_or("foreign issue claim")?;
                let delivery = o.claim.checked_sub(claim_count).and_then(|j| menu.deliveries.get(j));
                ladder::retirement(original, current, claim, &o.origin, o.book_seq, delivery)
            });
            let Some(reason) = result.clone()? else { continue };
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
            *total = total.add(&self.grid[*i].lots.count());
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
                s.total != self.grid[i].lots.last
                    || !self.grid[i].lots.contains(&s.lo)
                    || !self.grid[i].lots.contains(&s.hi)
                    || s.hi.sub(&s.lo).is_negative()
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
    pub(in crate::economic) fn finish(self, row: &mut Value) -> Result<(), String> {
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
        row["family"]["coverage"] = json!({"scope":"issued quantity vectors under the registered physical book and direction rule. Visits include explicit pricing refusals.", "original":ratio(&original), "retired":ratio(&original.sub(&active)), "current":ratio(&active), "declared":ratio(&declared),"additional_visited":ratio(&self.visited),"additional_bounded":ratio(&self.bounded),"additional_without_transfer":ratio(&unavailable)});
        if !self.exclusions.is_empty() {
            row["family"]["exclusions"] = json!(self.exclusions);
        }
        Ok(())
    }
}
