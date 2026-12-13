//! Bind the actual order columns to the native joint image. Dependency
//! incidence proposes a cohort; only the reader can certify its ordinary
//! image. The issued conditional rows never replace hard support.
use super::*;
use crate::economic::shadow::Settlement;
use std::collections::BTreeMap;

/// Issuance chooses orders. Subsequent comparisons recheck the same signed
/// payout columns, not today's liquidity rank or a newly optimized seed.
struct Projection<'a> {
    plan: &'a Schedule,
    binder: &'a Binder<'a>,
    members: &'a BTreeMap<Key, Member>,
    keys: &'a [Key],
    view: &'a View,
    original: Option<&'a PublicMenu>,
}
struct Member {
    listing: Listing,
    law: Settlement,
    requests: Vec<(Request, u64)>,
}

fn ticket(claim: usize, request: &Request, book_seq: u64) -> PublicOrder {
    PublicOrder {
        claim,
        origin: request.origin.clone(),
        buy: request.side == Side::Buy,
        quantity: ratio(&request.quantity),
        limit: ratio(&request.limit),
        book_seq,
    }
}

fn adverse_rows(
    full: &[Q],
    orders: &[PublicOrder],
    alternatives: &[Vec<usize>],
    original: Option<&PublicMenu>,
) -> Result<Vec<Vec<Q>>, String> {
    let mut rows = Vec::new();
    let mut seen = BTreeSet::new();
    for indices in alternatives {
        let mut sold = Vec::new();
        for &index in indices {
            let order = orders.get(index).ok_or("portfolio outside offer roster")?;
            if order.claim >= full.len() {
                if original.is_none_or(|m| order.claim - full.len() >= m.deliveries.len()) {
                    return Err("unknown delivery column".into());
                }
            } else if !order.buy {
                sold.push(order.claim);
            }
        }
        sold.sort_unstable();
        if seen.insert(sold.clone()) {
            let mut adverse = vec![Q::zero(); full.len()];
            for i in sold {
                adverse[i] = full[i].clone();
            }
            rows.push(adverse);
        }
    }
    rows.push(vec![Q::zero(); full.len()]);
    rows.push(full.to_vec());
    Ok(rows)
}

impl Group {
    fn orders(
        &self,
        b: &Binder<'_>,
        key: &Key,
        delivery: Option<&str>,
        report: &mut Vec<Value>,
        incomplete: &mut Option<String>,
    ) -> Vec<(Request, u64)> {
        let mut orders = Vec::new();
        let mut seen = BTreeSet::new();
        let mut excluded = BTreeMap::<&str, usize>::new();
        for offer in b.offers(key) {
            if delivery.is_some_and(|origin| origin != offer.origin) {
                continue;
            }
            let buy = offer.side == Side::Buy;
            let quantity = match offer.marketable_size((!self.sweep).then_some(self.lots)) {
                Ok(Some(q)) => q,
                Ok(None) => {
                    *excluded
                        .entry("outside order size or displayed depth")
                        .or_default() += 1;
                    continue;
                }
                Err(reason) => {
                    if delivery.is_some() {
                        incomplete.get_or_insert_with(|| reason.to_owned());
                    }
                    *excluded.entry(reason).or_default() += 1;
                    continue;
                }
            };
            let price = self.sweep.then(|| ratio(&offer.limit));
            if !seen.insert((&offer.origin, buy, price)) {
                continue;
            }
            let request = Request {
                listing: key.clone(),
                origin: offer.origin.clone(),
                side: offer.side,
                quantity,
                limit: offer.limit.clone(),
            };
            if delivery.is_some() {
                // Binder::offers already checked the exchange grid against
                // the physical route. Its cash payout binder needs a claim.
                if offer.limit.is_positive() {
                    orders.push((request, offer.book_seq));
                } else {
                    incomplete.get_or_insert_with(|| "nonpositive exchange price".into());
                    report.push(json!({"stage":"offer","listing":key,"refused":"nonpositive exchange price"}));
                }
                continue;
            }
            match b.bind(std::slice::from_ref(&request)) {
                Ok(bound) if bound.books == [offer.book_seq] => {
                    orders.push((request, offer.book_seq))
                }
                Ok(_) => {
                    report.push(json!({"stage":"offer","listing":key,"refused":"book changed"}))
                }
                Err(e) => report.push(json!({"stage":"offer","listing":key,"refused":e})),
            }
        }
        for (reason, levels) in excluded {
            report.push(json!({"stage":"offer","listing":key,"refused":reason,"levels":levels}));
        }
        if orders.is_empty() {
            report.push(json!({"stage":"offer","listing":key,"refused":"no authoritative depth at registered quantity","settlement_member":true}));
        }
        orders
    }

    /// Reconstructed at the issuance cut; rank is a slot in the registered
    /// rule, not authority to transfer a member's historical fills.
    pub(in super::super) fn cohorts(
        &self,
        plan: &Schedule,
        view: &View,
        end: u64,
        report: &mut Vec<Value>,
    ) -> Result<Cohorts, String> {
        let frontier = Frontier::at(view)?;
        let binder = Binder::new(view, &frontier)?;
        let mut result = Cohorts::default();
        if frontier.inventory.obligations.iter().any(|obligation| {
            matches!(
                obligation.kind,
                view::liquidity::LiquidityObligationKind::ListingMissing
            )
        }) {
            result.incomplete = Some("book without a declared listing".into());
        }
        let mut members = BTreeMap::new();
        let mut exchanges = BTreeMap::new();
        for anchor in frontier
            .domain
            .groups
            .keys()
            .filter(|a| a.kind == Kind::Listing)
        {
            let key = &anchor.key;
            if plan.schema == 4 {
                if let Some(reason) = frontier.exchange_errors.get(key) {
                    result.incomplete.get_or_insert_with(|| reason.clone());
                    report.push(json!({"stage":"membership","listing":key,"refused":reason}));
                    continue;
                }
                if let Some(delivery) = frontier.exchanges.get(key) {
                    result.depends_on_depth = true;
                    let origin = &delivery.origin;
                    let requests =
                        self.orders(&binder, key, Some(origin), report, &mut result.incomplete);
                    if requests.is_empty() {
                        let id = Agreement::of(Scoped::of(&key.0, &key.1));
                        let listing = view.listing(&id).ok_or("missing delivery declaration")?;
                        let at = view.current_utc().ok_or("missing public clock")?;
                        if !view::liquidity::retired(view, origin, &listing, &at) {
                            // An explicitly empty book or insufficient displayed
                            // size excludes a ticket. A missing book or failed
                            // reading of its order conditions does not.
                            if !frontier.inventory.has_native_book(origin, &id) {
                                result
                                    .incomplete
                                    .get_or_insert_with(|| "missing delivery book".into());
                            } else if binder.offers(key).is_empty()
                                && frontier.inventory.routes_for(origin, &id).next().is_some()
                            {
                                if let Err(reason) = binder.terms(origin, key) {
                                    result.incomplete.get_or_insert(reason);
                                }
                            }
                        }
                        report.push(json!({"stage":"membership","listing":key,"refused":"no executable delivery ticket"}));
                    } else {
                        exchanges.insert(key, (delivery.public(key), requests));
                    }
                    continue;
                }
            }
            let bind = || -> Result<(Listing, Settlement), Exclusion> {
                let (listing, law) = self.eligible_member(view, &binder, key, end)?;
                if law.measured.is_none() && binder.ordinary(std::slice::from_ref(key))?.is_none() {
                    return Err(Exclusion::Evidence(match frontier.faults.get(key) {
                        Some(e) => e.clone(),
                        None => "no signed ordinary payout program".into(),
                    }));
                }
                Ok((listing, law))
            };
            match bind() {
                Ok((listing, law)) => {
                    let requests = self.orders(&binder, key, None, report, &mut result.incomplete);
                    members.insert(
                        key.clone(),
                        Member {
                            listing,
                            law,
                            requests,
                        },
                    );
                }
                Err(e) => {
                    if let Exclusion::Evidence(reason) = &e {
                        result.incomplete.get_or_insert_with(|| reason.clone());
                    }
                    report.push(json!({"stage":"membership","listing":key,"refused":e.reason()}));
                }
            }
        }
        // An issued scalar fixes all of its strikes together. A different
        // reference period is a new observation even with the same issuer.
        let mut series = Vec::<(&view::terms::Fixing, Vec<Key>)>::new();
        let mut keys = BTreeSet::new();
        for (key, member) in &members {
            if let Some(award) = member.law.measured.as_deref() {
                match series.iter_mut().find(|(fix, _)| **fix == award.fixing) {
                    Some((_, group)) => group.push(key.clone()),
                    None => series.push((&award.fixing, vec![key.clone()])),
                }
            } else {
                keys.insert(key.clone());
            }
        }
        let mut cohorts = frontier.components(&keys);
        // Reachable choices first. Quotation never determines the truth of
        // the members' declarations or removes an unquoted sibling.
        let quoted = |keys: &Vec<Key>| keys.iter().any(|k| !members[k].requests.is_empty());
        cohorts.sort_by_key(|keys| !quoted(keys));
        if plan.schema == 4 {
            // Dependency components are a query optimization, not mutually
            // exclusive interventions. Reconstruct their union *before*
            // computing the public image, the scoring law and the original
            // ticket slots. Keep every sibling, including unquoted ones.
            let n = cohorts.partition_point(quoted);
            if n > 1 {
                let joint = cohorts.drain(..n).flatten().collect();
                cohorts.insert(0, joint);
            }
        }
        cohorts.extend(series.into_iter().map(|(_, keys)| keys));
        cohorts.sort_by_key(|keys| !quoted(keys));
        let selected = &mut result.sets;
        for keys in cohorts {
            match Self::cohort(
                Projection {
                    plan,
                    binder: &binder,
                    members: &members,
                    keys: &keys,
                    view,
                    original: None,
                },
                report,
            ) {
                Ok(s) => selected.push(s),
                Err(e) => {
                    result.incomplete.get_or_insert_with(|| e.clone());
                    report.push(json!({"stage":"cohort","members":keys,"refused":e}));
                }
            }
        }
        // Delivery is contingent on execution, so it adds tickets and
        // citations, never payout columns or independent settlement grades.
        if !exchanges.is_empty() {
            // The empty product has one outcome. A standalone delivery
            // cannot borrow an unrelated claim's expiry or calibration.
            if selected
                .first()
                .is_none_or(|s| s.menu.as_ref().is_none_or(|m| m.orders.is_empty()))
            {
                if plan.require_trigger {
                    result
                        .incomplete
                        .get_or_insert_with(|| "no current source observation".into());
                    for key in exchanges.keys() {
                        report.push(json!({"stage":"membership","listing":key,"refused":"no current source observation"}));
                    }
                    return Ok(result);
                }
                let mut direct = Selection::unconditioned(NativeDomain {
                    factors: Vec::new(),
                    rows: vec![Vec::new()],
                });
                direct.menu = Some(PublicMenu {
                    deliveries: Vec::new(),
                    residual_grade: None,
                    orders: Vec::new(),
                    alternatives: Vec::new(),
                    refusals: Vec::new(),
                });
                selected.insert(0, direct);
            }
            let selection = &mut selected[0];
            let menu = selection.menu.as_mut().ok_or("missing native roster")?;
            let claims = selection.domain.claims().count();
            if menu
                .orders
                .iter()
                .enumerate()
                .any(|(i, _)| menu.alternatives.get(i).is_none_or(|v| v != &[i]))
            {
                return Err("missing native singleton".into());
            }
            let composites = menu.alternatives.split_off(menu.orders.len());
            for (_, (delivery, requests)) in exchanges {
                let index = claims + menu.deliveries.len();
                selection.records.extend_from_slice(&delivery.records);
                menu.deliveries.push(delivery);
                for (request, seq) in requests {
                    menu.alternatives.push(vec![menu.orders.len()]);
                    menu.orders.push(ticket(index, &request, seq));
                }
            }
            menu.alternatives.extend(composites);
        }
        Ok(result)
    }

    pub(in super::super) fn recheck(
        &self,
        plan: &Schedule,
        view: &View,
        m: &intake::forecast::Manifest,
    ) -> Result<(), String> {
        let obs = m
            .observation
            .as_ref()
            .ok_or("missing native registration")?;
        let menu = obs.menu.as_ref().ok_or("missing registered roster")?;
        if m.domain.factors.is_empty() {
            if plan.schema != 4
                || plan.require_trigger
                || menu.deliveries.is_empty()
                || m.domain.rows.len() != 1
                || !m.domain.rows[0].is_empty()
            {
                return Err("invalid standalone delivery".into());
            }
            // Issuance replay proves the original declaration. Each
            // selected leg must separately retain current term authority.
            return Ok(());
        }
        let at = Frontier::at(view)?;
        let binder = Binder::new(view, &at)?;
        let keys = m
            .domain
            .claims()
            .map(|id| scoped_key(id.id()))
            .collect::<Vec<_>>();
        let mut members = BTreeMap::new();
        for key in &keys {
            let (listing, law) = self
                .eligible_member(view, &binder, key, obs.before_ns)
                .map_err(|e| e.reason().to_owned())?;
            members.insert(
                key.clone(),
                Member {
                    listing,
                    law,
                    requests: Vec::new(),
                },
            );
        }
        let current = Self::cohort(
            Projection {
                plan,
                binder: &binder,
                members: &members,
                keys: &keys,
                view,
                original: Some(menu),
            },
            &mut Vec::new(),
        )?;
        if current.domain != m.domain
            || current
                .records
                .iter()
                .any(|s| m.evidence_seqs.binary_search(s).is_err())
        {
            return Err("native payout support or original public evidence changed".into());
        }
        Ok(())
    }

    fn cohort(input: Projection<'_>, report: &mut Vec<Value>) -> Result<Selection, String> {
        let Projection {
            plan,
            binder: b,
            members,
            keys,
            view,
            original,
        } = input;
        let mut orders = Vec::new();
        let mut requests = Vec::new();
        if let Some(menu) = original {
            orders.clone_from(&menu.orders);
        } else {
            for (claim, key) in keys.iter().enumerate() {
                for (r, seq) in &members[key].requests {
                    orders.push(ticket(claim, r, *seq));
                    requests.push(r.clone());
                }
            }
        }
        let listings = || keys.iter().map(|key| members[key].listing.clone());
        let mut grading = None;
        let joint = if keys.iter().any(|k| members[k].law.measured.is_some()) {
            let projected = intake::forecast::measured::project(
                view,
                &listings().collect::<Vec<_>>(),
                &orders,
            )?;
            let mut sources = projected
                .factors
                .iter()
                .flat_map(|f| f.authority.iter().cloned())
                .collect::<Vec<_>>();
            sources.sort_by(|a, b| {
                (a.seq, &a.registry, &a.code, a.sha256).cmp(&(
                    b.seq,
                    &b.registry,
                    &b.code,
                    b.sha256,
                ))
            });
            sources.dedup();
            let mut rows = projected.payouts()?;
            if projected.determination_row().is_some() {
                rows.pop();
            }
            grading = Some(projected);
            crate::economic::valuation::Joint {
                image: crate::economic::valuation::Ordinary { rows, sources },
                observations: Vec::new(),
                determinations: BTreeMap::new(),
                excluded: BTreeMap::new(),
            }
        } else {
            b.joint(keys)?.ok_or("unresolved joint declaration")?
        };
        let image = joint.image;
        let observations = joint.observations;
        let determinations = joint.determinations.into_iter().collect::<Vec<_>>();
        for (key, reason) in joint.excluded {
            report.push(json!({"stage":"inverse","listing":key,"refused":reason}));
        }
        let sources = image.sources;
        let mut rows = image.rows;
        if rows.is_empty() || sources.is_empty() || sources.iter().any(|s| s.seq >= view.cut_u64())
        {
            return Err("missing or future ordinary evidence".into());
        }
        if plan.require_trigger && observations.is_empty() {
            return Err("no current source observation".into());
        }
        let mut records: Vec<_> = sources
            .iter()
            .map(|s| s.seq)
            .chain(determinations.iter().map(|(_, seq)| *seq))
            .collect();
        let mut details = Vec::new();
        let alternatives = if let Some(menu) = original {
            menu.alternatives.clone()
        } else if requests.is_empty() {
            Vec::new()
        } else {
            let columns = if let Some(domain) = &grading {
                domain
                    .cash_bounds()?
                    .iter()
                    .take(rows.len())
                    .map(|row| {
                        orders
                            .iter()
                            .map(|o| {
                                let side = if o.buy { Side::Buy } else { Side::Sell };
                                row[o.claim].adverse(side).cloned()
                            })
                            .collect::<Result<Vec<_>, _>>()
                    })
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                rows.iter()
                    .map(|r| orders.iter().map(|o| r[o.claim].clone()).collect())
                    .collect()
            };
            b.portfolios(&requests, &columns, &mut records, &mut details)?
        };
        let ordinary = rows.len();
        // A later ruling may refute the inference. Retain the original
        // declaration's rival vectors as scoreable contamination outcomes,
        // outside the conditioned ordinary mass and in native column order.
        if !determinations.is_empty() || !observations.is_empty() {
            let baseline = b.ordinary(keys)?.ok_or("lost unconditioned image")?;
            if rows.iter().any(|r| !baseline.rows.contains(r)) {
                return Err("conditioned row outside declared support".into());
            }
            for row in baseline.rows {
                if !rows.contains(&row) {
                    rows.push(row)
                }
            }
        }
        // A complementary contract has a finite adverse endpoint on
        // each side. A paid cash award is graded on its own entire line,
        // including the final open ray, with no invented upper payment.
        let mut domain = if let Some(mut measured) = grading {
            for (i, f) in measured.factors.iter_mut().enumerate() {
                f.id = format!("{}:{i}", plan.role);
                let grade = f.grading.as_ref().ok_or("lost measured grading")?;
                records.extend_from_slice(&grade.records);
            }
            measured
        } else {
            let full = keys
                .iter()
                .map(|k| members[k].law.binary_unit().cloned())
                .collect::<Result<Vec<_>, _>>()?;
            for row in adverse_rows(&full, &orders, &alternatives, original)? {
                if !rows.contains(&row) {
                    rows.push(row);
                }
            }
            let payouts = rows
                .iter()
                .map(|r| r.iter().map(ratio).collect())
                .collect::<Vec<_>>();
            plan.coordinates(view, listings().map(Some).collect(), &payouts)?
        };
        let identity = if determinations.is_empty() {
            serde_json::to_vec(&("ordinary-v1", &sources, &observations, ordinary))
        } else {
            serde_json::to_vec(&(
                "inverse-v1",
                &sources,
                &observations,
                ordinary,
                &determinations,
            ))
        };
        let digest = sha256_bytes(&identity.map_err(|e| e.to_string())?);
        for factor in &mut domain.factors {
            factor.id.push(':');
            factor.id.push_str(&tape::blob::digest_hex(&digest));
        }
        let mut selection = Selection::unconditioned(domain);
        link_sources(&mut selection.evidence, &sources);
        selection
            .evidence
            .determinations
            .extend(determinations.iter().cloned());
        selection.permitted.extend(0..ordinary);
        selection.records = records;
        report.push(json!({"stage":"native","members":keys,"ordinary":ordinary,"observations":observations,"determinations":determinations,"alternatives":alternatives.len(),"sources":sources}));
        let refusals = details
            .iter()
            .filter(|r| r.get("refused").is_some())
            .cloned()
            .collect();
        report.extend(details);
        selection.menu = Some(PublicMenu {
            deliveries: Vec::new(),
            residual_grade: None,
            orders,
            alternatives,
            refusals,
        });
        Ok(selection)
    }
}
