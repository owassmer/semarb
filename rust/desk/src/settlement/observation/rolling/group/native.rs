//! Bind the actual order columns to the native joint image. Dependency
//! incidence proposes a cohort; only the reader can certify its ordinary
//! image. The issued conditional rows never replace hard support.
use super::*;
use std::collections::BTreeMap;

struct Member {
    listing: Listing,
    full: Q,
    requests: Vec<(Request, u64)>,
}

impl Group {
    fn orders(&self, b: &Binder<'_>, key: &Key, report: &mut Vec<Value>) -> Vec<(Request, u64)> {
        let mut orders = Vec::new();
        let mut seen = BTreeSet::new();
        for offer in b.offers(key) {
            let buy = offer.side == Side::Buy;
            let quantity = offer.lot.mul(&Q::from_u64(self.lots));
            if quantity.sub(&offer.cumulative).is_positive() || !seen.insert((&offer.origin, buy)) {
                continue;
            }
            let request = Request {
                listing: key.clone(),
                origin: offer.origin.clone(),
                side: offer.side,
                quantity,
                limit: offer.limit.clone(),
            };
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
    ) -> Result<Vec<Selection>, String> {
        let frontier = Frontier::at(view)?;
        let binder = Binder::new(view, &frontier)?;
        let mut members = BTreeMap::new();
        for anchor in frontier
            .domain
            .groups
            .keys()
            .filter(|a| a.kind == Kind::Listing)
        {
            let key = &anchor.key;
            let bind = || -> Result<(Listing, Q), String> {
                let (listing, zero_or_full, full_or_zero) =
                    self.member(view, &binder, key, end, false)?;
                let full = if self.buy { full_or_zero } else { zero_or_full };
                if binder.ordinary(std::slice::from_ref(key))?.is_none() {
                    return Err(match frontier.faults.get(key) {
                        Some(e) => e.clone(),
                        None => "no signed ordinary payout program".into(),
                    });
                }
                Ok((listing, full))
            };
            match bind() {
                Ok((listing, full)) => {
                    let requests = self.orders(&binder, key, report);
                    members.insert(
                        key.clone(),
                        Member {
                            listing,
                            full,
                            requests,
                        },
                    );
                }
                Err(e) => report.push(json!({"stage":"membership","listing":key,"refused":e})),
            }
        }
        let keys = members.keys().cloned().collect();
        let mut cohorts = frontier.components(&keys);
        // Reachable choices first. Quotation never determines the truth of
        // the members' declarations or removes an unquoted sibling.
        cohorts.sort_by_key(|keys| !keys.iter().any(|k| !members[k].requests.is_empty()));
        let mut selected = Vec::new();
        for keys in cohorts {
            match self.cohort(plan, &binder, &members, &keys, view, report) {
                Ok(s) => selected.push(s),
                Err(e) => report.push(json!({"stage":"cohort","members":keys,"refused":e})),
            }
        }
        Ok(selected)
    }

    fn cohort(
        &self,
        plan: &Schedule,
        b: &Binder<'_>,
        members: &BTreeMap<Key, Member>,
        keys: &[Key],
        view: &View,
        report: &mut Vec<Value>,
    ) -> Result<Selection, String> {
        let image = b.ordinary(keys)?.ok_or("unresolved joint declaration")?;
        if image.rows.is_empty()
            || image.sources.is_empty()
            || image.sources.iter().any(|s| s.seq >= view.cut_u64())
        {
            return Err("missing or future ordinary evidence".into());
        }
        let mut sources = image.sources;
        let mut rows = image.rows;
        let mut observations = Vec::new();
        // A public fact about one claim conditions every compatible joint
        // row; a missing fact about another must not erase this one.
        for (i, key) in keys.iter().enumerate() {
            match b.publication(std::slice::from_ref(key)) {
                Ok(Some(t)) => {
                    if t.ordinary.is_empty()
                        || t.ordinary.iter().any(|r| r.len() != 1)
                        || t.sources.iter().any(|s| s.seq >= view.cut_u64())
                        || !t
                            .sources
                            .iter()
                            .any(|s| s.seq == t.seq && s.sha256 == t.sha256)
                    {
                        return Err("invalid publication".into());
                    }
                    rows.retain(|r| t.ordinary.iter().any(|v| v[0] == r[i]));
                    observations.push(i);
                    sources.extend(t.sources);
                }
                Ok(None) => (),
                Err(e) => report.push(json!({"stage":"observation","listing":key,"refused":e})),
            }
        }
        if rows.is_empty() {
            return Err("publication contradicts joint program".into());
        }
        if plan.require_trigger && observations.is_empty() {
            return Err("no current source observation".into());
        }
        sources.sort_by(|a, b| {
            (a.seq, &a.registry, &a.code, a.sha256).cmp(&(b.seq, &b.registry, &b.code, b.sha256))
        });
        sources.dedup();
        let mut orders = Vec::new();
        let mut requests = Vec::new();
        for (claim, key) in keys.iter().enumerate() {
            for (r, seq) in &members[key].requests {
                orders.push(PublicOrder {
                    claim,
                    origin: r.origin.clone(),
                    buy: r.side == Side::Buy,
                    quantity: ratio(&r.quantity),
                    limit: ratio(&r.limit),
                    book_seq: *seq,
                });
                requests.push(r.clone());
            }
        }
        let mut records: Vec<_> = sources.iter().map(|s| s.seq).collect();
        let mut details = Vec::new();
        let alternatives = if requests.is_empty() {
            Vec::new()
        } else {
            let columns = rows
                .iter()
                .map(|r| orders.iter().map(|o| r[o.claim].clone()).collect())
                .collect::<Vec<_>>();
            b.portfolios(&requests, &columns, &mut records, &mut details)?
        };
        let ordinary = rows.len();
        // Keep each action's independently adverse completion even where
        // the ordinary measurement would forbid it. Do not label another
        // action's best grade as the current action's loss.
        let full: Vec<_> = keys.iter().map(|k| members[k].full.clone()).collect();
        for indices in &alternatives {
            let mut adverse = vec![Q::zero(); keys.len()];
            for &index in indices {
                let order = orders.get(index).ok_or("portfolio outside offer roster")?;
                if !order.buy {
                    adverse[order.claim] = full[order.claim].clone();
                }
            }
            if !rows.contains(&adverse) {
                rows.push(adverse);
            }
        }
        for endpoint in [vec![Q::zero(); keys.len()], full] {
            if !rows.contains(&endpoint) {
                rows.push(endpoint);
            }
        }
        let payouts = rows
            .iter()
            .map(|r| r.iter().map(ratio).collect())
            .collect::<Vec<_>>();
        let mut domain = plan.coordinates(
            view,
            keys.iter()
                .map(|k| Some(members[k].listing.clone()))
                .collect(),
            &payouts,
        )?;
        let digest = sha256_bytes(
            &serde_json::to_vec(&("ordinary-v1", &sources, &observations, ordinary))
                .map_err(|e| e.to_string())?,
        );
        for factor in &mut domain.factors {
            factor.id.push(':');
            factor.id.push_str(&tape::blob::digest_hex(&digest));
        }
        let mut selection = Selection::unconditioned(domain);
        selection.permitted.extend(0..ordinary);
        selection.records = records;
        report.push(json!({"stage":"native","members":keys,"ordinary":ordinary,"observations":observations,"alternatives":alternatives.len(),"sources":sources}));
        let refusals = details
            .iter()
            .filter(|r| r.get("refused").is_some())
            .cloned()
            .collect();
        report.extend(details);
        selection.menu = Some(PublicMenu {
            residual_grade: None,
            orders,
            alternatives,
            refusals,
        });
        Ok(selection)
    }
}
