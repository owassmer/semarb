//! Bind the actual order columns to the native joint image. Dependency
//! incidence proposes a cohort; only the reader can certify its ordinary
//! image. The issued conditional rows never replace hard support.
use super::*;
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
    full: Q,
    requests: Vec<(Request, u64)>,
}

impl Group {
    fn orders(&self, b: &Binder<'_>, key: &Key, report: &mut Vec<Value>) -> Vec<(Request, u64)> {
        let mut orders = Vec::new();
        let mut seen = BTreeSet::new();
        for offer in b.offers(key) {
            let buy = offer.side == Side::Buy;
            let quantity = if self.sweep {
                let Q::Of {sign: Sign::Pos, size} = &offer.lot else {
                    report.push(json!({"stage":"offer","listing":key,"refused":"nonpositive lot"}));
                    continue;
                };
                exact::amount::Rounding::Down.apply(size, &offer.cumulative)
            } else {
                offer.lot.mul(&Q::from_u64(self.lots))
            };
            // A ticket represents every positive grid quantity up to this
            // cumulative size at this exact native limit, not an increment.
            let price = self.sweep.then(|| ratio(&offer.limit));
            if !quantity.is_positive() || quantity.sub(&offer.cumulative).is_positive() || !seen.insert((&offer.origin, buy, price)) {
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
                Err(e) => report.push(json!({"stage":"cohort","members":keys,"refused":e})),
            }
        }
        Ok(selected)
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
        let at = Frontier::at(view)?;
        let binder = Binder::new(view, &at)?;
        let keys = m
            .domain
            .claims()
            .map(|id| scoped_key(id.id()))
            .collect::<Vec<_>>();
        let mut members = BTreeMap::new();
        for key in &keys {
            let (listing, lo, hi) = self.member(view, &binder, key, obs.before_ns, false)?;
            let full = if self.buy { hi } else { lo };
            members.insert(
                key.clone(),
                Member {
                    listing,
                    full,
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
        let joint = b.joint(keys)?.ok_or("unresolved joint declaration")?;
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
        let (orders, alternatives, details) = if let Some(menu) = original {
            (menu.orders.clone(), menu.alternatives.clone(), Vec::new())
        } else {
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
            (orders, alternatives, details)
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
            residual_grade: None,
            orders,
            alternatives,
            refusals,
        });
        Ok(selection)
    }
}
