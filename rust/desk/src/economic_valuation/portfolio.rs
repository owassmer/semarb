//! Feed whole public interventions to the native solver. A conditional
//! sensitivity is not a calibrated issue. Export only comparison data: no
//! authenticated decision, order handle, credential or dispatch capability.
use super::{Cursor, State};
use crate::economic::{
    self, qs,
    shadow::{native_domain, settlement, JointValuation},
    EconomicDecision, EconomicInput,
};
use crate::settlement::calibration::Survivor;
use exact::{
    conservation::claim_value,
    growth_certificate::ProjectedCredalDomain,
    name::{Agreement, Scoped},
    num::{Mag, Q},
    schema::ParamValue,
};
use intake::forecast::{NativeDomain, NativeFactor, SourceVersion};
use reading::{
    formula::{Awards, Bindings},
    governing::{revision::Identity, Basis, Input},
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Key, View};

fn report(d: &EconomicDecision) -> Value {
    let orders=d.selected.iter().map(|o|json!({"listing":scoped_key(o.listing.id()),"side":economic::side_string(o.side),"quantity":qs(&o.quantity),"limit":qs(&o.limit_price),"gross_fee":qs(&o.gross_fee),"rebate":qs(&o.rebate),"fee_and_slippage_bound":qs(&o.fee_and_slippage_bound),"worst_debit":qs(&o.worst_debit)})).collect::<Vec<_>>();
    json!({"cut":d.cut,"orders":orders,"failure":d.failure,"partial_fill_floor":d.partial_fill_floor.as_ref().map(qs),"conditional_growth":d.portfolio.as_ref().map(|p|[qs(&p.checked.lower),qs(&p.checked.upper)]),"native_currencies":d.currency_results.iter().map(report).collect::<Vec<_>>()})
}

// A paid claim must be addressable in the original public agreement. Do not
// let an arbitrary retained document authorize the integration coordinate.
fn coordinate(
    view: &View,
    k: &Key,
    state: &State,
    awards: &Awards,
) -> Result<Option<NativeFactor>, String> {
    if awards.is_empty() {
        return Ok(None);
    }
    if awards.len() != 1 {
        return Err("joint dated obligations require a native cash path".into());
    }
    let (flow, amount) = awards.first_key_value().expect("one effect");
    let listing = view
        .listing(&Agreement::of(Scoped::of(&k.0, &k.1)))
        .ok_or("retired agreement")?;
    let asset = settlement(view, &listing)?.asset;
    if scoped_key(asset.id()) != flow.asset {
        return Err("non-native award".into());
    }
    let mut authority = vec![];
    for p in &listing.params {
        let ParamValue::Inline { source, text } = &p.value else {
            continue;
        };
        let sha256 = tape::blob::sha256_bytes(text.bytes());
        if !state
            .graph
            .flows
            .iter()
            .flat_map(|f| &f.evidence)
            .any(|cite| {
                let v = &cite.original().version;
                &v.source == source && v.digest.bytes() == sha256
            })
        {
            continue;
        }
        let seq = listing
            .records
            .iter()
            .filter_map(|r| match r {
                Mag::Small { value } => Some(*value),
                Mag::Wide { .. } => None,
            })
            .filter(|seq| view.has_inline_source_receipt(source, &sha256, *seq))
            .min()
            .ok_or("missing original claim receipt")?;
        let (registry, code) = scoped_key(source.id());
        let a = SourceVersion {
            registry,
            code,
            seq,
            sha256,
        };
        if !authority.contains(&a) {
            authority.push(a);
        }
    }
    if authority.is_empty() {
        return Err("activation has no verified native correspondence".into());
    }
    Ok(Some(NativeFactor {
        grading: None,
        id: json!(k).to_string(),
        asset: flow.asset.clone(),
        claims: vec![k.clone()],
        outcomes: vec![vec![qs(amount)]],
        authority,
    }))
}

/// No outcome is manufactured for an inactive implication. The selector
/// prices every uncovered factor on its original unrestricted support.
type Projection = BTreeMap<Key, Awards>;
impl Cursor {
    fn conditional(
        &self,
        view: &View,
        input: &EconomicInput,
        projection: &Projection,
    ) -> Result<Value, String> {
        self.robust(view, input, std::slice::from_ref(projection))
    }
    /// Minimize over complete conditional images, not independent
    /// per-claim adversaries. A claim without a positive entitlement in
    /// any one image retains its entire native support throughout.
    fn robust(
        &self,
        view: &View,
        input: &EconomicInput,
        images: &[Projection],
    ) -> Result<Value, String> {
        if images.is_empty() {
            return Err("empty conditional family".into());
        }
        if self.cut() != input.cut
            || view.cut_u64() != input.cut
            || !input
                .public_valuation
                .as_ref()
                .is_some_and(|v| std::sync::Arc::ptr_eq(v, &self.valuation))
        {
            return Err("foreign valuation snapshot".into());
        }
        let mut factors = vec![];
        let mut held = vec![];
        let mut unknown = vec![];
        let mut active = BTreeSet::new();
        let mut rows = vec![vec![]; images.len()];
        for factor in &input.factors {
            let mut whole = vec![];
            for (claim, position) in factor.claims.iter().zip(&factor.holdings) {
                let key = scoped_key(claim.id());
                if !images.iter().any(|image| image.contains_key(&key)) {
                    continue;
                }
                let state = self.states.get(&key).ok_or("changed dependency")?;
                let mut coordinates = vec![];
                let mut amounts = vec![];
                for image in images {
                    let awards = image.get(&key).ok_or("partial joint projection")?;
                    if let Some(coord) = coordinate(view, &key, state, awards)? {
                        coordinates.push(coord);
                        amounts.push(awards.values().next().expect("unique payment"));
                    }
                }
                if coordinates.len() != images.len() {
                    unknown.push(key);
                    continue;
                }
                let mut choices = vec![];
                let mut native = coordinates[0].clone();
                native.outcomes.clear();
                for coord in coordinates {
                    let index = match native.outcomes.iter().position(|o| o == &coord.outcomes[0]) {
                        Some(i) => i,
                        None => {
                            native.outcomes.extend(coord.outcomes);
                            native.outcomes.len() - 1
                        }
                    };
                    choices.push(index);
                }
                let evidence = state
                    .sources
                    .iter()
                    .map(|s| json!([scoped_key(s.source.id()), s.digest.bytes()]))
                    .collect::<Vec<_>>();
                let exposures = amounts
                    .iter()
                    .map(|q| json!({"award":qs(q),"position_cash":qs(&claim_value(position,q))}))
                    .collect::<Vec<_>>();
                whole.push((native,choices,json!({"claim":key,"worlds":exposures,"sources":evidence,"receipts":state.receipts,"scope_fault":state.exploratory})));
            }
            if !whole.is_empty() && whole.len() != factor.claims.len() {
                return Err("incomplete joint native factor".into());
            }
            for (coord, choices, exposure) in whole {
                if !active.insert(coord.claims[0].clone()) {
                    return Err("repeated native exposure".into());
                }
                for (row, id) in rows.iter_mut().zip(choices) {
                    row.push(id);
                }
                factors.push(coord);
                held.push(exposure);
            }
        }
        if factors.is_empty() {
            return Ok(json!({"unchanged_support":true,"inactive":unknown}));
        }
        let rows = rows
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        let proposal = NativeDomain { rows, factors };
        let domain = native_domain(view, &self.corpus, &proposal)?;
        if domain != proposal {
            return Err("changed native proposal".into());
        }
        // The entire simplex over distinct joint rows; no guessed odds.
        // The independent hard-solvency row remains in condition_problem.
        let width = domain.rows.len();
        let conditional = Survivor {
            id: tape::blob::sha256_bytes(&serde_json::to_vec(&domain).map_err(|e| e.to_string())?),
            wealth: Q::zero(),
            pending_stake: Q::zero(),
            settled_stakes: 0,
            domain: ProjectedCredalDomain {
                a: vec![vec![Q::one(); width]],
                b: vec![Q::one()],
                projection: (0..width)
                    .map(|j| {
                        let mut row = vec![Q::zero(); width];
                        row[j] = Q::one();
                        row
                    })
                    .collect(),
            },
        };
        let decision = economic::decide_input_conditioned(
            input,
            Some(&JointValuation {
                payments: economic::shadow::Payments::at(view, &domain, None)?,
                survivors: &[conditional],
            }),
        );
        Ok(
            json!({"conditional":report(&decision),"exposure":held,"inactive":unknown,"distinct_joint_rows":width}),
        )
    }
    /// The substitution is shared by every use. Cash, depth and private
    /// positions enter only after computing the graph image.
    pub(crate) fn stress(
        &self,
        view: &View,
        world: &Bindings,
        learned: &reading::formula::image::VersionSpace,
    ) -> Result<Value, String> {
        let mut programs = vec![];
        let mut facts = world.clone();
        let keys = world
            .keys()
            .flat_map(|p| self.valuation.affected(p))
            .collect::<BTreeSet<_>>();
        if keys.is_empty() {
            return Err("no incidence for intervention".into());
        }
        for &k in &keys {
            let state = self.states.get(k).ok_or("unindexed graph")?;
            for (name, role) in &state.basis.inputs {
                if *role == Input::UnitAmount {
                    let listing = view
                        .listing(&Agreement::of(Scoped::of(&k.0, &k.1)))
                        .ok_or("missing native listing")?;
                    let scale = settlement(view, &listing)?.unit;
                    if facts
                        .insert(name.clone(), scale.clone())
                        .is_some_and(|x| x != scale)
                    {
                        return Err("foreign payment scale".into());
                    }
                }
            }
            programs.push((&state.basis, state.graph.as_ref()));
        }
        let mut images = vec![];
        Basis::joint(&programs, &facts, learned, |region| {
            if region.variation.is_some() {
                return Err("conditional amounts vary inside an active region".into());
            }
            let row = keys
                .iter()
                .map(|k| (*k).clone())
                .zip(region.sample.awards)
                .collect::<Projection>();
            if !images.contains(&row) {
                images.push(row);
            }
            Ok(())
        })?;
        let input = self.compile(view)?;
        let after = self.robust(view, &input, &images)?;
        let before = economic::decide_input(&input);
        Ok(
            json!({"kind":"conditional_sensitivity","joint_images":images.len(),"baseline":report(&before),"world":world.iter().map(|(k,q)|(k,qs(q))).collect::<BTreeMap<_,_>>(),"after":after}),
        )
    }
    pub(crate) fn portfolio_record(&self, view: &View, input: &EconomicInput) -> Value {
        let pairs = self.compare(view, input);
        let decision = economic::decide_input(input);
        json!({"kind":"public_evidence_portfolios","cut":input.cut,"conditional_only":true,"challenged":self.challenged,"baseline":report(&decision),"comparisons":pairs})
    }
    pub(super) fn compare(&self, view: &View, input: &EconomicInput) -> Vec<Value> {
        let mut groups: BTreeMap<&Identity, BTreeMap<Key, _>> = BTreeMap::new();
        for f in &input.factors {
            for c in &f.claims {
                let key = scoped_key(c.id());
                let Some(state) = self.states.get(&key) else {
                    continue;
                };
                for change in &state.challenges {
                    for id in &change.basis.editions {
                        groups
                            .entry(id)
                            .or_default()
                            .entry(key.clone())
                            .or_insert_with(Vec::new)
                            .push(change);
                    }
                }
            }
        }
        groups.into_iter().map(|(id,rows)|{
            let pair=||->Result<_,String>{let mut prior=Projection::new();let mut revised=Projection::new();
                for (key,changes) in &rows {
                    let change=changes[0];
                    if changes.iter().any(|c|c.original!=change.original||c.revised!=change.revised){return Err("conflicting initial observations".into());}
                    let ([a],[b])=(change.original.as_slice(),change.revised.as_slice())else{return Err("disputed conditional award".into())};
                    prior.insert(key.clone(),a.clone());revised.insert(key.clone(),b.clone());
                }
                Ok(json!({"first":self.conditional(view,input,&prior)?,"replacement":self.conditional(view,input,&revised)?,"robust":self.robust(view,input,&[prior,revised])?}))
            };
            json!({"kind":"conditional_revision","cut":input.cut,"edition":id,"claims":rows.keys().collect::<Vec<_>>(),"original_revised":pair()})
        }).collect()
    }
}
