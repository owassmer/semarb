//! The most favorable admissible limit on each verified side bounds
//! the rate at every deeper limit on that side. The bound is for a fill
//! at its limit. A fill inside the limit has its own cash transition.
//! Never pool two venues or two private accounts by currency symbol.
use super::super::{interval, spendable, ChargeScenario};
use super::Limit;
use crate::economic::opt;
use exact::funding::{spot_exchange, transfer::Conversion};
use exact::name::Asset;
use exact::num::Q;
use exact::schema::Side;
use intake::admission::funding_basis;
use intake::forecast::{Delivery, PublicMenu, PublicOrder};
use proposer::growth::conversion::{
    separate_conversions, Barrier, Ladder, Market, Offer, OrderChain, Return, Sizing,
};
use proposer::growth::surface::Surface;
use proposer::q_to_ratio_string as ratio;
use proposer::qmath::q_pos_from_q;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Key, View};

struct Vertex {
    origin: String,
    asset: Asset,
}

struct TicketRef {
    ordinal: usize,
    lot: Q,
}

#[derive(Default)]
pub(super) struct Network {
    ids: BTreeMap<(String, Key), usize>,
    units: Vec<Vertex>,
    books: Vec<Ladder>,
    tickets: Vec<TicketRef>,
}

impl Network {
    fn unit(&mut self, origin: &str, asset: &Asset) -> usize {
        let key = (origin.to_owned(), scoped_key(asset.id()));
        *self.ids.entry(key).or_insert_with(|| {
            let id = self.units.len();
            self.units.push(Vertex {
                origin: origin.to_owned(),
                asset: asset.clone(),
            });
            id
        })
    }

    pub(super) fn add(
        &mut self,
        resource: usize,
        order: &PublicOrder,
        delivery: &Delivery,
        levels: Vec<Limit>,
    ) -> Result<(), String> {
        let first = levels.first().ok_or("empty verified ladder")?.index;
        let x = &delivery.exchange;
        let side = if order.buy { Side::Buy } else { Side::Sell };
        let lot = delivery.lot.to_q();
        let base = self.unit(&order.origin, &x.base);
        let quote = self.unit(&order.origin, &x.quote);
        let (from, to) = match side {
            Side::Buy => (quote, base),
            Side::Sell => (base, quote),
        };
        let levels = levels
            .into_iter()
            .map(|level| {
                let movement = opt(
                    spot_exchange(side, &lot, &x.units, &level.price),
                    "invalid conversion lot",
                )?;
                let (paid, received) = match side {
                    Side::Buy => (movement.quote.neg(), movement.base),
                    Side::Sell => (movement.base.neg(), movement.quote),
                };
                Ok(Offer {
                    id: level.index,
                    exchange: Conversion {
                        spend: q_pos_from_q(&paid).map_err(|e| e.to_string())?,
                        receive: q_pos_from_q(&received).map_err(|e| e.to_string())?,
                        lots: level.lots,
                    },
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        self.books.push(Ladder {
            from,
            to,
            resource,
            side,
            levels,
        });
        self.tickets.push(TicketRef {
            ordinal: first,
            lot,
        });
        Ok(())
    }

    pub(super) fn surface(
        self,
        view: &View,
        menu: &PublicMenu,
        opportunity: &Q,
        scenario: Option<&ChargeScenario>,
    ) -> Result<Value, String> {
        let market = Market::new(self.units.len(), self.books).map_err(|e| e.to_string())?;
        let network = Indexed {
            market,
            units: self.units,
            tickets: self.tickets,
        };
        network.surface(view, menu, opportunity, scenario)
    }
}

struct Indexed {
    market: Market,
    units: Vec<Vertex>,
    tickets: Vec<TicketRef>,
}

impl Indexed {
    fn frontier(
        &self,
        menu: &PublicMenu,
        request: &Return,
        stress: Option<&Q>,
    ) -> Result<Value, String> {
        let certificate = self.market.threshold(request).map_err(|e| e.to_string())?;
        certificate
            .verify(&self.market, request)
            .map_err(|e| e.to_string())?;
        let vertex = &self.units[request.source];
        let mut row = json!({"origin":vertex.origin, "unit":scoped_key(vertex.asset.id()),
            "opening":request.available.as_ref().map(ratio),"displaced":ratio(&request.displacement),
            "common_quote_charge_limit":ratio(&certificate.rate),
            "endpoint_profitable":certificate.attained,
            "at_limit":certificate.witness.as_ref().map(|w|self.illustrate(menu,w)),
            "bound":barrier(&certificate.upper)});
        if let Some(rate) = stress {
            let (best, upper) = self.market.best(request, rate).map_err(|e| e.to_string())?;
            let mut result = json!({"rate":ratio(rate),"bound":barrier(&upper)});
            if let Some(chain) = best {
                result["optimal"] = self.illustrate(menu, &chain);
                if let Some(opening) = &request.available {
                    result["recovery"] = completion(&chain.sizing, opening, &request.displacement)?;
                }
            } else {
                result["strict_improvement"] = json!(false);
            }
            row["stress"] = result;
        }
        Ok(row)
    }

    fn returns(
        &self,
        view: &View,
        menu: &PublicMenu,
        opportunity: &Q,
        scenario: Option<&ChargeScenario>,
    ) -> Result<Value, String> {
        let mut results = Vec::new();
        for (source, vertex) in self.units.iter().enumerate() {
            let cost = |opening: &Q, rate: Option<&Q>| {
                let request = Return {
                    source,
                    available: Some(opening.clone()),
                    displacement: opportunity.clone(),
                };
                self.frontier(menu, &request, rate)
            };
            if let Some(case) = scenario.filter(|q| q.unit == vertex.asset) {
                results.push(json!({"counterfactual":cost(&case.opening,Some(&case.rate))?}));
            }
            let Some(word) = view.word().filter(|w| w.bound_asset == vertex.asset) else {
                continue;
            };
            let mut row =
                json!({"word_bound_as_hypothetical_opening":cost(&word.bound_loss,None)?});
            match funding_basis(view, &vertex.asset) {
                Err(why) => row["funding_requirement"] = json!(why),
                Ok(accounts) => {
                    let mut covered = Vec::new();
                    for ledger in accounts.into_iter().filter(|a| a.origin == vertex.origin) {
                        let mut basis = json!({"attested_cut":ledger.attested_cut});
                        match spendable(view, ledger) {
                            Err(why) => basis["requires"] = json!(why),
                            Ok(cash) => basis["covered_opening"] = cost(&cash, None)?,
                        }
                        covered.push(basis);
                    }
                    if covered.is_empty() {
                        row["funding_requirement"] = json!("independent pool at originating venue");
                    }
                    row["accounts"] = json!(covered);
                }
            }
            results.push(row);
        }
        Ok(
            json!({"prices":results,"scope":"All registered limits and whole lots on chains returning to the opening asset, one order per physical book. Each leg spends only the preceding confirmed delivery. Unused intermediate assets get zero credit. The charge is a common fraction of gross quote, including fees, rounding and impact. Activation requires the actual charges, coverage and keeper releases."}),
        )
    }

    fn illustrate(&self, menu: &PublicMenu, chain: &OrderChain) -> Value {
        let route = &chain.path;
        let sizing = &chain.sizing;
        let mut legs = Vec::new();
        for (i, (&id, step)) in route.iter().zip(&sizing.steps).enumerate() {
            let ticket = &self.tickets[id];
            let id_on_menu = chain.orders[i];
            let order = &menu.orders[id_on_menu];
            let residual = sizing
                .steps
                .get(i + 1)
                .map(|s| ratio(&step.delivered.sub(&s.paid)));
            legs.push(
                json!({"at":id_on_menu,"book":order.book_seq,"buy":order.buy,
                "group":self.market.heads()[id].resource, "limit":order.limit,
                "lots":ratio(&step.lots),"quantity":ratio(&step.lots.mul(&ticket.lot)),
                "paid":ratio(&step.paid),"delivered":ratio(&step.delivered),
                "unused_before_next":residual}),
            );
        }
        json!({"legs":legs,"gain":ratio(&sizing.gain)})
    }

    fn rotation(
        &self,
        view: &View,
        menu: &PublicMenu,
        route: &[usize],
        opportunity: &Q,
    ) -> Result<Value, String> {
        let source = self.market.heads()[route[0]].from;
        let vertex = &self.units[source];
        let mut row = json!({"origin":vertex.origin,"unit":scoped_key(vertex.asset.id())});
        let solve = |budget: Option<&Q>| {
            self.market
                .size(
                    &Return {
                        source,
                        available: budget.cloned(),
                        displacement: Q::zero(),
                    },
                    route,
                    &Q::zero(),
                )
                .map_err(|e| e.to_string())
        };
        let Some(best) = solve(None)? else {
            row["requires"] = json!("compatible lot, minimum and depth on each consecutive book");
            return Ok(row);
        };
        row["gross"] = self.illustrate(menu, &best);
        let unit_bound =
            opportunity.is_zero() || view.word().is_some_and(|w| w.bound_asset == vertex.asset);
        if unit_bound {
            row["all_costs_in_opening_units_strictly_below"] =
                json!(ratio(&best.sizing.gain.sub(opportunity)));
        } else {
            row["displacement_requirement"] = json!("price displacement in the opening unit");
        }
        let mut prices = Vec::new();
        match funding_basis(view, &vertex.asset) {
            Err(reason) => row["funding_requirement"] = json!(reason),
            Ok(accounts) => {
                for ledger in accounts.into_iter().filter(|a| a.origin == vertex.origin) {
                    let mut result = json!({"attested_cut":ledger.attested_cut});
                    match spendable(view, ledger) {
                        Err(e) => result["requires"] = json!(e),
                        Ok(cash) => {
                            result["available"] = json!(ratio(&cash));
                            if let Some(size) = solve(Some(&cash))? {
                                result["at_limit"] = self.illustrate(menu, &size);
                                if unit_bound {
                                    result["completion"] =
                                        completion(&size.sizing, &cash, opportunity)?;
                                }
                            } else {
                                result["requires"] =
                                    json!("profitable compatible lots within available principal");
                            }
                        }
                    }
                    prices.push(result);
                }
                if prices.is_empty() {
                    row["funding_requirement"] = json!("independent pool at originating venue");
                }
            }
        }
        row["accounts"] = json!(prices);
        Ok(row)
    }

    fn surface(
        &self,
        view: &View,
        menu: &PublicMenu,
        opportunity: &Q,
        scenario: Option<&ChargeScenario>,
    ) -> Result<Value, String> {
        let envelope = separate_conversions(self.units.len(), self.market.heads())
            .map_err(|e| e.to_string())?;
        let prices = self.units.iter().zip(&envelope.potentials).map(|(u, p)| {
            json!({"origin":u.origin,"unit":scoped_key(u.asset.id()),"potential":ratio(p)})
        }).collect::<Vec<_>>();
        let mut route = envelope.circuit;
        let ordinals = route
            .iter()
            .map(|&i| self.tickets[i].ordinal)
            .collect::<Vec<_>>();
        let mut result = json!({"sides":self.market.heads().len(),"potentials":prices,
            "product":ratio(&envelope.product),"power":route.len().max(1),"at":ordinals,
            "bound":"Gross at-limit product to this power is at most product raised to the leg count on every closed walk. Each rotation sizes that circuit with prior delivery usable before the next spend."});
        result["return_to_funding_unit"] = self.returns(view, menu, opportunity, scenario)?;
        let mut resources = BTreeSet::new();
        if route
            .iter()
            .any(|&i| !resources.insert(self.market.heads()[i].resource))
        {
            result["requires"] = json!("shared depth clearing before sizing this circuit");
            return Ok(result);
        }
        let mut rotations = Vec::new();
        for _ in 0..route.len() {
            rotations.push(self.rotation(view, menu, &route, opportunity)?);
            route.rotate_left(1);
        }
        result["rotations"] = json!(rotations);
        Ok(result)
    }
}

fn barrier(upper: &Barrier) -> Value {
    json!({"discounts":upper.discounts.iter().map(|(id,d)|json!([id,ratio(d)])).collect::<Vec<_>>(),
        "return_prices":upper.prices.iter().map(ratio).collect::<Vec<_>>()})
}

fn completion(size: &Sizing, opening: &Q, displacement: &Q) -> Result<Value, String> {
    let first = &size.steps.first().ok_or("missing conversion source")?.paid;
    let last = &size
        .steps
        .last()
        .ok_or("missing conversion target")?
        .delivered;
    if !opening.sub(first).is_positive() {
        return Ok(json!({"requires_opening_strictly_above":ratio(first)}));
    }
    let surface = Surface::price(opening, first, displacement, std::slice::from_ref(last))
        .map_err(|e| e.to_string())?;
    let step = surface.steps.first().ok_or("absent conversion credit")?;
    Ok(json!({"unresolved_cash":ratio(&opening.sub(first)),
        "deficit_nats":interval(&surface.deficit),
        "log_increment":interval(&step.increment),
        "joint_recovery_mass_strictly_above":step.boundary.as_ref().map(|(lo,hi)| [ratio(lo),ratio(hi)])}))
}
