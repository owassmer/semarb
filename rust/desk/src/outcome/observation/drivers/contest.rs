//! Predictive relations between sport settlement sentences. Different
//! abandonment, overtime, postponement and review rules leave a residual
//! disagreement mass. No contractual relation is added to the world domain.
use super::{BTreeMap, GuardSource, Key, Market, QuoteGuard};
use crate::outcome::observation::{down, q_f64, up};
use chrono::NaiveDateTime;
use exact::{
    name::{Agreement, Scoped},
    num::Q,
    schema::ParamValue,
};
use view::Listing;

#[derive(PartialEq, Eq, PartialOrd, Ord, Clone)]
struct Game<'a> {
    start: NaiveDateTime,
    zone: &'a str,
    sport: &'a str,
}

fn parse_game(s: &str) -> Option<Game<'_>> {
    let (prefix, rest) = s.split_once("scheduled for ")?;
    let (time, _) = rest.split_once(" (as of ")?;
    let (date, clock) = time.split_once(" at ")?;
    let (hm, zone) = clock.rsplit_once(' ')?;
    let date = match date.split_once(", ") {
        Some((weekday, rest)) if weekday.chars().all(char::is_alphabetic) => rest,
        Some(_) | None => date,
    };
    let stamp = format!("{date} {}", hm.split_whitespace().collect::<String>());
    let Ok(start) = NaiveDateTime::parse_from_str(&stamp, "%B %e, %Y %I:%M%p") else {
        return None;
    };
    let (sport, _) = prefix.split_once(" game ")?;
    Some(Game {
        start,
        zone,
        sport: sport.split_whitespace().next_back()?,
    })
}

fn text<'a>(l: &'a Listing, param: &[u8]) -> Option<&'a str> {
    let mut entries = l.params.iter().filter(|p| p.quantity.id().code() == param);
    let ParamValue::Inline { text, .. } = &entries.next()?.value else {
        return None;
    };
    if entries.next().is_some() {
        return None;
    }
    let Ok(s) = std::str::from_utf8(text.bytes()) else {
        return None;
    };
    Some(s)
}

struct Event<'a> {
    game: Game<'a>,
    a: &'a str,
    b: &'a str,
    over: Option<u64>,
    affirmative: &'a str,
    negative: &'a str,
    // A league in the source schedule and a sport in the target schedule
    // require an independent, shared fixture identifier.
    league_fixture: bool,
}

fn source(body: &str) -> Option<Event<'_>> {
    let game = parse_game(body)?;
    let (_, subjects) = body.split_once(" game between ")?;
    let (teams, terms) = subjects.split_once(", originally scheduled for ")?;
    let (a, b) = teams.split_once(" and ")?;
    if a == b || a.is_empty() || b.is_empty() {
        return None;
    }
    let (_, rules) = terms.split_once("):")?;
    let mut lines = rules.lines().filter(|line| !line.is_empty());
    let first_rule = lines.next()?;
    if first_rule == format!("If the {a} win, the market will resolve to \"{a}\".")
        && lines.next()? == format!("If the {b} win, the market will resolve to \"{b}\".")
    {
        return Some(Event {
            game,
            a,
            b,
            over: None,
            affirmative: a,
            negative: b,
            league_fixture: true,
        });
    }
    let ("This market", clause) = rules.trim_start().split_once(" will resolve to ")? else {
        return None;
    };
    let first = clause.lines().next()?;
    if first == format!("\"{a}\" if {a} win the game.") {
        if clause.lines().nth(1)?
            != format!("This market will resolve to \"{b}\" if {b} win the game.")
        {
            return None;
        }
        return Some(Event {
            game,
            a,
            b,
            over: None,
            affirmative: a,
            negative: b,
            league_fixture: false,
        });
    }
    let (predicate, comparison) = first.split_once(" combine to score ")?;
    if predicate != format!("\"Over\" if the {a} and {b}") {
        return None;
    }
    let (amount, unit) = comparison.split_once(" or more ")?;
    if unit != "points in this game." {
        return None;
    }
    let Ok(n) = amount.parse() else { return None };
    if clause
        .lines()
        .find(|line| !line.is_empty() && *line != first)?
        != format!("If the combined total is less than {n}, this market will resolve to \"Under\".")
    {
        return None;
    }
    Some(Event {
        game,
        a,
        b,
        over: Some(n),
        affirmative: "Over",
        negative: "Under",
        league_fixture: false,
    })
}

fn names_team(long: &str, short: &str) -> bool {
    let mut words = long.split_whitespace().rev();
    short
        .split_whitespace()
        .rev()
        .all(|word| words.next() == Some(word))
}

fn fixture_side(
    event: &Event<'_>,
    source: &str,
    target: &str,
    body: &str,
    long: &[u8],
    short: &[u8],
) -> Option<bool> {
    let game = parse_game(body)?;
    if event.game.start != game.start || event.game.zone != game.zone {
        return None;
    }
    if !event.league_fixture {
        return (event.game == game).then(|| compatible(event, body, long, short))?;
    }
    let ("aec", fixture) = target.split_once('-')? else {
        return None;
    };
    let mut identity = source.splitn(4, '-');
    let (league, away, home, date) = (
        identity.next()?,
        identity.next()?,
        identity.next()?,
        identity.next()?,
    );
    if fixture != source
        || !league.eq_ignore_ascii_case(event.game.sport)
        || away.is_empty()
        || home.is_empty()
        || away == home
        || date != game.start.date().to_string()
    {
        return None;
    }
    let ("This market will settle to the winner", rest) = body.split_once(" of the ")? else {
        return None;
    };
    let (title, _) = rest.split_once(" game scheduled for ")?;
    let competition = include_str!("competitions.tsv").lines().find_map(|row| {
        let (name, wording) = row.split_once('\t')?;
        (name == event.game.sport).then_some(wording)
    })?;
    let (matchup, "") = title.rsplit_once(&format!(" {competition}"))? else {
        return None;
    };
    let (first, second) = matchup.split_once(" vs ")?;
    let (Ok(long), Ok(short)) = (std::str::from_utf8(long), std::str::from_utf8(short)) else {
        return None;
    };
    if long.is_empty() || short.is_empty() || long == short {
        return None;
    }
    let identifies = |team: &str, side: &str, declared: &str| {
        (declared == side && names_team(team, declared)) || declared == format!("{team} {side}")
    };
    let aligns = |a: &str, b: &str| {
        (identifies(first, a, event.a) && identifies(second, b, event.b))
            || (identifies(second, a, event.a) && identifies(first, b, event.b))
    };
    match (aligns(long, short), aligns(short, long)) {
        (true, false) => Some(true),
        (false, true) => Some(false),
        _ => None,
    }
}

fn compatible(event: &Event<'_>, body: &str, long: &[u8], short: &[u8]) -> Option<bool> {
    let (before, _) = body.split_once(" professional ")?;
    let teams = if let Some(n) = event.over {
        let ("This market will settle to Yes", condition) = before.split_once(" if ")? else {
            return None;
        };
        let (pair, score) = condition.split_once(" combine for over ")?;
        let (line, matchup) = score.split_once(" points in the ")?;
        let (whole, "5") = line.split_once('.')? else {
            return None;
        };
        let Ok(points) = whole.parse::<u64>() else {
            return None;
        };
        if points.checked_add(1)? != n {
            return None;
        }
        let (first, second) = pair.split_once(" and ")?;
        if matchup != format!("{first} vs {second}") {
            return None;
        }
        matchup
    } else {
        let ("This market will settle to the winner", matchup) = before.split_once(" of the ")?
        else {
            return None;
        };
        matchup
    };
    let (first, second) = teams.split_once(" vs ")?;
    let same = names_team(first, event.a) && names_team(second, event.b);
    let reverse = names_team(first, event.b) && names_team(second, event.a);
    if same == reverse {
        return None;
    }
    let (yes, no) = (event.affirmative.as_bytes(), event.negative.as_bytes());
    if long == yes && short == no {
        Some(true)
    } else if long == no && short == yes {
        Some(false)
    } else {
        None
    }
}

pub(super) struct Price {
    pub target: (String, Key),
    pub full: Q,
    pub engine: String,
    pub guards: Vec<QuoteGuard>,
    pub bounds: (Q, Q),
}

struct Reading {
    party: Key,
    measure: Vec<u8>,
    subject: String,
    listing: Listing,
}

impl Market<'_> {
    pub(super) fn contests(&self, active: &BTreeMap<(String, Key), Q>) -> Vec<Price> {
        let ticks = self.view.market.stream_ticks();
        let mut books = Vec::new();
        for row in include_str!("quotes.tsv")
            .lines()
            .filter(|r| r.as_bytes().first() != Some(&b'#'))
        {
            let columns: Vec<_> = row.split('\t').collect();
            let [registry, issuer, origin, measure, bid, _] = columns.as_slice() else {
                panic!("invalid public quote declaration")
            };
            let party = (issuer.as_bytes().to_vec(), origin.as_bytes().to_vec());
            let measure = measure.as_bytes().to_vec();
            for (who, (unit, id), subject) in ticks.keys() {
                if *who != party || *unit != measure || *id != format!("{subject}:{bid}").as_bytes()
                {
                    continue;
                }
                let agreement = Agreement::of(Scoped::of(registry.as_bytes(), subject.as_bytes()));
                let Some(listing) = self.view.listing(&agreement) else {
                    continue;
                };
                books.push(Reading {
                    party: party.clone(),
                    measure: measure.clone(),
                    subject: subject.clone(),
                    listing,
                });
            }
        }
        let mut events = BTreeMap::new();
        for book in &books {
            let Some(body) = text(&book.listing, b"description") else {
                continue;
            };
            let Some(event) = source(body) else { continue };
            if text(&book.listing, b"resolution_source").is_none() {
                continue;
            }
            events
                .entry((event.game.start, event.game.zone))
                .or_insert_with(Vec::new)
                .push((event, book));
        }
        let mut prices = Vec::new();
        if events.is_empty() {
            return prices;
        }
        for (target, full) in active {
            let (_, key) = target;
            let id = Agreement::of(Scoped::of(&key.0, &key.1));
            let Some(listing) = self.view.listing(&id) else {
                continue;
            };
            let Some(body) = text(&listing, b"description") else {
                continue;
            };
            let Some(game) = parse_game(body) else {
                continue;
            };
            let Some(sources) = events.get(&(game.start, game.zone)) else {
                continue;
            };
            let Ok(code) = std::str::from_utf8(&key.1) else {
                continue;
            };
            let (Some(long), Some(short)) = (
                super::hypothesis::named(&listing, b"long_side_description"),
                super::hypothesis::named(&listing, b"short_side_description"),
            ) else {
                continue;
            };
            for (event, book) in sources {
                let Some(same) = fixture_side(event, &book.subject, code, body, long, short) else {
                    continue;
                };
                let quote = |label: &str| {
                    ticks.get(&(
                        book.party.clone(),
                        (
                            book.measure.clone(),
                            format!("{}:outcome:{label}", book.subject).into_bytes(),
                        ),
                        label.to_string(),
                    ))
                };
                let (Some(a), Some(b)) = (quote(event.affirmative), quote(event.negative)) else {
                    continue;
                };
                if a.cut != b.cut || a.unit != b.unit {
                    continue;
                }
                let yes = a.unit.quantity(&a.value);
                let no = b.unit.quantity(&b.value);
                if yes.add(&no) != Q::one() || !yes.is_positive() || !no.is_positive() {
                    continue;
                }
                let chance = if same { q_f64(&yes) } else { q_f64(&no) };
                // Both quotation and semantic link can fail. Each is an explicit
                // predictive risk, not a grant of collateral or a binary proof.
                let error = super::CONTAMINATION + super::measurement_error(0, 0);
                let guards = [a, b]
                    .iter()
                    .map(|t| QuoteGuard {
                        source: GuardSource::Stream {
                            party: t.party.clone(),
                            quantity: t.quantity.clone(),
                        },
                        low: Some(t.value.clone()),
                        high: Some(t.value.clone()),
                    })
                    .collect();
                let Ok(engine) = String::from_utf8(book.party.1.clone()) else {
                    continue;
                };
                prices.push(Price {
                    engine,
                    guards,
                    full: full.clone(),
                    target: target.clone(),
                    bounds: (
                        down((chance - error).max(0.0)),
                        up((chance + error).min(1.0)),
                    ),
                });
            }
        }
        prices
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recorded_public_game_prices_the_funded_side_with_both_quote_guards() {
        // 0043Z receipt 61656, rest/events_open, and the corresponding Gamma page.
        let domestic: serde_json::Value =
            serde_json::from_str(include_str!("../tests/fixture_winner.json")).unwrap();
        let public: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../../../rows/evidence/fixtures/polymarket-intl/rest_markets_keyset.json"
        ))
        .unwrap();
        let codecs = intake::declared_codecs().unwrap();
        let mut folded = view::Folded::default();
        let mut active = BTreeMap::new();
        for (venue, channel, data) in [
            (
                "polymarket-intl",
                "rest/markets_active",
                public["payload"].clone(),
            ),
            (
                "polymarket-us",
                "rest/events",
                serde_json::json!({"events":[{"markets":[domestic]}]}),
            ),
        ] {
            let events = codecs
                .decode(venue, channel, "", 1, &serde_json::to_vec(&data).unwrap())
                .unwrap();
            for event in events {
                if let view::Event::ListingDeclared { listing, .. } = &event {
                    if listing.id().code() == b"aec-nba-bkn-det-2026-12-14" {
                        active.insert((venue.to_owned(), view::scoped_key(listing.id())), Q::one());
                    }
                }
                folded.apply(
                    1,
                    view::Stamp {
                        wall_ns: 1,
                        monotonic_ns: 1,
                    },
                    &event,
                );
            }
        }
        assert_eq!(active.len(), 1);
        let drivers = super::super::Public::default();
        let prices = drivers.at(&folded).contests(&active);
        assert_eq!(prices.len(), 1);
        let price = &prices[0];
        assert_eq!(price.guards.len(), 2);
        assert_eq!(price.engine, "polymarket-intl");
        let (lo, hi) = (q_f64(&price.bounds.0), q_f64(&price.bounds.1));
        assert!(lo < 0.195 && hi > 0.195 && hi < 0.5);
    }

    #[test]
    fn league_fixture_joins_named_outcomes_only_for_the_declared_full_game() {
        let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../../../rows/evidence/fixtures/polymarket-intl/rest_markets_keyset.json"
        ))
        .unwrap();
        let market = &fixture["payload"]["markets"][1];
        let id = market["slug"].as_str().unwrap();
        let event = source(market["description"].as_str().unwrap()).unwrap();
        let target = "aec-nba-bkn-det-2026-12-14";
        let body = "This market will settle to the winner of the BKN Nets vs DET Pistons professional basketball game scheduled for December 14, 2026 at 7:00PM ET (as of the listing of the event's first instrument). Overtime is included if played.";
        let side = |key, text, long: &str, short: &str| {
            fixture_side(&event, id, key, text, long.as_bytes(), short.as_bytes())
        };
        assert_eq!(side(target, body, "Nets", "Pistons"), Some(true));
        assert_eq!(side(target, body, "Pistons", "Nets"), Some(false));
        assert_eq!(side(target, body, "Nets", "Yes"), None);
        assert_eq!(
            side("aec-nba-bkn-det-2026-12-15", body, "Nets", "Pistons"),
            None
        );
        for (before, after) in [
            ("7:00PM", "7:30PM"),
            ("Pistons", "Pacers"),
            ("professional", "first half of professional"),
            ("basketball", "football"),
        ] {
            assert_eq!(
                fixture_side(
                    &event,
                    id,
                    target,
                    &body.replace(before, after),
                    b"Nets",
                    b"Pistons"
                ),
                None
            );
        }
    }

    #[test]
    fn quoted_contest_requires_the_same_sides_period_threshold_and_time() {
        let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../../../rows/evidence/fixtures/polymarket-intl/rest_markets_keyset.json"
        ))
        .unwrap();
        let recorded = fixture["payload"]["markets"][0]["description"]
            .as_str()
            .unwrap();
        let event = source(recorded).expect("the point where the total resolves");
        // First sentence, 0043Z rest/events_totals, including the stated ET schedule.
        let other="This market will settle to Yes if Pittsburgh Steelers and Jacksonville Jaguars combine for over 40.5 points in the Pittsburgh Steelers vs Jacksonville Jaguars professional football game scheduled for December 14, 2026 at 8:15PM ET (as of the listing of the event's first instrument).";
        assert!(parse_game(other).unwrap() == event.game);
        assert_eq!(compatible(&event, other, b"Over", b"Under"), Some(true));
        assert_eq!(compatible(&event, other, b"Under", b"Over"), Some(false));
        assert_eq!(compatible(&event, other, b"Yes", b"No"), None);
        for (original, new) in [
            ("40.5", "41.5"),
            ("Steelers", "Panthers"),
            ("points in", "points in the first half of"),
        ] {
            assert!(compatible(&event, &other.replace(original, new), b"Over", b"Under").is_none());
        }
        assert!(parse_game(&other.replace("8:15PM", "7:15PM")).unwrap() != event.game);
    }
}
