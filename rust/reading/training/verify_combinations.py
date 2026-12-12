"""Score a *closed* compiler run against issuer settlement receipts. No label
or receipt time from this program is available to combination_replay. The same
market can recur at two acquisition cuts. Report both cuts and the union.
"""
from collections import Counter
from combinations import utc_ns
from fractions import Fraction
from hashlib import sha256, file_digest
import json
from pathlib import Path
import sys


def records(path):
    with path.open() as stream:
        yield from map(json.loads, stream)


def number(q):
    def mag(xs):
        return sum(n << (64*i) for i, n in enumerate(xs))
    negative, top, bottom = q
    return Fraction(-mag(top) if negative else mag(top), mag(bottom))


def audit(panel, predictions, output):
    components = {(cohort, name): (event, yes, no, state, time, receipt)
                  for cohort, name, event, yes, no, state, time, receipt, *_
                  in records(panel/'components.jsonl')}
    # Stratify transfer by exact governing-layer identity, not by ticker.
    trained = {sha256(doc.encode()).hexdigest() for doc in records(panel/'training.jsonl')}
    layers = {url: key for url, key, _ in records(panel/'governing.jsonl')}
    date_sources = {row['url'] for row in records(Path(__file__).with_name('authority.jsonl'))}
    report = Counter()
    groups = Counter()
    receipts = {}
    discrepancies = []
    report['component bodies by parent time'] = 0
    failed = 0
    for rule, answer, observed in zip(records(panel/'declarations.jsonl'), records(predictions),
                                      records(panel/'labels.jsonl'), strict=True):
        cohort, venue, code, url, misses, legs, loc, link, collection = rule
        part, identity, source, actions, sufficient, error, first, immediate, received = answer
        group, market, amount, paid_at, provisional, volume, label_source, grades = observed
        if (sufficient is None) != (first is None) or (received is None) != (first is None):
            raise ValueError(('inconsistent clock evidence',code))
        if not (part == cohort == group and identity == code == market and source == loc == label_source):
            raise ValueError(('source alignment', code))
        if not legs or len({leg[0] for leg in legs}) != len(legs):
            raise ValueError('empty or repeated leg')
        facts = [components[cohort, name] for name, _, _ in legs]
        if any(event != fact[0] for (_, event, _), fact in zip(legs, facts, strict=True)):
            raise ValueError('wrong event identity')
        pending = sum(yes is None for _, yes, *_ in facts)
        scalar = sum(yes is not None and 0 < Fraction(yes) < 1 for _, yes, *_ in facts)
        if error or len(actions) != 1:
            verdict = 'unbound' if error else 'competing'
        elif amount is None:
            verdict = 'open' if actions[0][1] == 'open' else 'activation without parent final'
        elif actions[0][1] != 'pay':
            verdict = 'no activated award'
        else:
            _, _, yes, no = actions[0]
            correct = number(yes) == Fraction(amount)
            if no is not None and number(yes) + number(no) != 1:
                raise ValueError('inconsistent unit-complement control')
            verdict = 'agrees' if correct else 'contradiction'
        groups[cohort, verdict] += 1
        if provisional:
            groups[cohort, 'provisional flag'] += 1
        if volume and Fraction(volume) > 0:
            groups[cohort, 'traded', verdict] += 1
        if link[0] == 'dated filing':
            groups[cohort, 'indirect authority', verdict] += 1
        if amount and 0 < Fraction(amount) < 1:
            groups[cohort, 'graded', verdict] += 1
        key = (venue, code)
        # Repeats are retained individually in the underlying logs; no second
        # observation is counted as another independent contract.
        values = sha256(json.dumps([url,misses,legs,amount,verdict,paid_at],separators=(',',':')).encode()).digest()
        if key in receipts:
            if receipts[key] != values:
                raise ValueError(('cross-cut revision', code))
            report['repeat observations'] += 1
            continue
        receipts[key] = values
        report['declarations'] += 1
        report['legs'] += len(legs)
        report['max arity'] = max(report['max arity'], len(legs))
        report[verdict] += 1
        report['negative selections'] += sum(side == 'no' for _, _, side in legs)
        if scalar:
            report['graded component'] += 1
        if amount is None:
            if verdict != 'open':
                failed += 1
                discrepancies.append(dict(code=code, cohort=cohort, verdict=verdict,
                                          failure=error, prediction=actions, receipt=loc))
            continue
        report['settled'] += 1
        groups[venue,'distinct',verdict]+=1
        if provisional:
            report['settled provisional']+=1
        if volume and Fraction(volume)>0:
            report['settled positive volume']+=1
        if misses and not pending and not scalar:
            # Economic discriminator: a binary all-hit program fails whenever
            # an actual miss was forgiven. Do not extrapolate this probe to
            # nonbinary support, and never feed it back to the reader.
            contrary=any((Fraction(yes)==0)==(side=='yes') for (_,_,side),(_,yes,*_) in zip(legs,facts,strict=True))
            if Fraction(amount)==1 and contrary:
                report['paid full despite a losing selection']+=1
        if 0 < Fraction(amount) < 1:
            report['graded parent'] += 1
        if pending:
            report['final while legs still pending'] += 1
        if not paid_at:
            raise ValueError(('unbound parent timestamp',code))
        parent_time = utc_ns(paid_at)
        if any(x[4] and utc_ns(x[4]) > parent_time for x in facts):
            report['later component stamp'] += 1
        if received and received <= parent_time:
            report['component bodies by parent time'] += 1
        if first is not None and actions and first != actions[0][0]:
            report['first and terminal branches differ'] += 1
        if immediate:
            report['immediate clause'] += 1
        source_group = ('payout fit' if layers[url] in trained else
                        'date fit only' if url in date_sources else 'outside fit')
        if grades is not None:
            for (name,grade,stamp), leg, fact in zip(grades, legs, facts, strict=True):
                if name != leg[0] or grade not in (None,'Pass','Fail'):
                    raise ValueError(('foreign grade',code,name,grade))
                if stamp and utc_ns(stamp) > parent_time:
                    report['leg assessments stamped after parent'] += 1
                if grade and fact[1] is not None and 0 < Fraction(fact[1]) < 1:
                    groups[venue, 'graded leg with binary assessment',grade]+=1
        # A distinct audit of issuer clocks. Parent timestamps were withheld
        # at prediction time. These are not first-usable local receipt times.
        if not sufficient:
            timing = 'no sufficient prefix'
        elif utc_ns(sufficient) > parent_time:
            report['nominal evidence later than parent'] += 1
            timing = 'late evidence'
        else:
            timing = 'by parent time'
        groups[venue,timing,verdict] += 1
        groups[source_group,timing,verdict] += 1
        if timing == 'by parent time' and verdict == 'agrees':
            report['agrees by parent time'] += 1
            continue
        failed += 1
        if grades and any(k=='Fail' and t and utc_ns(t)<=parent_time for _,k,t in grades):
            groups[source_group,'fail assessment before parent',timing] += 1
        discrepancies.append(dict(code=code, cohort=cohort, rule=url, digest=layers[url],
                                  amount=amount, parent_time=paid_at, receipt=loc,
                                  legs=list(zip(legs,facts)), grades=grades,
                                  prediction=actions, failure=error, sufficient=sufficient,
                                  verdict=verdict, timing=timing, first_branch=first,
                                  immediate=immediate,component_bodies_ns=received))
    if not receipts:
        raise ValueError('empty run')
    with predictions.open('rb') as source:
        fingerprint=file_digest(source,'sha256').hexdigest()
    result = dict(counts=report, by_source={'/'.join(k): v for k,v in groups.items()},
                  discrepancies=discrepancies, predictions_sha256=fingerprint)
    with output.open('x') as stream:
        json.dump(result, stream, indent=1)
    print('unique', report, 'per cohort', groups, 'diagnostics', len(discrepancies))
    if failed:
        raise SystemExit(1)


if __name__ == '__main__':
    audit(*map(Path,sys.argv[1:]))
