"""Counterfactual data construction shared by fitting and split integrity checks."""
from hashlib import sha256


def intervene(training, policies):
    # Explicitly supervised grammar interventions. This artifact is used ONLY at
    # fit time. The inference code never reads a substitution list. No modified
    # sentence is attributed to its parent issuer or used as historical evidence.
    examples = []
    seen = {item['text'] for item in training}
    for policy in policies:
        for site in policy['sites']:
            original, = [r for r in training if r['page']==site['page'] and r['packed_sha256']==site['sha256']]
            index = site['node']
            _,begin,end = original['nodes'][index]
            for kind,wording in policy['substitutions']:
                changed = original['text'][:begin] + wording + original['text'][end:]
                if changed == original['text']:
                    if original['nodes'][index][0] != kind:
                        raise ValueError('identity substitution changes the operator')
                    continue
                if changed in seen:
                    raise ValueError('repeated intervention')
                seen.add(changed)
                delta = len(wording)-(end-begin)
                nodes = []
                for i,(role,a,b) in enumerate(original['nodes']):
                    if i == index:
                        nodes.append([kind,begin,begin+len(wording)])
                    elif b <= begin:
                        nodes.append([role,a,b])
                    elif a >= end:
                        nodes.append([role,a+delta,b+delta])
                    else:
                        raise ValueError('intervention would alter another binding')
                examples.append(dict(text=changed, nodes=nodes, edges=original['edges'],
                                     page='intervention:'+sha256(changed.encode()).hexdigest(), parent=site))
    return examples
