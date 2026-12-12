"""Train a biaffine typed dependency parser on verbatim, source-addressed clause graphs.

Offline only: fit.py CHECKPOINT OUT_DIR. The encoder is the published GLiNER2.5
encoder. Only the two training partitions supply supervision. Each node is [type, start, end)
(Unicode character offsets into the quoted source); each arc is [parent index,
role, dependent index]. Export includes the training data and encoder digests.
The separate test set is scored after the fixed training run, never for early stopping.
"""
from __future__ import annotations

from hashlib import file_digest, sha256
import json
from pathlib import Path
from runpy import run_path
import sys

import torch
from torch import nn
from torch.nn import functional as F
from safetensors.torch import save_file
from gliner2.auto import AutoExtractor

HERE = Path(__file__).resolve().parent
# drive.py launches Python in isolated mode. Do not extend the import path.
intervene = run_path(str(HERE/'intervene.py'))['intervene']


def digest(path):
    with path.open('rb') as f:
        return file_digest(f, 'sha256').hexdigest()


def partition(split):
    parts = [HERE / f'{split}.jsonl']
    if split != 'development':
        parts.append(HERE / f'multi-{split}.jsonl')
    data = b''.join(path.read_bytes() for path in parts)
    examples = [json.loads(row) for row in data.splitlines()]
    if not examples or len({x['text'] for x in examples}) != len(examples):
        raise ValueError(f'{split}: empty or repeated text')
    return examples, sha256(data).hexdigest()


def group(row):
    # Nested source collections may publish many independent events on a page.
    locator = row.get('locator')
    if locator and locator['format'] == 'json':
        return (row['page'], tuple(locator['pointer'][:2]))
    if locator and locator['format'] == 'text':
        return (row['page'], row['identity'])
    return (row['page'], ())


class Biaffine(nn.Module):
    def __init__(self, width, roles, rank):
        super().__init__()
        self.left = nn.Linear(width, roles * rank)
        self.right = nn.Linear(width, roles * rank)
        self.roles = roles
        self.rank = rank

    def forward(self, x):
        def project(layer):
            return layer(x).unflatten(-1, (self.roles, self.rank)).transpose(-3, -2)
        x = F.layer_norm(x, (x.shape[-1],), eps=1e-5)
        return (project(self.left) @ project(self.right).transpose(-1, -2)) / self.rank**0.5


def encode(model, schema, item, labels):
    sequence = model.processor.transform_record(item['text'], schema)
    ids = torch.tensor([sequence.input_ids], dtype=torch.long)
    with torch.no_grad():
        hidden = model.encoder(input_ids=ids, attention_mask=torch.ones_like(ids)).last_hidden_state[0]
        x = hidden[sequence.text_word_first_positions].contiguous()
    starts, ends = sequence.start_token_idx, sequence.end_token_idx
    n = len(starts)
    assert n == x.shape[0]
    truth = torch.zeros(len(labels), n, n)
    valid = torch.ones_like(truth, dtype=torch.bool)
    for k, name in enumerate(labels):
        if name.startswith('span:'):
            valid[k].triu_()
    for i, (s, e) in enumerate(zip(starts, ends, strict=True)):
        if s == e:
            valid[:, i, :] = False
            valid[:, :, i] = False
    anchors, terminals = [], []
    for kind, start, end in item['nodes']:
        i, j = starts.index(start), ends.index(end)
        assert i <= j and valid[labels.index('span:'+kind), i, j], (start, end, item)
        truth[labels.index('span:'+kind), i, j] = 1
        anchors.append(i)
        terminals.append(j)
    if len(set(anchors)) != len(anchors):
        raise ValueError('ambiguous graph anchor in annotation')
    for head, role, tail in item['edges']:
        truth[labels.index('arc:'+role), anchors[head], anchors[tail]] = 1
        # A directed end attachment provides a second view of the dependent mention.
        # It is an edge, not a marginal probability to multiply by the span score.
        truth[labels.index('end:'+role), anchors[head], terminals[tail]] = 1
    return x, truth, valid, sequence.input_ids


def adjacencies(training):
    # Learn the boundary between adjacent roles from disjoint annotated spans.
    # There is no issuer identifier, literal value, outcome or hand-built lexicon.
    rules = set()
    for item in training:
        nodes = item['nodes']
        for head, role, tail in item['edges']:
            kind, start, stop = nodes[tail]
            following = [node for node in nodes if node[1] > start]
            if not following:
                continue
            next_kind, at, _ = min(following, key=lambda node: node[1])
            if at < stop:
                continue
            gap = ' '.join(item['text'][stop:at].split())
            rules.add((nodes[head][0],role,kind,next_kind,gap))
    return sorted(rules)


def measure(model, examples):
    correct = missing = extra = graphs = 0
    with torch.no_grad():
        for x, target, valid, _ in examples:
            predicted = (model(x) > 0) & valid
            actual = target.bool()
            correct += int((predicted & actual).sum())
            missing += int((actual & ~predicted).sum())
            extra += int((predicted & ~actual).sum())
            graphs += int(torch.equal(predicted, actual))
    return dict(examples=len(examples), exact_graphs=graphs, correct=correct, missing=missing, extra=extra)


def operator_examples(training, batches, labels):
    # Infer interchangeable head channels from the argument signature. A shared
    # (left,right) operator competes with all observed alternatives for those
    # ports, regardless of document, syntax or number of words in its spelling.
    signatures = {}
    for record in training:
        for at,(kind,_,_) in enumerate(record['nodes']):
            ports = tuple(sorted(role for parent,role,_ in record['edges'] if parent == at))
            if signatures.setdefault(kind, ports) != ports:
                raise ValueError(f'inconsistent signature {kind}')
    groups = {}
    for kind, ports in signatures.items():
        if ports:
            groups.setdefault(ports, []).append(labels.index('span:'+kind))
    domains = [sorted(g) for g in groups.values() if len(g)>1]
    examples = []
    for _,truth,_ in batches:
        items=[]
        for group in domains:
            row,category,start,end = truth[:,group].nonzero(as_tuple=True)
            if len(row):
                items.append((torch.tensor(group),row,category,start,end))
        examples.append(items)
    return examples


def main(checkpoint, out):
    torch.set_num_threads(1)
    torch.manual_seed(20261211)
    torch.use_deterministic_algorithms(True)
    out.mkdir(parents=True, exist_ok=True)
    training, train_digest = partition('train')
    policy = (HERE/'interventions.json').read_bytes()
    interventions = intervene(training,json.loads(policy))
    print(len(training),'published,',len(interventions),'counterfactual',flush=True)
    training += interventions
    labels = sorted({'span:'+kind for record in training for kind, _, _ in record['nodes']} |
                    {kind+role for record in training for _, role, _ in record['edges']
                     for kind in ('arc:', 'end:')})
    spans = HERE.parent / 'spans.json'
    schema = {'entities': {label: [] for label in json.loads(spans.read_text())}}
    encoder = AutoExtractor.from_pretrained(str(checkpoint)).eval()
    train = [encode(encoder, schema, row, labels) for row in training]
    development, _ = partition('development')
    test, test_digest = partition('test')
    if ({x['text'] for x in training + development} & {x['text'] for x in test}
            or {group(x) for x in training + development} & {group(x) for x in test}):
        raise ValueError('test evidence overlaps prior evidence')
    # Cache only the frozen representations, then release the foundation weights before
    # fitting. Neither holdout influences the labels, gradients or number of steps.
    dev_vectors = [encode(encoder, schema, row, labels) for row in development]
    test_vectors = [encode(encoder, schema, row, labels) for row in test]
    del encoder
    rank = 16
    head = Biaffine(train[0][0].shape[-1], len(labels), rank)
    optimizer = torch.optim.AdamW(head.parameters(), lr=0.003)
    # Multilabel categorical cross entropy per channel. Contrast the absent and present
    # edges against a zero-logit null. This exposes hard negatives without sampling,
    # thresholds, or a proposal budget.
    # Pack examples of identical length, then accumulate the exact full-batch objective.
    # A long provision must not allocate its squared attention area for every short clause.
    groups = {}
    for example in train:
        groups.setdefault(len(example[0]), []).append(example)
    batches = [tuple(torch.stack([row[i] for row in group]) for i in range(3))
               for _, group in sorted(groups.items())]

    def compete(scores, mask):
        rivals = scores.masked_fill(~mask, -torch.inf).flatten(2)
        zeros = rivals.new_zeros(len(scores), len(labels), 1)
        return torch.logsumexp(torch.cat((rivals, zeros), dim=2), dim=2).sum()

    # Supervise operator identity conditional on the correct endpoints as a
    # distinct task, not as another class of negative span proposals.
    operators = operator_examples(training,batches,labels)
    # One term per operator decision, on the same scale as one span/edge channel.
    # Independently averaging the two losses gave each operator ~30 times the
    # weight of a structural channel and degraded even training fit.
    decisions = sum(len(row) for group in operators for _,row,_,_,_ in group)
    terms = len(train)*len(labels) + decisions
    epochs = 480
    for epoch in range(epochs):
        optimizer.zero_grad()
        for (words, truth, valid),sites in zip(batches,operators,strict=True):
            logits = head(words)
            loss = compete(logits, valid & ~truth.bool()) + compete(-logits, valid & truth.bool())
            for channels,row,category,start,end in sites:
                scores = logits[row[:,None],channels[None,:],start[:,None],end[:,None]]
                loss = loss + F.cross_entropy(scores,category,reduction='sum')
            (loss/terms).backward()
        optimizer.step()
        if epoch % 30 == 29:
            print(epoch + 1, measure(head, train), flush=True)
    head.eval()
    meta = {'rank': str(rank), 'roles': json.dumps(labels), 'train': train_digest,
            'interventions':sha256(policy).hexdigest(), 'epochs':str(epochs),
            'trainer':digest(Path(__file__)), 'transform':digest(HERE/'intervene.py'),
            'adjacencies': json.dumps(adjacencies(training), ensure_ascii=False),
            'encoder': digest(checkpoint / 'model.safetensors'), 'tokenizer': digest(checkpoint / 'tokenizer.json'),
            'schema': digest(spans), 'torch': str(torch.__version__), 'seed': '20261211'}
    save_file(head.state_dict(), out / 'clause.safetensors', metadata=meta)
    stats = {'train': measure(head, train), 'test': measure(head, test_vectors),
             'development': measure(head, dev_vectors)}
    print(json.dumps(stats), flush=True)
    tensors = {}
    with torch.no_grad():
        for i, (x, target, _, ids) in enumerate(test_vectors):
            tensors[f'ids.{i}'] = torch.tensor(ids, dtype=torch.int64)
            tensors[f'logits.{i}'] = head(x).contiguous()
            tensors[f'truth.{i}'] = target.contiguous()
    save_file(tensors, out / 'clause-check.safetensors', metadata={
        **meta, 'test': test_digest, 'head': digest(out / 'clause.safetensors')})


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
