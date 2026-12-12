"""Published directed relation scorer on explicit candidates, without proposal filtering.
Usage: attachment.py CHECKPOINT OUTPUT_JSON
"""
import json
import sys
from pathlib import Path

import torch
from gliner2.auto import AutoExtractor
from gliner2.models.boundary.relations import RelationPairBatch

checkpoint, out = map(Path, sys.argv[1:])
fixture = Path(__file__).resolve().parent.parent / 'tests/fixtures/kalshi_settled_interval_tie.json'
text = json.loads(fixture.read_bytes())['markets'][0]['rules_primary']
relation = 'measured quantity has a stated comparison threshold'
schema = {'relations': [{relation: {'head': 'minimum temperature', 'tail': '42-43'}}]}
model = AutoExtractor.from_pretrained(str(checkpoint)).eval()
record = model.processor.transform_record(text, schema)
torch.set_num_threads(2)

def words(quoted):
    start = text.index(quoted)
    end = start + len(quoted)
    return record.start_token_idx.index(start), record.end_token_idx.index(end) + 1

pairs = [(words('minimum temperature'), words('42-43')), (words('42-43'), words('minimum temperature')),
         (words('minimum temperature'), words('2026')), (words('The Weather Company'), words('42-43'))]
hs, he, ts, te = zip(*(head + tail for head, tail in pairs), strict=True)
idx = lambda xs: torch.tensor(xs, dtype=torch.long)
zeros = torch.zeros(len(pairs), dtype=torch.long)
ones = torch.ones(len(pairs))
scored = RelationPairBatch(zeros, zeros, idx(hs), idx(he), idx(ts), idx(te), ones, ones)
with torch.no_grad():
    ids = idx([record.input_ids])
    hidden = model.encoder(input_ids=ids, attention_mask=torch.ones_like(ids)).last_hidden_state[0]
    roles = hidden[record.schema_special_positions[0][1:]].reshape(1, 1, -1)
    word_states = hidden[record.text_word_first_positions].unsqueeze(0)
    logits = model.relation_scorer(word_states, roles, None, scored).tolist()
out.write_text(json.dumps({'ids': record.input_ids, 'relation': relation, 'pairs': [
    {'head': head, 'tail': tail, 'logit': logit} for (head, tail), logit in zip(pairs, logits, strict=True)
]}, indent=2) + '\n')
