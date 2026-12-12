"""Published GLiNER2.5 classification scores on judgment_check's recorded boundary clause.

Usage: judgment.py CHECKPOINT OUT_JSON (offline, using the published gliner2 environment).
"""
import json
import sys
from pathlib import Path

import torch
from gliner2.auto import AutoExtractor

checkpoint, out = map(Path, sys.argv[1:])
fixture = Path(__file__).resolve().parent.parent / 'tests/fixtures/kalshi_settled_interval_tie.json'
text = json.loads(fixture.read_bytes())['markets'][0]['rules_primary']
question = 'Payout at the two exact endpoints of the interval in the contract'
options = sorted(f'lower endpoint pays {lo}; upper endpoint pays {hi}'
                 for lo in ('NO', 'YES') for hi in ('NO', 'YES'))
model = AutoExtractor.from_pretrained(str(checkpoint)).eval()
schema = {'classifications': [{'task': question, 'labels': options}]}
record = model.processor.transform_record(text, schema)
torch.set_num_threads(2)
with torch.no_grad():
    ids = torch.tensor([record.input_ids], dtype=torch.long)
    hidden = model.encoder(input_ids=ids, attention_mask=torch.ones_like(ids)).last_hidden_state[0]
    logits = model.classifier(hidden[record.schema_special_positions[0][1:]]).flatten().tolist()
assert len(logits) == len(options)
out.write_text(json.dumps({'ids': record.input_ids, 'scores': [
    {'option': option, 'logit': logit} for option, logit in zip(options, logits, strict=True)
]}, indent=2) + '\n')
