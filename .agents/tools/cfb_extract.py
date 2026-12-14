#!/usr/bin/env python3
"""Every Kalshi CF Benchmarks frame on a tape's ledgers, verbatim, as JSON lines.

SBE kalshi.predictions v1: template 32 (cfbenchmarks_value, blockLength 78) and 33
(cfbenchmarks_value_5hz, blockLength 57). Each frame ends with the index id and Kalshi's raw
JSON ({"type":"value","time":ms,"id":...,"value":"decimal"}); the values are taken from that
JSON as the decimal strings Kalshi sent. Template 32 also carries Kalshi's trailing average over
[avg_win_start, avg_win_end) and, in the minute before a quarter-hour close, the quarter-hour
average: both are read from the block with their windows.
usage: extract.py TAPE_DIR OUT.jsonl
"""
import json
import os
import struct
import subprocess
import sys

H32 = bytes.fromhex('4e00200001000100')
H33 = bytes.fromhex('3900210001000100')

def index_number8(b, o):
    kind = b[o]
    raw = struct.unpack_from('<q', b, o + 1)[0]
    if kind == 0:
        return ('scaled_1e8', raw)
    return ('kind%d' % kind, raw)

def utf8(b, o):
    n = struct.unpack_from('<I', b, o)[0]
    return b[o + 4:o + 4 + n].decode('utf-8'), o + 4 + n

def frames(blob, out, ledger):
    for header, template in ((H32, 32), (H33, 33)):
        start = 0
        while True:
            i = blob.find(header, start)
            if i < 0:
                break
            start = i + 1
            try:
                if template == 32:
                    received = struct.unpack_from('<q', blob, i + 0x28)[0]
                    value = index_number8(blob, i + 0x30)
                    avg = index_number8(blob, i + 0x39)
                    size, = struct.unpack_from('<I', blob, i + 0x42)
                    w0, w1 = struct.unpack_from('<qq', blob, i + 0x46)
                    o = i + 8 + 78
                    gbl, gn = struct.unpack_from('<HI', blob, o)
                    o += 6
                    quarter = []
                    for _ in range(gn):
                        qa = index_number8(blob, o)
                        qs, = struct.unpack_from('<I', blob, o + 9)
                        q0, q1 = struct.unpack_from('<qq', blob, o + 13)
                        quarter.append({'avg': qa[1], 'size': qs, 'start': q0, 'end': q1})
                        o += gbl
                    index, o = utf8(blob, o)
                    raw, o = utf8(blob, o)
                    rec = {'t': 32, 'ledger': ledger, 'index': index, 'raw': json.loads(raw),
                           'received': received, 'avg': avg[1], 'avg_kind': avg[0], 'size': size,
                           'w0': w0, 'w1': w1, 'quarter': quarter}
                else:
                    source, received = struct.unpack_from('<qq', blob, i + 0x28)
                    o = i + 8 + 57
                    index, o = utf8(blob, o)
                    raw, o = utf8(blob, o)
                    rec = {'t': 33, 'ledger': ledger, 'index': index, 'raw': json.loads(raw),
                           'source': source, 'received': received}
                if not (2 <= len(index) <= 40 and all(c.isupper() or c.isdigit() or c == '_' for c in index)):
                    continue
                out.write(json.dumps(rec) + '\n')
            except Exception:
                continue

def main():
    tape, dest = sys.argv[1], sys.argv[2]
    names = sorted(n for n in os.listdir(tape) if n.startswith('ledger_') and n.endswith('.zst'))
    with open(dest, 'w') as out:
        for n in names:
            blob = subprocess.run(['zstdcat', os.path.join(tape, n)], capture_output=True).stdout
            frames(blob, out, n)
    print('done', len(names))

main()
