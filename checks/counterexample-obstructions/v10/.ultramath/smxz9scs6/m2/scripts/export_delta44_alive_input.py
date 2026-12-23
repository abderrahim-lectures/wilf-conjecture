#!/usr/bin/env python3
"""Export the 223,530 Delta=44 residual calls (B/K/A survivors) to TSV for the
exact C++ primitive-pair capacity + reflection filter scanner."""
import os, sys, json

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
cert = [json.loads(l) for l in open(os.path.join(HERE, 'certs/delta44_presat.jsonl')) if l.strip()]
rows = []
for r in cert:
    idx = r['idx']; m = r['m']; aq = r['alpha_q']
    n = [0] * 10
    for d, mu in r['lam'].items():
        n[9 - int(d)] += mu
    n[9] = aq + 1
    assert sum(n[u] for u in range(1, 10)) == m - 1
    rem = r['n'] - n[1] - 1
    assert rem >= 0
    for j, ch in enumerate(r['status']):
        if ch == 'R':
            rho = r['rho_lo'] + j
            rows.append((idx, rho, m, *[n[u] for u in range(1, 10)], aq, rem))
rows.sort()
assert len(rows) == 223530
out = os.path.join(HERE, 'work/delta44_alive_input.tsv')
with open(out, 'w') as f:
    f.write('#idx\trho\tm\tn1\tn2\tn3\tn4\tn5\tn6\tn7\tn8\tn9\taq\trem\n')
    for row in rows:
        f.write('\t'.join(map(str, row)) + '\n')
print('wrote', len(rows), 'rows to', out)
