#!/usr/bin/env python3
"""Run the exhaustive Delta-subset non-realisability checks for the A=4
members of the Proposition 6.2 family and save exact outputs."""
import os, sys, subprocess, hashlib, json
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
binp = os.path.join(here, 'bin', 'prop62_exhaust')
work = os.path.join(here, 'work')
os.makedirs(work, exist_ok=True)
runs = [('q4_A4_all', 4, 4, 0), ('q5_A4_all', 5, 4, 0), ('q6_A4_all', 6, 4, 0), ('q6_A4_restricted', 6, 4, 1)]
summary = {'runs': {}}
for name, q, A, mode in runs:
    p = subprocess.run([binp, str(q), str(A), str(mode)], capture_output=True, text=True, check=True)
    line = p.stdout.strip()
    with open(os.path.join(work, 'prop62_%s.out' % name), 'w') as f:
        f.write(line + '\n')
    sha = hashlib.sha256((line + '\n').encode()).hexdigest()
    summary['runs'][name] = {'cmd': [q, A, mode], 'line': line, 'sha256': sha}
    print(line)
with open(os.path.join(work, 'prop62_summary.json'), 'w') as f:
    json.dump(summary, f, indent=1, sort_keys=True)
print('PROP62 RUNS SAVED')
