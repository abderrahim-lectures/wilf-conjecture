#!/usr/bin/env python3
import hashlib, os
files = [
    'lib_audit.py', 'verify_small.py', 'verify_d4.py',
    'small_summary.json', 'd4_summary.json', 'd4_wild_canon.txt',
    'lean/RIT3.lean', 'run_all.sh', 'REPORT.md'
]
lines=[]
for f in files:
    if os.path.exists(f):
        h=hashlib.sha256(open(f,'rb').read()).hexdigest()
        lines.append(f'{h}  {f}')
    else:
        lines.append(f'MISSING  {f}')
open('MANIFEST.sha256','w').write('\n'.join(lines)+'\n')
print('\n'.join(lines))
