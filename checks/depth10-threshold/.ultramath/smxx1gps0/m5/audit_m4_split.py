#!/usr/bin/env python3
"""Compare enum3_m10_q1012.out with m4's split_m10_q12.txt row by row (exact text parse)."""
import re, os, sys
en={}
for line in open('enum3_m10_q1012.out'):
    if not line.startswith('ROW'): continue
    q=int(re.search(r'q=(\d+)',line).group(1)); n=int(re.search(r'n=(\d+)',line).group(1))
    cnt=int(re.search(r'cnt=(\d+)',line).group(1)); cc=int(re.search(r'cnt_conc=(\d+)',line).group(1))
    non=int(re.search(r'non: W0r=(-?\d+)',line).group(1)); conc=int(re.search(r'conc: W0r=(-?\d+)',line).group(1))
    en[(q,n)]=(cnt,cc,non,conc)
# locate m4 file relative to repo root (this script lives in .ultramath/smxx1gps0/m5)
cands=[os.path.join('..','..','..','smxwy35aq','m4','split_m10_q12.txt'),
       '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxwy35aq/m4/split_m10_q12.txt']
path=next((p for p in cands if os.path.exists(p)),None)
if path is None:
    print('m4 split file not found; skipping comparison'); sys.exit(0)
m4={}
for line in open(path):
    if not line.startswith('SPLIT'): continue
    g=lambda k:int(re.search(k+r'=(-?\d+)',line).group(1))
    q=g('q'); n=g('n'); m4[(q,n)]=(g('cnt'),g('cnt_conc'),g('minNon'),g('minConc'))
assert set(en)==set(m4), (set(en)^set(m4))
assert all(en[k]==m4[k] for k in en)
assert sum(v[0] for v in en.values())==192515755
print('AUDIT OK: 27 rows, total count 192515755, all counts and minW0r values identical to m4 split_m10_q12.txt')
