#!/usr/bin/env python3
"""Exact universal-inequality check on completion-inequality residual logs
(C=44..60, q=26..40) and the q=26 p_q=1 frontier signature. Python ints only."""
import re, glob, hashlib, json, os
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
FILES = [os.path.join(ROOT,'research/completion-pq-gapj-4/m6/completion2_44_50.out')]
FILES += sorted(glob.glob(os.path.join(ROOT,'research/completion-pq-gapj-4/m6/ext_C51_60/completion_pref_C*_q26_40.out')))
PATTERNS = [
    re.compile(r'^OPEN_NONTORSION C=(\d+) q=(\d+) m=(\d+) '),
    re.compile(r'^OPEN_SMALLSMALL C=(\d+) q=(\d+) m=(\d+) '),
    re.compile(r'^OPEN_BOUND C=(\d+) q=(\d+) m=(\d+) '),
]
rows=0; byC={}; min_worst=10**9; argmin=None; files_info=[]
for path in FILES:
    if not os.path.exists(path):
        files_info.append((os.path.basename(path), None, 0, None)); continue
    h=hashlib.sha256(open(path,'rb').read()).hexdigest()
    cnt=0
    for ln in open(path):
        for pat in PATTERNS:
            mm=pat.match(ln)
            if mm:
                C,q,m=map(int,mm.groups())
                L=2*q+C
                # worst case over all allowed rho in [0,m-2] and profiled e>=5
                # (p_q=1 branch: e=n+1>=6 actually, n>=5; use e>=6 gives even larger;
                #  use conservative e>=5 to be safe across all heights).
                wc=(q-2)*m + 5 + 1 - (m-2) - L
                if wc<min_worst:
                    min_worst=wc; argmin=(C,q,m,L)
                rows+=1; cnt+=1; byC[C]=byC.get(C,0)+1
                break
    files_info.append((os.path.basename(path), h, cnt, None))
frontier=dict(q=26,n=5,alpha_q=2,H=18,delta=45,m=21,L=88,e=6,D=15)
q=frontier['q']; m=frontier['m']; L=frontier['L']; e=frontier['e']
# rho range for a semigroup with conductor qm-rho: 0<=rho<=m-2
worst_frontier_slack = q*m - (m-2) - L - (2*m - e - 1)
assert min_worst>0, (min_worst,argmin)
assert worst_frontier_slack>0
out=dict(files=[(n,h,c) for n,h,c,_ in files_info], open_lines=rows,
         by_C={str(k):byC[k] for k in sorted(byC)},
         min_worst_slack=min_worst, argmin=argmin,
         frontier=frontier, frontier_worst_slack=worst_frontier_slack,
         pruned_rows=0, pruned_keys=0)
print(json.dumps(out,indent=1,sort_keys=True))
open(os.path.join(ROOT,'research/universal-genus-bound/certificates/completion_ug.json'),'w').write(json.dumps(out,indent=1,sort_keys=True)+'\n')
