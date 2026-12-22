#!/usr/bin/env python3
"""Exact KDC + Svoray filter on a residual-pair jsonl (from scan_only.py).

All arithmetic is exact Python integer arithmetic.  KDC = two-level Kneser
divisor criterion (results/realisability-additive.md Thm 2.1, restated in
results/completion-pq-gapj-5.md eq. (3.1)); Svoray = Svoray 2026 Thm A(3),
counterexample has n>=5, so T>m-5 is impossible.
"""
import json, sys
from collections import Counter
import sumset_lib as S

def main():
    inp = sys.argv[1] if len(sys.argv)>1 else 'next_residuals.jsonl'
    outp = sys.argv[2] if len(sys.argv)>2 else 'next_filtered.jsonl'
    pairs=[json.loads(l) for l in open(inp) if l.strip()]
    stats=Counter(); per_layer=Counter(); records=[]; tasks=[]
    for it in pairs:
        q,L,lam,m,T = it['q'],it['L'],tuple(it['lam']),it['m'],it['T']
        C=L-2*q
        assert L==q+sum(lam) and T==(m*sum(lam))//L+1
        Slev=S.level_sizes(lam,q)
        alive=[rho for rho in range(m-1) if S.kdc_violation(Slev,q,m,rho) is None]
        rec=dict(it); rec['alive_rhos_after_kdc']=alive
        if not alive:
            rec['verdict']='KDC'; stats['KDC']+=1; per_layer[(q,L,'KDC')]+=1; records.append(rec); continue
        if S.svoray_kill(m,T):
            rec['verdict']='SVORAY'; stats['SVORAY']+=1; per_layer[(q,L,'SVORAY')]+=1; records.append(rec); continue
        rec['verdict']='CNF'; stats['CNF_pairs']+=1; stats['CNF_tasks']+=len(alive)
        per_layer[(q,L,'CNF_pairs')]+=1; per_layer[(q,L,'CNF_tasks')]+=len(alive)
        records.append(rec)
        for rho in alive:
            tasks.append({'q':q,'L':L,'lam':list(lam),'m':m,'T':T,'rho':rho})
    with open(outp,'w') as fh:
        for r in records: fh.write(json.dumps(r)+'\n')
    with open(outp+'.tasks.jsonl','w') as fh:
        for t in tasks: fh.write(json.dumps(t)+'\n')
    print('pairs',len(pairs),'stats',dict(stats))
    for q,L in sorted(set((r['q'],r['L']) for r in records)):
        print(f"q={q} L={L} C={L-2*q} KDC={per_layer[(q,L,'KDC')]} SVORAY={per_layer[(q,L,'SVORAY')]} CNF_pairs={per_layer[(q,L,'CNF_pairs')]} CNF_tasks={per_layer[(q,L,'CNF_tasks')]}")
if __name__=='__main__': main()
