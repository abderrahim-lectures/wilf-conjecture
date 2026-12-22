#!/usr/bin/env python3
"""Check that split q=10 certificate files partition all non-concentrated
p_9=0 profiles for n=9 and n=10, with all 56 cells each."""
import gzip,json,sys,os
sys.path.insert(0,'scripts')
from check_q10_base import all_profiles, cell_list
Q=10
def load(fn):
    keys=set(); profs=set()
    with gzip.open(fn,'rt') as f:
        for line in f:
            r=json.loads(line); p=tuple(r['p']); profs.add(p)
            keys.add((p,r['lam'],r['mu'],bool(r['op'])))
    return profs,keys
cells=cell_list(Q)
expected_cells=set((str(l),str(m),o) for l,m,o in cells)
for n,files in [(9,['../m1/certs/base_n9_p0.jsonl.gz','../m1/certs/base_n9_p1.jsonl.gz']),
                (10,['../m1/certs/base_n10_p0.jsonl.gz','../m1/certs/base_n10_p1.jsonl.gz','../m1/certs/base_n10_p2.jsonl.gz','../m1/certs/base_n10_p3.jsonl.gz'])]:
    allp=set(p for p in all_profiles(n,Q) if any(x!=0 for x in p[1:]))
    union=set(); keys=set(); disjoint=True
    for fn in files:
        pset,kset=load(fn)
        if union & pset: disjoint=False
        union |= pset; keys |= kset
    expected={ (p,)+c for p in allp for c in expected_cells}
    print(f'n={n}: files={len(files)} profiles_union={len(union)} expected={len(allp)} disjoint={disjoint} union_ok={union==allp} cells={len(keys)} expected_cells={len(expected)} cells_ok={keys==expected}')
    assert disjoint and union==allp and keys==expected
print('PARTITION COVERAGE PASSED')
