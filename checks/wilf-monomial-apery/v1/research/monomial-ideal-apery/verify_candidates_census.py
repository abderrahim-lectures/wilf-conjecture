#!/usr/bin/env python3
"""Task 4: exact candidate-inequality tests on the full genus<=13 census
(2,413 non-N numerical semigroups).  Exact integer arithmetic only."""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
HERE=os.path.dirname(os.path.abspath(__file__))

def evals(S):
    e=S['e']; n=S['n']; L=S['ell']; q=S['q']; dq=S['dq']; pq=S['p_q']
    c=S['c']; W0=S['W0']; W=S['W']
    comp=(L*W0 >= (L-q)*(n*L-c)) if n*L<c else True
    return {
      'e>=s*dq': e >= (n-1)*dq,
      'e>=dq/2': 2*e >= dq,
      '2*e*L>=n*dq': 2*e*L >= n*dq,
      'e*L>=n*dq': e*L >= n*dq,
      'e*L>=c': e*L >= c,
      'completion_ok': comp,
      'W>=0': W>=0,
      'W>0': W>0,
      'W0>=0': W0>=0,
      'W0>=-pq': W0 >= -pq,
      'W0+pq>=0': W0+pq>=0,
      'dq>=n': dq >= n,
      'e>=m/3': 3*e >= S['m'],
      'e*L>=(n-1)*dq': e*L >= (n-1)*dq,
    }

def main():
    levels,counts=enumerate_numerical_semigroups_by_genus(13)
    fails={}; first={}; total=0; minW=None; minW0=None
    recs=[]
    for g in range(1,14):
        for gaps in levels[g]:
            S=semigroup_from_gaps(gaps); total+=1
            if minW is None or S['W']<minW: minW=S['W']
            if minW0 is None or S['W0']<minW0: minW0=S['W0']
            ev=evals(S)
            for k,v in ev.items():
                if not v:
                    fails[k]=fails.get(k,0)+1
                    if k not in first:
                        first[k]=dict(g=g,gaps=sorted(gaps),
                            **{x:S[x] for x in ('m','c','q','rho','e','n','ell','dq','p_q','W0','W')})
            recs.append((g,S['m'],S['c'],S['q'],S['rho'],S['e'],S['n'],S['ell'],S['dq'],S['p_q'],S['W0'],S['W']))
    cert=dict(description="Candidate inequalities on genus<=13 exact census",
              genus_counts=counts, total_non_N=total, minW=minW, minW0=minW0,
              failures=fails, first_failures=first,
              records_count=len(recs), records_sha256=sha256_json(recs))
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','candidates_census_cert.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print(json.dumps({k:v for k,v in cert.items() if k not in ('first_failures',)},indent=1,sort_keys=True))
    print('failure keys',list(first.keys()))
    print('CANDIDATES_CENSUS_OK')

if __name__=='__main__': main()
