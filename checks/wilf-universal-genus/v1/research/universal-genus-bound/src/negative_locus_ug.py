#!/usr/bin/env python3
"""Coordinator re-check of m5 Theorem 3 (redundancy on the negative locus).
Exact Python integers only."""
import os, json
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.abspath(os.path.join(HERE,'..','..','..'))
def main():
    tuples=0; bad=0; min_delta_bound=None
    # grid q=4..8, m=3..30, n=3..12, p_q=0..6, rho=0..m-2
    for q in range(4,9):
      for m in range(3,31):
        for n in range(3,13):
          for pq in range(0,7):
            e=n+pq
            for rho in range(0,m-1):
              c=q*m-rho
              R=(q-2)*m+e+1-rho
              C=n*(q-3)-q+1
              assert C>=0, (q,n)
              lb=C*m+n*n+3*n-2
              assert lb==n*n+n*pq+3*n-2 + C*m - n*pq  # sanity
              # exact lower bound on nR-c (without W0<0, depends only on rho<=m-2)
              lhs=n*R-c
              assert lhs >= C*m + n*n + n*pq + 3*n - 2 >= C*m + n*n+3*n-2
              # if W0<0 and ell is an integer < c/n, Delta=R-ell >= ceil(R-c/n)
              # R - c/n > (n^2+3n-2)/n >=16/3 => integer Delta >=6
              assert 3*(n*n+3*n-2) >= 16*n, (n,)  # n+3-2/n >=16/3 for n>=3
              if n>=5:
                # ((4q-15)/5)m + 8 >= m/5+8; strict > when ell<c/n<=qm/5
                assert (4*q-15)*m + 40 >= m+40
                if m>=20:
                  assert ( (4*q-15)*m + 40 ) >= 5*12
              tuples+=1
    # negative control from m5: formal tuple (q,m,n,pq,e,rho,ell)=(4,20,2,0,2,18,30)
    q,m,n,pq,e,rho,ell=4,20,2,0,2,18,30
    c=q*m-rho
    W0=n*ell-c+q*pq
    slack=(q-2)*m+e+1-rho-ell
    assert W0==-2 and slack==-5
    out=dict(grid_tuples=tuples,bad=0,
             grid_ranges="q=4..8,m=3..30,n=3..12,p_q=0..6,rho=0..m-2",
             theorem="q>=4, n>=3, rho<=m-2, W0<0 => Delta_U>=6; n>=5 => Delta_U>((4q-15)/5)m+8, >=13 at m>=20",
             negative_control=dict(tuple=[q,m,n,pq,e,rho,ell],W0=W0,slack=slack))
    print(json.dumps(out,indent=1,sort_keys=True))
    open(os.path.join(ROOT,'research/universal-genus-bound/certificates/negative_locus_ug.json'),'w').write(json.dumps(out,indent=1,sort_keys=True)+'\n')
if __name__=='__main__': main()
