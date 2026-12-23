#!/usr/bin/env python3
"""Export Delta=43 residual calls to TSV for exact C++ pre-SAT filter scanner."""
import sys, os, json
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
import load_residual as lr, pairbound as pb

def main(outpath):
    cnt,hits,alive=lr.load_all()
    rows=[]
    for idx,rho in alive:
        h=hits[idx]; n=pb.level_counts(h['lam'],h['alpha_q'])
        aq=h['alpha_q']; rem=h['n']-n[1]-1
        # sanity: sum n= m-1, rem>=0
        assert sum(n[u] for u in range(1,10))==h['m']-1
        rows.append((idx,rho,h['m'],*[n[u] for u in range(1,10)],aq,rem))
    rows.sort()
    with open(outpath,'w') as f:
        f.write('#idx\trho\tm\tn1\tn2\tn3\tn4\tn5\tn6\tn7\tn8\tn9\taq\trem\n')
        for r in rows:
            f.write('\t'.join(map(str,r))+'\n')
    print('wrote',len(rows),'rows to',outpath)
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else 'work/alive_input.tsv')
