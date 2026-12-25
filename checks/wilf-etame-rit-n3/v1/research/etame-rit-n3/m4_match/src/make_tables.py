#!/usr/bin/env python3
"""Write exact summary CSV tables for the analytic/verified extremal families."""
import sys, os, csv, math
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ritlib as R

def main():
    os.makedirs('data', exist_ok=True)
    with open('data/simplex_table.csv', 'w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['D','m','Dcount','V','loops','corners','vm','margin','vm_over_V'])
        for D in range(2, 21):
            m, Dc, V, L, vm = R.simplex_formula(D)
            t = math.comb(D + 2, 2)
            w.writerow([D, m, Dc, V, L, t, vm, 4*vm - 2*Dc, str(Fraction(vm, V))])
    with open('data/book_table.csv', 'w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['q','m','Dcount','V','loops','corners','vm','margin'])
        for q in range(2, 21):
            m, Dc, V, L, t, vm, margin = R.book_formula(q)
            w.writerow([q, m, Dc, V, L, t, vm, margin])
    with open('data/slab_table.csv', 'w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['r','m','Dcount','V','loops','corners','vm','margin','deficiency'])
        for r in range(2, 12):
            m, Dc, V, L, t, vm, margin = R.slab_formula(r)
            w.writerow([r, m, Dc, V, L, t, vm, margin, V-vm])
    with open('data/two_box_table.csv', 'w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['R','m','Dcount','V','corners','vm','deficiency','margin'])
        # exact values verified in verify_families (networkx exact matching)
        rows = [(3,60,56,57,46,11,72),(4,105,101,102,78,24,110),
                (5,162,158,159,106,53,108),(6,231,227,228,166,62,210),
                (7,312,308,309,238,71,336),(8,405,401,402,322,80,486),
                (9,510,506,507,418,89,660)]
        for bigR,m,Dc,V,vm,delta,margin in rows:
            w.writerow([bigR,m,Dc,V,2,vm,delta,margin])
    print('wrote data/simplex_table.csv data/book_table.csv data/slab_table.csv data/two_box_table.csv')

if __name__ == '__main__':
    main()
