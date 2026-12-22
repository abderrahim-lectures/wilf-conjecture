"""Exact search over the generic two-cluster family: fractions with denominators
<= 10, 0<=a<=10, 1<=b<=10, for q=4..8.  Records the smallest a+b giving
W0<0 and the minimum W0.  Pure integer arithmetic.
"""
from fractions import Fraction
from math import gcd
from genericmodel import generic_invariants

def fracs(dm):
    out=set()
    for d in range(1,dm+1):
        for p in range(0,d):
            out.add(Fraction(p,d))
    return sorted(out)

def main():
    G=fracs(10)
    cands=[]
    for al in G:
        for be in G:
            if be==0: continue
            den=al.denominator*be.denominator//gcd(al.denominator,be.denominator)
            l1=den+int(al*den); l2=2*den+int(be*den)
            cands.append((al,be,den,l1,l2))
    print("fraction pairs (beta>0, denominators<=10):",len(cands))
    for q in range(4,9):
        best_small=None
        best_w=None
        for (al,be,den,l1,l2) in cands:
            for a in range(0,11):
                for b in range(1,11):
                    r=generic_invariants(q,den,l1,l2,a,b)
                    if r['W0']<0:
                        row=(a+b,r['W0'],str(al),str(be),a,b,r['ell'],r['dq'],r['n'])
                        if best_small is None or row<best_small:
                            best_small=row
                        if best_w is None or r['W0']<best_w[0]:
                            best_w=(r['W0'],row)
        print(f"q={q}: smallest a+b negative: a+b={best_small[0]} W0={best_small[1]} "
              f"alpha={best_small[2]} beta={best_small[3]} a={best_small[4]} b={best_small[5]} "
              f"ell={best_small[6]} d_q={best_small[7]} n={best_small[8]}")
        print(f"       min W0: {best_w[0]} (a+b={best_w[1][0]}, alpha={best_w[1][2]}, beta={best_w[1][3]}, "
              f"a={best_w[1][4]}, b={best_w[1][5]})")

if __name__=="__main__":
    main()
