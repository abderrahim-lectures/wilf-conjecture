#!/usr/bin/env python3
from itertools import product
from math import comb
from semigroup_exact import Semigroup, Bfun, Phifun, mu_extremal, sumset_size

def enum_kunz(m, Q):
    """Enumerate all valid Kunz vectors length m with k_i in 1..Q."""
    out=[]
    rng=range(1,Q+1)
    # recursive assign k[1..m-1] with partial Kunz pruning
    k=[0]*m
    def valid_partial(idx):
        # check inequalities among assigned entries <= idx
        for a in range(1,idx+1):
            ka=k[a]
            for b in range(a,idx+1):
                s=a+b
                if s>=m: r=s-m; extra=1
                else: r=s; extra=0
                if r==0: continue
                if r<=idx and k[r] > ka + k[b] + extra:
                    return False
        return True
    def rec(idx):
        if idx==m:
            out.append(tuple(k)); return
        for v in rng:
            k[idx]=v
            if valid_partial(idx):
                rec(idx+1)
    rec(1)
    return out

if __name__=='__main__':
    import sys
    m=int(sys.argv[1]); Q=int(sys.argv[2])
    ks=enum_kunz(m,Q)
    print('m',m,'Q',Q,'valid',len(ks))
