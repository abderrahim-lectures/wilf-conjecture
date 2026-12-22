#!/usr/bin/env python3
"""Exact cumulative-sumset (Kneser) arithmetic filter for global level closure.

Lemma: if l: {1..m-1}->{1..q} has level counts n_u and satisfies the global Kunz
relaxation l_t <= l_r+l_s+1 for all nonzero t=(r+s) mod m, then with
T_k={r:l_r<=k}, N_k=sum_{u<=k} n_u, for all a,b with a+b+1<=q:
   T_a + T_b subset {0} union T_{a+b+1},
hence for every divisor d of m (subgroup of order d; Kneser):
   d*(ceil(N_a/d)+ceil(N_b/d)-1) <= N_{a+b+1}+1.
Any formal hit violating one of these inequalities cannot be realised.
"""
import sys, os
HERE=os.path.dirname(os.path.abspath(__file__))
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, HERE)
sys.path.insert(0, REPO+'/.ultramath/smxy17dm3/m2')
import scan_pq1_hits as sph

def divisors(n): return [d for d in range(1,n+1) if n%d==0]

def kneser_witness(m,n_by_level):
    """Return first violated (a,b,lb,N) or None. n_by_level[u]=count level u."""
    N=[0]*10
    for k in range(1,10): N[k]=N[k-1]+n_by_level[k]
    for a in range(1,10):
        if N[a]==0: continue
        for b in range(a,10):
            if N[b]==0: continue
            if a+b+1>9: break
            lb=min([m]+[d*(((N[a]+d-1)//d)+((N[b]+d-1)//d)-1) for d in divisors(m)])
            if lb>N[a+b+1]+1:
                return (a,b,lb,N[a+b+1])
    return None

def hit_levels(h):
    lm=[0]*10
    for d,mu in h['lam'].items(): lm[9-d]=mu
    lm[9]=h['alpha_q']+1
    return lm

if __name__=='__main__':
    D=int(sys.argv[1]) if len(sys.argv)>1 else 41
    cnt,hits=sph.partition_hits(9,D)
    bad=[]
    for i,h in enumerate(hits):
        w=kneser_witness(h['m'],hit_levels(h))
        if w: bad.append((i,h['m'],h['h'],h['alpha_q'],h['n'],dict(h['lam']),w))
    calls=sum(hits[i]['rho'][1]-hits[i]['rho'][0]+1 for i,*_ in bad)
    print(f"Delta={D} partitions={cnt} hits={len(hits)} kneser_refuted_hits={len(bad)} calls={calls}")
    for x in bad[:5]: print(x)
