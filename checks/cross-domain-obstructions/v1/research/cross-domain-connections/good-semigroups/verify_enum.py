"""Exact SAT enumeration of local good semigroups with c1+c2 <= 12.
Validates the encoding against brute force for c1+c2 <= 7, then verifies
  symmetry (Delgado: alpha in S iff Delta^S(gamma-alpha)=empty)  <=>  c_S = 2 g(S),
and the inequality l(S) <= c_S/2.
Run: python3 verify_enum.py
"""
import sys, time
sys.path.insert(0,'.')
from enum_good import enumerate_conductor
from gs import GoodSemigroup
from symm import is_symmetric_full

def brute_count(c):
    c1,c2=c
    pts=[(a,b) for a in range(c1+1) for b in range(c2+1)]
    allowed=[p for p in pts if not ((p[0]==0)!=(p[1]==0))]
    free=[p for p in allowed if p not in {(0,0),c}]
    cnt=0
    for mask in range(1<<len(free)):
        sm={(0,0),c}
        for i,p in enumerate(free):
            if mask>>i & 1: sm.add(p)
        S=GoodSemigroup(sm,c)
        if S.check_good() and S.conductor_is_minimal()[0]:
            cnt+=1
    return cnt

print("Brute-force vs SAT validation for c1+c2 <= 7:")
for C in range(2,8):
    for c1 in range(1,C//2+1):
        c2=C-c1
        bc=brute_count((c1,c2))
        sc=sum(1 for _ in enumerate_conductor((c1,c2),solver_name='cadical153'))
        assert bc==sc,(c1,c2,bc,sc)
        print("  c=(%d,%d): %d = %d OK"%(c1,c2,bc,sc),flush=True)

t0=time.time()
tot=0; symcount=0
bad_sym=[]; bad_ineq=[]
maxratio=None
for C in range(2,13):
    for c1 in range(1,C):
        c2=C-c1
        for S in enumerate_conductor((c1,c2),solver_name='cadical153'):
            tot+=1
            assert S.check_good() and S.conductor_is_minimal()[0]
            l,_=S.length(); g=S.genus(); cS=S.csum()
            sym,_=is_symmetric_full(S)
            if sym: symcount+=1
            if sym != (cS==2*g): bad_sym.append((c1,c2,S.members_small(),sym,cS,g))
            if 2*l>cS: bad_ineq.append((c1,c2,S.members_small(),l,cS))
            r=(2*l,cS)
            if maxratio is None or r[0]*maxratio[1] > maxratio[0]*r[1]: maxratio=r
print("Enumerated all local good semigroups with c1+c2 <= 12:")
print("  total (ordered conductors) =",tot,", symmetric =",symcount)
print("  symmetry <=> c_S=2g mismatches =",len(bad_sym))
print("  l <= c_S/2 violations =",len(bad_ineq),"; max 2l/c_S =", maxratio[0],"/",maxratio[1])
assert not bad_sym and not bad_ineq
print("  time = %.2fs"%(time.time()-t0))
