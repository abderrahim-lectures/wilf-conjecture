#!/usr/bin/env python3
"""MaxSAT minimization of the number of primitive nonzero Apery residues n
(so e=n+1) for fixed (m,rho,q=9,Delta=41,p_q=1), using RC2 on the global
Kunz CNF.  If maxsat reports optimum n <= (9m-rho-1)//50 - 1, an explicit
Wilf counterexample exists and is verified."""
import sys, time, json
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import global_sat as G
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF

m=int(sys.argv[1]); rho=int(sys.argv[2])
tlim=float(sys.argv[3]) if len(sys.argv)>3 else 60.0
t0=time.time()
built=G.build_global_cnf(m,rho,Delta=41,pq=1,max_e=None)
cnf,X,dom,rstar,eps,Z=built
print(f"m={m} rho={rho} vars={cnf.nv} clauses={len(cnf.clauses)} build={time.time()-t0:.2f}s",flush=True)
emax=(9*m-rho-1)//50
nmax=emax-1
print(f"counterexample requires n<= {nmax} (e<={(9*m-rho-1)//50})",flush=True)
wcnf=WCNF()
for cl in cnf.clauses: wcnf.append(cl)
# soft: encourage each Z[r] to be false (non-primitive)
for r in range(1,m):
    wcnf.append([-Z[r]], weight=1)
os_=__import__('os')
t1=time.time()
with RC2(wcnf, solver='cadical195', verbose=0, adapt=True) as rc2:
    # use a timer to stop? RC2 has no easy limit; rely on shell timeout externally
    model, cost = rc2.compute()
dt=time.time()-t1
print(f"maxsat done {dt:.1f}s cost(nprim)={cost}",flush=True)
if model:
    lev=G.decode_levels(model,X,dom,m)
    res=G.raw_verify(m,rho,lev)
    print("RESULT", {k:res[k] for k in ('m','rho','e','D','pq','W','c','ell')},flush=True)
    print("lev", [lev[r] for r in range(m)],flush=True)
    if res['W']<0:
        print("COUNTEREXAMPLE FOUND", json.dumps({k:v for k,v in res.items()}))
    else:
        print("W>=0 (n =",res['e']-1," > nmax =",nmax,")")
