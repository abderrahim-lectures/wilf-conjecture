import sys, time
sys.path.insert(0,'scripts')
import global_sat as G
from pysat.solvers import Solver
m=int(sys.argv[1]); rho=int(sys.argv[2]); emax=int(sys.argv[3])
t0=time.time()
built=G.build_global_cnf(m,rho,Delta=41,pq=1,max_e=emax)
if built is None:
    print("pre-SAT none"); sys.exit(0)
cnf,X,dom,rstar,eps=built
tb=time.time(); print(f"m={m} rho={rho} e<={emax} vars={cnf.nv} clauses={len(cnf.clauses)} build={tb-t0:.2f}s",flush=True)
with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
    sat=s.solve(); model=s.get_model() if sat else None
ts=time.time(); print(f"solve={ts-tb:.2f}s sat={sat}",flush=True)
if sat:
    lev=G.decode_levels(model,X,dom,m)
    res=G.raw_verify(m,rho,lev)
    print("FOUND", {k:res[k] for k in ('m','rho','e','D','pq','W','c','ell')},flush=True)
    print("lev",lev,flush=True)
