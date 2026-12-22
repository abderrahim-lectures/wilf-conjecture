import sys, time
sys.path.insert(0,'scripts')
import global_sat as G
from pysat.solvers import Solver
m=int(sys.argv[1]); rho=int(sys.argv[2])
for emax in map(int, sys.argv[3:]):
    t0=time.time()
    built=G.build_global_cnf(m,rho,Delta=41,pq=1,max_e=emax)
    if built is None:
        print(f"e<={emax}: pre-SAT none",flush=True); continue
    cnf,X,dom,rstar,eps,Z=built
    tb=time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        # manual time budget via solve_limited? Use interrupt timer thread
        import threading
        timer=threading.Timer(30.0, s.interrupt)
        timer.start()
        sat=s.solve_limited(expect_interrupt=True)
        timer.cancel()
    ts=time.time()
    print(f"e<={emax}: vars={cnf.nv} clauses={len(cnf.clauses)} build={tb-t0:.2f}s solve={ts-tb:.2f}s sat={sat}",flush=True)
    if sat is True:
        model=s.get_model()
        lev=G.decode_levels(model,X,dom,m)
        res=G.raw_verify(m,rho,lev)
        print("  FOUND e=",res['e'],"W=",res['W'],"D=",res['D'],"pq=",res['pq'],"lev=",lev,flush=True)
        break
