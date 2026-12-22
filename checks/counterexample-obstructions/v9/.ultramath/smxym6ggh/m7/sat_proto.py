import sys, time
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def solve_feasible(q, lam, m, rho, solver_name='cadical195', want_model=True):
    mult=Counter(lam); supp=sorted(mult)
    h=len(lam)
    vals=[0]+supp
    rstar=m-1-rho
    # var id x[(r,v)]
    vid={}
    nv=0
    for r in range(1,m):
        for v in vals:
            # allowed domain: v=0 always; v>0: v<=b_r-1
            b = q if r<=rstar else q-1
            if v>0 and v>b-1: continue
            nv+=1; vid[(r,v)]=nv
    cls=[]
    # exactly one per residue (over allowed values)
    for r in range(1,m):
        lits=[vid[(r,v)] for v in vals if (r,v) in vid]
        cls.append(lits)
        for i in range(len(lits)):
            for j in range(i+1,len(lits)):
                cls.append([-lits[i],-lits[j]])
    # fix rstar = 0
    cls.append([vid[(rstar,0)]])
    # multiplicities
    for v in supp:
        lits=[vid[(r,v)] for r in range(1,m) if (r,v) in vid]
        if len(lits)<mult[v]: return False, None, 'dom'
        cnf=CardEnc.equals(lits=lits, bound=mult[v], top_id=nv, encoding=EncType.seqcounter)
        nv=max(nv,cnf.nv); cls.extend(cnf.clauses)
    # Kunz inequalities
    delta={r:(1 if r>rstar else 0) for r in range(1,m)}
    for i in range(1,m):
        for j in range(i,m):
            r=(i+j)%m
            if r==0: continue
            eps=(i+j)//m
            eta=delta[i]+delta[j]-delta[r]-eps
            Vi=[v for v in vals if (i,v) in vid]
            Vj=[v for v in vals if (j,v) in vid]
            Vr=[v for v in vals if (r,v) in vid]
            for a in Vi:
                for b in Vj:
                    rhs=a+b-q+eta
                    good=[v for v in Vr if v>=rhs]
                    lits=[-vid[(i,a)], -vid[(j,b)]]
                    if i==j and a==b:
                        lits=[-vid[(i,a)]]
                    if not good:
                        cls.append(lits)
                    else:
                        cls.append(lits+[vid[(r,v)] for v in good])
    # solve
    with Solver(name=solver_name, bootstrap_with=cls) as s:
        sat=s.solve()
        model = s.get_model() if sat else None
    if not sat: return False,None,None
    if want_model:
        assign={}
        for r in range(1,m):
            for v in vals:
                if (r,v) in vid and vid[(r,v)] in set(model):
                    assign[r]=v; break
        # compute D
        D=0
        for r in range(1,m):
            dec=False
            for i in range(1,m):
                j=(r-i)%m
                if j==0: continue
                # i,j in 1..m-1; i+j ≡ r mod m; eps=(i+j)//m (i+j in 1..2m-2)
                eps=(i+j)//m
                k_i=(q if i<=rstar else q-1)-assign[i]
                k_j=(q if j<=rstar else q-1)-assign[j]
                k_r=(q if r<=rstar else q-1)-assign[r]
                if k_i+k_j+eps==k_r:
                    dec=True; break
            if dec: D+=1
        return True, (assign,D), None
    return True,None,None

if __name__=='__main__':
    # test t28 K4DH hard case
    q=41; lam=[39,22,21,20,2,1,1,1,1,1,1]; m=20
    t0=time.time()
    for rho in range(m-1):
        sat,res,err=solve_feasible(q,lam,m,rho)
        print("rho",rho,"sat",sat,"res",res if res else None, "time",round(time.time()-t0,2))
        if sat: break
    print("done",time.time()-t0)
