from pysat.solvers import Solver
from itertools import product
import sys
sys.path.insert(0,'.')
from gs import GoodSemigroup, clamp_pt

def enumerate_conductor(c, max_models=None, solver_name='cadical153'):
    c1,c2=c
    pts=[(a,b) for a in range(c1+1) for b in range(c2+1)]
    # variable for every point; we'll force forbidden false
    var={p:i+1 for i,p in enumerate(pts)}
    clauses=[]
    def add_clause(cl): clauses.append(cl)
    # include (0,0), c
    add_clause([var[(0,0)]])
    add_clause([var[c]])
    # forbidden local
    for (a,b) in pts:
        if ((a==0) != (b==0)):  # exactly one zero -> nonzero with zero coord
            add_clause([-var[(a,b)]])
    # min closure
    for p in pts:
        for q in pts:
            if p==q: continue
            r=(min(p[0],q[0]),min(p[1],q[1]))
            if r!=p and r!=q:
                add_clause([-var[p],-var[q],var[r]])
    # addition closure
    for i,p in enumerate(pts):
        for q in pts[i:]:
            r=clamp_pt((p[0]+q[0],p[1]+q[1]),c)
            if r!=p and r!=q:
                add_clause([-var[p],-var[q],var[r]])
            elif r==p and p!=q:
                # p+q clamps to p -> if p,q in S then p already; trivial
                pass
    # G3 box
    for p in pts:
        a,b=p
        for q in pts:
            if p==q: continue
            a2,b2=q
            if a==a2 and b<b2 and a<c1:
                # need x in (a,c1] with (x,b) in S
                wits=[var[(x,b)] for x in range(a+1,c1+1) if (x,b) in var]
                add_clause([-var[p],-var[q]]+wits)
            if b==b2 and a<a2 and b<c2:
                wits=[var[(a,y)] for y in range(b+1,c2+1) if (a,y) in var]
                add_clause([-var[p],-var[q]]+wits)
    # conductor minimality
    for d1 in range(1,c1+1):
        for d2 in range(1,c2+1):
            if (d1,d2)==c: continue
            rect=[var[(x,y)] for x in range(d1,c1+1) for y in range(d2,c2+1)]
            # at least one excluded
            add_clause([-v for v in rect])
    # determine forced vars: (0,0) and c true; local forbidden false
    forced_true={(0,0),c}
    forced_false=set()
    for p in pts:
        if ((p[0]==0)!=(p[1]==0)): forced_false.add(p)
    free=[p for p in pts if p not in forced_true and p not in forced_false]
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        count=0
        while s.solve():
            model=s.get_model()
            small=frozenset(p for p in pts if model[var[p]-1]>0)
            yield GoodSemigroup(small,c)
            count+=1
            if max_models is not None and count>=max_models: break
            # block: for each free var, literal opposite to model value
            block=[]
            for p in free:
                if model[var[p]-1]>0: block.append(-var[p])
                else: block.append(var[p])
            s.add_clause(block)
