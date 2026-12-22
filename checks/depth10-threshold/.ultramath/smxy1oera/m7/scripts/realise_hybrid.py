#!/usr/bin/env python3
"""Hybrid CNF: exact decomposability for levels <=3 (all combos yielding
level<=3), level4 primitivity count relaxed one-way (P true => no equality).
UNSAT certifies non-realisability."""
import sys
sys.path.insert(0,'scripts')
from realise_exact2 import CNF, half_adder, exact_card, read_rows

def build_hybrid(row):
    cnf=CNF()
    m=row['m']; rho=row['rho']; P=row['P']; p2=row['p2']
    al1,al2,al3=row['al1'],row['al2'],row['al3']
    Aend=m-rho
    D={i:list(range(1,4-(1 if i>=Aend else 0)+1)) for i in range(1,m)}
    b={}
    for i in range(1,m):
        for v in D[i]: b[(i,v)]=cnf.newvar()
        cnf.add(*[b[(i,v)] for v in D[i]])
        vs=D[i]
        for x in range(len(vs)):
            for y in range(x+1,len(vs)):
                cnf.add(-b[(i,vs[x])],-b[(i,vs[y])])
    rstar=m-1-rho
    if 4 in D[rstar]: cnf.add(b[(rstar,4)])
    else: cnf.add()
    # type-I forced: c-2 not in S  => x_{r*-1}=4
    if rstar-1>=1 and 4 in D[rstar-1]:
        cnf.add(b[(rstar-1,4)])
    # Kunz
    for i in range(1,m):
        for j in range(i,m):
            s=i+j
            if s==m: continue
            if s<m: t=s; delta=0
            else: t=s-m; delta=1
            if t==0: continue
            vi,vj,vt=D[i],D[j],D[t]; maxt=vt[-1]
            for ia,a in enumerate(vi):
                for jb in range(ia if i==j else 0,len(vj)):
                    bb=vj[jb]; ub=a+bb+delta
                    if ub<maxt:
                        for c in vt:
                            if c>ub:
                                if i==j and a==bb: cnf.add(-b[(i,a)],-b[(t,c)])
                                else: cnf.add(-b[(i,a)],-b[(j,bb)],-b[(t,c)])
    # redundant closure for beta2==0: x_i=x_j=1, i+j<Aend -> x_{i+j}=1
    if row['al2']-row['p2']==0:
        for i in range(1,m):
            if 1 not in D[i]: continue
            for j in range(i,m):
                s=i+j
                if s < Aend:
                    cnf.add(-b[(i,1)], -b[(j,1)], b[(s,1)])
    # histogram
    L={1:[],2:[],3:[]}
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        for v in D[i]:
            lev=v+eps
            if lev<=3: L[lev].append(b[(i,v)])
    exact_card(cnf,L[1],al1); exact_card(cnf,L[2],al2); exact_card(cnf,L[3],al3)
    # Exact D for level<=3 equalities
    Dv={i:cnf.newvar() for i in range(1,m)}
    T_by={i:[] for i in range(1,m)}
    for d in range(1,m):
        for k in range(d,m):
            s=d+k
            if s==m: continue
            if s<m: t=s; delta=0
            else: t=s-m; delta=1
            if t==0: continue
            eps_t=1 if t>=Aend else 0
            for ai,a in enumerate(D[d]):
                for bi,bb in enumerate(D[k]):
                    if d==k and ai>bi: continue
                    c=a+bb+delta
                    if c in D[t] and c+eps_t<=3:
                        lits=[b[(d,a)],b[(k,bb)],b[(t,c)]]
                        if d==k and a==bb: lits=[b[(d,a)],b[(t,c)]]
                        T=cnf.newvar()
                        for lit in lits: cnf.add(-T,lit)
                        cnf.add(*( [-lit for lit in lits]+[T] ))
                        cnf.add(-T,Dv[t])
                        T_by[t].append(T)
    for i in range(1,m):
        if T_by[i]: cnf.add(-Dv[i],*T_by[i])
        else: cnf.add(-Dv[i])
    # force level3 all decomposable (Dv true)
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        v=3-eps
        if v in D[i]: cnf.add(-b[(i,v)],Dv[i])
    # level2 primitive count exact using Dv
    def level2_nondec():
        aux=[]
        for i in range(1,m):
            eps=1 if i>=Aend else 0
            v=2-eps
            if v in D[i]:
                q=cnf.newvar()
                cnf.add(-q,b[(i,v)]); cnf.add(-q,-Dv[i])
                cnf.add(-b[(i,v)],Dv[i],q)
                aux.append(q)
        exact_card(cnf,aux,p2)
    level2_nondec()
    # relaxed primitive indicators for level4
    Pr={i:cnf.newvar() for i in range(1,m)}
    cnf.add(Pr[rstar])  # type-I: M=w_{r*} is primitive
    for d in range(1,m):
        for k in range(d,m):
            s=d+k
            if s==m: continue
            if s<m: t=s; delta=0
            else: t=s-m; delta=1
            if t==0: continue
            for ai,a in enumerate(D[d]):
                for bi,bb in enumerate(D[k]):
                    if d==k and ai>bi: continue
                    c=a+bb+delta
                    if c in D[t]:
                        if d==k and a==bb:
                            cnf.add(-Pr[t],-b[(d,a)],-b[(t,c)])
                        else:
                            cnf.add(-Pr[t],-b[(d,a)],-b[(k,bb)],-b[(t,c)])
    # count Pr true among level4 = P
    aux=[]
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        v=4-eps
        if v in D[i]:
            q=cnf.newvar()
            cnf.add(-q,b[(i,v)]); cnf.add(-q,Pr[i])
            cnf.add(-b[(i,v)],-Pr[i],q)
            aux.append(q)
    exact_card(cnf,aux,P)
    return cnf

def main():
    fn=sys.argv[1]; idx=int(sys.argv[2]); out=sys.argv[3]
    row=read_rows(fn)[idx-1]
    cnf=build_hybrid(row)
    cnf.write(out)
    print('row',idx,'vars',cnf.nv,'clauses',len(cnf.clauses))
if __name__=='__main__': main()
