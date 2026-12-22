#!/usr/bin/env python3
"""Relaxed exact CNF for non-realisability of q=4 type-I rows.
Primitive indicators P_i satisfy only sound direction: P_i true => no Kunz
equality decomposition of w_i.  Hence every realisable row yields a model;
UNSAT certifies non-realisability.  If SAT, extract x and verify directly."""
import sys
from math import comb

class CNF:
    def __init__(self):
        self.nv=0; self.clauses=[]
    def newvar(self):
        self.nv+=1; return self.nv
    def add(self,*lits):
        self.clauses.append(list(lits))
    def write(self,fn):
        with open(fn,'w') as f:
            f.write('p cnf %d %d\n'%(self.nv,len(self.clauses)))
            for cl in self.clauses:
                f.write(' '.join(map(str,cl))+' 0\n')

def at_most_k(cnf,lits,k):
    n=len(lits)
    if k<0: cnf.add(); return
    if k>=n: return
    if k==0:
        for x in lits: cnf.add(-x)
        return
    s=[[cnf.newvar() for _ in range(k)] for _ in range(n)]
    cnf.add(-lits[0], s[0][0])
    for j in range(1,k): cnf.add(-s[0][j])
    for i in range(1,n):
        cnf.add(-lits[i], s[i][0])
        cnf.add(-s[i-1][0], s[i][0])
        for j in range(1,k):
            cnf.add(-lits[i], -s[i-1][j-1], s[i][j])
            cnf.add(-s[i-1][j], s[i][j])
        cnf.add(-lits[i], -s[i-1][k-1])

def exactly_k(cnf,lits,k):
    at_most_k(cnf,lits,k)
    at_most_k(cnf,[-x for x in lits],len(lits)-k)

def read_rows(fn):
    with open(fn) as f:
        header=f.readline().split()
        return [dict(zip(header,map(int,l.split()))) for l in f if l.strip()]

def build_relax(row):
    cnf=CNF()
    m=row['m']; rho=row['rho']; P=row['P']; p2=row['p2']
    al1,al2,al3=row['al1'],row['al2'],row['al3']
    Aend=m-rho
    D={i:(list(range(1,4-(1 if i>=Aend else 0)+1))) for i in range(1,m)}
    b={}
    for i in range(1,m):
        for v in D[i]: b[(i,v)]=cnf.newvar()
        cnf.add(*[b[(i,v)] for v in D[i]])
        vs=D[i]
        for x in range(len(vs)):
            for y in range(x+1,len(vs)):
                cnf.add(-b[(i,vs[x])], -b[(i,vs[y])])
    rstar=m-1-rho
    cnf.add(b[(rstar,4)]) if 4 in D[rstar] else cnf.add()
    # Kunz
    for i in range(1,m):
        for j in range(i,m):
            s=i+j
            if s==m: continue
            if s<m: t=s; delta=0
            else: t=s-m; delta=1
            if t==0: continue
            vi,vj,vt=D[i],D[j],D[t]
            maxt=vt[-1]
            for ia,a in enumerate(vi):
                for jb in range(ia if i==j else 0,len(vj)):
                    bb=vj[jb]
                    ub=a+bb+delta
                    if ub<maxt:
                        for c in vt:
                            if c>ub:
                                if i==j and a==bb: cnf.add(-b[(i,a)],-b[(t,c)])
                                else: cnf.add(-b[(i,a)],-b[(j,bb)],-b[(t,c)])
    # level histogram
    L={1:[],2:[],3:[],4:[]}
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        for v in D[i]: L[v+eps].append(b[(i,v)])
    exactly_k(cnf,L[1],al1)
    exactly_k(cnf,L[2],al2)
    exactly_k(cnf,L[3],al3)
    # primitive vars P_i (relaxed)
    Pr={i:cnf.newvar() for i in range(1,m)}
    # P_t => no equality: for pair (d,k) combo a,b with c=a+b+delta, forbid P_t & x_t=c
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
                            cnf.add(-Pr[t], -b[(d,a)], -b[(t,c)])
                        else:
                            cnf.add(-Pr[t], -b[(d,a)], -b[(k,bb)], -b[(t,c)])
    # level3 all non-primitive
    eps3=0
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        v=3-eps
        if v in D[i]:
            cnf.add(-b[(i,v)], -Pr[i])   # level3 => not primitive
    # level2 primitive count = p2 (count Pr among level2)
    def level_prim_count(lev,target):
        aux=[]
        for i in range(1,m):
            eps=1 if i>=Aend else 0
            v=lev-eps
            if v in D[i]:
                q=cnf.newvar()
                cnf.add(-q, b[(i,v)])
                cnf.add(-q, Pr[i])
                cnf.add(-b[(i,v)], -Pr[i], q)
                aux.append(q)
        exactly_k(cnf,aux,target)
    level_prim_count(2,p2)
    level_prim_count(4,P)
    return cnf

def main():
    fn=sys.argv[1]; idx=int(sys.argv[2]); out=sys.argv[3]
    row=read_rows(fn)[idx-1]
    cnf=build_relax(row)
    cnf.write(out)
    print('row',idx,row)
    print('vars',cnf.nv,'clauses',len(cnf.clauses))
if __name__=='__main__': main()
