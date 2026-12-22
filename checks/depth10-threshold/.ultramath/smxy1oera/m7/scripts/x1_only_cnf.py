#!/usr/bin/env python3
"""X1-only CNF for slack-0 q=4 rows: y_i=[x_i=1], p_{a,b}=y_a&y_b.
Constraints: counts; all pair sums distinct mod m; all pair sums in
level-3 window [Aend,2m-rho-1]; no pair sum equal to an X1 residue.
Writes DIMACS."""
import sys

class CNF:
    def __init__(self): self.nv=0; self.cl=[]; self.names={}
    def var(self,name=None):
        self.nv+=1
        if name: self.names[name]=self.nv
        return self.nv
    def add(self,*l):
        self.cl.append(list(l))
    def write(self,fn):
        with open(fn,'w') as f:
            f.write('p cnf %d %d\n'%(self.nv,len(self.cl)))
            for c in self.cl: f.write(' '.join(map(str,c))+' 0\n')

def at_most_one(cnf,lits):
    # pairwise (fine for lengths <= ~200? use sequential)
    n=len(lits)
    if n<=1: return
    # Sinz sequential
    s=[cnf.var() for _ in range(n-1)]
    cnf.add(-lits[0], s[0])
    for i in range(1,n-1):
        cnf.add(-lits[i], s[i])
        cnf.add(-s[i-1], s[i])
        cnf.add(-lits[i], -s[i-1])
    cnf.add(-lits[n-1], -s[n-2])

def main():
    m=int(sys.argv[1]); rho=int(sys.argv[2]); al1=int(sys.argv[3]); al2=int(sys.argv[4]); b1=int(sys.argv[5]); out=sys.argv[6]
    Aend=m-rho
    cnf=CNF()
    y={i:cnf.var() for i in range(1,m)}
    # exactly n1=al1+b1 y true, b1 in B zone, al1 in A zone
    # use simple cardinality by sequential? implement exact via enumerating? use adder not available; use combinations?
    # We'll encode with at_most/at_least using sequential counters
    def at_most(lits,k):
        n=len(lits)
        if k>=n: return
        if k==0:
            for x in lits: cnf.add(-x)
            return
        s=[[cnf.var() for _ in range(k)] for __ in range(n)]
        cnf.add(-lits[0], s[0][0])
        for j in range(1,k): cnf.add(-s[0][j])
        for i in range(1,n):
            cnf.add(-lits[i], s[i][0]); cnf.add(-s[i-1][0], s[i][0])
            for j in range(1,k):
                cnf.add(-lits[i], -s[i-1][j-1], s[i][j])
                cnf.add(-s[i-1][j], s[i][j])
            cnf.add(-lits[i], -s[i-1][k-1])
    def exact(lits,k):
        at_most(lits,k); at_most([-x for x in lits],len(lits)-k)
    A=[i for i in range(1,Aend)]; B=[i for i in range(Aend,m)]
    exact([y[i] for i in A],al1); exact([y[i] for i in B],b1)
    # pair variables
    p={}
    for a in range(1,m):
        for b in range(a,m):
            p[(a,b)]=cnf.var()
    for (a,b),v in p.items():
        cnf.add(-v,y[a]); cnf.add(-v,y[b])
        if a==b: cnf.add(-y[a],v)
        else: cnf.add(-y[a],-y[b],v)
    # window restriction and collision by residue
    byres={t:[] for t in range(m)}
    for a in range(1,m):
        for b in range(a,m):
            s=a+b
            if s<Aend or s>2*m-rho-1:
                cnf.add(-y[a],-y[b])
            else:
                t=s % m
                byres[t].append(p[(a,b)])
    for t in range(m):
        at_most_one(cnf,byres[t])
    # no pair sum equal to X1 residue: a+b ≡ c mod m
    for a in range(1,m):
        for b in range(a,m):
            s=a+b
            if s<Aend or s>2*m-rho-1: continue
            c=s % m
            if c==0: cnf.add(-y[a],-y[b])
            else:
                cnf.add(-y[a],-y[b],-y[c])
    cnf.write(out)
    print('vars',cnf.nv,'clauses',len(cnf.cl))
if __name__=='__main__': main()
