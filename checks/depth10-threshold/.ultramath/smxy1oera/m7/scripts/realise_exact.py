#!/usr/bin/env python3
"""Exact CNF encoding (compact binary-adder cardinality) of realizability
of a q=4 type-I signature row."""
import sys

class CNF:
    def __init__(self):
        self.nv=0; self.clauses=[]; self.names={}
    def newvar(self,name=None):
        self.nv+=1
        if name is not None: self.names[name]=self.nv
        return self.nv
    def add(self,*lits):
        self.clauses.append(list(lits))
    def write(self,fn):
        with open(fn,'w') as f:
            f.write('p cnf %d %d\n'%(self.nv,len(self.clauses)))
            for cl in self.clauses:
                f.write(' '.join(map(str,cl))+' 0\n')

def half_adder(cnf,a,b):
    s=cnf.newvar(); c=cnf.newvar()
    # s = a xor b
    cnf.add(-a,-b,-s); cnf.add(a,b,-s); cnf.add(a,-b,s); cnf.add(-a,b,s)
    # c = a and b
    cnf.add(-c,a); cnf.add(-c,b); cnf.add(-a,-b,c)
    return s,c

def add_bits(cnf,A,B):
    """return bit list of A+B (LSB first), length max+1"""
    n=max(len(A),len(B))
    carry=None
    out=[]
    for i in range(n):
        a=A[i] if i<len(A) else None
        b=B[i] if i<len(B) else None
        # normalize to literals with constants? build full adder by half adders
        if a is None and b is None:
            if carry is not None:
                out.append(carry); carry=None
            continue
        if a is None: a=b; b=None
        if b is None:
            if carry is None:
                out.append(a)
            else:
                s,c=half_adder(cnf,a,carry)
                out.append(s); carry=c
            continue
        # both a,b
        if carry is None:
            s,c=half_adder(cnf,a,b)
            out.append(s); carry=c
        else:
            s1,c1=half_adder(cnf,a,b)
            s2,c2=half_adder(cnf,s1,carry)
            # carry_out = c1 OR c2
            co=cnf.newvar()
            cnf.add(-c1,co); cnf.add(-c2,co); cnf.add(c1,c2,-co)
            out.append(s2); carry=co
    if carry is not None:
        out.append(carry)
    return out

def exact_card(cnf,lits,k):
    """exact cardinality = k using balanced binary adder tree."""
    if k<0 or k>len(lits):
        cnf.add(); return
    if not lits:
        if k!=0: cnf.add()
        return
    level=[[x] for x in lits]  # each number 1-bit
    while len(level)>1:
        nxt=[]
        i=0
        while i+1<len(level):
            # ripple add two bit-lists
            A=level[i]; B=level[i+1]
            n=max(len(A),len(B)); carry=None; out=[]
            for j in range(n):
                a=A[j] if j<len(A) else None
                b=B[j] if j<len(B) else None
                if a is None: a=b; b=None
                if b is None:
                    if carry is None: out.append(a)
                    else:
                        s,c=half_adder(cnf,a,carry); out.append(s); carry=c
                else:
                    if carry is None:
                        s,c=half_adder(cnf,a,b); out.append(s); carry=c
                    else:
                        s1,c1=half_adder(cnf,a,b)
                        s2,c2=half_adder(cnf,s1,carry)
                        co=cnf.newvar()
                        cnf.add(-c1,co); cnf.add(-c2,co); cnf.add(c1,c2,-co)
                        out.append(s2); carry=co
            if carry is not None: out.append(carry)
            nxt.append(out)
            i+=2
        if i<len(level): nxt.append(level[i])
        level=nxt
    bits=level[0]
    kb=k
    for j,b in enumerate(bits):
        if (kb>>j)&1: cnf.add(b)
        else: cnf.add(-b)
    # if k has bits beyond len(bits), must be zero (guaranteed k<=len)
    if kb>>len(bits): cnf.add()

def read_rows(fn):
    with open(fn) as f:
        header=f.readline().split()
        return [dict(zip(header,map(int,l.split()))) for l in f if l.strip()]

def build_exact(row, use_exact_dec=True):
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
                cnf.add(-b[(i,vs[x])], -b[(i,vs[y])])
    rstar=m-1-rho
    if 4 in D[rstar]: cnf.add(b[(rstar,4)])
    else: cnf.add()
    # Kunz inequalities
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
    # histogram levels 1..3
    L={1:[],2:[],3:[],4:[]}
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        for v in D[i]: L[v+eps].append(b[(i,v)])
    exact_card(cnf,L[1],al1); exact_card(cnf,L[2],al2); exact_card(cnf,L[3],al3)
    # decomposability D_i
    Dv={i:cnf.newvar() for i in range(1,m)}
    T_by_target={i:[] for i in range(1,m)}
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
                        # direct equality -> dec_t clause and T var
                        if d==k and a==bb:
                            cnf.add(-b[(d,a)],-b[(t,c)],Dv[t])
                        else:
                            cnf.add(-b[(d,a)],-b[(k,bb)],-b[(t,c)],Dv[t])
                        if use_exact_dec:
                            T=cnf.newvar()
                            cnf.add(-T, Dv[t])
                            cnf.add(-b[(d,a)],-b[(k,bb)],-b[(t,c)],T) if not (d==k and a==bb) else cnf.add(-b[(d,a)],-b[(t,c)],T)
                            T_by_target[t].append(T)
    if use_exact_dec:
        # D_t -> OR T ; T -> equality literals
        # build T -> literals: need map T to combo; regenerate simplistically by storing?
        pass
    # level3 all decomposable
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        v=3-eps
        if v in D[i]:
            cnf.add(-b[(i,v)], Dv[i])
    # prim counts via Dv (primitive = not decomposable)
    def level_nondec(lev,target):
        aux=[]
        for i in range(1,m):
            eps=1 if i>=Aend else 0
            v=lev-eps
            if v in D[i]:
                # literal: level leaf b and not Dv
                q=cnf.newvar()
                cnf.add(-q,b[(i,v)]); cnf.add(-q,-Dv[i])
                cnf.add(-b[(i,v)],Dv[i],q)
                aux.append(q)
        exact_card(cnf,aux,target)
    level_nondec(2,p2)
    level_nondec(4,P)
    return cnf

def main():
    fn=sys.argv[1]; idx=int(sys.argv[2]); out=sys.argv[3]
    row=read_rows(fn)[idx-1]
    cnf=build_exact(row, use_exact_dec=False)
    cnf.write(out)
    print('row',idx,row)
    print('relaxed-exact-dec-free vars',cnf.nv,'clauses',len(cnf.clauses))
if __name__=='__main__': main()
