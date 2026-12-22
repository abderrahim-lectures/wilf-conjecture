#!/usr/bin/env python3
"""Exact CNF encoding of realizability of a q=4 type-I signature row.
Row fields: n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho ...
Variables x_i = Kunz coordinate (i=1..m-1), x_i in {1..4-eps_i}, eps_i=1[i>=m-rho].
Constraints: Kunz inequalities, level histogram (l=1,2,3 counts al1,al2,al3),
primitivity counts (level2 primitives p2, level3 primitives p3=0, level4 primitives P),
r* = m-1-rho has x=4.
Writes DIMACS CNF."""
import sys
from math import comb

class CNF:
    def __init__(self):
        self.nv=0
        self.clauses=[]
        self.names={}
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

def at_most_k(cnf, lits, k):
    """Sinz sequential counter for at most k true among lits (list of signed ints)."""
    n=len(lits)
    if k<0:
        cnf.add(); return
    if k>=n: return
    if k==0:
        for x in lits: cnf.add(-x)
        return
    # s[i][j], i=0..n-1 (first i+1 lits), j=0..k-1 (>=j+1 true)
    s=[[cnf.newvar() for _ in range(k)] for _ in range(n)]
    # (not x_i or s[i][0])
    cnf.add(-lits[0], s[0][0])
    for j in range(1,k):
        cnf.add(-s[0][j])
    for i in range(1,n):
        cnf.add(-lits[i], s[i][0])
        cnf.add(-s[i-1][0], s[i][0])
        for j in range(1,k):
            cnf.add(-lits[i], -s[i-1][j-1], s[i][j])
            cnf.add(-s[i-1][j], s[i][j])
        cnf.add(-lits[i], -s[i-1][k-1])
    # Note: standard also needs? above suffices for at most k (Sinz 2005)

def exactly_k(cnf, lits, k):
    n=len(lits)
    at_most_k(cnf, lits, k)
    # at most n-k of negations
    at_most_k(cnf, [-x for x in lits], n-k)

def parse_row(line, header):
    return dict(zip(header, map(int,line.split())))

def build(row, cnf):
    m=row['m']; rho=row['rho']; P=row['P']; p2=row['p2']; p3=row['p3']
    al1,al2,al3,al4=row['al1'],row['al2'],row['al3'],row['A']
    Aend=m-rho  # i=0..m-rho-1 A zone eps=0 ; i>=Aend B zone eps=1
    D={}
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        vals=list(range(1,4-eps+1))
        D[i]=vals
    # one-hot b[(i,v)]
    b={}
    for i in range(1,m):
        for v in D[i]:
            b[(i,v)]=cnf.newvar(('b',i,v))
        cnf.add(*[b[(i,v)] for v in D[i]])
        vs=D[i]
        for a in range(len(vs)):
            for c in range(a+1,len(vs)):
                cnf.add(-b[(i,vs[a])], -b[(i,vs[c])])
    # r* force x=4
    rstar=m-1-rho
    if rstar<1 or rstar>=m: raise ValueError('rstar')
    if 4 not in D[rstar]:
        cnf.add()  # unsat
    else:
        cnf.add(b[(rstar,4)])
    # Kunz inequalities: x_t <= x_i + x_j + delta
    for i in range(1,m):
        for j in range(i,m):
            s=i+j
            if s==m: continue
            if s<m: t=s; delta=0
            else: t=s-m; delta=1
            if t==0: continue
            vals_i=D[i]; vals_j=D[j]; vals_t=D[t]
            maxt=max(vals_t)
            for ia,a in enumerate(vals_i):
                jstart=ia if i==j else 0
                for jb in range(jstart,len(vals_j)):
                    bb=vals_j[jb]
                    ub=a+bb+delta
                    if ub<maxt:
                        for c in vals_t:
                            if c>ub:
                                # not (x_i=a and x_j=b and x_t=c)
                                if i==j and a==bb:
                                    cnf.add(-b[(i,a)], -b[(t,c)])
                                else:
                                    cnf.add(-b[(i,a)], -b[(j,bb)], -b[(t,c)])
    # level literals L[(i,lev)] for lev=1..4 (lev=x+eps)
    L={}
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        for v in D[i]:
            lev=v+eps
            L.setdefault(lev,[]).append(b[(i,v)])
    for lev,target in [(1,al1),(2,al2),(3,al3)]:
        lits=L.get(lev,[])
        exactly_k(cnf, lits, target)
    # level 4 count automatic = m-1-al1-al2-al3
    # Decomposability variables D_i and Tseitin combos
    Dv={}
    for i in range(1,m):
        Dv[i]=cnf.newvar(('dec',i))
    # collect T combos per target
    T_by_target={i:[] for i in range(1,m)}
    for d in range(1,m):
        for k in range(d,m):
            s=d+k
            if s==m: continue
            if s<m: t=s; delta=0
            else: t=s-m; delta=1
            if t==0: continue
            # combos a<=b if d==k else any a in D[d], b in D[k]
            for ai,a in enumerate(D[d]):
                for bi,bb in enumerate(D[k]):
                    if d==k and ai>bi: continue
                    c=a+bb+delta
                    if c in D[t]:
                        T=cnf.newvar()
                        # T -> b_da, b_kb, b_tc
                        cnf.add(-T, b[(d,a)])
                        cnf.add(-T, b[(k,bb)])
                        cnf.add(-T, b[(t,c)])
                        # combo -> T
                        if d==k and a==bb:
                            cnf.add(-b[(d,a)], -b[(t,c)], T)
                        else:
                            cnf.add(-b[(d,a)], -b[(k,bb)], -b[(t,c)], T)
                        # T -> dec_t
                        cnf.add(-T, Dv[t])
                        T_by_target[t].append(T)
    # dec_i -> OR T targeting i
    for i in range(1,m):
        if T_by_target[i]:
            cnf.add(-Dv[i], *T_by_target[i])
        else:
            cnf.add(-Dv[i])
    # level3 all decomposable: L_i3 -> dec_i
    # find literal for level3 each i
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        v=3-eps
        if v in D[i]:
            cnf.add(-b[(i,v)], Dv[i])
    # level2 primitive count = p2 : prim2_i -> (L_i2 and not dec_i)
    prim2=[]; prim4=[]
    for i in range(1,m):
        eps=1 if i>=Aend else 0
        v2=2-eps; v4=4-eps
        if v2 in D[i]:
            pv=cnf.newvar()
            # pv <-> b[(i,v2)] and -Dv[i]
            cnf.add(-pv, b[(i,v2)])
            cnf.add(-pv, -Dv[i])
            cnf.add(-b[(i,v2)], Dv[i], pv)
            prim2.append(pv)
        if v4 in D[i]:
            pv=cnf.newvar()
            cnf.add(-pv, b[(i,v4)])
            cnf.add(-pv, -Dv[i])
            cnf.add(-b[(i,v4)], Dv[i], pv)
            prim4.append(pv)
    exactly_k(cnf, prim2, p2)
    exactly_k(cnf, prim4, P)
    return dict(m=m,rho=rho,D=D,b=b,Dv=Dv,L=L)

def verify_model(row, x):
    """Verify from x (list index 0..m-1, x[0]=0) that semigroup invariants match row."""
    m=row['m']; rho=row['rho']
    assert len(x)==m and x[0]==0
    eps=[1 if i+rho>=m else 0 for i in range(m)]
    # Kunz inequalities
    for i in range(1,m):
        assert x[i]>=1
        for j in range(1,m):
            s=i+j
            if s==m: continue
            if s<m: t=s; d=0
            else: t=s-m; d=1
            assert x[t] <= x[i]+x[j]+d, ('kunz',i,j,t,x[i],x[j],x[t])
    # geometry
    w=[i+m*x[i] for i in range(m)]
    c=max(w)-m+1
    q=-(-c//m)
    if q*m-c != rho or q!=4: return ('bad_rho_q',q,rho,q*m-c)
    lev=[(w[i]+rho)//m for i in range(m)]
    assert lev[0]==0
    # primitive Apéry elements
    Pset=[]
    for i in range(1,m):
        isp=True
        for j in range(1,m):
            k=(i-j)%m
            if k==0: continue
            # w_i - w_j in S? s>=0 and s>=w[s%m]
            s=w[i]-w[j]
            if s>0 and s>=w[s%m]:
                isp=False;break
        if isp: Pset.append(w[i])
    Pfull=sorted([m]+Pset)
    Pc=[p for p in Pfull if p<c]
    pq=len([p for p in Pfull if p>=c and p<c+m])
    n=len(Pc)
    prof=[0]*q
    for p in Pc:
        if p==m: continue
        j=(p+rho)//m
        if 1<=j<=q-1: prof[j]+=1
    prof[1]+=1  # m in level1
    prof=prof[1:]
    alpha=[0]*(q+1); alpha[0]=1
    Xq=[]
    for i in range(1,m):
        if lev[i]<=q-1: alpha[lev[i]]+=1
        else: Xq.append(i)
    # alpha_q = |X_q \ P|
    Pq_res={0}
    # primitive elements in X_q
    cntPq=0
    for i in Xq:
        wi=w[i]
        isp=True
        for j in range(1,m):
            s=wi-w[j]
            if s>0 and s>=w[s%m]: isp=False;break
        if not isp: alpha[q]+=1
    d_q=sum(alpha)
    L=sum((q-i)*alpha[i] for i in range(q))
    W0=n*L-q*d_q+rho
    W=len(Pfull)*L-c
    # compare row
    checks={
      'n':n,'p1':prof[0] if len(prof)>0 else 0,'p2':prof[1] if len(prof)>1 else 0,
      'p3':prof[2] if len(prof)>2 else 0,
      'al1':alpha[1],'al2':alpha[2],'al3':alpha[3],'A':alpha[4],'P':pq,
    }
    bad={k:(checks[k],row[k]) for k in checks if checks[k]!=row[k]}
    return dict(bad=bad,x=x,w=w,alpha=alpha,prof=prof,pq=pq,n=n,L=L,W0=W0,W=W,c=c,q=q,rho=rho)

def main():
    fn=sys.argv[1]; idx=int(sys.argv[2])  # 1-based row number in file
    out=sys.argv[3]
    with open(fn) as f:
        header=f.readline().split()
        rows=[parse_row(l,header) for l in f if l.strip()]
    row=rows[idx-1]
    cnf=CNF()
    build(row,cnf)
    cnf.write(out)
    print('row',idx,row)
    print('vars',cnf.nv,'clauses',len(cnf.clauses))

if __name__=='__main__':
    main()
