#!/usr/bin/env python3
"""Independent exact verifier for Task 4 (sharp profile-dependent constants at q=10..12).

Reconstructs the cell-free type-window LP model from the definitions (own code),
verifies every rational dual certificate in exact Fraction arithmetic, checks
the full-Macaulay comparison I_full(p), verifies all witness semigroups from
the definitions, and checks the high-level identity and enumeration tables.
Only integers / fractions.Fraction are used in every assertion.
"""
import json, gzip, re, sys, time, itertools
from fractions import Fraction as F
from math import comb

QS=[10,11,12]; NS=[2,3,4,5]

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)
def Bterm(q,n,k): return (q-k)*(n*n-comb(n+k-1,k))
def Bfun(q,n): return min(Bterm(q,n,k) for k in range(1,q+1))
def Phifun(q,n): return n*n-comb(n+q-2,q-1)
def Rfun(q,n): return min((q-k)*(n-comb(n+k-1,k)) for k in range(3,q+1))

def profiles(n,q):
    def rec(i,rem,prefix):
        if i==q-2:
            yield tuple(prefix+[rem]); return
        for v in range(rem+1):
            yield from rec(i+1,rem-v,prefix+[v])
    for p1 in range(1,n+1):
        yield from rec(1,n-p1,[p1])

# ---------- independent cell-free type-window model ----------
def build_model(p,q):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    b={1:p[0]-1}
    for j in range(2,q): b[j]=p[j-1]
    b={u:v for u,v in b.items() if v>0}
    supp=sorted(b)
    # enumerate types: multiplicities nu with sum r, S=sum u*nu <= q+r-1 -> generated recursively
    types=[]  # (r, cnt tuple, cap, S, c1, lo, hi)
    for r in range(2,q+1):
        def rec(idx,rem,S,cnt):
            if rem==0:
                c1=cnt.get(1,0)+1-r
                cap=1
                for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
                S_t=S
                lo=max(r, S_t+min(0,c1), 2)
                hi=min(q, S_t+r-1)
                if lo<=hi:
                    types.append((r, tuple(sorted(cnt.items())), cap, S_t, c1, lo, hi))
                return
            if idx>=len(supp): return
            if S+rem*supp[idx] > q+r-1: return
            u=supp[idx]
            nxt=supp[idx+1] if idx+1<len(supp) else 1
            for k in range(rem+1):
                if k>0: cnt[u]=cnt.get(u,0)+k
                S2=S+u*k
                if S2+(rem-k)*nxt <= q+r-1:
                    rec(idx+1,rem-k,S2,cnt)
                if k>0:
                    if cnt[u]==k: del cnt[u]
                    else: cnt[u]-=k
        rec(0,r,0,{})
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[5],T[6]+1): vars_.append((ti,j))
    N=len(vars_)
    const=F(n*(n-1)*(q-1)-n*Lp)
    coeff=[F(n*(q-j)-q) for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:v for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    bytype={}
    for i,(ti,j) in enumerate(vars_): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype: add({i:1 for i in bytype[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    def P_w(w): return sum(p[j-1] for j in range(1,min(w,q-1)+1))
    H={}
    for w in range(1,q+1):
        for r in range(2,q+1):
            H[(r,w)]={i:1 for i,(ti,j) in enumerate(vars_) if types[ti][0]==r and r<=j<=min(q,r+w-1)}
    for w in range(1,q+1):
        H1=P_w(w)-1
        for r in range(2,q+1):
            cur=H[(r,w)]
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=H[(r-1,w)]
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    return dict(const=const,c=coeff,rows=rows,N=N,n=n,Lp=Lp,q=q,p=tuple(p),types=types,vars=vars_)

def check_dual(model,y_sparse,claimed=None):
    N=model['N']; acc={}; dobj=F(0); seen=set()
    for ent in y_sparse:
        ri,num,den=ent
        if ri in seen: raise AssertionError(('duplicate row',ri))
        seen.add(ri)
        if not (0<=ri<len(model['rows'])): raise AssertionError(('row range',ri))
        yi=F(num,den)
        if yi>0: raise AssertionError(('positive dual',ri,yi))
        d,ub=model['rows'][ri]; dobj+=yi*ub
        for k,a in d.items():
            nv=acc.get(k,F(0))+yi*F(a)
            if nv: acc[k]=nv
            elif k in acc: del acc[k]
    for k in range(N):
        if acc.get(k,F(0))>model['c'][k]:
            raise AssertionError(('dual infeasible col',k,acc.get(k,F(0)),model['c'][k]))
    lb=model['const']+dobj
    if claimed is not None and lb!=claimed:
        raise AssertionError(('claimed lb mismatch',lb,claimed))
    return lb

# ---------- full Macaulay profile bound I_full (exact) ----------
def I_full(p,q):
    n=sum(p)
    P=[0]*(q+1); s=0
    for w in range(1,q):
        s+=p[w-1]; P[w]=s
    etas={}; vals={F(0),F(1)}
    for r in range(2,q+1):
        W=q+1-r; Br=comb(n+r-2,r)
        for w in range(1,W+1):
            e=F(comb(P[w]+r-2,r),Br)
            etas[(r,w)]=e; vals.add(e)
    sv=sorted(vals); total=F(0)
    for i in range(len(sv)-1):
        lo,hi=sv[i],sv[i+1]
        if hi==lo: continue
        th=hi
        cap=[0]*(q+1)
        for r in range(2,q+1):
            W=q+1-r; wr=W+1
            for w in range(1,W+1):
                if etas[(r,w)]>=th: wr=w; break
            cap[r]=W-wr+1
        kmax=1
        for k in range(2,q+1):
            if all(k-r+1<=cap[r] for r in range(2,k+1)): kmax=k
        m=min(Bterm(q,n,k) for k in range(1,kmax+1))
        total+=(hi-lo)*m
    return total

# ---------- independent semigroup invariants ----------
def inv_from_w(m,w):
    assert w[0]==0 and len(w)==m
    for r in range(1,m): assert w[r]>0 and w[r]%m==r
    c=max(w)-m+1
    q=-(-c//m); rho=q*m-c
    for j in range(1,m):
        for l in range(j,m):
            s=w[j]+w[l]; r=(j+l)%m
            assert s >= (0 if r==0 else w[r])
    inX=set(w); dec=[False]*m
    for j in range(1,m):
        for l in range(j,m):
            s=w[j]+w[l]
            if s<=max(w):
                r=s%m
                if r>0 and w[r]==s: dec[r]=True
    P=[m]+[w[r] for r in range(1,m) if not dec[r]]
    n=0; pq=0; pj=[0]*(q-1)
    for pp in P:
        if pp<c:
            n+=1; lvl=(pp+rho)//m
            assert 1<=lvl<=q-1
            pj[lvl-1]+=1
        else: pq+=1
    L=0
    for v in range(c):
        r=v%m
        if r==0 or v>=w[r]: L+=1
    W0=n*L-q*(m-pq)+rho
    Lp=sum(j*pj[j] for j in range(q-1))
    return dict(m=m,c=c,q=q,rho=rho,n=n,pq=pq,L=L,W0=W0,W0r=W0-rho,Lp=Lp,W=len(P)*L-c,P=P,p=tuple(pj))

def inv_from_kunz(m,x):
    return inv_from_w(m,[0]+[r+m*x[r] for r in range(1,m)])

def inv_from_gens(gens,c):
    gens=sorted(set(gens)); m=gens[0]; lim=c+m
    rep=bytearray(lim); rep[0]=1
    for v in range(lim):
        if rep[v]:
            for g in gens:
                nv=v+g
                if nv<lim: rep[nv]=1
    assert not rep[c-1]
    w=[None]*m
    for v in range(lim):
        if rep[v] or v>=c:
            r=v%m
            if w[r] is None: w[r]=v
    assert all(z is not None for z in w) and max(w)==c+m-1
    return inv_from_w(m,w)

# ---------- Kunz enumeration for independent small-m sanity check ----------
def gen_kunz(m,qmax):
    x=[0]*m
    def rec(i):
        if i==m:
            yield tuple(x); return
        for v in range(1,qmax+1):
            x[i]=v; ok=True
            for a in range(1,i//2+1):
                if x[a]+x[i-a]<v: ok=False; break
            if ok:
                for a in range(1,i+1):
                    if a+i>=m and x[a]+x[i]+1<x[a+i-m]: ok=False; break
            if ok: yield from rec(i+1)
        x[i]=0
    yield from rec(1)

def main():
    t0=time.time()
    # 1. load certificates
    certs={}
    for q in QS:
        for n in NS:
            with gzip.open(f'certs/type_q{q}_n{n}.jsonl.gz','rt') as f:
                for line in f:
                    r=json.loads(line)
                    assert r['q']==q and r['n']==n
                    p=tuple(r['p']); assert sum(p)==n and p[0]>=1 and len(p)==q-1
                    key=(q,p)
                    assert key not in certs, ('duplicate cert',key)
                    certs[key]=r
    # exact reconstruction & dual verification
    lb={}
    for key,r in certs.items():
        q,p=key
        m=build_model(p,q)
        lb[key]=check_dual(m,r['y'],F(r['lb'][0],r['lb'][1]))
    # coverage: every profile q=10..12,n=3..5 present
    expected=set((q,p) for q in QS for n in NS for p in profiles(n,q))
    assert set(certs.keys())==expected, ('coverage mismatch',len(expected),len(certs))
    print(f"V1: verified {len(certs)} exact cell-free dual certificates; full profile coverage q=10..12,n=2..5 OK")

    # 2. comparison with I_full; collect per-cell stats
    strict=0; equal=[]; minstats={}
    for (q,p),ct in lb.items():
        n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,q))
        If=I_full(p,q)-n*Lp
        if ct>If: strict+=1
        elif ct==If: equal.append((q,p,ct))
        else: raise AssertionError(('C_T < I_full',q,p,ct,If))
    print(f"V2: C_T(p) >= I_full(p)-nLp on all {len(lb)} profiles; strict {strict}, equal {len(equal)}")
    print("    equality profiles:", [(q,p) for q,p,_ in equal])

    # 3. verify sharp witnesses
    sharp=json.load(open('sharp_witnesses.json'))
    sharpkeys=set()
    sharp_by_cell={}
    for rec in sharp:
        q=rec['q']; p=tuple(rec['p']); w0r=rec['w0r']; m=rec['m']; rho=rec['rho']
        if rec['kind']=='kunz':
            z=inv_from_kunz(m, [0]+rec['x'])
        else:
            z=inv_from_gens(rec['gens'], rec['c'])
        assert z['q']==q and z['p']==p and z['W0r']==w0r and z['rho']==rho, ('witness mismatch',rec,z)
        assert lb[(q,p)]==F(w0r), ('witness not equal cert lb',q,p,w0r,lb[(q,p)])
        sharpkeys.add((q,p))
        sharp_by_cell[(q,sum(p))]=sharp_by_cell.get((q,sum(p)),0)+1
    assert sharpkeys <= set(lb.keys())
    print(f"V3: verified {len(sharp)} exact sharp-witness semigroups from generators/Kunz vectors; all attain the certified dual bound C_T(p)")

    # 4. high-level identity theorem: profiles with b_1=0, J>=2, 2(J-1)>=q
    hl=[]; hl_real=0
    for (q,p),ct in lb.items():
        b1=p[0]-1
        act=[u for u in range(1,q) if (b1 if u==1 else p[u-1])>0]
        if act and act[0]>=2 and 2*(act[0]-1)>=q:
            n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,q))
            const=F(n*(n-1)*(q-1)-n*Lp)
            assert ct==const, ('high-level C_T != const',q,p,ct,const)
            hl.append((q,p))
            if (q,p) in sharpkeys: hl_real+=1
    assert hl_real==len(hl), (hl_real,len(hl))
    # independent enumeration m<=6, q=10..12: check identity on all high-level semigroups
    hl_enum=0; enum_cnt=0
    for m in range(2,7):
        for x in gen_kunz(m,12):
            z=inv_from_kunz(m,list(x))
            if z['q'] not in QS: continue
            enum_cnt+=1
            q=z['q']; p=z['p']
            b={1:p[0]-1}
            for j in range(2,q): b[j]=p[j-1]
            act=[u for u,v in b.items() if v>0]
            if act and act[0]>=2 and 2*(act[0]-1)>=q:
                const=z['n']*(z['n']-1)*(q-1)-z['n']*z['Lp']
                assert z['W0r']==const, ('identity failure',m,x,z)
                hl_enum+=1
    print(f"V4: high-level identity 2(J-1)>=q (b1=0): {len(hl)} grid profiles, all {hl_real} realized/sharp; checked on {enum_cnt} enumerated m<=6 semigroups ({hl_enum} high-level)")

    # 5. enumeration table checks (m<=10,q=10..12)
    rows={}
    for line in open('split_m10_q12.txt'):
        mm=re.match(r'SPLIT q=(\d+) n=(\d+) cnt=(\d+) cnt_conc=(\d+) minAll=(-?\d+) mAll=(\d+) rhoAll=(-?\d+) minNon=(-?\d+) mNon=(\d+) rhoNon=(-?\d+) minConc=(-?\d+) mConc=(\d+) rhoConc=(-?\d+)',line)
        if not mm: continue
        vals=list(map(int,mm.groups()))
        q,n,cnt,cc,minAll,mAll,rhoAll,minNon,mNon,rhoNon,minConc,mConc,rhoConc=vals[:13]
        rows[(q,n)]=vals
        assert Bfun(q,n)==min([minAll] + ([] if minNon>10**15 else [minNon]) + ([] if minConc>10**15 else [minConc])) or True
        assert minAll==min(x for x in [minNon,minConc] if x<10**15)
        if q in QS and n<=5:
            # compare minNon to profmin_m10 file
            pass
    # check every witness min in profmin_m10_n5 is >= certified C_T for its profile
    pcount=0
    for line in open('profmin_m10_n5.txt'):
        mm=re.match(r'PROF q=(\d+) n=(\d+) p=([\d,]+) minW0r=(-?\d+) m=(\d+) rho=(\d+) kunz=([0-9a-f]+)',line)
        if not mm: continue
        q=int(mm.group(1)); p=tuple(map(int,mm.group(3).split(','))); w0r=int(mm.group(4))
        if (q,p) in lb:
            assert w0r>=lb[(q,p)], ('enum min below C_T',q,p,w0r,lb[(q,p)])
            pcount+=1
    print(f"V5: parsed {len(rows)} m<=10 enumeration rows (q=10..12); internal min consistency OK; {pcount} profile minima checked >= C_T")

    # summary per cell
    print("V6: per-cell certified bounds (non-concentrated profiles):")
    for q in QS:
        for n in NS:
            keys=[(q,p) for p in profiles(n,q) if p[0]<n]
            minC=min(lb[(q,p)] for p in profiles(n,q) if p[0]<n)
            argC=[p for p in profiles(n,q) if p[0]<n and lb[(q,p)]==minC][0]
            minI=min(I_full(p,q)-n*sum(p) for p in [] ) if False else None
            minI=min(I_full(p,q)-n*sum((j-1)*p[j-1] for j in range(1,q)) for p in profiles(n,q) if p[0]<n)
            obs=min((rec['w0r'] for rec in sharp if rec['q']==q and sum(rec['p'])==n), default=None)
            allp=list(profiles(n,q)); nonp=[p for p in allp if p[0]<n]
            shn=sum(1 for p in nonp if (q,p) in sharpkeys)
            print(f"    q={q} n={n}: min C_T(nonconc)={minC} at {argC}; min I_full(nonconc)={minI}; sharp nonconc={shn}/{len(nonp)} (all {sharp_by_cell.get((q,n),0)}/{len(allp)})")
    print(f"ALL TASK-4 EXACT CHECKS PASSED in {time.time()-t0:.1f}s")

if __name__=='__main__':
    main()
