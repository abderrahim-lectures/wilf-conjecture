import itertools, sys
from collections import Counter
from kunzsolve import best_over_rho

def enum_kunz(m,q,rho):
    rstar=m-1-rho
    b=[0]+[q if r<=rstar else q-1 for r in range(1,m)]
    ranges=[range(1,b[r]+1) for r in range(1,m)]
    for ks in itertools.product(*ranges):
        k=[0]+list(ks)
        if k[rstar]!=q: continue  # exact depth/conductor
        ok=True
        for i in range(1,m):
            for j in range(i,m):
                s=i+j
                r=s%m
                if r==0: continue
                eps=s//m
                if k[i]+k[j]+eps < k[r]: ok=False; break
            if not ok: break
        if not ok: continue
        yield k

def invariants(m,q,rho,k):
    rstar=m-1-rho
    b=[0]+[q if r<=rstar else q-1 for r in range(1,m)]
    d=[0]+[b[r]-k[r] for r in range(1,m)]
    Delta=sum(d)
    # decomposable count s
    s=0
    for r in range(1,m):
        dec=False
        for i in range(1,m):
            for j in range(i,m):
                if (i+j)%m!=r: continue
                eps=(i+j)//m
                if k[i]+k[j]+eps==k[r]:
                    dec=True; break
            if dec: break
        if dec: s+=1
    return d,Delta,s

total=0; tested=0; mism=0
for m in range(2,8):
    for q in range(2,7):
        for rho in range(0,m-1):
            for k in enum_kunz(m,q,rho):
                total+=1
                d,Delta,s=invariants(m,q,rho,k)
                pos=sorted([x for x in d[1:] if x>0],reverse=True)
                if not pos: continue
                a=pos[0]; small=pos[1:]
                if a not in (q-1,q-2): continue
                if len([x for x in pos if x==a])>1: continue
                if small and 2*small[0]>=q-1: continue
                # find residue i with d_i=a
                is_=[r for r in range(1,m) if d[r]==a]
                if len(is_)!=1: continue
                i=is_[0]
                # dominance check
                a2=small[0] if small else 0
                A=q-a
                if not (a2 < q-2*A-2): continue
                if 2*i % m !=0:
                    print('LEMMA FAIL 2i!=0',m,q,rho,k,d,i); mism+=1; continue
                tested+=1
                ms,w,brho=best_over_rho(q,m,a,small)
                if ms is None or s>ms:
                    print('SOLVER FAIL',m,q,rho,a,small,'actual s',s,'solver',ms,k,d); mism+=1
print('total semigroups',total,'tested structural cases',tested,'mismatches',mism)
