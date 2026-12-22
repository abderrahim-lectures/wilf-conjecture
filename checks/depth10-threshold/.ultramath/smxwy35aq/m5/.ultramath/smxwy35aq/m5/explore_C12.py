from functools import lru_cache
from collections import Counter
import itertools

@lru_cache(None)
def feas(a,b,c,q,selfpair):
    eta=a+b-c-q
    if eta not in (-1,0,1): return False
    def deltas(d): return (0,) if d==q-1 else (0,1)
    for da in deltas(a):
        if selfpair:
            dbs=(da,) if da in deltas(b) else ()
        else:
            dbs=deltas(b)
        for db in dbs:
            for dc in deltas(c):
                for eps in (0,1):
                    if eta != eps+dc-da-db: continue
                    if eps==0 and (da+db>=1) and dc!=1: continue
                    if eps==1 and not(da==1 and db==1) and dc!=0: continue
                    return True
    return False

def partitions(n, maxpart=None):
    if maxpart is None: maxpart=n
    if n==0:
        yield ()
        return
    for k in range(min(n,maxpart),0,-1):
        for rest in partitions(n-k,k):
            yield (k,)+rest

def stats(lam,q):
    h=len(lam); cnt=Counter(lam); vals=sorted(cnt)
    Ppos=0; Pzero=0; Pany=0
    for ai,a in enumerate(vals):
        na=cnt[a]
        pairlist=[(a,a,True,na)]
        if na>=2: pairlist.append((a,a,False,na*(na-1)//2))
        for b in vals[ai+1:]:
            pairlist.append((a,b,False,na*cnt[b]))
        for aa,bb,sp,mult in pairlist:
            pos=any(feas(aa,bb,c,q,sp) for c in vals)
            zer=feas(aa,bb,0,q,sp)
            if pos: Ppos+=mult
            if zer: Pzero+=mult
            if pos or zer: Pany+=mult
    return h,Ppos,Pzero,Pany

# shapes for Delta = q+12 at q>=26: lambda_1 <= q-1, sum=q+12.
# By Lemma 2, if P_any >= 11 then either (q-2,mu) mu|-14 k>=10 or (q-1,mu) mu|-13 k>=10
if __name__=="__main__":
  for q in [26,27,30,50,100,120,121,150,200]:
    print("=== q",q)
    for D in (13,14):
        L0 = q-1 if D==13 else q-2
        for mu in partitions(D):
            if len(mu)<10: continue
            # parts <= q-1 automatically
            lam=(L0,)+mu
            h,Ppos,Pzero,Pany=stats(lam,q)
            B3_crude=min(Pany,Ppos+ (21-1-h))
            # compute for m in 20..24 exact bound min(Pany, Ppos+m-1-h)
            row=[]
            for m in range(20,25):
                B=min(Pany, Ppos+m-1-h)
                margin=m*(q+12)-B*(2*q+12)
                row.append((m,B,margin))
            # only print if any margin <=0 for m in 20..28
            bad=[]
            for m in range(20,29):
                B=min(Pany, Ppos+m-1-h)
                margin=m*(q+12)-B*(2*q+12)
                if margin<=0: bad.append((m,B,margin))
            if bad:
                print("  L0",L0,"mu",mu,"h",h,"Ppos",Ppos,"Pzero",Pzero,"Pany",Pany,"bad",bad)
