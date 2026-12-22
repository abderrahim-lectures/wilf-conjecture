import sys, random
sys.path.insert(0,'../../../.ultramath/smxy17dm3/m7/baseline')
from classify_t8 import pair_counts, partitions
from fractions import Fraction

def surv_info(q0,t,A1,A2,rest):
    lam=[1000-A1,1000-A2]+list(rest)  # h,pa,pp q-independent? use q=1000 for eventual pair counts
    h,pa,pp=pair_counts(lam,1000)
    msat=h+1+pa-pp
    if msat<=20:
        coef=40-3*pa; const=(20-pa)*t
    else:
        coef=2*(h+1-pp)-pa; const=(h+1-pp)*t
    if coef<0: is_surv=True
    elif coef==0: is_surv=const<0
    else: is_surv=(coef*q0+const<0)
    return is_surv,(h,pa,pp,msat,coef,const)

def closure_ok(q0,A1,A2,rest):
    M=max(rest) if rest else 0
    return q0-A1-A2-1>M and q0-2*A1-1>M

def closure_fail(q0,A1,A2,rest):
    return not closure_ok(q0,A1,A2,rest)

random.seed(1)
# sample random partitions with a given max part for t 27..30
for t in [27,28,29,30]:
    found=[]
    for trial in range(200000):
        A1=random.randint(7,20)
        A2=random.randint(A1,min(2*A1+2,30))
        R=t+A1+A2
        # random partition of R via random parts, ensure max M leads closure fail maybe
        # generate random composition then sort
        k=random.randint(1,min(R,15))
        cuts=sorted(random.sample(range(1,R),k-1)) if k>1 else []
        parts=[]; prev=0
        for c in cuts+[R]:
            parts.append(c-prev); prev=c
        parts.sort(reverse=True)
        M=parts[0]
        q0=max(41,2*M+2)
        if not closure_fail(q0,A1,A2,parts): continue
        s,info=surv_info(q0,t,A1,A2,parts)
        if s:
            found.append((A1,A2,M,parts[:10],info))
            if len(found)>=3: break
    print("t",t,"found",len(found),found[:1])
