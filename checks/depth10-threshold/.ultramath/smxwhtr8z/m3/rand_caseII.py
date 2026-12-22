import random, sys
sys.path.insert(0,'.')
import two_big as tb

def rand_partition_budget(R, maxp, maxlen):
    # random partition of sum<=R with parts<=maxp, len<=maxlen
    p=[]; rem=R
    for _ in range(maxlen):
        if rem<=0: break
        x=random.randint(1, min(maxp, rem))
        p.append(x); rem-=x
    return p

def compute(p,q,m):
    p=tuple(sorted(p,reverse=True))
    if len(p)>m-2: return None
    D=sum(p)
    if D>2*q-1: return None
    floor=(m*D)//(q+D)
    M=tb.match_bound_tuple(p,q,m)
    return M,floor,D

bad=[]; best=-999; bestp=None
random.seed(1)
trials=0
for it in range(20000):
    q=random.randint(35,200); m=random.randint(20,40)
    k=random.choice([2,2,3,4])
    larges=sorted([random.randint((q-1)//2+1, q-1) for _ in range(k)],reverse=True)
    if sum(larges)>2*q-1: continue
    R=random.randint(0,2*q-1-sum(larges))
    small=rand_partition_budget(R, larges[-1], m-2-k)
    p=larges+small
    r=compute(p,q,m)
    if r is None: continue
    M,floor,D=r; trials+=1
    if M-floor>best: best=M-floor; bestp=(q,m,p,D,M,floor)
    if M>floor: bad.append((q,m,p,D,M,floor))
print('trials',trials,'bad',len(bad),'bestmargin',best,bestp)
for b in bad[:10]: print('BAD',b)
