import sys,random,time
sys.path.insert(0,'.')
from flip_search import quick_stats, exact_vm_from
rng=random.Random(2)
def rand_2d():
    rows=[]; cur=rng.randint(2,12)
    while cur>0 and len(rows)<12:
        rows.append(cur)
        if rng.random()<0.35: cur=rng.randint(1,cur)
        else: cur=max(1,cur-rng.randint(0,min(2,cur)))
    if len(rows)<2: rows=[2,1]
    return frozenset((j,k) for j in range(len(rows)) for k in range(rows[j]))
best=[]; bad=[]
for trial in range(10000):
    A=rand_2d(); B=rand_2d()
    X=frozenset((0,j,k) for (j,k) in A) | frozenset((i,0,k) for (i,k) in B)
    st=quick_stats(X); m,n1,D,c,greedy,data=st
    if n1!=3 or D==0: continue
    if 4*greedy<2*D:
        L,E=data; vm=exact_vm_from(L,E); marg=4*vm-2*D
        if marg<0:
            bad.append((m,n1,D,c,vm,marg,A,B)); print('BAD',m,n1,D,c,vm,marg); break
        best.append((marg,m,D,c,vm))
print('done bad',len(bad),'tested candidates',len(best),'min',min(best) if best else None)
