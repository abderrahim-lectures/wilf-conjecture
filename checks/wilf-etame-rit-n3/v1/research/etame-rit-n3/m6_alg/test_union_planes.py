import sys,random,time
sys.path.insert(0,'.')
from flip_search import quick_stats, exact_vm_from
rng=random.Random(1)
def rand_2d():
    # random partition (row widths h_j nonincreasing) with max degree up to ~10
    rows=[]; cur=rng.randint(1,12)
    while cur>0 and len(rows)<12:
        rows.append(cur)
        if rng.random()<0.35: cur=rng.randint(0,cur)
        else: cur=cur-rng.randint(0,min(2,cur))
    # shape in (j,k): row index j? rows are widths in i? build X={(i,j,0)?}
    # columns j=0..len(rows)-1 have height rows[j]
    return frozenset((j,k) for j in range(len(rows)) for k in range(rows[j]))
best=[]; bad=[]
for trial in range(5000):
    A=rand_2d(); B=rand_2d()
    # X = A x {0} (coordinates x,z?) union B x {0} in other plane
    X=frozenset((0,j,k) for (j,k) in A) | frozenset((i,0,k) for (i,k) in B)
    # ensure all e_i present? Downset yes. Shared k-axis: A rows j index? Here A coords (j,k) with j range; shared k-axis k values from A and B intersection? Wait A elements (0,j,k), B (i,0,k): intersection (0,0,k) belongs if k<=rowsA[0] and k<=rowsB[0]. Union is downset only if A,B both downsets: yes. Missing xy monomial in X always.
    st=quick_stats(X); m,n1,D,c,greedy,data=st
    if D==0: continue
    if (n1+1)*greedy<2*D:
        L,E=data; vm=exact_vm_from(L,E); marg=(n1+1)*vm-2*D
        if marg<0:
            bad.append((m,n1,D,c,vm,marg,A,B)); print('BAD',m,n1,D,c,vm,marg); break
        best.append((marg,m))
print('done bad',len(bad),'best min',min(best) if best else None)
