"""Exact exploration of q=2 q-vectors and red; integer only."""
from itertools import combinations, product

def semigroup_from_A(m,A):
    A=set(A)
    k=[0]+[1 if r in A else 2 for r in range(1,m)]
    # compute s = ((A+A) mod below m) \ A
    R=set()
    for a in A:
        for b in A:
            sm=a+b
            if sm<m and sm not in A:
                R.add(sm)
    s=len(R); e=m-s
    # b, rho
    B=[r for r in range(1,m) if r not in A]
    b=max(B) if B else 0
    rho=m-1-b
    u=len(A); v=u-rho
    return dict(m=m,A=A,k=k,R=R,s=s,e=e,b=b,rho=rho,u=u,v=v)

def feasible_q(q,A,m):
    # q0=0, entries 0..2, closure simplified
    if q[0]!=0 or any(x<0 or x>2 for x in q): return False
    # exact general closure
    for a in range(m):
        for b in range(m):
            j=(a-b)%m
            if j==0: continue
            kk=1 if j in A else 2
            ind=1 if a<b else 0
            if q[b] >= q[a]-kk-ind: pass
            else: return False
    return True

def red_count(q,A,m):
    red=0
    reds=[]
    for x in range(m):
        ok=False
        for y in range(m):
            if y==x: continue
            j=(y-x)%m
            kk=1 if j in A else 2
            ind=1 if y<x else 0
            if q[y]-q[x]==kk+ind:
                ok=True; break
        if ok:
            red+=1; reds.append(x)
    return red,reds

def enumerate_feasible_sum(A,m,eta):
    # entries q_1..q_{m-1} in {0,1,2}, q0=0, sum eta
    out=[]
    n=m-1
    def rec(i,left,q):
        if i==n+1:
            if left==0:
                if feasible_q(q,A,m): out.append(tuple(q))
            return
        # crude bounds remaining
        rem=n-i+1
        for val in range(0,3):
            if left-val<0 or left-val>2*(rem-1): continue
            q.append(val); rec(i+1,left-val,q); q.pop()
    rec(1,eta,[0])
    return out

if __name__=='__main__':
    # small sanity and table
    for m in range(4,10):
        best={}
        for mask in range(1,1<<(m-1)): # exclude A empty maybe
            A=[i+1 for i in range(m-1) if mask>>i&1]
            if len(A)==m-1: continue
            info=semigroup_from_A(m,A)
            if info['e']>=m: continue
            if not (info['u']<=info['s']): continue
            for eta in range(2,7):
                H=(info['e']+1)*(info['v']+eta-2)+4-4*info['s']+2*info['rho']
                if H>2: continue
                for q in enumerate_feasible_sum(A,m,eta):
                    red,_=red_count(q,A,m)
                    if red>info['s']:
                        print('VIOLATION?',m,A,info,'eta',eta,'H',H,'q',q,'red',red)
                        raise SystemExit
                # track min H and maxred maybe
        print('m',m,'done')
