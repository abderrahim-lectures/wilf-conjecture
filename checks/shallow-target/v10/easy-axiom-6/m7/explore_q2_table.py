from explore_q2 import *

def all_feasible_fast(A,m,eta):
    # use simplified rule: q[0]=0, 0..2, sum eta, for x<y q[y]-q[x]==2 => y-x notin A
    Aset=set(A)
    out=[]
    n=m-1
    def rec(i,left,q):
        if i==m:
            if left==0: out.append(tuple(q))
            return
        rem=m-i
        for val in range(3):
            nl=left-val
            if nl<0 or nl>2*(m-1-i): continue
            ok=True
            # check pairs x<i with q[i]-q[x]==2
            if val==2:
                for x in range(i):
                    if q[x]==0 and (i-x) in Aset:
                        ok=False;break
            q.append(val)
            if ok: rec(i+1,nl,q)
            q.pop()
    rec(1,eta,[0])
    return out

if __name__=='__main__':
    maxred_by={}
    for m in range(4,9):
      for mask in range(1, (1<<(m-1))-1):
        A=[i+1 for i in range(m-1) if mask>>i&1]
        info=semigroup_from_A(m,A)
        if info['e']>=m or info['u']>info['s']: continue
        for eta in range(2,6):
            H=(info['e']+1)*(info['v']+eta-2)+4-4*info['s']+2*info['rho']
            qs=all_feasible_fast(A,m,eta)
            maxred=0; best=None
            for q in qs:
                red,_=red_count(q,A,m)
                if red>maxred: maxred=red;best=q
            d=maxred-info['s']
            key=(eta,H-2,m)
            if d>0:
                maxred_by.setdefault(d,[]).append((m,A,info,eta,H,maxred,best))
    for d in sorted(maxred_by):
        print('red-s =',d,'count',len(maxred_by[d]))
        for item in maxred_by[d][:3]: print(item)
