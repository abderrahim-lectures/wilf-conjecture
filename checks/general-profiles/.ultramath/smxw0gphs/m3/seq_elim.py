from math import comb
from explore import gen_kunz_max, inv_from_kunz, Phi
from analyze import inv_from_membership, delete_generators

def seq_elim(inv,Q=6):
    cur=inv
    out=[]
    # eliminate top occupied layers down to level1
    for t in range(Q-1,1,-1):
        p=cur['p']
        if all(p[j]==0 for j in range(t,Q)):
            continue
        # delete generators with level >=t: keep p < t*m-rho? levels I_j start jm-rho, so keep p < t*m-rho
        rho=cur['rho']; m=cur['m']
        nxt=delete_generators(cur, lambda z, t=t, rho=rho, m=m: z < t*m-rho)
        n_old=cur['n']; n_new=nxt['n']
        res=(cur['W0']-nxt['W0']) + Phi(Q,n_new)-Phi(Q,n_old)
        out.append((t,cur['p'][1:Q],nxt['p'][1:Q],n_old-n_new,res,cur['W0']-Phi(Q,n_old),nxt['W0']-Phi(Q,n_new)))
        cur=nxt
    return out

if __name__=='__main__':
    import sys
    maxm=int(sys.argv[1]) if len(sys.argv)>1 else 8
    Q=int(sys.argv[2]) if len(sys.argv)>2 else 6
    mins={}
    bad=[]
    total=0
    for m in range(2,maxm+1):
        for x in gen_kunz_max(m,Q):
            inv=inv_from_kunz(x,m,Q)
            if inv['q']!=Q: continue
            total+=1
            seq=seq_elim(inv,Q)
            for step in seq:
                t=step[0]; res=step[4]
                if t not in mins or res<mins[t][0]:
                    mins[t]=(res,m,x,inv['p'][1:Q],step)
                if res<0: bad.append((res,m,x,inv['p'][1:Q],step))
        print('done m',m,'total',total,'bad',len(bad))
    print('mins per t')
    for t in sorted(mins): print(t,mins[t])
    print('bad sample')
    for z in sorted(bad)[:30]: print(z)
