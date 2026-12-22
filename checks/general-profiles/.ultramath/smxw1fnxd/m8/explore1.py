import itertools, time, json
from semigroup_tools import kunz_valid, compute_kunz, phi

def enumerate_kunz(m, maxq):
    # x_i in 1..maxq
    # prune using Kunz inequalities incrementally maybe; simple product for small
    cnt=0; valid=0
    best={}  # (q,n)-> (slack, x)
    worst_general={}
    for x in itertools.product(range(1, maxq+1), repeat=m-1):
        cnt+=1
        if not kunz_valid(x, m):
            continue
        valid+=1
        r = compute_kunz(x)
        key=(r['q'], r['n'])
        sl=r['slack']
        if key not in best or sl<best[key][0]:
            best[key]=(sl,x,r['prof'],r['W0'],r['Lsize'],r['dq'],r['rho'],r['p_q'])
    return cnt, valid, best

if __name__=='__main__':
    for m in range(2,8):
        t=time.time(); cnt,valid,best=enumerate_kunz(m, 7)
        print('m',m,'cnt',cnt,'valid',valid,'time',round(time.time()-t,2))
        # print minima for q>=5
        for key in sorted(best):
            q,n=key
            if q>=5 and q<=7:
                sl,x,prof,W0,Ls,dq,rho,pq=best[key]
                print('  ',key,'slack',sl,'x',x,'prof',prof,'W0',W0,'|L|',Ls,'dq',dq,'rho',rho,'pq',pq)
