import sys, random
sys.path.insert(0,'work')
from eval_semigroup import evaluate_rho

def search(q,a,b,Ms,rhos,trials=200,seed=1):
    rng=random.Random(seed)
    best=(10**9,None)
    levs=[1]*a+[2]*b
    for m in Ms:
        top=m-1
        for rho in rhos:
            if rho>=m: continue
            lo=-rho; hi=m-rho-1
            for t in range(trials):
                # choose offsets
                offs=[]
                for lev in levs:
                    if lev==1: offs.append(rng.randint(1,hi))
                    else: offs.append(rng.randint(lo,hi))
                # ensure distinct mod m and nonzero
                res=[o%m for o in offs]
                if len(set(res))<len(res) or 0 in res: continue
                r=evaluate_rho(m,rho,levs,offs,q)
                if not r.get('valid'): continue
                if r['profile']!=tuple([a+1,b]+[0]*(q-3)): continue
                if r['W0']<best[0]: best=(r['W0'],(m,rho,offs,r['L'],r['dq'],r['pq']))
    return best
if __name__=='__main__':
    q=5; a,b=0,3
    # test some targeted configurations for prof2 at large m small rho
    for m in [100,200,500]:
        for rho in [0,5,10,20,24]:
            levs=[2,2,2]
            hi=m-rho-1; lo=-rho
            # try offsets near top (large), near 0, mixed
            cands=[[hi-2,hi-1,hi],[lo,lo+1,lo+2],[hi,hi-1,lo],[hi,hi-1,1],[1,2,3],[hi-10,hi-5,hi]]
            for offs in cands:
                if len(set(o%m for o in offs))<3 or 0 in [o%m for o in offs]: continue
                try:
                    r=evaluate_rho(m,rho,levs,offs,q)
                except Exception as e:
                    continue
                if r.get('valid') and r['profile']==(1,3,0,0):
                    print('m',m,'rho',rho,'offs',offs,'W0',r['W0'],'p5',r['pq'],'L',r['L'],'dq',r['dq'])
