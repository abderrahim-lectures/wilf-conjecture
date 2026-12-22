import bisect,time,sys
src=open('scripts/scan_scaled_bacher.py').read().split("m0=72218181625")[0]
ns={}; exec(src,ns)
xcalc=ns['xcalc']; m0=72218181625; h=16; d0=ns['d0']; q=18; ell=10
def scan_L(L,win):
    cands=[]
    base=L*m0
    for off in range(-win,win+1):
        m=base+off
        if h*L*d0>m-1: continue
        r0=(19*m-1)%16
        # rho values <278: r0+16j; we want min rho>=need
        for j in range(18):
            rho=r0+16*j
            if rho>=278: break
            x=xcalc(m,rho,L)
            if x is None: continue
            need=17700-10*x
            if 1<=need<=rho:
                cands.append((rho,need,m,L,x))
                break  # smallest rho for this m? j increasing; once qualifies stop? need may qualify at later j too but same m; smallest j qualifies first
    cands.sort()
    return cands
for L in [int(a) for a in sys.argv[1:]]:
    t=time.time(); cs=scan_L(L,200000)
    print('L',L,'count',len(cs),'time',round(time.time()-t,2),'best',cs[:10],flush=True)
