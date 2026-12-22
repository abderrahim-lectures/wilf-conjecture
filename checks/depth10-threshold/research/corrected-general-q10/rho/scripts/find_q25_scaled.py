import bisect,time,sys
src=open('scripts/bacher_probe_q25.py').read().split("if __name__")[0]
ns={}; exec(src,ns)
xcalc=ns['xcalc']; d0=ns['d0']
mbase=int(183.5*d0)
def xm(m,L):
    r0=(26*m-1)%23
    rho=r0 if r0>0 else 23
    return xcalc(m,rho,L),rho
for L in [1,10,100,1000,10000]:
    m=mbase*L
    x,rho=xm(m,L)
    print('L',L,'m',m,'x',x,'rho',rho,flush=True)
