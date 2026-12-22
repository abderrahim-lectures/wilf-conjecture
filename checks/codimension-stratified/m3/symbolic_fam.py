from math import gcd
from families import FAM, Eform, build_inv

def lin_nonneg(c1,c0,t0):
    # c1*t+c0 >=0 all t>=t0
    return c1*t0+c0>=0 and c1>=0

def lin_pos(c1,c0,t0):
    # c1*t+c0 >0 all t>=t0
    return c1*t0+c0>0 and c1>=0

def symbolic_check(D, r, P, t0):
    q=lambda t:P*t+r
    # infer linear forms from t=10,11
    h0,tau0,a10,b10=FAM[D](q(10))
    h1,tau1,a11,b11=FAM[D](q(11))
    assert h0==h1 and tau0==tau1
    h,tau=h0,tau0
    a1=a11-a10; a0=a10-10*a1
    b1=b11-b10; b0=b10-10*b1
    # verify q linear
    assert q(10)==P*10+r
    # hypotheses
    assert h>=3 and 0<=tau<h
    for (c1,c0,name) in [(a1,a0,'a'),(b1,b0,'b')]:
        if not lin_nonneg(c1,c0-h,t0): return (False,f'{name}>=h fails')
    if not lin_pos(P*h - a1, h*(r) - tau - a0, t0): return (False,'a<qh-tau fails')
    if not lin_pos(P*h - b1, h*(r) - tau - b0, t0): return (False,'b<qh-tau fails')
    if a1%h!=0 or b1%h!=0: return (False,'slopes not multiple h')
    ar=a0%h; br=b0%h
    if ar==0 or br==0 or ar==br: return (False,'bad residues')
    if gcd(gcd(h,ar),br)!=1: return (False,'not gcd1')
    # words of length <= h-1
    vals={}
    for i in range(h):
        for j in range(h-i):
            if i+j==0: continue
            res=(i*ar+j*br)%h
            v1=i*a1+j*b1; v0=i*a0+j*b0
            vals.setdefault(res,[]).append((v1,v0,i,j))
    if len(vals)<h: return (False,'not all residues reached')
    # minimal word for each residue for all t>=t0
    zlin={}
    for res,ws in vals.items():
        # choose minimizer at large t
        tbig=10**6
        best=min(ws,key=lambda w:(w[0]*tbig+w[1],w[0]+w[1]))
        v1,v0,i,j=best
        for (w1,w0,_,_) in ws:
            # best <= comp: (v1-w1)t+(v0-w0)>=0
            if not lin_nonneg(w1-v1, w0-v0, t0):
                return (False,f'minimality residue {res} fails')
        zlin[res]=(v1,v0,i,j)
    # generators minimal
    if zlin[ar][2:]!=(1,0) or zlin[br][2:]!=(0,1):
        return (False,'generators not minimal')
    # rule out a=r*b or b=r*a (tie in residue, would make a generator decomposable)
    for (x1,x0,y1,y0) in [(a1,a0,b1,b0),(b1,b0,a1,a0)]:
        for rr in range(1, 1000):
            d1=x1-rr*y1; d0=x0-rr*y0
            if d1==0 and d0==0:
                return (False, f'a=r*b identically r={rr}')
            if d1!=0 and (-d0)%d1==0:
                tt=(-d0)//d1
                if tt>=t0:
                    return (False, f'a=r*b at t={tt}, r={rr}')
    # levels
    levlin={}
    Dec=[]
    for res in range(1,h):
        if res==ar or res==br: continue
        v1,v0,_,_=zlin[res]
        # quotient L(t)=v1/h t + v0//h (since v1 multiple h and r fixed)
        assert v1%h==0
        L1=v1//h; L0=v0//h
        # verify v0 = h*L0+res? should be (v0%h)==res; wait v0 mod h = (i*a0+j*b0)%h = res
        # level = L(t)+[res+tau>=h]
        lev1=L1; lev0=L0+(1 if res+tau>=h else 0)
        levlin[res]=(lev1,lev0)
        # Dec condition R(t)= (q+1)h - tau - z = (P*h - v1)t + (h*(r+1)-tau - v0) >0
        R1=P*h - v1; R0=h*(r+1)-tau - v0
        # determine truth for all t>=t0
        val0=R1*t0+R0
        if val0>0 and R1>=0:
            Dec.append(res)
        elif val0<=0 and R1<=0:
            pass
        else:
            return (False,f'Dec condition crosses for res {res}')
    if len(Dec)!=D: return (False,f'D={len(Dec)} != {D}')
    # E(t)=sum(q - lev)=sum((P-lev1)t + (r-lev0))
    E1=sum(P-levlin[res][0] for res in Dec)
    E0=sum(r-levlin[res][1] for res in Dec)
    # compare to Eform[D](P*t+r)
    f1=Eform[D](q(10+1))-Eform[D](q(10))
    f0=Eform[D](q(10))-10*f1
    if (E1,E0)!=(f1,f0): return (False,f'E coeffs {(E1,E0)} vs {(f1,f0)}')
    # also verify at a few t
    for t in [t0,t0+1,t0+2,50,1000]:
        inv=build_inv(h,tau,a1*t+a0,b1*t+b0,q(t))
        E=q(t)*inv['D']-inv['J']
        if inv['n']!=3 or inv['D']!=D or inv['q']!=q(t) or E!=Eform[D](q(t)):
            return (False,f'direct mismatch t={t}')
    return (True,dict(h=h,tau=tau,a=(a1,a0),b=(b1,b0),ar=ar,br=br,
                      E=(E1,E0),Dec=Dec))

if __name__=='__main__':
    P={4:6,5:4,6:12,7:3}
    t0s={4:[1,1,1,1,0,0],5:[4,3,3,4],6:[1,1,1,1,0,0,0,0,0,0,0,0],7:[2,1,1]}
    for D in [4,5,6,7]:
        for r in range(P[D]):
            ok,info=symbolic_check(D,r,P[D],t0s[D][r])
            print(D,r,ok, info if not ok else '')
