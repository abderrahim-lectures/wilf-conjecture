#!/usr/bin/env python3
"""Exact infinite family of LB2-geo counterexamples (c=5).

For the base antichain B = [(5,4,9),(5,9,4),(6,11,2),(9,5,5),(14,3,4)] and
even dilation t=2s (s>=1), every box appearing in the LB2 formula has
endpoints that are integer multiples of s.  Hence the size m(2s) and each
LB2_{ij}(2s) are exact integer polynomials in s of degree at most 3.
We compute these polynomials by exact inclusion-exclusion and check that,
for every ordered pair i!=j, the deficit polynomial
D_{ij}(s) = 2*LB2_{ij}(2s) - (m(2s)-4)
has only negative coefficients after the substitution s=u+2.  Therefore
D_{ij}(s)<0 for all integers s>=2 and all 20 ordered pairs, giving
infinitely many counterexamples to LB2-geo (already at s=2, t=4).
All arithmetic is exact integer arithmetic; no floating point is used.
"""
import json

BASE=[(5,4,9),(5,9,4),(6,11,2),(9,5,5),(14,3,4)]

# ---------- exact integer polynomials in s, degree <=3 ----------
def pzero(): return [0]
def pclean(p):
    p=list(p)
    while len(p)>1 and p[-1]==0: p.pop()
    return p
def padd(a,b):
    n=max(len(a),len(b)); out=[0]*n
    for i in range(len(a)): out[i]+=a[i]
    for i in range(len(b)): out[i]+=b[i]
    return pclean(out)
def psub(a,b): return padd(a,[-x for x in b])
def pscale(a,c): return pclean([c*x for x in a])
def pmul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return pclean(out)
def plin(a): return pclean([1,a])  # 1 + a*s
def peval(p,s):
    v=0
    for c in reversed(p): v=v*s+c
    return v
def pcompose_shift(p,shift):
    # p(s+shift)
    out=[0]
    sp=[1]
    for c in p:
        out=padd(out,pscale(sp,c))
        sp=pmul(sp,[shift,1])
    return pclean(out)

# ---------- exact box unions with endpoints = coeff*s ----------
def coeff_vol(l,u):
    # volume polynomial of inclusive box [l*s,u*s], l,u integer 3-vectors coeffs
    for t in range(3):
        if l[t]>u[t]: return [0]
    p=[1]
    for t in range(3):
        p=pmul(p,plin(u[t]-l[t]))
    return p

def coeff_inter(boxes):
    l=[max(b[0][t] for b in boxes) for t in range(3)]
    u=[min(b[1][t] for b in boxes) for t in range(3)]
    if any(l[t]>u[t] for t in range(3)): return None
    return (tuple(l),tuple(u))

def coeff_union(boxes):
    bs=[]; seen=set()
    for l,u in boxes:
        l=tuple(max(0,x) for x in l); u=tuple(u)
        if any(l[t]>u[t] for t in range(3)): continue
        if (l,u) in seen: continue
        seen.add((l,u)); bs.append((l,u))
    tot=[0]; n=len(bs)
    for mask in range(1,1<<n):
        sub=[bs[i] for i in range(n) if (mask>>i)&1]
        it=coeff_inter(sub)
        if it is None: continue
        p=coeff_vol(*it)
        if len(sub)%2==1: tot=padd(tot,p)
        else: tot=psub(tot,p)
    return pclean(tot)

# ---------- integer box union for cross-check ----------
def int_vol(l,u):
    v=1
    for t in range(3):
        a=max(0,l[t]); b=u[t]
        if b<a: return 0
        v*=b-a+1
    return v
def int_inter(boxes):
    l=[max(b[0][t] for b in boxes) for t in range(3)]
    u=[min(b[1][t] for b in boxes) for t in range(3)]
    if any(l[t]>u[t] for t in range(3)): return None
    return (tuple(l),tuple(u))
def int_union(boxes):
    bs=[]; seen=set()
    for l,u in boxes:
        l=tuple(max(0,x) for x in l); u=tuple(u)
        if any(l[t]>u[t] for t in range(3)): continue
        if (l,u) in seen: continue
        seen.add((l,u)); bs.append((l,u))
    tot=0; n=len(bs)
    for mask in range(1,1<<n):
        sub=[bs[i] for i in range(n) if (mask>>i)&1]
        it=int_inter(sub)
        if it is None: continue
        v=int_vol(*it)
        tot += v if len(sub)%2==1 else -v
    return tot

def polys_for_even_scale(base):
    c=len(base)
    def bbox(w,factor): return ((0,0,0),tuple(factor*x for x in w))
    m_poly=coeff_union([bbox(w,2) for w in base])
    Lboxes=[bbox(w,1) for w in base]
    Lvol=coeff_union(Lboxes)
    lp={}
    for i,w in enumerate(base):
        bi=bbox(w,2)
        ints=[]
        for h in Lboxes:
            it=coeff_inter([h,bi])
            if it is not None: ints.append(it)
        Lcap=coeff_union(ints)
        Vbi=coeff_vol((0,0,0),tuple(2*x for x in w))
        basep=padd(psub(Vbi,[2]),psub(Lvol,Lcap))
        for j,v in enumerate(base):
            if i==j: continue
            bj=bbox(v,2)
            # obs: B_i, reflection of B_i about w_j, and L boxes
            obs=[bi,
                 (tuple(max(0,2*(v[t]-w[t])) for t in range(3)),tuple(2*x for x in v))]
            obs += Lboxes
            ints2=[]
            for ob in obs:
                it=coeff_inter([bj,ob])
                if it is not None: ints2.append(it)
            E=psub(Vbi if False else coeff_vol((0,0,0),tuple(2*x for x in v)), coeff_union(ints2))
            lp[(i,j)]=padd(basep,E)
    return m_poly,lp

def int_LB2_table(num_corners):
    c=len(num_corners)
    B=lambda w: ((0,0,0),tuple(w))
    m=int_union([B(w) for w in num_corners])
    Lboxes=[B((w[0]//2,w[1]//2,w[2]//2)) for w in num_corners]
    Lvol=int_union(Lboxes)
    vals={}
    for i,w in enumerate(num_corners):
        bi=B(w); ints=[]
        for h in Lboxes:
            it=int_inter([h,bi])
            if it is not None: ints.append(it)
        Lcap=int_union(ints)
        base=int_vol((0,0,0),tuple(w))-2+Lvol-Lcap
        for j,v in enumerate(num_corners):
            if i==j: continue
            bj=B(v)
            obs=[bi,(tuple(v[t]-w[t] for t in range(3)),tuple(v))]+Lboxes
            ints2=[]
            for ob in obs:
                it=int_inter([bj,ob])
                if it is not None: ints2.append(it)
            E=int_vol((0,0,0),tuple(v))-int_union(ints2)
            vals[(i,j)]=base+E
    return m,vals

def main():
    print('=== INFINITE EVEN-DILATION FAMILY OF LB2-geo COUNTEREXAMPLES ===')
    print('base corners:',BASE)
    m_poly,lp=polys_for_even_scale(BASE)
    print('m(2s) =',m_poly)
    assert m_poly==[1,68,968,3816]
    # cross-check polynomial evaluation against independent integer computation at s=1,2
    for s in (1,2):
        cs=[tuple(2*s*x for x in w) for w in BASE]
        m_int,vals_int=int_LB2_table(cs)
        assert peval(m_poly,s)==m_int, (s,peval(m_poly,s),m_int)
        for k,p in lp.items():
            assert peval(p,s)==vals_int[k], (s,k,peval(p,s),vals_int[k])
    print('cross-check: polynomial evaluation matches independent integer LB2 computation at s=1,2')
    print('s=1: m=%d, max LB2=%d, deficit=%d (still >=0)'%(
        peval(m_poly,1),max(peval(p,1) for p in lp.values()),
        2*max(peval(p,1) for p in lp.values())-(peval(m_poly,1)-4)))
    print('s=2: m=%d, max LB2=%d, deficit=%d'%(
        peval(m_poly,2),max(peval(p,2) for p in lp.values()),
        2*max(peval(p,2) for p in lp.values())-(peval(m_poly,2)-4)))
    # check every pair deficit polynomial is strictly negative for s>=2
    summary={}
    for k,p in sorted(lp.items()):
        D=psub(pscale(p,2),psub(m_poly,[4]))
        # substitute s = u+2; verify all coefficients <= -1 (strict negative for u>=0)
        Du=pcompose_shift(D,2)
        assert all(c<=-1 for c in Du), (k,D,Du)
        summary['%d,%d'%k]=D
    print('For all 20 ordered pairs i!=j, D_{ij}(s)=2*LB2_{ij}(2s)-(m(2s)-4)')
    print('has all strictly negative coefficients in u=s-2, hence D_{ij}(s)<0 for all s>=2.')
    # print a few representatives
    for k in [(0,2),(2,0),(2,3),(3,2),(2,4)]:
        print('  D_%s(s) ='%str(k),summary['%d,%d'%k])
    # At s=2 report which pair maximises
    s=2
    vals={k:peval(p,s) for k,p in lp.items()}
    mx=max(vals.values())
    mxpairs=[k for k,v in vals.items() if v==mx]
    Dmx=2*mx-(peval(m_poly,s)-4)
    print('At s=2 (t=4): m=%d, max LB2=%d attained at %s, deficit=%d < 0'%(
        peval(m_poly,s),mx,mxpairs,Dmx))
    assert Dmx==-217
    cert={'base_corners':[list(w) for w in BASE],
          'm_poly_coeffs_low_to_high':m_poly,
          'LB2_polys':{'%d,%d'%k:lp[k] for k in sorted(lp)},
          'deficit_polys':summary,
          'all_deficits_negative_for_s_ge_2':True,
          's2_max_LB2':mx,'s2_m':peval(m_poly,2),'s2_deficit':Dmx}
    with open('scaling_family.json','w') as f:
        json.dump(cert,f,sort_keys=True,indent=1)
    print('wrote scaling_family.json')
    print('ALL SCALING-FAMILY CHECKS PASSED')

if __name__=='__main__':
    main()
