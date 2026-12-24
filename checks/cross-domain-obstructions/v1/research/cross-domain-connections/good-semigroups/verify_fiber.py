"""Exact checks for fiber-product good semigroups S(T1,T2) = {0} U (T1+ x T2+).
Formulas checked:
  c_S=c1+c2, l=n1+n2-1, g=g1+g2+1, |I_A(S)|=e1+e2,
  W_good = W(T1)+W(T2)+e1(n2-1)+e2(n1-1).
Run: python3 verify_fiber.py
"""
import sys
sys.path.insert(0,'.')
from gs import GoodSemigroup
from tracks import TrackTools

def num_semigroup(gens, B=500):
    S={0}; changed=True
    while changed:
        changed=False
        for x in list(S):
            for g in gens:
                y=x+g
                if y<=B and y not in S:
                    S.add(y); changed=True
    return S

def info(gens):
    S=num_semigroup(gens)
    c=next(x for x in range(1,500) if all(y in S for y in range(x,x+50)))
    L=[x for x in range(c) if x in S]
    n=len(L)
    g=c-n
    # minimal generators (below c; generators >=c never minimal)
    mg=[]
    for x in sorted(S):
        if x==0: continue
        if x>c+50: break
        if not any(y in S and (x-y) in S for y in range(1,x)):
            mg.append(x)
    e=len(mg)
    return dict(S=S,c=c,n=n,g=g,e=e,mg=mg,W=e*n-c)

def prod_semigroup(I1,I2):
    c1,c2=I1['c'],I2['c']
    small={(0,0)}
    for a in I1['S']:
        if a>c1: break
        for b in I2['S']:
            if b>c2: break
            if a>0 and b>0: small.add((a,b))
    small.add((c1,c2))
    return GoodSemigroup(small,(c1,c2))

pairs=[([3,5],[3,5]),([3,5],[2,3]),([4,6,9],[3,5]),([5,6,7],[2,3]),([4,5],[5,7]),([5,6,8,9],[3,4])]
for g1,g2 in pairs:
    I1=info(g1); I2=info(g2)
    S=prod_semigroup(I1,I2)
    assert S.check_good() and S.conductor_is_minimal()[0]
    l,(l1,l2)=S.length(); cS=S.csum(); gS=S.genus()
    TT=TrackTools(S); IA=TT.IA_list
    Wg=(I1['e']+I2['e'])*l-cS
    formula=I1['W']+I2['W']+I1['e']*(I2['n']-1)+I2['e']*(I1['n']-1)
    print("T1=%s T2=%s"%(g1,g2))
    print("  T1: c=%d n=%d g=%d e=%d W=%d ; T2: c=%d n=%d g=%d e=%d W=%d"%(
        I1['c'],I1['n'],I1['g'],I1['e'],I1['W'],I2['c'],I2['n'],I2['g'],I2['e'],I2['W']))
    print("  S: c=%s c_S=%d l=%d=(%d,%d) g=%d |I_A|=%d"%(S.c,cS,l,l1,l2,gS,len(IA)))
    print("  W_good=%d  formula=%d  match=%s"%(Wg,formula,Wg==formula))
    assert cS==I1['c']+I2['c']
    assert l==I1['n']+I2['n']-1
    assert gS==I1['g']+I2['g']+1
    assert len(IA)==I1['e']+I2['e']
    assert Wg==formula
print("All fiber-product checks passed.")
