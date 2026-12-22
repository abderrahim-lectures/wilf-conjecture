from math import comb, ceil

def paircap(alpha, q):
    # max number unordered pairs (with repetition) of nonzero Apery elements in levels <=q-1 with level sum in {q-1,q,q+1}
    tot=0
    for i in range(1,q):
        for j in range(i,q):
            if abs(i+j-q)<=1:
                if i==j: tot += alpha[i-1]*(alpha[i-1]+1)//2
                else: tot += alpha[i-1]*alpha[j-1]
    return tot

def feasible(alpha, q, n=5):
    # alpha list length q-1
    if alpha[0]>4: return None
    D=sum(alpha)-4
    if D<0: return None
    H=n+D
    delta=sum((q-1-i)*alpha[i-1] for i in range(1,q-1))  # i=1..q-2
    # p_q=0 criterion
    A0=(q-n)*D + q*0 - n*(n-1+delta)  # wait alpha_q variable! handle below
    return D,H,delta

# search alpha with alpha_q variable. criterion involves alpha_q linearly.
# For given alpha (levels 1..q-1), D, H, delta fixed. Need integer m_q=alpha_q>=1 satisfying:
# A0=(q-5)D + q*m_q -5(4+delta) >=1
# A0>B0 where B0=(q-1)D -(5+m_q)*delta
# B0 <= m0-1 = 5+D+m_q-1
# m_q <= paircap(alpha,q)
# also W<0 criterion (rho >=0) all included.
# Also m>=20 known exclusion maybe optionally.
def feasible_alpha(alpha,q,n=5,use_m20=False):
    if alpha[0]>4: return None
    D=sum(alpha)-4
    if D<0: return None
    H=n+D
    delta=sum((q-1-i)*alpha[i-1] for i in range(1,q-1))
    P=paircap(alpha,q)
    # A0 = (q-5)D + q*aq -5(4+delta)
    # B0 = (q-1)D - (5+aq)*delta
    res=[]
    for aq in range(1,P+1):
        A0=(q-n)*D + q*aq - n*(n-1+delta)
        B0=(q-1)*D - (n+aq)*delta
        m0=H+aq
        if use_m20 and m0<20: continue
        if A0>=1 and A0>B0 and B0<=m0-1:
            res.append((aq,A0,B0,m0))
    return (D,H,delta,P,res) if res else None

# generate alpha vectors with sum <= some cap for small q
from itertools import product
for q in range(5,10):
    found=[]
    # brute force sum <= Smax
    Smax=25
    def gen(pos, rem, cur):
        if pos==q-2:
            # last coordinate alpha_{q-1} from 0..rem
            for v in range(rem+1):
                yield cur+[v]
            return
        for v in range(rem+1):
            yield from gen(pos+1, rem-v, cur+[v])
    # alpha_1 <=4
    count=0
    for a1 in range(0,min(4,Smax)+1):
        for rest in gen(0,Smax-a1,[]):
            alpha=[a1]+rest
            if sum(alpha)<4: continue
            count+=1
            r=feasible_alpha(alpha,q)
            if r:
                found.append((alpha,r))
    print('q',q,'tested',count,'feasible',len(found))
    for x in found[:10]:
        print('  ',x)
