import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from collections import Counter,defaultdict
def union_size(corners):
    # explicit downset union maybe cache/implicit; use inclusion-exclusion
    n=len(corners); tot=0
    for mask in range(1,1<<n):
        ms=[corners[i] for i in range(n) if mask>>i&1]
        mn=(min(w[0] for w in ms),min(w[1] for w in ms),min(w[2] for w in ms))
        v=(mn[0]+1)*(mn[1]+1)*(mn[2]+1)
        tot += v if len(ms)%2==1 else -v
    return tot
def main(maxm):
    t0=time.time(); bad=defaultdict(int); tot=Counter(); minv=defaultdict(lambda:10**9); ex={}
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        tot[c]+=1
        V,L,E=R.graph_data(X); nV=len(V)
        # LB_X(w)
        best=-10**9
        for idx,w in enumerate(cs):
            B=(w[0]+1)*(w[1]+1)*(w[2]+1)
            LinB=sum(1 for u in L if u[0]<=w[0] and u[1]<=w[1] and u[2]<=w[2])
            LB=B-2+len(L)-LinB
            Xprime=[cs[j] for j in range(c) if j!=idx]
            mprime=union_size(Xprime)
            Vprime=mprime-1-(c-1) # =mprime-c
            # for c=4, cov_W=V'/2; for c=5 cov=(V'+2)/2
            bonus=0 if c==4 else 2
            # condition Vprime+bonus + 2*LB >= 2*(m-4)
            val=Vprime+bonus+2*LB - 2*(m-4)
            if val>best: best=val
        if best<minv[c]: minv[c]=best; ex[c]=(seq,m,len(L),best)
        if best<0: bad[c]+=1
    print('time',time.time()-t0,'tot',tot,'bad',bad)
    for c in (4,5): print('c',c,'min val',minv[c],ex[c])
if __name__=='__main__': main(int(sys.argv[1]))
