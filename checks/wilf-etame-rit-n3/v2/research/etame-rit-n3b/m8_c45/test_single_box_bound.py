import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from collections import Counter,defaultdict

def main(maxm):
    t0=time.time(); bad=Counter(); tot=Counter(); examples={}
    marginal_best=defaultdict(lambda:10**9)
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        tot[c]+=1
        V,L,E=R.graph_data(X); nV=len(V)
        # need 2vm >= nV+c-3 -> vm >= ceil(...)
        need=(nV+c-3+1)//2
        best=-1; bw=None
        for w in cs:
            B=1
            for a in w: B*=a+1
            LinB=sum(1 for u in L if all(u[i]<=w[i] for i in range(3)))
            lb=B-2+(len(L)-LinB)
            if lb>best: best=lb; bw=w
        if best<need:
            bad[c]+=1
            if c not in examples: examples[c]=(seq,m,c,nV,len(L),best,need,bw)
        if best-need<marginal_best[c]:
            marginal_best[c]=best-need
    print('time',time.time()-t0,'tot',tot,'bad',bad)
    print('min best-need',dict(marginal_best),'examples',examples)
if __name__=='__main__': main(int(sys.argv[1]))
