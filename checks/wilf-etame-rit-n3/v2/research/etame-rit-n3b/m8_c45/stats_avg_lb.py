import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from collections import Counter,defaultdict
def main(maxm):
    t0=time.time(); bad=defaultdict(int); tot=Counter(); minv=defaultdict(lambda:10**9); ex={}
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        tot[c]+=1
        V,L,E=R.graph_data(X); nV=len(V)
        lbs=[]
        for w in cs:
            B=(w[0]+1)*(w[1]+1)*(w[2]+1)
            LinB=sum(1 for u in L if u[0]<=w[0] and u[1]<=w[1] and u[2]<=w[2])
            lbs.append(B-2+len(L)-LinB)
        # compare sum lbs / c to (nV+c-3)/2 = (m-4)/2
        # need c*sum? 2*sum lbs >= c*(nV+c-3)
        diff=2*sum(lbs)-c*(nV+c-3)
        if diff < minv[c]: minv[c]=diff; ex[c]=(seq,m,len(L),lbs,diff)
        if diff<0: bad[c]+=1
    print('time',time.time()-t0,'tot',tot,'bad avgLB',bad)
    for c in (4,5): print('c',c,'min diff',minv[c],ex[c])
if __name__=='__main__': main(int(sys.argv[1]))
