import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from collections import Counter,defaultdict
def main(maxm):
    t0=time.time(); dist=defaultdict(Counter); tot=Counter(); ex={}
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        tot[c]+=1
        V,L,E=R.graph_data(X); nV=len(V)
        # target rational (nV+c-3)/2; compute 2*bestLB - (nV+c-3)
        best=-1
        for w in cs:
            B=(w[0]+1)*(w[1]+1)*(w[2]+1)
            LinB=sum(1 for u in L if u[0]<=w[0] and u[1]<=w[1] and u[2]<=w[2])
            lb=B-2+len(L)-LinB
            if lb>best: best=lb
        sl=2*best-(nV+c-3)
        dist[c][sl]+=1
        if sl< -4 and len(ex)<5: ex[(c,sl)]=(seq,m,nV,len(L),best)
    print('time',time.time()-t0,'tot',tot)
    for c in (4,5):
        print('c',c,'slack 2*maxLB-(V+c-3) min',min(dist[c]),'hist low',sorted(dist[c].items())[:12])
    print('examples low',ex)
if __name__=='__main__': main(int(sys.argv[1]))
