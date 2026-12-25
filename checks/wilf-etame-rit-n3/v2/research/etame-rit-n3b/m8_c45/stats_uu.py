import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from collections import Counter,defaultdict
def main(maxm):
    t0=time.time(); stats=defaultdict(lambda:[0,0,0]) # noUU count,max UL ratio as (U)/(L) rational? store U*?; 
    maxratio=defaultdict(lambda:(-1,None)); examples=defaultdict(list)
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        V,L,E=R.graph_data(X)
        U=V-L
        # H edges
        H=set()
        for w in cs:
            for u in V:
                if all(u[i]<=w[i] for i in range(3)) and u!=w:
                    v=tuple(w[i]-u[i] for i in range(3))
                    if u<v: H.add((u,v))
                    elif v<u: H.add((v,u))
        hasUU=any(u in U and v in U for u,v in H)
        if not hasUU:
            stats[c][0]+=1
            if len(L)>0:
                key=(len(U)*100)//len(L)
                if key>maxratio[c][0]: maxratio[c]=(key,(seq,m,len(U),len(L),len(V)))
            else:
                examples[c].append((seq,m,len(U),0))
    print('time',time.time()-t0)
    for c in (4,5):
        print('c',c,'noUU count',stats[c][0],'max U/L*100',maxratio[c])
        if examples[c]: print(' L=0 examples',examples[c][:3])
if __name__=='__main__': main(int(sys.argv[1]))
