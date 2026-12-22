import sys,time
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth
from ns import invariants_from_apery, inv_from_gens_conductor

def check_m(m,q):
    xs=gen_depth(m,q)
    stats={}; bad=[]; nmin=10**9; ex=[]
    for x in xs:
        w=[0]+[i+m*x[i] for i in range(1,m)]
        try: inv=invariants_from_apery(w)
        except AssertionError as e:
            print("ASSERT",m,q,x,e); raise
        P=inv["P"]; c=inv["c"]; rho=inv["rho"]
        lev=lambda z:(z+rho)//m
        bylev={}
        for z in P:
            if z<c and z!=m: bylev.setdefault(lev(z),[]).append(z)
        for j,Q in bylev.items():
            U=inv_from_gens_conductor([z for z in P if z not in Q],c)
            diff=inv["gap"]-U["gap"]
            key=j; st=stats.setdefault(key,[0,10**9,-10**9]); st[0]+=1; st[1]=min(st[1],diff); st[2]=max(st[2],diff)
            if diff<0:
                bad.append((x,j,diff,inv["p"],inv["gap"],U["gap"]))
                if len(bad)<=10: print("BAD",m,q,x,j,diff,inv["p"],inv["gap"],U["gap"],flush=True)
        if inv["gap"]<nmin:
            nmin=inv["gap"]; ex=[(x,inv["p"],inv["gap"])]
    print("m",m,"q",q,"count",len(xs),"min gap",nmin,"stats",stats,"bad",len(bad),flush=True)
    return bad

if __name__=="__main__":
    q=int(sys.argv[1]); mmax=int(sys.argv[2])
    allbad=[]
    for m in range(3,mmax+1):
        allbad+=check_m(m,q)
    print("TOTAL BAD",len(allbad))
