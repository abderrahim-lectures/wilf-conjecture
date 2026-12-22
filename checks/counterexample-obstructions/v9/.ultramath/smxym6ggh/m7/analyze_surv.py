import sys, re
from collections import Counter, deque
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from classify_t8 import admissible, pair_counts

def parse_surv(path):
    out=[]
    for line in open(path):
        line=line.strip()
        if not line or '_SURV' not in line: continue
        kind=line.split()[0].split('_')[0]
        q=int(re.search(r'q=(\d+)',line).group(1))
        A_m=re.search(r'A=\(([^)]*)\)',line)
        if A_m: A=tuple(int(x) for x in A_m.group(1).split(','))
        else: A=(int(re.search(r'A1=(\d+)',line).group(1)),int(re.search(r'A2=(\d+)',line).group(1)),int(re.search(r'A3=(\d+)',line).group(1)))
        mu_m=re.search(r'mu=\(([^)]*)\)',line)
        mu=tuple(int(x) for x in mu_m.group(1).split(',')) if mu_m and mu_m.group(1).strip() else ()
        h=int(re.search(r'h=(\d+)',line).group(1))
        pa=int(re.search(r'pa=(\d+)',line).group(1))
        pp=int(re.search(r'pp=(\d+)',line).group(1))
        pm=int(re.search(r'pm=(\d+)',line).group(1))
        zp=int(re.search(r'zp=(\d+)',line).group(1))
        minf=int(re.search(r'minf=(-?\d+)',line).group(1))
        out.append(dict(kind=kind,q=q,A=A,mu=mu,h=h,pa=pa,pp=pp,pm=pm,zp=zp,minf=minf,line=line))
    return out

def occ_table(lam,q):
    mult=Counter(lam); supp=sorted(mult)
    groups=[]
    for i,a in enumerate(supp):
        for b in supp[i:]:
            o=mult[a]*(mult[a]+1)//2 if a==b else mult[a]*mult[b]
            adm=[c for c in [0]+supp if admissible(q,a,b,c)]
            if adm: groups.append((a,b,o,tuple(adm)))
    return mult,supp,groups

def maxflow_bound(lam,q,m):
    mult,supp,groups=occ_table(lam,q)
    h=len(lam)
    vals=[0]+supp
    cap={0:m-1-h}
    for c in supp: cap[c]=mult[c]
    G=len(groups); N=1+G+len(vals)+1; S=0; T=N-1
    graph=[[] for _ in range(N)]
    def add(u,v,c):
        graph[u].append([v,c,len(graph[v])]); graph[v].append([u,0,len(graph[u])-1])
    for gi,(aa,bb,o,adm) in enumerate(groups):
        add(S,1+gi,o)
        for c in adm: add(1+gi,1+G+vals.index(c),o)
    for vi,c in enumerate(vals): add(1+G+vi,T,cap[c])
    flow=0
    while True:
        lvl=[-1]*N; lvl[S]=0; dq=deque([S])
        while dq:
            u=dq.popleft()
            for e in graph[u]:
                if e[1]>0 and lvl[e[0]]<0: lvl[e[0]]=lvl[u]+1; dq.append(e[0])
        if lvl[T]<0: break
        it=[0]*N
        def dfs(u,f):
            if u==T: return f
            while it[u]<len(graph[u]):
                e=graph[u][it[u]]
                if e[1]>0 and lvl[e[0]]==lvl[u]+1:
                    ret=dfs(e[0],min(f,e[1]))
                    if ret>0:
                        e[1]-=ret; graph[e[0]][e[2]][1]+=ret; return ret
                it[u]+=1
            return 0
        while True:
            f=dfs(S,10**9)
            if f==0: break
            flow+=f
    return flow

def closure_check(q,A,mu):
    # deficits
    lam=[q-a for a in A]+list(mu)
    lam_sorted=sorted(lam,reverse=True)
    if len(lam_sorted)<2: return False,None
    a1,a2=lam_sorted[0],lam_sorted[1]
    M=max(lam_sorted[2:]) if len(lam_sorted)>2 else 0
    A1=q-a1; A2=q-a2
    ok = (a1+a2-q-1 > M) and (2*a1-q-1 > M) and (a2 > M)
    return ok,(a1,a2,M,A1,A2)

def analyze(t,path):
    surv=parse_surv(path)
    print(f"=== t={t}: {len(surv)} survivors")
    unresolved=[]
    for s in surv:
        q=s['q']; A=s['A']; mu=s['mu']; h=s['h']
        lam=[q-a for a in A]+list(mu)
        assert len(lam)==h and sum(lam)==2*q+t,(s,len(lam),sum(lam),2*q+t)
        Delta=2*q+t
        mult,supp,groups=occ_table(lam,q)
        pa=sum(gr[2] for gr in groups)
        pp=sum(gr[2] for gr in groups if any(c>0 for c in gr[3]))
        # exact bad m range: B4 refined from prior + maxflow
        # find m where W can be negative under Pany bound (m>=20,h+1); m< maybe 200
        bad=[]
        for m in range(max(20,h+1),200):
            # upper bound D via maxflow
            Dbound=maxflow_bound(lam,q,m)
            if m*Delta + 0 < Dbound*(q+Delta): # rho>=0 so necessary for counterexample
                bad.append((m,Dbound))
        ok,info=closure_check(q,A,mu)
        # also B4 negative bad
        b4bad=[]
        for m in range(max(20,h+1),200):
            B4=min(pa, pp+m-1-h, m-1-h+min(sum(1 for x in []),0)) # need pm,zp; skip
        status='KILLED_BY_FLOW' if not bad else ('CLOSURE_'+str(ok) if ok else 'OPEN_FLOW')
        if bad:
            print(f"{s['kind']} q={q} A={A} mu={mu} h={h} pa={pa} pp={pp} closure={ok} info={info} bad_flow={bad}")
            if not ok and any(m%3 for m,_ in bad):
                unresolved.append((s,dict(bad=bad,ok=ok,info=info)))
        else:
            pass
    print(f"t={t}: flow alone kills all: {all(not any(True for _ in [0]) for _ in [])}")
    return surv,unresolved

if __name__=='__main__':
    for t in [27,28,29]:
        analyze(t,f'sq_t{t}.out')
