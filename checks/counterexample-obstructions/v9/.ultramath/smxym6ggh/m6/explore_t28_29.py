import re, sys
from collections import Counter, deque
import audit_t27_shapes as A

def parse(path):
    rows=[]
    for line in open(path):
        line=line.strip()
        if '_SURV ' not in line: continue
        kind=line.split()[0]
        q=int(re.search(r'q=(\d+)',line).group(1))
        Am=re.search(r'A=\(([^)]*)\)',line)
        if Am: As=tuple(int(x) for x in Am.group(1).split(','))
        else: As=tuple(int(re.search(r'A%d=(\d+)'%i,line).group(1)) for i in (1,2,3))
        mum=re.search(r'mu=\(([^)]*)\)',line)
        mu=tuple(int(x) for x in mum.group(1).split(',')) if mum and mum.group(1).strip() else ()
        h=int(re.search(r'h=(\d+)',line).group(1))
        pa=int(re.search(r'pa=(\d+)',line).group(1))
        pp=int(re.search(r'pp=(\d+)',line).group(1))
        pm=int(re.search(r'pm=(\d+)',line).group(1))
        zp=int(re.search(r'zp=(\d+)',line).group(1))
        mn=int(re.search(r'minf=(-?\d+)',line).group(1))
        rows.append((kind,q,As,mu,dict(h=h,pa=pa,pp=pp,pm=pm,zp=zp,minf=mn)))
    return rows

def closure_check(q,As,mu):
    deficits=[q-a for a in As]+list(mu)
    n=len(deficits)
    for i in range(n):
        for j in range(i+1,n):
            a1=max(deficits[i],deficits[j]); a2=min(deficits[i],deficits[j])
            A1=q-a1; A2=q-a2
            if A1>A2: continue
            M=max([deficits[k] for k in range(n) if k not in (i,j)])
            if q-A1-A2-1>M and q-2*A1-1>M:
                return dict(A1=A1,A2=A2,M=M,a1=a1,a2=a2)
    return None

def bad_m(q,t,info,mrange=range(20,200)):
    D=2*q+t
    out=[]
    for m in mrange:
        B=A.B4(q,m,info)
        if m*D-B*(q+D)<0: out.append((m,B,m*D-B*(q+D)))
    return out

def max_matching(info,m):
    h=info['h']; mult=info['mult']; zslots=max(0,m-1-h)
    vals=['zero']+[c for c in sorted(mult) if c>0]
    caps=[zslots]+[mult[c] for c in sorted(mult) if c>0]
    pair_types=[]
    for p in info['pairs']:
        if p['targets']: pair_types.append((p['occ'], list(p['targets'])))
    N=len(pair_types)+len(vals)+2; S=N-2; T=N-1
    g=[{} for _ in range(N)]
    def add(u,v,c):
        g[u][v]=g[u].get(v,0)+c
        g[v].setdefault(u,0)
    for i,(occ,targets) in enumerate(pair_types):
        add(S,i,occ)
        for tv in targets:
            key='zero' if tv==0 else tv
            if key in vals:
                add(i,len(pair_types)+vals.index(key),occ)
    for j,c in enumerate(caps):
        if c>0: add(len(pair_types)+j,T,c)
    flow=0
    while True:
        parent={S:None}; dq=deque([S])
        while dq and T not in parent:
            u=dq.popleft()
            for v,c in g[u].items():
                if c>0 and v not in parent:
                    parent[v]=u; dq.append(v)
        if T not in parent: break
        b=10**9; v=T
        while v!=S:
            u=parent[v]; b=min(b,g[u][v]); v=u
        v=T
        while v!=S:
            u=parent[v]; g[u][v]-=b; g[v][u]+=b; v=u
        flow+=b
    return flow

if __name__ == '__main__':
    for t in (28,29):
        print("##### t=",t)
        rows=parse(f'../m7/sq_t{t}.out')
        for kind,q,As,mu,exp in rows:
            info=A.analyse_partition(q,As,mu)
            vals=dict(h=info['h'],pa=info['Pany'],pp=info['Ppos'],pm=info['pos_mult'],zp=info['Zpos'],minf=exp['minf'])
            # check expected first five
            for k in ('h','pa','pp','pm','zp'):
                assert vals[k]==exp[k],(kind,q,As,mu,k,vals[k],exp[k])
            cl=closure_check(q,As,mu)
            bm=bad_m(q,t,info)
            mbad=[x for x,_,_ in bm]
            interesting=[x for x in mbad if (cl is None or x%3==0)]
            okkill=[]
            for m in interesting:
                dm=max_matching(info,m)
                D=2*q+t
                val=m*D-dm*(q+D)
                okkill.append((m,dm,val))
            status='OK' if all(v>0 for m,dm,v in okkill) else 'NEEDCHECK'
            print(f"{kind} q={q} A={As} mu={mu} h={info['h']} pa={info['Pany']} cl={'Y' if cl else 'N'} badm={mbad} interesting={interesting} match={okkill} {status}")
            if cl: print('   closure:',cl)
