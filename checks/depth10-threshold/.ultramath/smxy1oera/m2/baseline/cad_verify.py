from fractions import Fraction as F
from math import gcd
import itertools, sys, time, functools, math

def make_cad(Q, amax_den):
    def normalize3(h):
        A,B,C,D=h
        g=0
        for v in (A,B,C,D): g=gcd(g,abs(v))
        if g: A//=g;B//=g;C//=g;D//=g
        for v in (A,B,C):
            if v:
                if v<0: A,B,C,D=-A,-B,-C,-D
                break
        return (A,B,C,D)
    def normalize_line2(a,b,c):
        g=0
        for v in (a,b,c): g=gcd(g,abs(v))
        if g: a//=g;b//=g;c//=g
        for v in (a,b):
            if v:
                if v<0: a,b,c=-a,-b,-c
                break
        return (a,b,c)
    def setup(prof):
        if prof==0:
            l1,l2=1,1
            facets=[(-1,0,0,0),(amax_den,0,0,1),(0,-1,0,0),(0,1,-1,0),(1,0,1,1)]
            poly=[(F(0),F(0)),(F(0),F(1)),(F(1),F(1))]
        elif prof==1:
            l1,l2=1,2
            facets=[(-1,0,0,0),(amax_den,0,0,1),(0,-1,0,0),(1,1,0,1),(-1,0,-1,0),(1,0,1,1)]
            poly=[(F(0),F(-1,amax_den)),(F(1),F(-1,amax_den)),(F(1),F(1)),(F(0),F(1))]
        else:
            l1,l2=2,2
            facets=[(-1,0,0,0),(amax_den,0,0,1),(-1,-1,0,0),(1,1,0,1),(-1,0,-1,0),(1,0,1,1)]
            poly=[(F(-1,amax_den),F(-1,amax_den)),(F(1),F(-1,amax_den)),(F(1),F(1)),(F(-1,amax_den),F(1))]
        import sympy as sp
        verts=set()
        for comb in itertools.combinations(range(len(facets)),3):
            M=[facets[i][:3] for i in comb]; d=[facets[i][3] for i in comb]
            Ms=sp.Matrix(M)
            if Ms.det()==0: continue
            sol=Ms.LUsolve(sp.Matrix(d))
            pt=tuple(F(int(sol[i].p),int(sol[i].q)) for i in range(3))
            if all(A*pt[0]+B*pt[1]+C*pt[2]<=D for (A,B,C,D) in facets): verts.add(pt)
        verts=list(verts)
        def ext(coeff):
            vals=[sum(coeff[i]*v[i] for i in range(3)) for v in verts]
            return min(vals),max(vals)
        multis=[(c1,r-c1) for r in range(0,Q+1) for c1 in range(r+1)]
        cand=[]
        for (c1,c2) in multis:
            S=c1*l1+c2*l2
            lo,hi=ext((1,c1,c2))
            if S+math.floor(lo)<=Q: cand.append((c1,c2))
        H=set()
        for f in facets: H.add(normalize3(f))
        for (c1,c2) in cand:
            r=c1+c2
            if r<2: continue
            S=c1*l1+c2*l2
            lo,hi=ext((1,c1,c2))
            kmin=max(2-S, math.floor(lo))
            kmax=min(Q+1-S, math.ceil(hi)+1)
            for k in range(kmin,kmax+1):
                H.add(normalize3((1,c1,c2,k)))
        diffs=set()
        for a in cand:
            for b in cand:
                d=(a[0]-b[0],a[1]-b[1])
                if d!=(0,0): diffs.add(d)
        for (d1,d2) in diffs:
            lo,hi=ext((0,d1,d2))
            for k in range(math.floor(lo),math.ceil(hi)+1):
                H.add(normalize3((0,d1,d2,k)))
        H=sorted(H)
        lines=set(); alpha_h=[]
        for h in H:
            A,B,C,D=h
            if A==0: lines.add(normalize_line2(B,C,D))
            else: alpha_h.append(h)
        for i in range(len(alpha_h)):
            A1,B1,C1,D1=alpha_h[i]
            for j in range(i+1,len(alpha_h)):
                A2,B2,C2,D2=alpha_h[j]
                a=-A2*B1+A1*B2; b=-A2*C1+A1*C2; c=A1*D2-A2*D1
                if a==0 and b==0: continue
                lines.add(normalize_line2(a,b,c))
        n=len(poly)
        for i in range(n):
            x1,y1=poly[i]; x2,y2=poly[(i+1)%n]
            a=y2-y1; b=x1-x2; c=a*x1+b*y1
            den=1
            for z in (a,b,c):
                den=den*z.denominator//gcd(den,z.denominator)
            lines.add(normalize_line2(int(a*den),int(b*den),int(c*den)))
        keep=[]
        for (a,b,c) in lines:
            vals=[a*x+b*y-c for (x,y) in poly]
            if min(vals)<=0<=max(vals): keep.append((a,b,c))
        return dict(prof=prof,l1=l1,l2=l2,facets=facets,poly=poly,H=H,lines=sorted(keep),verts=verts,cand=cand)
    def in_poly(poly,x,y):
        n=len(poly); pos=neg=False
        for i in range(n):
            x1,y1=poly[i]; x2,y2=poly[(i+1)%n]
            cr=(x2-x1)*(y-y1)-(y2-y1)*(x-x1)
            if cr>0: pos=True
            elif cr<0: neg=True
        return not (pos and neg)
    def intersect(l1,l2):
        a1,b1,c1=l1; a2,b2,c2=l2
        det=a1*b2-a2*b1
        if det==0: return None
        return (F(c1*b2-c2*b1,det), F(a1*c2-a2*c1,det))
    def cmp_angle(u,w):
        def half(v):
            x,y=v; return 0 if (y>0 or (y==0 and x>0)) else 1
        hu,hw=half(u),half(w)
        if hu!=hw: return -1 if hu<hw else 1
        cr=u[0]*w[1]-u[1]*w[0]
        if cr>0: return -1
        if cr<0: return 1
        return 0
    def base_cells_graph(S):
        lines=S['lines']; poly=S['poly']; t0=time.time()
        verts={}; vlist=[]; inc=set()
        for i in range(len(lines)):
            for j in range(i+1,len(lines)):
                p=intersect(lines[i],lines[j])
                if p is None: continue
                x,y=p
                if in_poly(poly,x,y):
                    if p not in verts: verts[p]=len(vlist); vlist.append(p)
                    inc.add((i,verts[p])); inc.add((j,verts[p]))
        for p in poly:
            if p not in verts: verts[p]=len(vlist); vlist.append(p)
        nv=len(vlist); linepts={}
        for li,vi in inc: linepts.setdefault(li,[]).append(vi)
        edges=set()
        for li,pts in linepts.items():
            a,b,c=lines[li]; dx,dy=-b,a
            pts=sorted(set(pts), key=lambda vi: vlist[vi][0]*dx+vlist[vi][1]*dy)
            for t in range(len(pts)-1):
                u=pts[t]; v=pts[t+1]
                x1,y1=vlist[u]; x2,y2=vlist[v]; xm=(x1+x2)/2; ym=(y1+y2)/2
                if not in_poly(poly,xm,ym): continue
                if u!=v: edges.add((min(u,v),max(u,v)))
        adj=[set() for _ in range(nv)]
        for (u,v) in edges: adj[u].add(v); adj[v].add(u)
        adjlist=[]
        for u in range(nv):
            x0,y0=vlist[u]
            lst=list(adj[u])
            def cmpv(v,w):
                return cmp_angle((vlist[v][0]-x0,vlist[v][1]-y0),(vlist[w][0]-x0,vlist[w][1]-y0))
            lst.sort(key=functools.cmp_to_key(cmpv)); adjlist.append(lst)
        pos_in={}
        for v,lst in enumerate(adjlist):
            for idx,w in enumerate(lst): pos_in[(v,w)]=idx
        visited=set(); faces=[]
        for (u,v) in edges:
            for (a,b) in [(u,v),(v,u)]:
                if (a,b) in visited: continue
                cyc=[]; ca,cb=a,b; ok=True
                while (ca,cb) not in visited:
                    visited.add((ca,cb)); cyc.append(ca)
                    lst=adjlist[cb]; idx=pos_in[(cb,ca)]; w=lst[(idx-1)%len(lst)]
                    ca,cb=cb,w
                    if len(cyc)>1000000: ok=False;break
                if not ok: continue
                area=F(0)
                for i in range(len(cyc)):
                    x1,y1=vlist[cyc[i]]; x2,y2=vlist[cyc[(i+1)%len(cyc)]]
                    area+=x1*y2-x2*y1
                if area>0 and len(cyc)>=3: faces.append(cyc)
        cells2=[(sum(vlist[i][0] for i in cyc)/len(cyc), sum(vlist[i][1] for i in cyc)/len(cyc)) for cyc in faces]
        cells1=[((vlist[u][0]+vlist[v][0])/2,(vlist[u][1]+vlist[v][1])/2) for (u,v) in edges]
        cells0=[vlist[i] for i in range(nv)]
        euler=nv-len(edges)+len(faces)
        assert euler==1, ('planar graph Euler mismatch',nv,len(edges),len(faces))
        print('graph V',nv,'E',len(edges),'F',len(faces),'euler',euler,'time',round(time.time()-t0,2),file=sys.stderr)
        return [(2,c) for c in cells2]+[(1,c) for c in cells1]+[(0,c) for c in cells0]
    def eval_eta_int(alpha,x,y,l1,l2):
        M=1
        for z in (alpha,x,y): M=M*z.denominator//gcd(M,z.denominator)
        A=alpha.numerator*(M//alpha.denominator); X=x.numerator*(M//x.denominator); Y=y.numerator*(M//y.denominator)
        best={0:(0,0)}
        for r in range(1,Q+1):
            for c2 in range(r+1):
                c1=r-c2
                num=c1*(l1*M+X)+c2*(l2*M+Y)+A
                lev=num//M
                res=(c1*X+c2*Y)%M
                if lev<=Q:
                    cur=best.get(res)
                    if cur is None or lev<cur[0] or (lev==cur[0] and r<cur[1]): best[res]=(lev,r)
        eta=[0]*(Q+1)
        for res,(lev,sz) in best.items():
            if res==0: continue
            if sz>=2 and 2<=lev<=Q: eta[lev]+=1
        return eta
    def run_profile(prof):
        S=setup(prof); facets=S['facets']; H=S['H']; l1=S['l1']; l2=S['l2']
        cells=base_cells_graph(S)
        a,b=(2,0) if prof==0 else ((1,1) if prof==1 else (0,2))
        baseC=3*((Q-1)*a+(Q-2)*b)
        coef={j:3*(Q-j)-Q for j in range(2,Q+1)}
        ah=[h for h in H if h[0]!=0]
        fpos=[(A,B,C,D) for (A,B,C,D) in facets if A>0]
        fneg=[(A,B,C,D) for (A,B,C,D) in facets if A<0]
        fzero=[(A,B,C,D) for (A,B,C,D) in facets if A==0]
        minC=10**9; arg=None; cnt=0; t0=time.time()
        for dim,(x,y) in cells:
            bad=False
            for (A,B,C,D) in fzero:
                if B*x+C*y>D: bad=True;break
            if bad: continue
            hi=None; lo=None
            for (A,B,C,D) in fpos:
                v=(D-B*x-C*y)/A
                if hi is None or v<hi: hi=v
            for (A,B,C,D) in fneg:
                v=(D-B*x-C*y)/A
                if lo is None or v>lo: lo=v
            if lo is None or hi is None or lo>hi: continue
            crit=set()
            for (A,B,C,D) in ah:
                v=(D-B*x-C*y)/A
                if lo<=v<=hi: crit.add(v)
            crit=sorted(crit)
            samples=[]
            if lo<hi:
                prev=lo
                for v in crit:
                    if v>prev: samples.append((prev+v)/2)
                    samples.append(v); prev=v
                if hi>prev: samples.append((prev+hi)/2)
            else: samples=[lo]
            for alpha in samples:
                eta=eval_eta_int(alpha,x,y,l1,l2)
                C=baseC+sum(coef[j]*eta[j] for j in range(2,Q+1))
                cnt+=1
                if C<minC:
                    minC=C; arg=(dim,x,y,alpha,eta)
                    print('new minC',minC,'eta',eta,'dim',dim,'x,y,a',x,y,alpha,file=sys.stderr)
        print('Q',Q,'amax 1/',amax_den,'PROF',prof,'cells',len(cells),'samples',cnt,'time',round(time.time()-t0,2),'minC',minC,'arg',arg)
        return minC,arg
    return setup, run_profile

def verify_all():
    checks=[
        (6,3,0,-3),   # prof0 (a=2,b=0): min C = -3
        (6,3,1,0),    # prof1 (a=1,b=1): min C = 0
        (6,3,2,0),    # prof2 (a=0,b=2): min C = 0
        (6,48,1,3),   # prof1 on alpha <= 1/48: min C = 3
    ]
    summary=[]
    for Q,aden,prof,expect in checks:
        _,run=make_cad(Q,aden)
        minC,arg=run(prof)
        assert minC==expect, ('CAD minimum mismatch',Q,aden,prof,minC,expect)
        summary.append(dict(Q=Q,amax_den=aden,prof=prof,minC=minC,
                            eta=arg[4],sample=[str(arg[1]),str(arg[2]),str(arg[3])]))
        print(f'CAD CHECK PASS: Q={Q} amax=1/{aden} prof={prof} minC={minC}')
    print('CAD VERIFICATION PASSED',len(summary),'arrangements')
    return summary

if __name__=='__main__':
    verify_all()
