import re, sys, os, ast
sys.path.insert(0,'scripts')
from verify_t27_survivors import pair_data, B4_at
from maxflow_bound import match_bound
M7='../m7'
def parse(path):
    out=[]
    for line in open(path):
        if '_SURV ' not in line: continue
        kind=line.split()[0]
        d={}
        for k in ('q','A1','A2','A3','A4'):
            mm=re.search(k+r'=(\d+)',line)
            if mm: d[k]=int(mm.group(1))
        if 'A=(' in line:
            d['A']=tuple(int(x) for x in re.search(r'A=\(([^)]*)\)',line).group(1).split(','))
        elif 'A1=' in line:
            arr=[d['A1'],d['A2']]
            if 'A3' in d: arr.append(d['A3'])
            if 'A4' in d: arr.append(d['A4'])
            d['A']=tuple(arr)
        mu=re.search(r'mu=\(([^)]*)\)',line)
        d['mu']=tuple(int(x) for x in mu.group(1).split(',')) if mu and mu.group(1).strip() else ()
        for k in ('h','pa','pp','pm','zp','minf'):
            mm=re.search(k+r'=(-?\d+)',line)
            if mm: d[k]=int(mm.group(1))
        out.append((kind,d))
    return out

for t in (28,29):
    print('############ t=',t)
    lines=parse(os.path.join(M7,f'sq_t{t}.out'))
    bykind={}
    for kind,d in lines: bykind.setdefault(kind,[]).append(d)
    for kind in sorted(bykind):
        print('###',kind)
        for d in bykind[kind]:
            q=d['q']; A=d['A']; mu=d['mu']
            lam=[q-a for a in A]+list(mu)
            data=pair_data(lam,q)
            h,pa,pp,zp=data['h'],data['Pany'],data['Ppos'],data['Zpos']
            assert (h,pa,pp,zp)==(d['h'],d['pa'],d['pp'],d['zp']), (t,d,(h,pa,pp,zp))
            Delta=2*q+t
            neg=[]
            for m in range(max(20,h+1), 300):
                b4=B4_at(m,data)
                val=m*Delta - b4*(q+Delta)
                if val<0: neg.append((m,b4,val))
            # tail positivity check
            assert 300*Delta - pa*(q+Delta) > 0, (t,q,A,mu)
            # closure hypotheses: top two deficits q-A1,q-A2, M=max remaining deficits
            rem=[q-a for a in A[2:]]+list(mu)
            M=max(rem) if rem else 0
            clos = (q-A[0]-A[1]-1 > M) and (q-2*A[0]-1 > M)
            tri=[m for m,b4,v in neg if m%3==0]
            print(f"q={q} A={A} mu={mu} h={h} pa={pa} pp={pp} zp={zp} M={M} closure={clos} negm={[x[0] for x in neg]} tri={tri} minval={min([x[2] for x in neg]) if neg else None}")
            for m in tri[:3]:
                bm,detail=match_bound(lam,q,m)
                print(f"    m={m} Bmatch={bm}")
