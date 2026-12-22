import glob, re
for fn in sorted(glob.glob('../../../.ultramath/smxy17dm3/m7/ce_t*.out')):
    bad=[]
    n=0
    for line in open(fn):
        if not line.strip(): continue
        n+=1
        kv=dict(x.split('=') for x in line.split())
        A1=int(kv['A1']); A2=int(kv['A2'])
        rest=kv['rest']
        parts=[int(x) for x in rest.split(',')] if rest else []
        M=max(parts) if parts else 0
        qmin=max(41,2*M+2)
        if not (qmin-A1-A2-1>M and qmin-2*A1-1>M):
            bad.append((A1,A2,M,qmin,parts[:10]))
    print(fn.split('/')[-1], n, 'bad', len(bad), bad[:3])
