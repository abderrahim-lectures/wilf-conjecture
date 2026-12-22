import re, os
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
