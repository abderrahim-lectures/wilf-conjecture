import sys, glob, time
from collections import Counter
from kunzsolve import best_over_rho

def analyze(files):
    tot=0; bad=[]; nonstruct=[]; nodom=[]; stats=Counter(); margins=Counter()
    t0=time.time()
    for fn in files:
        for line in open(fn):
            if not line.startswith('FP'): continue
            tok=line.split()
            q=int(tok[1]); D=int(tok[2]); m=int(tok[3]); floor=int(tok[4]); Bm=int(tok[5])
            parts=[int(x) for x in tok[6].split(',')]
            tot+=1
            big=parts[0]; small=parts[1:]
            A=q-big
            okstruct = (A in (1,2)) and (not small or 2*small[0] < q-1)
            if not okstruct: nonstruct.append((fn,q,D,m,floor,Bm,parts))
            a2=small[0] if small else 0
            if not (a2 < q-2*A-2): nodom.append((q,D,m,floor,Bm,parts,q-2*A-2))
            ms,w,rho=best_over_rho(q,m,big,small)
            if ms is None: stats['infeasible']+=1
            else:
                stats[(A,ms)]+=1
                margins[floor-ms]+=1
                if ms>floor: bad.append((q,D,m,floor,Bm,parts,ms,rho))
    print('total failures',tot,'elapsed %.1f'%(time.time()-t0))
    print('nonstruct',len(nonstruct), nonstruct[:5])
    print('nodom',len(nodom), nodom[:5])
    print('bad',len(bad), bad[:10])
    print('margins floor-ms',dict(sorted(margins.items())))
    print('stats',dict(sorted(stats.items(), key=lambda kv:str(kv[0]))))

if __name__=='__main__':
    files=sys.argv[1:] or sorted(glob.glob('fp*.txt'))
    analyze(files)
