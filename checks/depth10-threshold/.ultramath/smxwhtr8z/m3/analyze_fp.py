import sys, glob, time
from collections import Counter
from kunzsolve import best_over_rho

def analyze(files):
    tot=0; bad=[]; nonstruct=[]; stats=Counter()
    t0=time.time()
    for fn in files:
        for line in open(fn):
            if not line.startswith('FP'): continue
            tok=line.split()
            q=int(tok[1]); D=int(tok[2]); m=int(tok[3]); floor=int(tok[4]); Bm=int(tok[5])
            parts=[int(x) for x in tok[6].split(',')]
            tot+=1
            big=parts[0]; small=parts[1:]
            z=m-1-len(parts)
            okstruct = (big in (q-1,q-2)) and (not small or 2*small[0] < q-2)
            if not okstruct:
                nonstruct.append((fn,q,D,m,floor,Bm,parts))
                continue
            ms,w,rho=best_over_rho(q,m,big,small)
            stats[(big==q-1, ms)]+=1
            if ms is None:
                stats['infeasible']+=1
            elif ms>floor:
                bad.append((q,D,m,floor,Bm,parts,ms,rho))
    print('total failures',tot,'elapsed %.1f'%(time.time()-t0))
    print('nonstruct count',len(nonstruct))
    for x in nonstruct[:20]: print('NONSTRUCT',x)
    print('bad (max_s>floor) count',len(bad))
    for x in bad[:30]: print('BAD',x)
    print('stats',stats)

if __name__=='__main__':
    files=sys.argv[1:] or sorted(glob.glob('fp*.txt'))
    analyze(files)
