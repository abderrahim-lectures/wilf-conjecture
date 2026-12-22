import random, sys
from code.ns import Phi
from code.fastns import FastSG

def rand_semigroup_q7(rng, mmax=120, maxk=6):
    m = rng.randint(8, mmax)
    rho = rng.randint(0, m-1)
    k = rng.randint(1, maxk)
    gens = []
    for _ in range(k):
        j = rng.randint(1,5)
        lo = j*m - rho
        hi = (j+1)*m - rho - 1
        gens.append(rng.randint(max(m+1,lo), max(m+1,hi)))
    try:
        sg = FastSG(m, gens)
    except Exception:
        return None
    if sg.q != 7: return None
    if sg.p[6] != 0: return None
    return sg

def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    N = int(sys.argv[2]) if len(sys.argv)>2 else 20000
    best = {}
    bestprof = {}
    hits=0
    for it in range(N):
        sg = rand_semigroup_q7(rng)
        if sg is None: continue
        hits+=1
        q=7; n=sg.n
        if n==0: continue
        margin = sg.W0 - Phi(7,n)
        prof = tuple(sg.p[1:6])
        if n not in best or margin < best[n][0]:
            best[n]=(margin, sg.W0, sg.rho, sg.m, sg.c, sg.P, prof, sg.nL, sg.pq)
            print("NEW n=",n,"margin",margin,"W0",sg.W0,"rho",sg.rho,"m",sg.m,"c",sg.c,"prof",prof, flush=True)
        if prof not in bestprof or margin < bestprof[prof][0]:
            bestprof[prof]=(margin, sg.W0, sg.rho, sg.m, sg.c, prof, n)
    print("hits",hits)
    print("BEST BY N")
    for n in sorted(best):
        print(n, best[n][0], best[n][1:])
    neg=[(k,v) for k,v in bestprof.items() if v[0]<0]
    print("neg profiles",len(neg))
    for k,v in sorted(neg,key=lambda t:t[1][0])[:20]:
        print("NEG",k,v)

main()
