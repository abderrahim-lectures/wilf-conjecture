import random, math, sys
from code.ns import Semigroup, Phi

def valid_kunz(m, x):
    # x list index 1..m-1 (0-based list length m-1)
    X = [0]+list(x)
    if any(v<1 for v in x): return False
    for i in range(1,m):
        xi = X[i]
        for j in range(i,m):
            s=i+j
            if s<m:
                if xi + X[j] < X[s]: return False
            else:
                if xi + X[j] + 1 < X[s-m]: return False
    return True

def sg_from_x(m,x):
    return Semigroup(m, tuple(x))

def anneal(m, x0, target_n=None, strong=False, iters=20000, seed=0):
    rng = random.Random(seed)
    x = list(x0)
    sg = sg_from_x(m,x)
    def score(sg):
        if sg.q != 7: return 10**9
        if target_n is not None and sg.n != target_n: return 10**9 - abs(sg.n-target_n)*1000
        base = sg.W0 - sg.rho - Phi(7,sg.n) if strong else sg.W0 - Phi(7,sg.n)
        return base
    cur = score(sg)
    best = (cur, tuple(x), sg)
    for it in range(iters):
        T = max(0.01, 5.0*(1 - it/iters))
        i = rng.randint(1,m-1)
        delta = rng.choice([-1,1])
        x[i-1] += delta
        if x[i-1] < 1 or x[i-1] > 8:
            x[i-1] -= delta; continue
        if not valid_kunz(m,x):
            x[i-1] -= delta; continue
        sg2 = sg_from_x(m,x)
        sc = score(sg2)
        if sc <= cur or rng.random() < math.exp((cur-sc)/T):
            cur = sc; sg = sg2
            if sc < best[0]:
                best = (sc, tuple(x), sg2)
        else:
            x[i-1] -= delta
    return best

if __name__ == "__main__":
    # collect q=7 seeds m<=8
    from code.ns import enumerate_kunz
    seeds = {}
    for m in range(4,9):
        for x in enumerate_kunz(m):
            sg = Semigroup(m,x)
            if sg.q==7 and sg.p[6]==0:
                seeds.setdefault(sg.n,[]).append((m,x))
    for n in sorted(seeds):
        print("seed n",n,len(seeds[n]))
    mode = sys.argv[1] if len(sys.argv)>1 else 'ordinary'
    strong = mode=='strong'
    for target_n in [2,3,4,5,6]:
        bestall=None
        for trial in range(20):
            n = target_n
            if n not in seeds: continue
            m,x = random.Random(trial).choice(seeds[n])
            res = anneal(m, list(x), target_n=n, strong=strong, iters=8000, seed=trial*17+1)
            if bestall is None or res[0] < bestall[0]:
                bestall = res
        if bestall:
            sc,x,sg = bestall
            print(mode,"n",target_n,"best",sc,"m",sg.m,"rho",sg.rho,"c",sg.c,"p",sg.p[1:6],"W0",sg.W0,"x",x)
