import random, math
from functools import reduce
from ns import inv_from_generators, inv_from_gens_conductor

def random_semigroup(maxm=60, ngen=None):
    m = random.randint(3, maxm)
    if ngen is None:
        ngen = random.randint(1, min(6, m - 1))
    gens = {m}
    while len(gens) < ngen + 1:
        gens.add(m + random.randint(1, 4 * m))
    if reduce(math.gcd, gens) != 1:
        gens.add(m + 1)
    gens = sorted(gens)
    try:
        return gens, inv_from_generators(gens)
    except AssertionError as e:
        return None

def del_set(P, c, Q):
    keep = [x for x in P if x not in Q]
    return inv_from_gens_conductor(keep, c)

if __name__ == "__main__":
    random.seed(7)
    stats = {}
    bad = []
    cnt = 0
    mins = {}
    for it in range(15000):
        r = random_semigroup(random.choice([12, 18, 25, 35, 50]))
        if r is None: continue
        gens, inv = r
        q = inv["q"]
        if q not in (10, 11, 12): continue
        cnt += 1
        P = inv["P"]; c = inv["c"]; rho = inv["rho"]; m = inv["m"]
        lev = lambda x: (x + rho) // m
        P_by_lev = {}
        for x in P:
            if x < c and x != m:
                P_by_lev.setdefault(lev(x), set()).add(x)
        # individual non-m primitive deletion
        for j, Q in P_by_lev.items():
            U = del_set(P, c, Q)
            if U["c"] != c or U["q"] != q:
                print("depth change!", gens, c, j, U["c"], U["q"])
                continue
            diff = inv["gap"] - U["gap"]
            key = (q, j)
            st = stats.setdefault(key, [0, 10**18, -10**18])
            st[0] += 1; st[1] = min(st[1], diff); st[2] = max(st[2], diff)
            if diff < 0:
                bad.append(("single", gens, q, j, inv["gap"], U["gap"], diff, inv["p"], U["p"]))
        # concentrated reduction (delete all non-level1)
        Qall = set()
        for j, Q in P_by_lev.items():
            if j >= 2: Qall |= Q
        if Qall:
            U = del_set(P, c, Qall)
            diff = inv["gap"] - U["gap"]
            key = (q, "conc")
            st = stats.setdefault(key, [0, 10**18, -10**18])
            st[0] += 1; st[1] = min(st[1], diff); st[2] = max(st[2], diff)
            if diff < 0:
                bad.append(("conc", gens, q, inv["gap"], U["gap"], diff, inv["p"], U["p"]))
        # full deletion to n=1 (delete all P except m)
        Qall2 = set(x for x in P if x < c and x != m)
        if Qall2:
            U = del_set(P, c, Qall2)
            diff = inv["gap"] - U["gap"]
            key = (q, "n1")
            st = stats.setdefault(key, [0, 10**18, -10**18])
            st[0] += 1; st[1] = min(st[1], diff); st[2] = max(st[2], diff)
            if diff < 0:
                bad.append(("n1", gens, q, inv["gap"], U["gap"], diff, inv["p"], U["p"]))
    print("samples", cnt)
    for k in sorted(stats, key=str):
        print(k, stats[k])
    print("bad", len(bad))
    for b in bad[:20]: print(b)
