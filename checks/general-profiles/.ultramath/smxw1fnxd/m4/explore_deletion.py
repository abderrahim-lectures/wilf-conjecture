import random
from math import comb
from ns import inv_from_generators, inv_from_gens_conductor, apery_from_generators

def random_semigroup(maxm=40):
    m = random.randint(3, maxm)
    ng = random.randint(1, min(6, m - 1))
    gens = {m}
    while len(gens) < ng + 1:
        gens.add(m + random.randint(1, 3 * m))
    import math
    from functools import reduce
    g = reduce(math.gcd, gens)
    if g != 1:
        gens.add(m + 1)
    try:
        return sorted(gens), inv_from_generators(sorted(gens))
    except AssertionError:
        return None

def delete_levels(P, c, levels):
    keep = [x for x in P if x not in levels]
    if keep[0] != min(P):
        pass
    return inv_from_gens_conductor(keep, c)

if __name__ == "__main__":
    random.seed(1)
    stats = {}
    bad = []
    examples = []
    for it in range(3000):
        r = random_semigroup(45)
        if r is None:
            continue
        gens, inv = r
        q = inv["q"]
        if q not in (6, 7):
            continue
        P = inv["P"]
        c = inv["c"]
        # map primitive -> level
        rho = inv["rho"]
        lev = lambda x: (x + rho) // inv["m"]
        for j in range(2, q):
            Pj = {x for x in P if lev(x) == j and x < c}
            if not Pj:
                continue
            U = delete_levels(P, c, Pj)
            if U["q"] != q or U["c"] != c:
                print("unexpected depth change", gens, c, j, U["q"], U["c"])
                continue
            diff = inv["gap"] - U["gap"]
            key = (q, j)
            stats.setdefault(key, [0, 10**9, -10**9])
            stats[key][0] += 1
            stats[key][1] = min(stats[key][1], diff)
            stats[key][2] = max(stats[key][2], diff)
            if diff < 0:
                bad.append((gens, q, j, inv["gap"], U["gap"], diff))
            if len(examples) < 20 and inv["gap"] <= 5:
                examples.append((gens, inv["m"], inv["c"], q, inv["rho"], inv["n"], inv["p"], inv["gap"], U["gap"], j))
    print("stats (q,j): [count,min diff,max diff]")
    for k in sorted(stats):
        print(k, stats[k])
    print("bad count", len(bad))
    for b in bad[:10]:
        print("BAD", b)
    print("small gap examples")
    for e in examples:
        print(e)
