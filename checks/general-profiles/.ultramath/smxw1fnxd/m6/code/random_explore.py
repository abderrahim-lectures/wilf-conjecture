import random, sys
sys.path.insert(0,'code')
from ns import apery_from_gens, invariants_from_apery, phi
from math import comb

def sample_semigroup(m, qtarget, rng):
    # random generators in [m, (qtarget+1)m), always include m; random count
    lo = m
    hi = (qtarget+1)*m
    k = rng.randint(1, min(8, m))
    gens = [m] + [rng.randint(m+1, hi) for _ in range(k)]
    w = apery_from_gens(gens)
    if w is None: return None
    # multiplicity must be m
    c = max(w)-m+1
    q = (c+m-1)//m
    if q != qtarget: return None
    return w

def report_random(q, trials=20000, seed=0):
    rng = random.Random(seed)
    best = None
    best_gap = None
    counts = 0
    profile_min = {}
    for t in range(trials):
        m = rng.randint(4, 40)
        w = sample_semigroup(m, q, rng)
        if w is None: continue
        inv = invariants_from_apery(w)
        if inv['q'] != q: continue
        assert inv['check_identity']
        gap = inv['W0'] - inv['Phi']
        assert gap >= 0, ("VIOLATION", w, inv)
        counts += 1
        prof = tuple(inv['p'])
        if best_gap is None or gap < best_gap:
            best_gap = gap; best = (m, inv, w)
        if prof not in profile_min or gap < profile_min[prof][0]:
            profile_min[prof] = (gap, m, inv['rho'])
    print(f"q={q} sampled={counts} best_gap={best_gap} at m={best[0]} p={best[1]['p']} n={best[1]['n']} rho={best[1]['rho']} L={best[1]['L']} W0={best[1]['W0']} Phi={best[1]['Phi']} Delta={best[1]['Delta']} Lp={best[1]['Lp']}")
    worst = sorted(profile_min.items(), key=lambda kv: kv[1][0])[:10]
    for prof,(g,m,rho) in worst:
        print("  p",prof,"min gap",g,"m",m,"rho",rho)

for q in [5,6,7,8,9]:
    report_random(q, trials=4000, seed=q)
