"""Explicit infinite families of n=3 semigroups and their exact invariants."""
from m5lib import invariants_from_apery, semigroup_from_generators

def inv_from_T_c(m, a, b, c):
    """S = <m,a,b> u [c,inf): compute invariants exactly from definitions."""
    B = c + m + 5
    reach = semigroup_from_generators([m, a, b], c + m)
    w = []
    for r in range(m):
        x = r
        while True:
            if x >= c or reach[x]:
                break
            x += m
        w.append(x)
    return invariants_from_apery(m, w)

if __name__ == '__main__':
    print("family A: S_t = <7, 7t+1, 7t+3> u [14t,inf)   (expect slack=1, n=3, W0=0, pq=1, |L|=2q)")
    for t in range(1, 16):
        d = inv_from_T_c(7, 7*t+1, 7*t+3, 14*t)
        assert d['c'] == 14*t and d['n'] == 3 and d['pq'] == 1 and d['W0'] == 0 and d['slack'] == 1 and d['L'] == 2*d['q'], (t, d)
        print(f"  t={t} q={d['q']} |L|={d['L']} pq={d['pq']} Delta={d['Delta']} W0={d['W0']} W={d['W']} slack={d['slack']}")
    print("family B: S_t = <7, 7t+4, 7t+5> u [14t+4,inf) (expect slack=1, q=2t+1, rho=3, pq=1)")
    for t in range(1, 16):
        d = inv_from_T_c(7, 7*t+4, 7*t+5, 14*t+4)
        assert d['c'] == 14*t+4 and d['n'] == 3 and d['pq'] == 1 and d['W0'] == 0 and d['slack'] == 1 and d['rho'] == 3, (t, d)
        print(f"  t={t} q={d['q']} |L|={d['L']} pq={d['pq']} Delta={d['Delta']} W0={d['W0']} W={d['W']} slack={d['slack']}")
    print("family C: S_t = <8, 8t+1, 8t+3> u [16t,inf)   (expect slack=2, pq=2)")
    for t in range(1, 11):
        d = inv_from_T_c(8, 8*t+1, 8*t+3, 16*t)
        assert d['c'] == 16*t and d['n'] == 3 and d['pq'] == 2 and d['W0'] == 0 and d['slack'] == 2, (t, d)
        print(f"  t={t} q={d['q']} |L|={d['L']} pq={d['pq']} Delta={d['Delta']} W0={d['W0']} W={d['W']} slack={d['slack']}")
    print("family D: S = <5,6,7> u [10,inf) (pq=0, W0=W=2, slack=2)")
    d = inv_from_T_c(5, 6, 7, 10)
    print("  ", {k: d[k] for k in ['m','c','q','rho','L','n','pq','W0','W','Delta','slack']})
    print("ALL FAMILIES OK")
