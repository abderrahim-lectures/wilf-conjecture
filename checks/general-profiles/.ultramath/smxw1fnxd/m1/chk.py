import sys
from kunz import enumerate_kunz, kunz_gens
from ns import NS
from collections import defaultdict

def run(m, q, nmin=2):
    rows = enumerate_kunz(m, q)
    stats = defaultdict(lambda: [10**9, 10**9, 10**9])  # (min slack, min Delta, min (rho - nLp))
    worst = {}
    bad_delta = 0; bad_rho = 0; bad_slack = 0
    for x in rows:
        gens, c = kunz_gens(m, x)
        S = NS(gens, c)
        assert S.q == q and S.m == m
        n = S.n
        key = (n, S.profile())
        st = stats[key]
        st[0] = min(st[0], S.slack); st[1] = min(st[1], S.Delta); st[2] = min(st[2], S.rho - n*S.Lp)
        if S.Delta < 0: bad_delta += 1
        if S.rho < n*S.Lp: bad_rho += 1
        if S.slack < 0: bad_slack += 1
        if key not in worst or S.slack < worst[key][0]:
            worst[key] = (S.slack, S.Delta, S.rho, S.Lp, n, gens, c, S.dq, S.absL)
    return stats, bad_delta, bad_rho, bad_slack, worst

if __name__ == '__main__':
    m = int(sys.argv[1]); q = int(sys.argv[2])
    stats, bd, br, bs, worst = run(m, q)
    print("m=%d q=%d: #profiles=%d  #Delta<0: %d  #rho<nLp: %d  #slack<0: %d" % (m, q, len(stats), bd, br, bs))
    rows = sorted(stats.items(), key=lambda kv: (kv[0][0], kv[1][0]))
    for key, st in rows[:25]:
        print("   n=%d prof=%s  min slack=%d  min Delta=%d  min(rho-nLp)=%d" % (key[0], key[1], st[0], st[1], st[2]))
