// Second, independent C++ enumerator for minimal-depth top-heavy signatures
// at fixed (q,L), written directly from the defining invariants W0, W, W(T)
// and the capacity caps (N5), without the A0/B0 interval criterion of
// enum_signatures.py / enum_m7.cpp.
// Usage: indep_enum_m7 q L outfile
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

static int Q, L0;
static i64 al[32], pv[32];

static i64 choose(int n, int k) {
    if (k < 0 || k > n || n < 0) return 0;
    i128 r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (i64)r;
}
static i64 Phi(int q, i64 n) { return n * n - choose((int)n + q - 2, q - 1); }
static i64 BQ(int q, i64 n) {
    i64 best = LLONG_MAX;
    for (int k = 1; k <= q; k++) {
        i64 v = (i64)(q - k) * (n * n - choose((int)n + k - 1, k));
        if (v < best) best = v;
    }
    return best;
}
static i64 PhiSafe(int q, i64 n) { return (q <= 9 ? Phi(q, n) : (q == 10 ? BQ(q, n) : Phi(q, n))); }

static i64 cap_at(int i, i64 rho, i64 m) {
    i64 Lm = rho, L0v = m, Lp = max<i64>(0, m - rho - 1);
    i64 tot = 0;
    for (int kap = -1; kap <= 1; kap++) {
        i64 s = 0;
        for (int j = 1; j < Q; j++) {
            int k = i - kap - j;
            if (k < j || k > Q - 1 || k < 1) continue;
            if (kap == -1 && (j == 1 || k == 1)) continue;
            i64 x = al[j], y = al[k];
            s += (j == k ? x * (x + 1) / 2 : x * y);
        }
        if (s == 0) continue;
        i64 ln = (kap == -1 ? Lm : (kap == 0 ? L0v : Lp));
        tot += min(ln, s);
    }
    return tot;
}

struct E {
    FILE *out = nullptr;
    i64 rows = 0;
    void gen_p(int i, i64 H, i64 delta) {
        if (i == Q) {
            i64 n = al[1] + 1;
            for (int j = 2; j < Q; j++) n += pv[j];
            if (n < 5) return;
            if (delta < Q / 2 - 1) return;
            i64 D = 0;
            for (int j = 2; j < Q; j++) D += al[j] - pv[j];
            i64 raw = 0;
            for (int j = 1; j < Q; j++)
                for (int k = j; k < Q; k++)
                    if (abs(j + k - Q) <= 1)
                        raw += (j == k ? al[j] * (al[j] + 1) / 2 : al[j] * al[k]);
            if (raw == 0) return;
            for (i64 aq = 1; aq <= raw; aq++) {
                // 3e<m  <=>  p_q <= (H+aq-3n-1)/2
                i64 pqmax = (H + aq - 3 * n - 1) / 2;
                if (pqmax < 0) continue;
                for (i64 pq = 0; pq <= pqmax; pq++) {
                    i64 m = H + aq + pq;
                    i64 e = n + pq;
                    if (m < 20 || 3 * e >= m) continue;
                    i64 nT = n - pv[Q - 1];
                    if (nT < 2) continue;
                    i64 LT = L0 - H;
                    i64 pT = pv[Q - 1] + pq + aq;
                    i64 eT = e + aq;
                    for (i64 rho = 0; rho <= m - 2; rho++) {
                        // defining identities: d_q=m-pq=H+aq
                        i64 W0 = n * (i64)L0 - Q * (m - pq) + rho;
                        if (W0 < PhiSafe(Q, n)) continue;
                        i64 W0T = nT * LT - (Q - 1) * (m - pT) + rho;
                        if (W0T < Phi(Q - 1, nT)) continue;
                        i64 WS = e * (i64)L0 - (Q * m - rho);
                        if (WS >= 0) continue;
                        i64 WT = eT * LT - ((Q - 1) * m - rho);
                        if (WT < 0) continue;
                        i64 rstar = m - 1 - rho;
                        if (al[1] > rstar) continue;
                        bool ok = true;
                        for (int s = 2; s < Q; s++)
                            if (al[s] - pv[s] > cap_at(s, rho, m)) { ok = false; break; }
                        if (!ok) continue;
                        if (aq > cap_at(Q, rho, m)) continue;
                        rows++;
                        if (out) {
                            fprintf(out, "%d", L0);
                            for (int j = 1; j < Q; j++) fprintf(out, " %lld", al[j]);
                            for (int j = 2; j < Q; j++) fprintf(out, " %lld", pv[j]);
                            fprintf(out, " %lld %lld %lld %lld %lld %lld %lld %lld 0 0\n",
                                    n, D, delta, aq, pq, m, e, rho);
                        }
                    }
                }
            }
            return;
        }
        for (i64 v = 0; v <= al[i]; v++) { pv[i] = v; gen_p(i + 1, H, delta); }
    }
    void gen_alpha(int i, i64 rem) {
        if (i == Q) {
            if (rem != 0) return;
            i64 H = 1, delta = 0;
            for (int j = 1; j < Q; j++) H += al[j];
            for (int j = 1; j < Q - 1; j++) delta += (Q - 1 - j) * al[j];
            gen_p(2, H, delta);
            return;
        }
        i64 w = Q - i;
        for (i64 v = 0; v <= rem / w; v++) {
            al[i] = v;
            gen_alpha(i + 1, rem - v * w);
        }
        al[i] = 0;
    }
};

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: indep_enum_m7 q L outfile\n"); return 2; }
    Q = atoi(argv[1]); L0 = atoi(argv[2]);
    E e;
    e.out = fopen(argv[3], "w");
    if (!e.out) { perror("fopen"); return 1; }
    e.gen_alpha(1, L0 - Q);
    fclose(e.out);
    printf("q=%d L=%d rows=%lld\n", Q, L0, e.rows);
    return 0;
}
