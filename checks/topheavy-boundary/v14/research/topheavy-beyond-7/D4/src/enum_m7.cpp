// Independent C++ re-implementation of the (N1)-(N5)+depth-bound+p_q-criterion
// signature enumerator for fixed (q, L).  All arithmetic exact int64/__int128.
// Usage: enum_m7 q L outfile
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

static int Q, L0;
static i64 al[32], pv[32];

static i64 combv[200][20];
static i64 C(int n, int k) {
    if (k < 0 || k > n || n < 0) return 0;
    if (n < 200 && k < 20) return combv[n][k];
    i128 r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (i64)r;
}
static i64 Phi(int q, i64 n) { return n * n - C((int)n + q - 2, q - 1); }
static i64 BQ(int q, i64 n) {
    i64 best = LLONG_MAX;
    for (int k = 1; k <= q; k++) {
        i64 v = (i64)(q - k) * (n * n - C((int)n + k - 1, k));
        if (v < best) best = v;
    }
    return best;
}
static i64 PhiSafe(int q, i64 n) { return (q <= 9 ? Phi(q, n) : (q == 10 ? BQ(q, n) : Phi(q, n))); }
static i64 floor_div(i64 a, i64 b) {
    if (b < 0) { a = -a; b = -b; }
    if (a >= 0) return a / b;
    return -(((-a) + b - 1) / b);
}
static i64 ceil_div(i64 a, i64 b) {
    if (b < 0) { a = -a; b = -b; }
    if (a >= 0) return (a + b - 1) / b;
    return a / b; // C++ trunc toward zero == ceil for negative a
}

static i64 caps_for(i64 *a, i64 rho, i64 m) {
    // returns cap[Q] (we recompute per i in loop below)
    (void)a; (void)rho; (void)m; return 0;
}

struct Enum {
    FILE *out = nullptr;
    i64 rows = 0;
    i64 h[32];

    i64 cap_at(int i, i64 a[], i64 rho, i64 m) {
        i64 Lm = rho, Lm0 = m, Lp = max<i64>(0, m - rho - 1);
        i64 tot = 0;
        for (int kappa = -1; kappa <= 1; kappa++) {
            i64 s = 0;
            for (int j = 1; j < Q; j++) {
                int k = i - kappa - j;
                if (k < j || k > Q - 1 || k < 1) continue;
                if (kappa == -1 && (j == 1 || k == 1)) continue;
                i64 x = a[j], y = a[k];
                s += (j == k ? x * (x + 1) / 2 : x * y);
            }
            if (s == 0) continue;
            i64 ln = (kappa == -1 ? Lm : (kappa == 0 ? Lm0 : Lp));
            tot += min(ln, s);
        }
        return tot;
    }

    void gen_p(int i, i64 H, i64 delta) {
        if (i == Q) {
            i64 n = al[1] + 1;
            for (int j = 2; j < Q; j++) n += pv[j];
            if (n < 5) return;
            i64 D = 0;
            for (int j = 2; j < Q; j++) D += al[j] - pv[j];
            i64 raw = 0;
            for (int j = 1; j < Q; j++)
                for (int k = j; k < Q; k++) {
                    if (abs(j + k - Q) <= 1) {
                        raw += (j == k ? al[j] * (al[j] + 1) / 2 : al[j] * al[k]);
                    }
                }
            if (raw == 0) return;
            if (delta < Q / 2 - 1) return;
            for (i64 aq = 1; aq <= raw; aq++) {
                if (aq * (Q + delta) <= (n - 1) * H) continue;
                i64 A0 = (Q - n) * D + Q * aq - n * (n - 1 + delta);
                i64 B0 = (Q - 1) * D - (n + aq) * delta;
                i64 num = B0 - H - aq + 1;
                i64 pmin = max<i64>(0, ceil_div(num, delta + 1));
                i64 pmax = min({floor_div(A0 - 1, H + delta - 1),
                                floor_div(A0 - B0 - 1, H - 1),
                                floor_div(H + aq - 3 * n - 1, 2)});
                if (pmin > pmax) continue;
                for (i64 pq = pmin; pq <= pmax; pq++) {
                    i64 m = H + aq + pq;
                    i64 e = n + pq;
                    if (m < 20 || 3 * e >= m) continue;
                    i64 A = A0 - pq * (H + delta - 1);
                    i64 B = B0 - pq * delta;
                    i64 lo = max<i64>(0, B);
                    i64 hi = min({A - 1, m - 1, m - 2});
                    if (lo > hi) continue;
                    lo = max(lo, A0 + PhiSafe(Q, n));
                    if (lo > hi) continue;
                    i64 nT = n - pv[Q - 1];
                    if (nT < 2) continue;
                    i64 pT = pv[Q - 1] + pq + aq;
                    lo = max(lo, B + pT * delta + Phi(Q - 1, nT));
                    if (lo > hi) continue;
                    for (i64 rho = lo; rho <= hi; rho++) {
                        i64 rstar = m - 1 - rho;
                        if (al[1] > rstar) continue;
                        bool ok = true;
                        for (int s = 2; s < Q; s++) {
                            if (al[s] - pv[s] > cap_at(s, al, rho, m)) { ok = false; break; }
                        }
                        if (!ok) continue;
                        if (aq > cap_at(Q, al, rho, m)) continue;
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
        for (i64 v = 0; v <= al[i]; v++) {
            pv[i] = v;
            gen_p(i + 1, H, delta);
        }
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
    if (argc < 4) { fprintf(stderr, "usage: enum_m7 q L outfile\n"); return 2; }
    Q = atoi(argv[1]);
    L0 = atoi(argv[2]);
    for (int n = 0; n < 200; n++) {
        combv[n][0] = 1;
        for (int k = 1; k < 20; k++) combv[n][k] = 0;
        for (int k = 1; k < 20 && k <= n; k++) combv[n][k] = combv[n - 1][k - 1] + combv[n - 1][k];
    }
    Enum e;
    e.out = fopen(argv[3], "w");
    if (!e.out) { perror("fopen"); return 1; }
    e.gen_alpha(1, L0 - Q);
    fclose(e.out);
    printf("q=%d L=%d rows=%lld\n", Q, L0, e.rows);
    return 0;
}
