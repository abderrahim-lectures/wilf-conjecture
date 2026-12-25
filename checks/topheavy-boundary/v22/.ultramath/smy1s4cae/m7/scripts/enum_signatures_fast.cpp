// Fast exact C++ re-implementation of .ultramath/smxxp4gfx/m1/scripts/enum_signatures.py
// for fixed (q,L).  Exact integer arithmetic only.  Output row order matches the
// Python generator exactly (tested byte-identically on q=6,L=36,37 and q=5,L=32).
#include <bits/stdc++.h>
using namespace std;
using int64 = long long;

static inline int64 floor_div(int64 a, int64 b) {
    // b > 0; floor(a/b) as in Python //
    if (a >= 0) return a / b;
    return - ((-a + b - 1) / b);
}
static inline int64 ceil_div(int64 a, int64 b) {
    // b > 0
    return -floor_div(-a, b);
}
static int64 comb_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    int64 r = 1;
    for (int i = 1; i <= k; i++) {
        r = r * (n - k + i) / i;
    }
    return r;
}
static inline int64 Phi(int q, int n) {
    return (int64)n * n - comb_small(n + q - 2, q - 1);
}

struct RowGen {
    int q; int64 L;
    ofstream out;
    int64 a[16];
    int64 p2[16];
    int64 rows = 0;

    RowGen(int q_, int64 L_, const string &path) : q(q_), L(L_), out(path) {}

    void caps_for(int64 rho, int64 m, int64 cap[16]) {
        int64 Lm = rho;
        int64 L0 = m;
        int64 Lp = m - rho - 1; if (Lp < 0) Lp = 0;
        for (int i = 0; i <= q; i++) cap[i] = 0;
        for (int i = 2; i <= q; i++) {
            int64 tot = 0;
            for (int kappa = -1; kappa <= 1; kappa++) {
                int64 s = 0;
                for (int j = 1; j <= q - 1; j++) {
                    int k = i - kappa - j;
                    if (k < j || k > q - 1 || k < 1) continue;
                    if (kappa == -1 && (j == 1 || k == 1)) continue;
                    if (j == k) s += a[j] * (a[j] + 1) / 2;
                    else s += a[j] * a[k];
                }
                if (s == 0) continue;
                int64 ln = (kappa == -1 ? Lm : (kappa == 0 ? L0 : Lp));
                tot += (ln < s ? ln : s);
            }
            cap[i] = tot;
        }
    }

    void emit_row(int64 n, int64 D, int64 delta, int64 aq, int64 pq,
                  int64 m, int64 e, int64 rho) {
        // L, a[1..q-1], p2[2..q-1], n,D,delta,aq,pq,m,e,rho,0,0
        out << L;
        for (int i = 1; i <= q - 1; i++) out << ' ' << a[i];
        for (int i = 2; i <= q - 1; i++) out << ' ' << p2[i];
        out << ' ' << n << ' ' << D << ' ' << delta << ' ' << aq << ' ' << pq
            << ' ' << m << ' ' << e << ' ' << rho << " 0 0\n";
        rows++;
    }

    void process_p_tuple() {
        int qq = q;
        int64 n = a[1] + 1;
        for (int i = 2; i <= qq - 1; i++) n += p2[i];
        if (n < 5) return;
        int64 D = 0;
        for (int i = 2; i <= qq - 1; i++) D += a[i] - p2[i];
        int64 raw = 0;
        for (int j = 1; j <= qq - 1; j++) {
            for (int k = j; k <= qq - 1; k++) {
                int d = j + k - qq; if (d < 0) d = -d;
                if (d <= 1) {
                    if (j == k) raw += a[j] * (a[j] + 1) / 2;
                    else raw += a[j] * a[k];
                }
            }
        }
        if (raw == 0) return;
        int64 H = 1;
        for (int i = 1; i <= qq - 1; i++) H += a[i];
        int64 delta = 0;
        for (int i = 1; i <= qq - 2; i++) delta += (int64)(qq - 1 - i) * a[i];
        for (int64 aq = 1; aq <= raw; aq++) {
            if (aq * (qq + delta) <= (n - 1) * H) continue;
            int64 A0 = (int64)(qq - n) * D + (int64)qq * aq - n * (n - 1 + delta);
            int64 B0 = (int64)(qq - 1) * D - (n + aq) * delta;
            int64 pmax1 = floor_div(A0 - 1, H + delta - 1);
            int64 pmax2 = floor_div(A0 - B0 - 1, H - 1);
            int64 num = B0 - H - aq + 1;
            int64 pmin = max<int64>(0, -floor_div(-num, delta + 1));
            int64 pmax3 = floor_div(H + aq - 3 * n - 1, 2);
            int64 pmax = min(pmax1, min(pmax2, pmax3));
            if (pmin > pmax) continue;
            for (int64 pq = pmin; pq <= pmax; pq++) {
                int64 m = H + aq + pq;
                int64 e = n + pq;
                if (m < 20 || 3 * e >= m) continue;
                int64 A = A0 - pq * (H + delta - 1);
                int64 B = B0 - pq * delta;
                int64 lo = max<int64>(0, B);
                int64 hi = min(A - 1, min(m - 1, m - 2));
                if (lo > hi) continue;
                int64 lo2 = max(lo, A0 + Phi(qq, (int)n));
                if (lo2 > hi) continue;
                int64 nT = n - p2[qq - 1];
                if (nT < 2) continue;
                if (delta < qq / 2 - 1) continue;
                int64 pT = p2[qq - 1] + pq + aq;
                int64 lo3 = max(lo2, B + pT * delta + Phi(qq - 1, (int)nT));
                if (lo3 > hi) continue;
                for (int64 rho = lo3; rho <= hi; rho++) {
                    int64 rstar = m - 1 - rho;
                    if (a[1] > rstar) continue;
                    int64 cap[16];
                    caps_for(rho, m, cap);
                    bool ok = true;
                    for (int i = 2; i <= qq - 1; i++) {
                        if (a[i] - p2[i] > cap[i]) { ok = false; break; }
                    }
                    if (!ok || aq > cap[qq]) continue;
                    emit_row(n, D, delta, aq, pq, m, e, rho);
                }
            }
        }
    }

    void gen_p(int i) {
        if (i == q) { process_p_tuple(); return; }
        for (int64 v = 0; v <= a[i]; v++) {
            p2[i] = v;
            gen_p(i + 1);
        }
        p2[i] = 0;
    }

    void gen_alpha(int i, int64 rem) {
        if (i == q) {
            if (rem == 0) {
                gen_p(2);
            }
            return;
        }
        int64 w = q - i;
        int64 vmax = floor_div(rem, w);
        for (int64 v = 0; v <= vmax; v++) {
            a[i] = v;
            gen_alpha(i + 1, rem - v * w);
        }
        a[i] = 0;
    }

    void run() {
        memset(a, 0, sizeof(a));
        memset(p2, 0, sizeof(p2));
        gen_alpha(1, L - q);
        out.close();
    }
};

int main(int argc, char **argv) {
    if (argc < 4) { cerr << "usage: enum_signatures_fast q L outfile\n"; return 1; }
    int q = atoi(argv[1]);
    int64 L = atoll(argv[2]);
    string out = argv[3];
    RowGen rg(q, L, out);
    rg.run();
    cout << "q=" << q << " L=" << L << " rows=" << rg.rows << "\n";
    return 0;
}
