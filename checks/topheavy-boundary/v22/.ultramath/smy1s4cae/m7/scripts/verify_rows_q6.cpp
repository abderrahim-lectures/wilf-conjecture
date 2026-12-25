// Independent exact row-level verifier for (N1)-(N5), the exact p_q interval
// criterion, and the level/profile identities, for depth q=6 lists produced
// by enum_signatures(.py|_fast).  Exact int64 integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
using int64 = long long;

static inline int64 floor_div(int64 a, int64 b) {
    if (a >= 0) return a / b;
    return - ((-a + b - 1) / b);
}
static int64 comb_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    int64 r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}
static inline int64 Phi(int q, int n) {
    return (int64)n * n - comb_small(n + q - 2, q - 1);
}

int main(int argc, char **argv) {
    if (argc < 3) { cerr << "usage: verify_rows_q6 q infile [expectedL]\n"; return 1; }
    int q = atoi(argv[1]);
    string fn = argv[2];
    int64 expectedL = (argc >= 4 ? atoll(argv[3]) : -1);
    ifstream f(fn);
    if (!f) { cerr << "cannot open " << fn << "\n"; return 1; }
    string line;
    int64 lineno = 0, bad = 0, rows = 0;
    while (getline(f, line)) {
        if (line.empty()) continue;
        lineno++;
        vector<int64> v;
        {
            stringstream ss(line);
            int64 x;
            while (ss >> x) v.push_back(x);
        }
        auto fail = [&](const string &msg) {
            if (bad < 20) cout << "BAD line " << lineno << ": " << msg << "\n";
            bad++;
        };
        if ((int)v.size() != 2 * q + 8) { fail("size"); continue; }
        int64 L = v[0];
        if (expectedL >= 0 && L != expectedL) fail("L != expected");
        int64 a[16]; int64 p[16]; int64 p2[16];
        for (int i = 1; i <= q - 1; i++) a[i] = v[i];
        for (int i = 2; i <= q - 1; i++) p2[i] = v[i + q - 2];
        int idx = 2 * q - 2; // v[10] for q=6
        int64 n = v[idx], D = v[idx+1], delta = v[idx+2], aq = v[idx+3],
              pq = v[idx+4], m = v[idx+5], e = v[idx+6], rho = v[idx+7];
        if (v[idx+8] != 0 || v[idx+9] != 0) fail("tail not zero");
        p[1] = a[1] + 1;
        for (int i = 2; i <= q - 1; i++) p[i] = p2[i];
        // nonneg + bounds
        for (int i = 1; i <= q - 1; i++) {
            if (a[i] < 0) fail("alpha negative");
            if (i >= 2 && (p[i] < 0 || p[i] > a[i])) fail("p_i range");
        }
        if (aq < 1 || pq < 0) fail("aq/pq range");
        int64 sumAi = 0, H = 1, delta2 = 0, n2 = 0, D2 = 0;
        int64 L2 = q;
        for (int i = 1; i <= q - 1; i++) {
            sumAi += a[i]; H += a[i];
            n2 += p[i];
            L2 += (int64)(q - i) * a[i];
            if (i <= q - 2) delta2 += (int64)(q - 1 - i) * a[i];
            if (i >= 2) D2 += a[i] - p[i];
        }
        if (L != L2) fail("L identity");
        if (n != n2) fail("n identity");
        if (D != D2) fail("D identity");
        if (delta != delta2) fail("delta identity");
        if (m != H + aq + pq) fail("m identity");
        if (e != n + pq) fail("e identity");
        // (N1)
        if (n < 5) fail("N1 n<5");
        if (m < 20) fail("N1 m<20");
        if (3 * e >= m) fail("N1 3e>=m");
        if (rho < 0 || rho > m - 2) fail("N1 rho range");
        // (N2)
        int64 nT = n - p[q - 1];
        if (aq < 1) fail("N2 aq<1");
        if (nT < 2) fail("N2 nT<2");
        if (delta < q / 2 - 1) fail("N2 delta");
        // p_q criterion quantities
        int64 A0 = (int64)(q - n) * D + (int64)q * aq - n * (n - 1 + delta);
        int64 B0 = (int64)(q - 1) * D - (n + aq) * delta;
        int64 A = A0 - pq * (H + delta - 1);
        int64 B = B0 - pq * delta;
        // exact criterion inequalities
        if (!(aq * (q + delta) > (n - 1) * H)) fail("criterion aq(q+delta)");
        int64 pmax1 = floor_div(A0 - 1, H + delta - 1);
        int64 pmax2 = floor_div(A0 - B0 - 1, H - 1);
        int64 num = B0 - H - aq + 1;
        int64 pmin = max<int64>(0, -floor_div(-num, delta + 1));
        int64 pmax3 = floor_div(H + aq - 3 * n - 1, 2);
        int64 pmax = min(pmax1, min(pmax2, pmax3));
        if (pq < pmin || pq > pmax) fail("p_q interval");
        // rho interval / W(S)<0<=W(T) / raw depth bounds
        int64 lo = max<int64>(0, B);
        int64 hi = min(A - 1, min(m - 1, m - 2));
        if (rho < lo || rho > hi) fail("rho A/B interval");
        if (!(rho - A < 0)) fail("W(S)>=0");
        if (!(rho - B >= 0)) fail("W(T)<0");
        int64 W0 = rho - A0;
        if (W0 != n * L - (int64)q * (m - pq) + rho) fail("W0 direct mismatch");
        if (W0 < Phi(q, (int)n)) fail("N3 W0(S)<Phi_q");
        int64 LT = (q - 1) + delta;
        int64 pT = p[q - 1] + pq + aq;
        int64 W0T = rho - (B + pT * delta); // equals nT*LT-(q-1)*(m-pT)+rho
        int64 W0T_direct = nT * LT - (int64)(q - 1) * (m - pT) + rho;
        if (W0T != W0T_direct) fail("W0(T) direct mismatch");
        if (W0T < Phi(q - 1, (int)nT)) fail("N3 W0(T)<Phi_{q-1}");
        // (N5) caps
        int64 Lm = rho, L0 = m, Lp = m - rho - 1; if (Lp < 0) Lp = 0;
        int64 cap[16]; fill(cap, cap + 16, 0);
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
        for (int i = 2; i <= q - 1; i++) if (a[i] - p[i] > cap[i]) fail("N5 eta_i");
        if (aq > cap[q]) fail("N5 aq");
        // rho upper from narrowed criterion
        if (a[1] > m - 1 - rho) fail("alpha1 > rstar");
        int64 lo2 = max(lo, A0 + Phi(q, (int)n));
        if (rho < lo2) fail("rho < A0+Phi_q");
        if (rho < B + pT * delta + Phi(q - 1, (int)nT)) fail("rho < B+pT delta+Phi_{q-1}");
        rows++;
    }
    cout << "verify_rows_q6 q=" << q << " rows=" << rows << " bad=" << bad << "\n";
    return bad == 0 ? 0 : 1;
}
