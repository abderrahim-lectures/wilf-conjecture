// Third, independent exact row checker for the necessary conditions (N1)-(N5)
// plus the exact p_q criterion and depth bounds, for a saved signature list.
// Row format: L0, alpha_1..alpha_{q-1}, p_2..p_{q-1},
//             n, D, delta, alpha_q, p_q, m, e, rho, 0, 0.
// All arithmetic exact (long long / __int128).  No floating point.
// Usage: verify_rows q file     -> prints VERIFY_ROWS PASS q=.. rows=..
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

static i128 choose(int n, int k) {
    if (n < 0 || k < 0 || k > n) return 0;
    i128 r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}
static i128 Phi(int q, i64 n) { return (i128)n * n - choose((int)n + q - 2, q - 1); }
static i128 BQ(int q, i64 n) {
    i128 best = (i128(1) << 120);
    for (int k = 1; k <= q; k++) {
        i128 v = (i128)(q - k) * ((i128)n * n - choose((int)n + k - 1, k));
        if (v < best) best = v;
    }
    return best;
}
static i128 PhiSafe(int q, i64 n) { return (q <= 9 ? Phi(q, n) : (q == 10 ? BQ(q, n) : Phi(q, n))); }

static i128 cap_at(int Q, int i, const vector<i64> &a, i64 rho, i64 m) {
    i64 Lm = rho, L0v = m, Lp = max<i64>(0, m - rho - 1);
    i128 tot = 0;
    for (int kap = -1; kap <= 1; kap++) {
        i128 s = 0;
        for (int j = 1; j < Q; j++) {
            int k = i - kap - j;
            if (k < j || k > Q - 1 || k < 1) continue;
            if (kap == -1 && (j == 1 || k == 1)) continue;
            i64 x = a[j], y = a[k];
            s += (j == k ? (i128)x * (x + 1) / 2 : (i128)x * y);
        }
        if (s == 0) continue;
        i64 ln = (kap == -1 ? Lm : (kap == 0 ? L0v : Lp));
        tot += min((i128)ln, s);
    }
    return tot;
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: verify_rows q file\n"); return 2; }
    int Q = atoi(argv[1]);
    if (Q < 2 || Q > 12) { fprintf(stderr, "bad q\n"); return 2; }
    ifstream fin(argv[2]);
    if (!fin) { perror("open"); return 2; }
    string line;
    long long rows = 0;
    const int NF = 2 * Q + 8;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        stringstream ss(line);
        vector<i64> v;
        i64 x;
        while (ss >> x) v.push_back(x);
        if ((int)v.size() != NF) {
            printf("FAIL rows=%lld bad_field_count=%zu expected=%d\n", rows, v.size(), NF);
            return 1;
        }
        i64 L0 = v[0];
        vector<i64> al(Q, 0), pv(Q, 0);
        for (int j = 1; j <= Q - 1; j++) al[j] = v[j];
        for (int j = 2; j <= Q - 1; j++) pv[j] = v[Q + j - 2];
        int idx = 2 * Q - 2;
        i64 n = v[idx], D = v[idx + 1], delta = v[idx + 2], aq = v[idx + 3],
            pq = v[idx + 4], m = v[idx + 5], e = v[idx + 6], rho = v[idx + 7];
        if (v[idx + 8] != 0 || v[idx + 9] != 0) {
            printf("FAIL rows=%lld trailing_nonzero\n", rows); return 1;
        }
        auto fail = [&](const char *why) {
            printf("FAIL rows=%lld reason=%s L=%lld\n", rows, why, (long long)L0);
            return 1;
        };
        // N4: level/profile identities
        i64 H = 1;
        for (int j = 1; j <= Q - 1; j++) H += al[j];
        i64 delta_c = 0;
        for (int j = 1; j <= Q - 2; j++) delta_c += (i64)(Q - 1 - j) * al[j];
        if (delta_c != delta) return fail("delta_identity");
        i64 Lc = Q;
        for (int j = 1; j <= Q - 1; j++) Lc += (i64)(Q - j) * al[j];
        if (Lc != L0) return fail("L_identity");
        i64 nc = al[1] + 1;
        for (int j = 2; j <= Q - 1; j++) nc += pv[j];
        if (nc != n) return fail("n_identity");
        i64 Dc = 0;
        for (int j = 2; j <= Q - 1; j++) Dc += al[j] - pv[j];
        if (Dc != D) return fail("D_identity");
        if (H + aq + pq != m) return fail("m_identity");
        if (n + pq != e) return fail("e_identity");
        // N1
        if (n < 5 || m < 20 || 3 * e >= m || rho < 0 || rho > m - 2) return fail("N1");
        // N2
        if (aq < 1) return fail("N2_aq");
        if (delta < Q / 2 - 1) return fail("N2_delta");
        i64 nT = n - pv[Q - 1];
        if (nT < 2) return fail("N2_nT");
        // p_i <= alpha_i
        for (int j = 2; j <= Q - 1; j++)
            if (pv[j] < 0 || pv[j] > al[j]) return fail("p_le_alpha");
        for (int j = 1; j <= Q - 1; j++)
            if (al[j] < 0) return fail("alpha_negative");
        // alpha_1 <= m-1-rho
        if (al[1] > m - 1 - rho) return fail("alpha1_cap");
        // exact p_q criterion, direct W and W(T) forms
        i64 A0 = (Q - n) * D + Q * aq - n * (n - 1 + delta);
        i64 B0 = (Q - 1) * D - (n + aq) * delta;
        i64 A = A0 - pq * (H + delta - 1);
        i64 B = B0 - pq * delta;
        if (!(B <= rho && rho <= A - 1)) return fail("pq_interval");
        i64 c = Q * m - rho;
        i64 W = e * L0 - c;
        i64 WT = (e + aq) * delta + rho - (Q - 1) * D;
        if (W >= 0) return fail("W_not_neg");
        if (WT < 0) return fail("WT_not_nonneg");
        if (W != rho - A) return fail("W_identity");
        if (WT != rho - B) return fail("WT_identity");
        // strict consequence of p_q criterion
        if (!((i128)aq * (Q + delta) > (i128)(n - 1) * H)) return fail("strict_consequence");
        // N3 depth bounds
        i64 dq = m - pq; // = H + aq
        i64 W0 = n * L0 - Q * dq + rho;
        if ((i128)W0 < PhiSafe(Q, n)) return fail("depth_bound_S");
        if ((i128)W0 != (i128)W - (i128)pq * (L0 - Q)) return fail("W0_identity");
        i64 pT = pv[Q - 1] + pq + aq;
        i64 LT = (Q - 1) + delta;
        i64 W0T = nT * LT - (Q - 1) * (m - pT) + rho;
        if ((i128)W0T < Phi(Q - 1, nT)) return fail("depth_bound_T");
        // N5 carry caps
        for (int s = 2; s <= Q - 1; s++)
            if ((i128)(al[s] - pv[s]) > cap_at(Q, s, al, rho, m)) return fail("cap_s");
        if ((i128)aq > cap_at(Q, Q, al, rho, m)) return fail("cap_q");
        // raw pair count bound on aq (implied by cap_q; checked for completeness)
        i128 raw = 0;
        for (int j = 1; j <= Q - 1; j++)
            for (int k = j; k <= Q - 1; k++)
                if (abs(j + k - Q) <= 1)
                    raw += (j == k ? (i128)al[j] * (al[j] + 1) / 2 : (i128)al[j] * al[k]);
        if ((i128)aq > raw) return fail("raw_bound");
        rows++;
    }
    printf("VERIFY_ROWS PASS q=%d rows=%lld\n", Q, rows);
    return 0;
}
