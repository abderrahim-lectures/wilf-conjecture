// Independent exact checker for direct-Kunz necessary-condition row lists.
// Written from the documented profile identities, (N1)-(N5), the exact p_q
// interval criterion and the all-profile depth bounds; exact integer
// arithmetic only (long long / __int128), no floating point.
//
// Usage: indep_check_rows q m minL file1 [file2 ...]
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

static i128 choose_exact(int n, int k) {
    if (n < 0 || k < 0 || k > n) return 0;
    i128 r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static i128 Phi_q(int q, i64 n) {
    return (i128)n * n - choose_exact((int)n + q - 2, q - 1);
}

static i128 B_q(int q, i64 n) {
    i128 best = (i128(1) << 120);
    for (int k = 1; k <= q; k++) {
        i128 v = (i128)(q - k) * ((i128)n * n - choose_exact((int)n + k - 1, k));
        if (v < best) best = v;
    }
    return best;
}

static i128 depth_bound(int q, i64 n) {
    if (q <= 9) return Phi_q(q, n);
    if (q == 10) return B_q(q, n);
    return Phi_q(q, n);
}

static i128 cap_at(int Q, int s, const i64 *a, i64 rho, i64 m) {
    i128 tot = 0;
    for (int kap = -1; kap <= 1; kap++) {
        i128 ss = 0;
        for (int j = 1; j <= Q - 1; j++) {
            int k = s - kap - j;
            if (k < j || k > Q - 1 || k < 1) continue;
            if (kap == -1 && (j == 1 || k == 1)) continue;
            i64 x = a[j], y = a[k];
            ss += (j == k ? (i128)x * (x + 1) / 2 : (i128)x * y);
        }
        if (ss == 0) continue;
        i64 ln;
        if (kap == -1) ln = rho;
        else if (kap == 0) ln = m;
        else { ln = m - rho - 1; if (ln < 0) ln = 0; }
        tot += min((i128)ln, ss);
    }
    return tot;
}

struct FastInput {
    static const int BS = 1 << 20;
    vector<unsigned char> buf;
    size_t pos = 0, len = 0;
    FILE *f = nullptr;
    FastInput(const string &path) {
        buf.resize(BS);
        f = fopen(path.c_str(), "rb");
        if (!f) { fprintf(stderr, "cannot open %s\n", path.c_str()); exit(2); }
    }
    ~FastInput() { if (f) fclose(f); }
    inline int gc() {
        if (pos >= len) {
            len = fread(buf.data(), 1, BS, f);
            pos = 0;
            if (len == 0) return -1;
        }
        return (int)buf[pos++];
    }
    inline int peek() {
        if (pos >= len) {
            len = fread(buf.data(), 1, BS, f);
            pos = 0;
            if (len == 0) return -1;
        }
        return (int)buf[pos];
    }
    // Strict row parser: exactly NF integers separated by single spaces,
    // terminated by '\n' (optional '\r' before).  Leading '-' is accepted so
    // malformed negative fields are reported by the semantic checks.
    bool read_row(int NF, i64 *v) {
        for (int i = 0; i < NF; i++) {
            int c = gc();
            bool neg = false;
            if (c == '-') { neg = true; c = gc(); }
            if (c < '0' || c > '9') return false;
            i64 x = 0;
            while (c >= '0' && c <= '9') {
                x = x * 10 + (c - '0');
                c = gc();
            }
            v[i] = neg ? -x : x;
            if (i + 1 < NF) {
                if (c != ' ') return false;
            } else {
                if (c == '\r') c = gc();
                if (c != '\n') return false;
            }
        }
        return true;
    }
};

static string check_row(int Q, int M, int MINL, const i64 *v) {
    i64 a[20] = {0}, p[20] = {0};
    i64 L = v[0];
    for (int j = 1; j <= Q - 1; j++) a[j] = v[j];
    for (int j = 2; j <= Q - 1; j++) p[j] = v[Q + j - 2];
    int idx = 2 * Q - 2;
    i64 n = v[idx], D = v[idx + 1], delta = v[idx + 2], aq = v[idx + 3],
        pq = v[idx + 4], m = v[idx + 5], e = v[idx + 6], rho = v[idx + 7];
    if (v[idx + 8] != 0 || v[idx + 9] != 0) return "trailing_nonzero";
    for (int j = 1; j <= Q - 1; j++)
        if (a[j] < 0) return "alpha_negative";
    for (int j = 2; j <= Q - 1; j++)
        if (p[j] < 0 || p[j] > a[j]) return "p_out_of_range";
    if (aq < 0 || pq < 0 || rho < 0 || m < 1 || n < 0 || e < 0) return "negative_field";
    if (m != M) return "m_cell_mismatch";
    if (L < MINL) return "L_below_minL";
    // Profile identities
    i64 H = 1;
    for (int j = 1; j <= Q - 1; j++) H += a[j];
    i64 delta_c = 0;
    for (int j = 1; j <= Q - 2; j++) delta_c += (i64)(Q - 1 - j) * a[j];
    if (delta_c != delta) return "delta_identity";
    i64 Lc = Q;
    for (int j = 1; j <= Q - 1; j++) Lc += (i64)(Q - j) * a[j];
    if (Lc != L) return "L_identity";
    i64 nc = 1 + a[1];
    for (int j = 2; j <= Q - 1; j++) nc += p[j];
    if (nc != n) return "n_identity";
    i64 Dc = 0;
    for (int j = 2; j <= Q - 1; j++) Dc += a[j] - p[j];
    if (Dc != D) return "D_identity";
    if (H + aq + pq != m) return "m_identity";
    if (n + pq != e) return "e_identity";
    if (pq > m || aq > m) return "count_exceeds_m";
    // (N1)
    if (n < 5 || m < 20 || (i128)3 * e >= m) return "N1";
    if (rho > m - 2) return "N1_rho";
    // (N2)
    if (aq < 1) return "N2_aq";
    if (delta < Q / 2 - 1) return "N2_delta";
    i64 nT = n - p[Q - 1];
    if (nT < 2) return "N2_nT";
    if (a[1] > m - 1 - rho) return "alpha1_cap";
    // Exact p_q interval criterion
    i64 A0 = (Q - n) * D + (i64)Q * aq - n * (n - 1 + delta);
    i64 B0 = (i64)(Q - 1) * D - (n + aq) * delta;
    i64 A = A0 - pq * (H + delta - 1);
    i64 B = B0 - pq * delta;
    if (!(B <= rho && rho <= A - 1)) return "pq_interval";
    i64 c = (i64)Q * m - rho;
    i64 W = e * L - c;
    i64 WT = (e + aq) * delta + rho - (i64)(Q - 1) * D;
    if (W >= 0) return "W_not_negative";
    if (WT < 0) return "WT_negative";
    if (W != rho - A) return "W_identity";
    if (WT != rho - B) return "WT_identity";
    if ((i128)aq * (Q + delta) <= (i128)(n - 1) * H) return "strict_consequence";
    if ((i128)5 * L >= (i128)Q * m) return "fiveL_ge_qm";
    // (N3) depth bounds and exact W0 identities
    i64 dq = m - pq;
    i64 W0 = n * L - (i64)Q * dq + rho;
    if ((i128)W0 < depth_bound(Q, n)) return "depth_bound_S";
    if ((i128)W0 != (i128)W - (i128)pq * (L - Q)) return "W0_identity";
    i64 pT = p[Q - 1] + pq + aq;
    i64 LT = (Q - 1) + delta;
    i64 W0T = nT * LT - (i64)(Q - 1) * (m - pT) + rho;
    if ((i128)W0T < depth_bound(Q - 1, nT)) return "depth_bound_T";
    // (N5) carry caps
    for (int s = 2; s <= Q - 1; s++)
        if ((i128)(a[s] - p[s]) > cap_at(Q, s, a, rho, m)) return "cap_s";
    if ((i128)aq > cap_at(Q, Q, a, rho, m)) return "cap_q";
    // raw adjacent-level pair count bound on alpha_q
    i128 raw = 0;
    for (int j = 1; j <= Q - 1; j++)
        for (int k = j; k <= Q - 1; k++)
            if (llabs((long long)j + k - Q) <= 1)
                raw += (j == k ? (i128)a[j] * (a[j] + 1) / 2 : (i128)a[j] * a[k]);
    if ((i128)aq > raw) return "raw_bound";
    return "";
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: indep_check_rows q m minL file1 [file2 ...]\n");
        return 2;
    }
    int Q = atoi(argv[1]), M = atoi(argv[2]), MINL = atoi(argv[3]);
    if (Q < 2 || Q > 12) { fprintf(stderr, "bad q\n"); return 2; }
    const int NF = 2 * Q + 8;
    i64 v[64];
    i64 rows = 0;
    for (int fi = 4; fi < argc; fi++) {
        string path = argv[fi];
        FastInput in(path);
        while (true) {
            if (in.peek() < 0) break;
            if (!in.read_row(NF, v)) {
                fprintf(stderr, "FAIL q=%d m=%d file=%s rows=%lld reason=parse\n",
                        Q, M, path.c_str(), (long long)rows);
                return 1;
            }
            string why = check_row(Q, M, MINL, v);
            if (!why.empty()) {
                fprintf(stderr, "FAIL q=%d m=%d file=%s rows=%lld reason=%s L=%lld\n",
                        Q, M, path.c_str(), (long long)rows, why.c_str(), (long long)v[0]);
                return 1;
            }
            rows++;
        }
    }
    printf("INDEP_CHECK_ROWS PASS q=%d m=%d minL=%d rows=%lld\n", Q, M, MINL, (long long)rows);
    return 0;
}
