// Independent exact checker for the (q,m)=(10,38) direct-Kunz necessary-condition rows.
// Reads shard file(s), parses every row (2q+8 signed integers), and checks the exact
// identities (N1)-(N5), exact p_q interval, W<0 and W(T)>=0, and depth bounds
// (BQ for q=10, Phi for q=9).  Exact integer arithmetic (long long / __int128),
// no floating point.
// Usage: check_rows q file            (one file; exact PASS/FAIL line)
//        check_rows q file1 file2 ... (batch; per-file PASS with path + summary)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
using i64 = long long;
using i128 = __int128_t;

static i128 binom(i64 n, int k) {
    if (n < 0 || k < 0 || k > n) return 0;
    i128 r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}
static i128 Phi(int q, i64 n) { return (i128)n * n - binom(n + q - 2, q - 1); }
static i128 BQ(int q, i64 n) {
    i128 best = ((i128)1 << 120);
    for (int k = 1; k <= q; k++) {
        i128 v = (i128)(q - k) * ((i128)n * n - binom(n + k - 1, k));
        if (v < best) best = v;
    }
    return best;
}
static i128 depth_bound(int q, i64 n) { return (q == 10) ? BQ(q, n) : Phi(q, n); }
static i128 carry_cap(int Q, int i, const i64 *al, i64 rho, i64 m) {
    i64 Lneg = rho, Lzero = m, Lpos = m - rho - 1;
    if (Lpos < 0) Lpos = 0;
    i128 tot = 0;
    for (int kap = -1; kap <= 1; kap++) {
        i128 pairs = 0;
        for (int j = 1; j < Q; j++) {
            int k = i - kap - j;
            if (k < j || k > Q - 1 || k < 1) continue;
            if (kap == -1 && (j == 1 || k == 1)) continue;
            i64 x = al[j], y = al[k];
            pairs += (j == k) ? (i128)x * (x + 1) / 2 : (i128)x * y;
        }
        if (pairs == 0) continue;
        i64 lim = (kap == -1 ? Lneg : (kap == 0 ? Lzero : Lpos));
        tot += (pairs < lim ? pairs : (i128)lim);
    }
    return tot;
}

static int check_one(int Q, const char *path, i64 &rows_out, bool with_path) {
    const int NF = 2 * Q + 8;
    FILE *fp = std::fopen(path, "rb");
    if (!fp) { std::printf("FAIL open path=%s\n", path); return 1; }
    std::fseek(fp, 0, SEEK_END);
    long fsz = std::ftell(fp);
    std::fseek(fp, 0, SEEK_SET);
    std::vector<char> buf((size_t)fsz + 1);
    if (fsz > 0 && std::fread(buf.data(), 1, (size_t)fsz, fp) != (size_t)fsz) {
        std::fclose(fp); std::printf("FAIL read_error path=%s\n", path); return 1;
    }
    std::fclose(fp);
    buf[(size_t)fsz] = 0;
    const char *p = buf.data();
    const char *end = p + fsz;
    i64 rows = 0;
    auto fail = [&](const char *why) {
        if (with_path) std::printf("FAIL rows=%lld reason=%s path=%s\n", rows, why, path);
        else std::printf("FAIL rows=%lld reason=%s\n", rows, why);
        return 1;
    };
    while (p < end) {
        if (*p == '\n') return fail("empty_line");
        i64 val[64];
        int nf = 0;
        while (p < end && *p != '\n') {
            while (p < end && (*p == ' ' || *p == '\t')) p++;
            if (p >= end || *p == '\n') break;
            bool neg = false;
            if (*p == '-') { neg = true; p++; }
            else if (*p == '+') { p++; }
            if (p >= end || *p < '0' || *p > '9') return fail("bad_char");
            i64 v = 0;
            while (p < end && *p >= '0' && *p <= '9') { v = v * 10 + (*p - '0'); p++; }
            if (neg) v = -v;
            if (nf >= 64) return fail("too_many_fields");
            val[nf++] = v;
        }
        if (p < end && *p == '\n') p++;
        if (nf != NF) return fail("field_count");
        i64 L0 = val[0];
        i64 al[16] = {0}, pv[16] = {0};
        for (int j = 1; j <= Q - 1; j++) al[j] = val[j];
        for (int j = 2; j <= Q - 1; j++) pv[j] = val[Q + j - 2];
        int base = 2 * Q - 2;
        i64 n = val[base], D = val[base + 1], delta = val[base + 2];
        i64 aq = val[base + 3], pq = val[base + 4], m = val[base + 5];
        i64 e = val[base + 6], rho = val[base + 7];
        if (val[base + 8] != 0 || val[base + 9] != 0) return fail("trailing_nonzero");
        i64 H = 1, Lcalc = Q, delcalc = 0, ncalc = al[1] + 1, Dcalc = 0;
        for (int j = 1; j <= Q - 1; j++) {
            H += al[j];
            Lcalc += (i64)(Q - j) * al[j];
            if (j <= Q - 2) delcalc += (i64)(Q - 1 - j) * al[j];
        }
        for (int j = 2; j <= Q - 1; j++) { ncalc += pv[j]; Dcalc += al[j] - pv[j]; }
        if (Lcalc != L0) return fail("L_identity");
        if (delcalc != delta) return fail("delta_identity");
        if (ncalc != n) return fail("n_identity");
        if (Dcalc != D) return fail("D_identity");
        if (H + aq + pq != m) return fail("m_identity");
        if (n + pq != e) return fail("e_identity");
        if (n < 5 || m < 20 || 3 * e >= m || rho < 0 || rho > m - 2) return fail("N1");
        if (aq < 1) return fail("N2_aq");
        if (delta < Q / 2 - 1) return fail("N2_delta");
        i64 nT = n - pv[Q - 1];
        if (nT < 2) return fail("N2_nT");
        for (int j = 1; j <= Q - 1; j++) if (al[j] < 0) return fail("alpha_negative");
        for (int j = 2; j <= Q - 1; j++) {
            if (pv[j] < 0) return fail("p_negative");
            if (pv[j] > al[j]) return fail("p_le_alpha");
        }
        if (al[1] > m - 1 - rho) return fail("alpha1_cap");
        i128 A0 = (i128)(Q - n) * D + (i128)Q * aq - (i128)n * (n - 1 + delta);
        i128 B0 = (i128)(Q - 1) * D - (i128)(n + aq) * delta;
        i128 A = A0 - (i128)pq * (H + delta - 1);
        i128 B = B0 - (i128)pq * delta;
        if (!(B <= rho && (i128)rho <= A - 1)) return fail("pq_interval");
        i64 c = (i64)Q * m - rho;
        i128 W = (i128)e * L0 - c;
        i128 WT = (i128)(e + aq) * delta + rho - (i128)(Q - 1) * D;
        if (W >= 0) return fail("W_not_neg");
        if (WT < 0) return fail("WT_not_nonneg");
        if (W != (i128)rho - A) return fail("W_identity");
        if (WT != (i128)rho - B) return fail("WT_identity");
        if (!((i128)aq * (Q + delta) > (i128)(n - 1) * H)) return fail("strict_consequence");
        i64 dq = m - pq;
        if (dq != H + aq) return fail("dq_identity");
        i128 W0 = (i128)n * L0 - (i128)Q * dq + rho;
        if (W0 < depth_bound(Q, n)) return fail("depth_bound_S");
        if (W0 != W - (i128)pq * (L0 - Q)) return fail("W0_identity");
        i64 pT = pv[Q - 1] + pq + aq;
        i64 LT = (Q - 1) + delta;
        i128 W0T = (i128)nT * LT - (i128)(Q - 1) * (m - pT) + rho;
        if (W0T < Phi(Q - 1, nT)) return fail("depth_bound_T");
        for (int s = 2; s <= Q - 1; s++)
            if ((i128)(al[s] - pv[s]) > carry_cap(Q, s, al, rho, m)) return fail("cap_s");
        if ((i128)aq > carry_cap(Q, Q, al, rho, m)) return fail("cap_q");
        i128 raw = 0;
        for (int j = 1; j <= Q - 1; j++) {
            for (int k = j; k <= Q - 1; k++) {
                int d = j + k - Q;
                if (d < -1 || d > 1) continue;
                raw += (j == k) ? (i128)al[j] * (al[j] + 1) / 2 : (i128)al[j] * al[k];
            }
        }
        if ((i128)aq > raw) return fail("raw_bound");
        rows++;
    }
    rows_out = rows;
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) { std::fprintf(stderr, "usage: check_rows q file [file ...]\n"); return 2; }
    int Q = std::atoi(argv[1]);
    if (Q < 4 || Q > 12) { std::fprintf(stderr, "bad q\n"); return 2; }
    if (argc == 3) {
        i64 rows = 0;
        if (check_one(Q, argv[2], rows, false) != 0) return 1;
        std::printf("CHECK_ROWS PASS q=%d rows=%lld\n", Q, rows);
        return 0;
    }
    i64 total = 0;
    int nfiles = 0;
    for (int i = 2; i < argc; i++) {
        i64 rows = 0;
        if (check_one(Q, argv[i], rows, true) != 0) return 1;
        total += rows; nfiles++;
        std::printf("CHECK_ROWS PASS q=%d rows=%lld path=%s\n", Q, rows, argv[i]);
    }
    std::printf("CHECK_ROWS_BATCH_PASS q=%d files=%d rows=%lld\n", Q, nfiles, total);
    return 0;
}
