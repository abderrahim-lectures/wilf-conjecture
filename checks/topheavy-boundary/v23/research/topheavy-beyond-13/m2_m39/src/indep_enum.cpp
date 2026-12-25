// Independent direct-Kunz necessary-condition enumerator.
// Re-derives the candidate set from the profile identities, (N1)-(N5), the
// exact p_q interval criterion and the all-profile depth bounds, generating
// rows in the deterministic order L increasing, alpha lexicographic, rho
// increasing, p-vector lexicographic, p_q increasing.
// Exact integer arithmetic only (long long / __int128), no floating point.
//
// Usage:
//   indep_enum q m minL --count
//   indep_enum q m minL --compare <shards_dir> <nshards>
// In compare mode every generated row is compared byte-for-byte with the
// concatenated shard stream s_0000.txt ... s_{nshards-1}.txt and any extra
// trailing byte is an error.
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

struct StreamMatcher {
    vector<string> files;
    int fi = -1;
    FILE *f = nullptr;
    static const int BS = 1 << 20;
    vector<unsigned char> buf;
    size_t pos = 0, len = 0;
    bool failed = false;
    string failmsg;
    long long line = 0;
    StreamMatcher(const string &dir, int n) : buf(BS) {
        for (int i = 0; i < n; i++) {
            char name[64];
            snprintf(name, sizeof(name), "%s/s_%04d.txt", dir.c_str(), i);
            files.push_back(name);
        }
        open_next();
    }
    ~StreamMatcher() { if (f) fclose(f); }
    void open_next() {
        if (f) { fclose(f); f = nullptr; }
        fi++;
        pos = len = 0;
        if (fi < (int)files.size()) {
            f = fopen(files[fi].c_str(), "rb");
            if (!f) {
                failed = true;
                failmsg = "cannot open " + files[fi];
            }
        }
    }
    inline int gc() {
        while (true) {
            if (pos < len) return (int)buf[pos++];
            if (fi >= (int)files.size()) return -1;
            if (failed) return -1;
            len = fread(buf.data(), 1, BS, f);
            pos = 0;
            if (len == 0) { open_next(); continue; }
        }
    }
    inline bool match(const char *s, int n) {
        for (int i = 0; i < n; i++) {
            int c = gc();
            if (c != (unsigned char)s[i]) {
                failed = true;
                char tmp[512];
                int m = min(n, 500);
                memcpy(tmp, s, m); tmp[m] = 0;
                char got[32];
                if (c < 0) snprintf(got, sizeof(got), "EOF");
                else snprintf(got, sizeof(got), "byte=%d(%c)", c, isprint(c) ? c : '?');
                failmsg = string("mismatch at line ") + to_string(line + 1) +
                          " pos " + to_string(i) + " got " + got + " expected_line=[" + tmp + "]";
                return false;
            }
        }
        return true;
    }
    bool finish_extra() {
        int c = gc();
        if (c >= 0) {
            failed = true;
            failmsg = "extra trailing bytes after generated rows (first byte " + to_string(c) + ")";
            return false;
        }
        return !failed;
    }
};

struct Gen {
    int Q, M, MINL;
    int al[20] = {0}, pv[20] = {0};
    i64 rows = 0;
    bool compare = false;
    StreamMatcher *matcher = nullptr;

    i64 cap_at(int s, i64 rho, i64 m) const {
        i128 tot = 0;
        for (int kap = -1; kap <= 1; kap++) {
            i128 ss = 0;
            for (int j = 1; j <= Q - 1; j++) {
                int k = s - kap - j;
                if (k < j || k > Q - 1 || k < 1) continue;
                if (kap == -1 && (j == 1 || k == 1)) continue;
                i64 x = al[j], y = al[k];
                ss += (j == k ? (i128)x * (x + 1) / 2 : (i128)x * y);
            }
            if (ss == 0) continue;
            i64 ln;
            if (kap == -1) ln = rho;
            else if (kap == 0) ln = m;
            else { ln = m - rho - 1; if (ln < 0) ln = 0; }
            tot += min((i128)ln, ss);
        }
        return (i64)tot;
    }

    static inline char *app_int(char *p, i64 x) {
        if (x == 0) { *p++ = '0'; return p; }
        if (x < 0) { *p++ = '-'; x = -x; }
        char tmp[24];
        int n = 0;
        while (x > 0) { tmp[n++] = char('0' + x % 10); x /= 10; }
        while (n > 0) *p++ = tmp[--n];
        return p;
    }

    void emit(int rho, int L, int n, int D, int delta, int aq, int pq, int e) {
        i64 fields[32];
        int idx = 0;
        fields[idx++] = L;
        for (int i = 1; i < Q; i++) fields[idx++] = al[i];
        for (int i = 2; i < Q; i++) fields[idx++] = pv[i];
        fields[idx++] = n; fields[idx++] = D; fields[idx++] = delta;
        fields[idx++] = aq; fields[idx++] = pq; fields[idx++] = M;
        fields[idx++] = e; fields[idx++] = rho;
        fields[idx++] = 0; fields[idx++] = 0;
        if (compare) {
            char out[1024];
            char *p = out;
            for (int i = 0; i < idx; i++) {
                if (i) *p++ = ' ';
                p = app_int(p, fields[i]);
            }
            *p++ = '\n';
            if (!matcher->match(out, (int)(p - out))) {
                fprintf(stderr, "INDEP_ENUM_MISMATCH q=%d m=%d %s\n", Q, M, matcher->failmsg.c_str());
                exit(1);
            }
            matcher->line++;
        }
        rows++;
    }

    void process_rho_p(int rho, int L, int H, int delta, int top, int capq) {
        int LT = L - H;
        int n = 1 + al[1];
        for (int i = 2; i < Q; i++) n += pv[i];
        if (n < 5 || 3 * n >= M) return;
        int pq_lo = max(0, top - capq);
        int pq_hi = min(top - 1, (M - 1) / 3 - n);
        if (pq_lo > pq_hi) return;
        i128 phiS = depth_bound(Q, n);
        int p_last = pv[Q - 1];
        int nT = n - p_last;
        if (nT < 2) return;
        i128 phiT = depth_bound(Q - 1, nT);
        for (int pq = pq_lo; pq <= pq_hi; pq++) {
            int aq = top - pq;
            int e = n + pq;
            if ((i128)e * L >= (i128)Q * M - rho) continue; // W >= 0
            int ptop = p_last + pq + aq;
            int eT = n + pq + aq;
            if ((i128)eT * LT < (i128)(Q - 1) * M - rho) continue; // W(T) < 0
            i64 W0 = (i128)n * L - (i128)Q * (M - pq) + rho;
            if ((i128)W0 < phiS) continue;
            i64 W0T = (i128)nT * LT - (i128)(Q - 1) * (M - ptop) + rho;
            if ((i128)W0T < phiT) continue;
            int D = H - n;
            emit(rho, L, n, D, delta, aq, pq, e);
        }
    }

    void rec_p(int i, int rho, int L, int H, int delta, int top, const i64 *cap, int capq) {
        if (i == Q) {
            process_rho_p(rho, L, H, delta, top, capq);
            return;
        }
        int lo = al[i] - (int)cap[i];
        if (lo < 0) lo = 0;
        int hi = al[i];
        for (int v = lo; v <= hi; v++) {
            pv[i] = v;
            rec_p(i + 1, rho, L, H, delta, top, cap, capq);
        }
    }

    void process_alpha(int Delta) {
        int L = Q + Delta;
        if (L < MINL) return;
        int H = 1;
        for (int i = 1; i < Q; i++) H += al[i];
        int top = M - H;
        if (top < 1) return;
        int delta = 0;
        for (int i = 1; i < Q - 1; i++) delta += (Q - 1 - i) * al[i];
        if (delta < Q / 2 - 1) return;
        i64 cap[20] = {0};
        for (int rho = 0; rho <= M - 2; rho++) {
            int rstar = M - 1 - rho;
            if (al[1] > rstar) continue;
            for (int i = 2; i <= Q; i++) cap[i] = cap_at(i, rho, M);
            rec_p(2, rho, L, H, delta, top, cap, (int)cap[Q]);
        }
    }

    void rec_alpha_run(int j, int rem, int Delta) {
        if (j == Q - 1) {
            al[j] = rem;
            process_alpha(Delta);
            return;
        }
        int w = Q - j;
        for (int v = 0; v * w <= rem; v++) {
            al[j] = v;
            rec_alpha_run(j + 1, rem - v * w, Delta);
        }
    }

    void run() {
        int maxDelta = (Q * M - 1) / 5 - Q;
        if (maxDelta < 0) return;
        for (int Delta = 0; Delta <= maxDelta; Delta++) {
            rec_alpha_run(1, Delta, Delta);
        }
    }
};

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: indep_enum q m minL (--count | --compare dir nshards)\n");
        return 2;
    }
    Gen g;
    g.Q = atoi(argv[1]); g.M = atoi(argv[2]); g.MINL = atoi(argv[3]);
    string mode = argv[4];
    StreamMatcher *m = nullptr;
    if (mode == "--count") {
        g.compare = false;
    } else if (mode == "--compare" && argc >= 7) {
        int nsh = atoi(argv[6]);
        m = new StreamMatcher(argv[5], nsh);
        if (m->failed) { fprintf(stderr, "%s\n", m->failmsg.c_str()); return 2; }
        g.compare = true; g.matcher = m;
    } else {
        fprintf(stderr, "bad mode\n"); return 2;
    }
    g.run();
    if (g.compare) {
        if (!m->finish_extra()) {
            fprintf(stderr, "INDEP_ENUM_MISMATCH q=%d m=%d %s\n", g.Q, g.M, m->failmsg.c_str());
            return 1;
        }
        printf("INDEP_ENUM_MATCH q=%d m=%d minL=%d rows=%lld files=%d\n",
               g.Q, g.M, g.MINL, (long long)g.rows, (int)m->files.size());
    } else {
        printf("INDEP_ENUM_COUNT q=%d m=%d minL=%d rows=%lld\n",
               g.Q, g.M, g.MINL, (long long)g.rows);
    }
    delete m;
    return 0;
}
