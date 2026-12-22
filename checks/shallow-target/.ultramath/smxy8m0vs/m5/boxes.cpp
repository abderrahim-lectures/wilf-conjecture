// Exact enumeration of valid Kunz vectors and the node slack W0 + p_q.
// Pure integer arithmetic (int64).  No floating point.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <thread>
#include <atomic>
#include <string>
using namespace std;

struct Stat {
    long long rows = 0;
    long long minexc = 0;      // slack < 0 (violations)
    long long eq = 0;          // slack == 0
    long long min_slack = (1LL<<60);
    long long max_deficit = -(1LL<<60); // max of Delta-(q+1)p_q = -slack
    long long minW0 = (1LL<<60), minW = (1LL<<60);
    // witnesses
    vector<pair<long long,string>> eqwit;
    string minwit;
};

static int M, K;

inline void evaluate(int *kk, Stat &st) {
    int m = M;
    long long w[32];
    w[0] = 0;
    long long mx = 0;
    for (int r = 1; r < m; r++) { w[r] = (long long)r + (long long)m * kk[r]; if (w[r] > mx) mx = w[r]; }
    long long c = mx - m + 1;
    long long q = (c + m - 1) / m;
    long long rho = q * m - c;
    long long L = 0;
    for (int r = 0; r < m; r++) if (w[r] < c) L += (c - 1 - w[r]) / m + 1;
    // primitive test
    int n = (m < c) ? 1 : 0;   // m itself is a minimal generator
    int e = 1;
    int pq = (c == m) ? 1 : 0;   // the generator m lies in I_q iff q=1 (c=m)
    for (int r = 1; r < m; r++) {
        bool prim = true;
        for (int a = 1; a < m && prim; a++) {
            for (int b = a; b < m; b++) {
                if ((a + b) % m == r) {
                    int eps = (a + b >= m) ? 1 : 0;
                    if (kk[a] + kk[b] + eps == kk[r]) { prim = false; break; }
                }
            }
        }
        if (prim) {
            e++;
            if (w[r] < c) n++; else pq++;
        }
    }
    long long dq = m - pq;
    long long W0 = (long long)n * L - q * dq + rho;
    long long W = (long long)e * L - c;
    long long Delta = c - (long long)n * L;
    long long slack = W0 + pq;
    // identities
    if (slack != (q + 1) * (long long)pq - Delta) { fprintf(stderr, "IDENTITY FAIL slack\n"); exit(3); }
    if (W != W0 + (long long)pq * (L - q)) { fprintf(stderr, "IDENTITY FAIL W m=%d k=", m); for(int r=1;r<m;r++) fprintf(stderr,"%d,",kk[r]); fprintf(stderr," n=%d e=%d pq=%d L=%lld q=%lld c=%lld W0=%lld W=%lld\n", n,e,pq,L,q,c,W0,W); exit(4); }
    st.rows++;
    if (slack < st.min_slack) {
        st.min_slack = slack;
        char buf[512];
        snprintf(buf, sizeof buf, "m=%d q=%lld rho=%lld |L|=%lld n=%d e=%d pq=%d W0=%lld W=%lld Delta=%lld slack=%lld k=[", m,q,rho,L,n,e,pq,W0,W,Delta,slack);
        string s = buf;
        for (int r = 1; r < m; r++) { s += to_string(kk[r]); if (r + 1 < m) s += ","; }
        s += "]";
        st.minwit = s;
    }
    if (W0 < st.minW0) st.minW0 = W0;
    if (W < st.minW) st.minW = W;
    if (slack < 0) { st.minexc++; }
    if (slack == 0) {
        st.eq++;
        if (st.eqwit.size() < 40) {
            char buf[512];
            snprintf(buf, sizeof buf, "m=%d q=%lld rho=%lld |L|=%lld n=%d e=%d pq=%d W0=%lld W=%lld Delta=%lld k=[", m,q,rho,L,n,e,pq,W0,W,Delta);
            string s = buf;
            for (int r = 1; r < m; r++) { s += to_string(kk[r]); if (r + 1 < m) s += ","; }
            s += "]";
            st.eqwit.push_back({slack, s});
        }
    }
}

static void rec(int *kk, int j, Stat &st) {
    if (j == M) { evaluate(kk, st); return; }
    int ub = K;
    for (int i = 1; i <= j / 2; i++) { int s = kk[i] + kk[j - i]; if (s < ub) ub = s; }
    int lo = max(1, M - j);
    for (int v = 1; v <= ub; v++) {
        bool ok = true;
        for (int i = lo; i < j; i++) { int r = i + j - M; if (r >= 1 && kk[r] > kk[i] + v + 1) { ok = false; break; } }
        if (ok && 2 * j >= M) { int r = 2 * j - M; if (r >= 1 && kk[r] > 2 * v + 1) ok = false; }
        if (ok) { kk[j] = v; rec(kk, j + 1, st); }
    }
    kk[j] = 0;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: boxes m K outfile [nthreads]\n"); return 1; }
    M = atoi(argv[1]); K = atoi(argv[2]);
    const char *out = argv[3];
    int nthreads = (argc > 4) ? atoi(argv[4]) : 1;
    Stat st;
    if (M <= 2 || nthreads <= 1) {
        int kk[32] = {0};
        rec(kk, 1, st);
    } else {
        // parallelise over k_1 values (valid range 1..K)
        vector<Stat> stats(nthreads);
        atomic<int> next(1);
        auto worker = [&](int tid) {
            Stat &ls = stats[tid];
            int kk[32] = {0};
            while (true) {
                int v = next.fetch_add(1);
                if (v > K) break;
                // k_1 = v always satisfies constraints (no sum equals 1)
                kk[1] = v;
                rec(kk, 2, ls);
            }
        };
        vector<thread> ths;
        for (int t = 0; t < nthreads; t++) ths.emplace_back(worker, t);
        for (auto &th : ths) th.join();
        // merge
        for (int t = 0; t < nthreads; t++) {
            Stat &ls = stats[t];
            st.rows += ls.rows; st.minexc += ls.minexc; st.eq += ls.eq;
            if (ls.min_slack < st.min_slack) { st.min_slack = ls.min_slack; st.minwit = ls.minwit; }
            if (ls.max_deficit > st.max_deficit) st.max_deficit = ls.max_deficit;
            if (ls.minW0 < st.minW0) st.minW0 = ls.minW0;
            if (ls.minW < st.minW) st.minW = ls.minW;
            for (auto &w : ls.eqwit) if (st.eqwit.size() < 40) st.eqwit.push_back(w);
        }
    }
    st.max_deficit = -st.min_slack;
    FILE *f = fopen(out, "w");
    fprintf(f, "{\"m\":%d,\"K\":%d,\"rows\":%lld,\"violations\":%lld,\"equality_rows\":%lld,\"min_slack\":%lld,\"max_deficit\":%lld,\"minW0\":%lld,\"minW\":%lld,\n", M, K, st.rows, st.minexc, st.eq, st.min_slack, st.max_deficit, st.minW0, st.minW);
    fprintf(f, " \"min_witness\":\"%s\",\n \"equality_witnesses\":[\n", st.minwit.c_str());
    for (size_t i = 0; i < st.eqwit.size(); i++) fprintf(f, "  \"%s\"%s\n", st.eqwit[i].second.c_str(), (i + 1 < st.eqwit.size()) ? "," : "");
    fprintf(f, " ]}\n");
    fclose(f);
    printf("m=%d K=%d rows=%lld violations=%lld eq=%lld min_slack=%lld minW0=%lld minW=%lld\n", M, K, st.rows, st.minexc, st.eq, st.min_slack, st.minW0, st.minW);
    printf("min_witness: %s\n", st.minwit.c_str());
    return 0;
}
