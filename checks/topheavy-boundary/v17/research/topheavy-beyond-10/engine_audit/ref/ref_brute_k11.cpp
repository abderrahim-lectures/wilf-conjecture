// Fresh independent exact brute-force enumerator for K=11 concentrated
// depth-4 realizations, written from the definition:
//   Delta subset of [1, tau-2], |Delta|=K, tau=m-rho;
//   Apéry level of a sum s of t elements (t=1..4) of Delta represented by
//   value t*m+s is j = t + floor((s+rho)/m), tracked at shifted residue
//   (s+rho) mod m; lev[rho mod m] = 0; levels taken minimal; lev[m-1] > 3
//   (tau-1 is not in Delta u D2 u D3).
//   alpha_2/3/4 and p4 are counts of tracked residues with minimal level
//   2,3,4 and >4 respectively.
// Exact integer arithmetic only. Output: "a2 a3 a4 rho p4 m count";
// optional 5th argument writes tuple lines "a2 a3 a4 rho p4 m U V W count"
// with U,V,W the carry-corrected high pair/triple counters of the report.
#include <bits/stdc++.h>
using namespace std;

static const int K = 11;

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: %s m_lo m_hi rho_max outfile\n", argv[0]);
        return 2;
    }
    int m_lo = atoi(argv[1]), m_hi = atoi(argv[2]), rho_max = atoi(argv[3]);
    string outpath = argv[4];
    // key = (a2,a3,a4,rho,p4,m)
    map<array<int,6>, long long> counts;
    map<array<int,9>, long long> tuple_counts;
    string tuple_outpath = argc >= 6 ? argv[5] : "";
    long long total_real = 0;
    vector<int> d(K);
    for (int m = m_lo; m <= m_hi; m++) {
        int rlim = min(rho_max, m - (K + 2));
        for (int rho = 0; rho <= rlim; rho++) {
            int tau = m - rho;
            int maxel = tau - 2;
            if (maxel < K) continue;
            function<void(int,int)> rec = [&](int pos, int lo) {
                if (pos == K) {
                    unsigned char lev[128];
                    for (int r = 0; r < m; r++) lev[r] = 99;
                    lev[rho % m] = 0;
                    auto put = [&](int s, int t) {
                        int lv = t + (s + rho) / m;
                        if (lv <= 4) {
                            int idx = (s + rho) % m;
                            if (lv < lev[idx]) lev[idx] = (unsigned char)lv;
                        }
                    };
                    for (int i = 0; i < K; i++) put(d[i], 1);
                    for (int i = 0; i < K; i++)
                        for (int j = i; j < K; j++)
                            put(d[i] + d[j], 2);
                    for (int i = 0; i < K; i++)
                        for (int j = i; j < K; j++)
                            for (int l = j; l < K; l++)
                                put(d[i] + d[j] + d[l], 3);
                    for (int i = 0; i < K; i++)
                        for (int j = i; j < K; j++)
                            for (int l = j; l < K; l++)
                                for (int q = l; q < K; q++)
                                    put(d[i] + d[j] + d[l] + d[q], 4);
                    if (lev[m - 1] <= 3) return;
                    int a2 = 0, a3 = 0, a4 = 0, p4 = 0;
                    for (int r = 0; r < m; r++) {
                        int j = lev[r];
                        if (j == 2) a2++;
                        else if (j == 3) a3++;
                        else if (j == 4) a4++;
                        else if (j > 4) p4++;
                    }
                    int V = 0;
                    if (!tuple_outpath.empty()) {
                        // V counts low good triple values not in Delta or D2_low
                        vector<int> inD2(4 * maxel + 8, 0), inD(4 * maxel + 8, 0), triM(4 * maxel + 8, 0);
                        int lim0 = 4 * maxel + 8;
                        for (int i = 0; i < K; i++) inD[d[i]] = 1;
                        for (int i = 0; i < K; i++)
                            for (int j = i; j < K; j++) inD2[d[i] + d[j]] = 1;
                        for (int i = 0; i < K; i++)
                            for (int j = i; j < K; j++)
                                for (int l = j; l < K; l++) triM[d[i] + d[j] + d[l]] = 1;
                        for (int s = 1; s < tau && s < lim0; s++)
                            if (triM[s] && !inD[s] && !inD2[s]) V++;
                    }
                    if (m != (K + 1) + a2 + a3 + a4 + p4) {
                        fprintf(stderr, "identity failure m=%d rho=%d\n", m, rho);
                        exit(3);
                    }
                    counts[{a2, a3, a4, rho, p4, m}]++;
                    if (!tuple_outpath.empty()) {
                        int lim = 4 * maxel + 8;
                        vector<int> inD(lim, 0), pairMult(lim, 0), inD2(lim, 0);
                        vector<int> inD2low(lim, 0), triMark(lim, 0), d3low(lim, 0), unionDW(lim, 0);
                        for (int i = 0; i < K; i++) inD[d[i]] = 1;
                        for (int i = 0; i < K; i++)
                            for (int j = i; j < K; j++) {
                                int s = d[i] + d[j];
                                pairMult[s]++;
                                if (pairMult[s] == 1) inD2[s] = 1;
                            }
                        for (int i = 0; i < K; i++)
                            for (int j = i; j < K; j++)
                                for (int l = j; l < K; l++) triMark[d[i] + d[j] + d[l]] = 1;
                        for (int s = 1; s < tau; s++) {
                            if (inD2[s]) inD2low[s] = 1;
                            if (triMark[s]) d3low[s] = 1;
                        }
                        for (int s = 0; s < lim; s++)
                            unionDW[s] = (inD[s] || inD2[s] || d3low[s]) ? 1 : 0;
                        int T = 2 * tau + rho;
                        int U = 0, W = 0;
                        for (int s = tau; s < T; s++) {
                            if (inD2[s] && s != m && (s < m || !(inD[s - m] || inD2low[s - m]))) U++;
                            if (triMark[s]) {
                                if (inD2[s] || s == m) continue;
                                if (s > m && unionDW[s - m]) continue;
                                W++;
                            }
                        }
                        tuple_counts[{a2, a3, a4, rho, p4, m, U, V, W}]++;
                    }
                    total_real++;
                    return;
                }
                int need = K - pos;
                for (int v = lo; v <= maxel - (need - 1); v++) {
                    d[pos] = v;
                    rec(pos + 1, v + 1);
                }
            };
            rec(0, 1);
        }
    }
    ofstream out(outpath);
    if (!out) { perror("open outfile"); return 2; }
    for (auto& kv : counts) {
        auto& k = kv.first;
        out << k[0] << ' ' << k[1] << ' ' << k[2] << ' ' << k[3] << ' '
            << k[4] << ' ' << k[5] << ' ' << kv.second << '\n';
    }
    out.close();
    if (!tuple_outpath.empty()) {
        ofstream tout(tuple_outpath);
        if (!tout) { perror("open tuple outfile"); return 2; }
        for (auto& kv : tuple_counts) {
            auto& k = kv.first;
            tout << k[0] << ' ' << k[1] << ' ' << k[2] << ' ' << k[3] << ' '
                 << k[4] << ' ' << k[5] << ' ' << k[6] << ' ' << k[7] << ' '
                 << k[8] << ' ' << kv.second << '\n';
        }
    }
    printf("REF_BRUTE_K11 m=%d..%d rho<=%d realizations=%lld groups=%zu\n",
           m_lo, m_hi, rho_max, total_real, counts.size());
    return 0;
}
