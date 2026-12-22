// Independent exhaustive search over concentrated numerical semigroups
// S = <{m} U {m+b : b in B}> U [c, inf), m <= M, checking the strong gap
// W0 - rho - Phi_q(n) >= 0.
//
// This is an independent C++ reimplementation of research/keylemma_search.lean
// (different algorithm: Dijkstra on Z_m, direct evaluation from definitions).
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

static i64 binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    k = min(k, n - k);
    i64 r = 1;
    for (int i = 1; i <= k; ++i) {
        r = r * (n - k + i) / i;
    }
    return r;
}

static i64 Phi(int q, int n) {
    i64 s = binom(n, 3);
    for (int r = 4; r <= q - 1; ++r) s += binom(n + r - 2, r);
    return -s;
}

int main(int argc, char** argv) {
    int M = (argc > 1) ? atoi(argv[1]) : 20;
    long long total_cfgs = 0, total_bad = 0, total_eq = 0, total_badId = 0;
    long long total_eq_n_ge3 = 0;
    map<pair<int,int>, long long> eqByQN;
    const int INF = 1e9;
    for (int m = 2; m <= M; ++m) {
        long long cfgs = 0, bad = 0, eq = 0, badId = 0;
        long long minSlack = (1LL << 60);
        long long eqNge3 = 0;
        unsigned long long tot = 1ULL << (m - 1);
        vector<int> gens; gens.reserve(m);
        vector<int> dist(m), wS(m);
        for (unsigned long long mask = 0; mask < tot; ++mask) {
            gens.clear();
            gens.push_back(m);
            for (int b = 1; b < m; ++b)
                if ((mask >> (b - 1)) & 1ULL) gens.push_back(m + b);
            // Dijkstra on Z_m with edge weights m+b (residue b); generator m
            // has residue 0 and positive weight, irrelevant for shortest paths.
            fill(dist.begin(), dist.end(), INF);
            dist[0] = 0;
            vector<char> used(m, 0);
            for (int it = 0; it < m; ++it) {
                int u = -1, best = INF;
                for (int i = 0; i < m; ++i)
                    if (!used[i] && dist[i] < best) { best = dist[i]; u = i; }
                if (u < 0) break;
                used[u] = 1;
                for (int g : gens) {
                    int v = (u + g) % m;
                    if (dist[u] + g < dist[v]) dist[v] = dist[u] + g;
                }
            }
            bool ok = true;
            int mx = 0;
            for (int r = 0; r < m; ++r) {
                if (dist[r] >= INF) { ok = false; break; }
                mx = max(mx, dist[r]);
            }
            if (!ok) continue;
            int fmax = mx - m; // Frobenius number of T
            // candidate c = x+1 for gaps x of T with x in [m, fmax]
            for (int x = m; x <= fmax; ++x) {
                if (x >= dist[x % m]) continue; // x is in T
                int c = x + 1;
                int q = (c + m - 1) / m;
                if (q < 4) continue;
                int rho = q * m - c;
                // concentrated profile condition
                bool conc = true;
                for (int g : gens) {
                    if (g == m) continue;
                    if (g >= c) continue;
                    if (g >= 2 * m - rho) { conc = false; break; }
                }
                if (!conc) continue;
                // Apéry of S = T U [c,inf)
                int cm = c % m;
                for (int r = 0; r < m; ++r) {
                    int d = (r - cm + m) % m;
                    int ray = c + d;
                    wS[r] = min(dist[r], ray);
                }
                long long L = 0;
                for (int r = 0; r < m; ++r)
                    if (wS[r] < c) L += (c - 1 - wS[r]) / m + 1;
                int n = 1;
                for (int g : gens) if (g > m && g < c) ++n;
                int dq = 0;
                for (int t = 0; t < m; ++t) {
                    int y = c + t;
                    bool dec = false;
                    for (int g : gens) {
                        if (g < y && y - g >= wS[(y - g) % m]) { dec = true; break; }
                    }
                    if (dec) ++dq;
                }
                long long W0 = (long long)n * L - (long long)q * dq + rho;
                long long slack = W0 - rho - Phi(q, n);
                ++cfgs;
                if (slack < minSlack) minSlack = slack;
                if (slack < 0) ++bad;
                if (slack == 0) {
                    ++eq;
                    if (n >= 3) { ++eqNge3; eqByQN[{q, n}]++; }
                }
            }
        }
        cout << "m=" << m << " cfgs=" << cfgs << " bad=" << bad << " eq=" << eq
             << " badId=" << badId << " minSlack=" << (cfgs ? minSlack : -1)
             << " eqNge3=" << eqNge3 << "\n";
        total_cfgs += cfgs; total_bad += bad; total_eq += eq; total_badId += badId;
        total_eq_n_ge3 += eqNge3;
    }
    cout << "TOTAL cfgs=" << total_cfgs << " bad=" << total_bad << " eq=" << total_eq
         << " badId=" << total_badId << " eqNge3=" << total_eq_n_ge3 << "\n";
    cout << "EQn>=3 by (q,n): ";
    for (auto& [qn, cnt] : eqByQN) cout << "(" << qn.first << "," << qn.second << "):" << cnt << " ";
    cout << "\n";
    return 0;
}
