// Exact exhaustive non-realisability check for the smallest (A=4) member
// of the Proposition 6.2 formal family at q=4,5,6.
// Enumerates Delta subsets of size A in [1,m-1] (or [ceil(m/2),m-1] in
// restricted mode) and computes the exact Apéry set of <m, m+Delta>.
// Prints counts and any realization (expected none).
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

static i64 binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    i64 r = 1;
    for (int i = 1; i <= k; ++i) {
        r = r * (n - k + i) / i;
    }
    return r;
}

int main(int argc, char** argv) {
    int q = atoi(argv[1]);
    int A = atoi(argv[2]);
    int mode = (argc > 3 ? atoi(argv[3]) : 0); // 0 = all subsets of [1,m-1], 1 = restricted d>=ceil(m/2)
    i64 m0 = binom(A + q - 1, q - 1);
    int m = (int)m0;
    vector<int> target(q + 1, 0);
    target[1] = A;
    target[2] = 0;
    for (int j = 3; j <= q; ++j) target[j] = (int)binom(A + j - 2, j - 1); // C_{j-1}
    vector<int> gensBase;
    int lo = 1, hi = m - 1;
    if (mode == 1) lo = (m + 1) / 2;
    i64 total = 0, match = 0, qmatch = 0, maxAperyBad = 0;
    i64 cMax = 0;
    vector<int> del(A);
    function<void(int,int)> rec = [&](int pos, int start) {
        if (pos == A) {
            total++;
            // Dijkstra on residues mod m with gens m and m+del[i]
            const int INF = 1e9;
            vector<int> dist(m, INF);
            dist[0] = 0;
            priority_queue<pair<int,int>, vector<pair<int,int>>, greater<pair<int,int>>> pq;
            pq.push({0,0});
            int gens[8]; gens[0] = m;
            for (int i = 0; i < A; ++i) gens[i+1] = m + del[i];
            while (!pq.empty()) {
                auto [d, r] = pq.top(); pq.pop();
                if (d != dist[r]) continue;
                for (int gi = 0; gi <= A; ++gi) {
                    int g = gens[gi];
                    int nr = (r + g) % m;
                    int nd = d + g;
                    if (nd < dist[nr]) { dist[nr] = nd; pq.push({nd, nr}); }
                }
            }
            int maxX = 0;
            for (int r = 0; r < m; ++r) maxX = max(maxX, dist[r]);
            int c = maxX - m + 1;
            int qa = (c + m - 1) / m;
            if (qa != q) return;
            if (qa == q) qmatch++;
            if (qa * m != c) return; // rho must be 0
            vector<int> alpha(q + 1, 0);
            alpha[0] = 1;
            bool ok = true;
            for (int r = 1; r < m; ++r) {
                int x = dist[r];
                int lev = (x + 0) / m;
                if (lev <= q) alpha[lev]++;
                else { ok = false; break; }
            }
            if (!ok) return;
            if (alpha == target) {
                match++;
                if (match <= 5) {
                    cerr << "REALIZATION q=" << q << " A=" << A << " m=" << m << " delta=";
                    for (int i = 0; i < A; ++i) cerr << del[i] << (i+1<A?",":"");
                    cerr << "\n";
                }
            }
            return;
        }
        for (int d = start; d <= hi; ++d) {
            del[pos] = d;
            rec(pos + 1, d + 1);
        }
    };
    rec(0, lo);
    cout << "PROP62_EXHAUST q=" << q << " A=" << A << " m=" << m
         << " mode=" << mode << " lo=" << lo << " hi=" << hi
         << " subsets=" << total << " qmatch=" << qmatch
         << " realizations=" << match << "\n";
    return 0;
}
