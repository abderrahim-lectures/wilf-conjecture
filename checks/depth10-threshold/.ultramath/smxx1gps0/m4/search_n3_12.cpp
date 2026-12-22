// Exact search for n=3, profile (1,2,0,...,0) (support {1,2}, both non-m
// primitives in level 2), at depth q.  Parameters:
//   m, t=m-rho (2<=t<=m), a<b in [t,m-1],
//   gens m, m+a, m+b; c=q*m-rho; S=<gens> U [c,inf).
// Requires conductor exactly c.  Computes Apéry set via Dijkstra on Z_m
// (edges a,b with costs m+a,m+b, length 1), then w_r=min(dijkstra, cfill).
// Decomposable Apéry elements = those whose minimal representation by
// B={m+a,m+b} has length >=2 (distance < c+m and not overwritten by cfill).
// W0-rho = 6(q-1)-6 + sum_j (2q-3j) b_j  (n=3, L_p=2).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const ll INF = (1LL<<60);

int main(int argc, char** argv) {
    int QLO = 10, QHI = 12;
    ll M = 40;
    if (argc > 1) M = atoll(argv[1]);
    if (argc > 2) QLO = atoi(argv[2]);
    if (argc > 3) QHI = atoi(argv[3]);
    for (int q = QLO; q <= QHI; ++q) {
        ll best = (ll)4e18;
        ll bm=0,bt=0,ba=0,bb=0;
        ll bestprof[64]; // best by (a,b)? no
        for (ll m = 4; m <= M; ++m) {
            for (ll t = 2; t <= m; ++t) {
                ll rho = m - t;
                ll c = q * m - rho;
                if (c <= 2*m) continue;
                for (ll a = t; a < m; ++a) {
                    for (ll b = a + 1; b < m; ++b) {
                        // Dijkstra on residues 0..m-1 with edges +a (cost m+a), +b (cost m+b)
                        vector<ll> dist(m, INF), len(m, INF);
                        priority_queue<tuple<ll,ll,int>, vector<tuple<ll,ll,int>>, greater<>> pq;
                        dist[0] = 0; len[0] = 0; pq.push({0,0,0});
                        while (!pq.empty()) {
                            auto [d, ln, r] = pq.top(); pq.pop();
                            if (d != dist[r] || ln != len[r]) continue;
                            for (int e = 0; e < 2; ++e) {
                                ll st = e ? b : a;
                                ll nr = (r + st) % m;
                                ll nd = d + m + st, nl = ln + 1;
                                if (nd < dist[nr] || (nd == dist[nr] && nl < len[nr])) {
                                    dist[nr] = nd; len[nr] = nl; pq.push({nd, nl, nr});
                                }
                            }
                        }
                        // build Apéry w and conductor check
                        bool ok = true;
                        ll maxw = 0;
                        vector<ll> w(m);
                        for (ll r = 0; r < m; ++r) {
                            ll cfill = c + ((r - c) % m + m) % m;
                            ll wr = min(dist[r], cfill);
                            if (dist[r] == cfill) {
                                // tie: conductor fill equals representation; still Apéry = value;
                                // prefer min length if len>=? keep dist length
                            }
                            if (cfill < dist[r]) { /* primitive top */ }
                            w[r] = wr;
                            maxw = max(maxw, wr);
                        }
                        if (maxw != c + m - 1) continue; // conductor not exact
                        // compute beta levels
                        map<ll,ll> bj;
                        for (ll r = 1; r < m; ++r) {
                            ll wr = w[r];
                            ll cfill = c + ((r - c) % m + m) % m;
                            bool fromB = (wr == dist[r]);
                            if (fromB && len[r] >= 2) {
                                ll lev = (wr + rho) / m;
                                if (lev < 2 || lev > q) { ok = false; break; }
                                bj[lev]++;
                            }
                        }
                        if (!ok) continue;
                        // Verify profile: m+a, m+b in level 2 (already t<=a,b<m) and < c
                        ll val = 6LL*(q-1) - 6;
                        for (auto &kv : bj) val += (2LL*q - 3LL*kv.first) * kv.second;
                        if (val < best) { best = val; bm=m; bt=t; ba=a; bb=b; }
                    }
                }
            }
        }
        cout << "q=" << q << " M=" << M << " best=" << best
             << " at m=" << bm << " t=" << bt << " (rho=" << bm-bt << ") a=" << ba << " b=" << bb
             << "\n";
    }
    return 0;
}
