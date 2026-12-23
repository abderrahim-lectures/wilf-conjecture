// Probe for actual support-{1,2} semigroups with profile (2,1,0^{q-3})
// near the closure-CAD minimizer of q=9, checking C=W0-rho < H(9,3)=-42.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const ll INF = (ll)4e18;
int Q = 9;

struct Best { ll C = (ll)4e18; int ok = 0; };

Best eval(int m, int rho, int u0, int u1) {
    ll b0 = (ll)m + u0;          // level 1: l0=1
    ll b1 = 2LL*m + u1;          // level 2: l1=2
    ll c = (ll)Q*m - rho;
    Best out;
    if (b0 <= 0 || b1 <= 0 || b0 >= c || b1 >= c) return out;
    if (u0 < 0 || u0 + rho >= m) return out;
    if (u1 < -rho || u1 + rho >= m) return out;
    vector<ll> dist(m, INF);
    vector<int> sz(m, 1000), lev(m, 0);
    dist[0] = 0; sz[0] = 0;
    priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<>> pq;
    pq.push({0,0});
    int arcs[2] = {(int)(b0 % m), (int)(b1 % m)};
    ll vals[2] = {b0, b1};
    while (!pq.empty()) {
        auto [d, r] = pq.top(); pq.pop();
        if (d != dist[r]) continue;
        for (int t = 0; t < 2; t++) {
            int nr = r + arcs[t]; if (nr >= m) nr -= m;
            ll nd = d + vals[t];
            if (nd < dist[nr]) { dist[nr] = nd; pq.push({nd, nr}); }
        }
    }
    // conductor exactly c
    if (dist[(int)((c-1)%m)] <= c - 1) return out;
    // eta from multisets of B={b0,b1} of size 1..Q
    vector<ll> minv(m, INF); vector<int> minsz(m, 1000), minlev(m, 0);
    minv[0] = 0; minsz[0] = 0; minlev[0] = 0;
    bool prim0 = true, prim1 = true;
    for (int r = 1; r <= Q; r++) {
        for (int c1 = 0; c1 <= r; c1++) {
            int c0 = r - c1;
            ll val = (ll)c0 * b0 + (ll)c1 * b1;
            int l = (int)((val + rho) / m);
            if (l <= Q) {
                int res = (int)(val % m);
                if (val < minv[res] || (val == minv[res] && r < minsz[res])) {
                    minv[res] = val; minsz[res] = r; minlev[res] = l;
                }
            }
            if (r >= 2) {
                if (val == b0) prim0 = false;
                if (val == b1) prim1 = false;
            }
        }
    }
    if (!prim0 || !prim1) return out;
    vector<int> eta(Q+1, 0);
    for (int res = 1; res < m; res++) {
        if (minv[res] < INF && minsz[res] >= 2 && minlev[res] >= 2 && minlev[res] <= Q)
            eta[minlev[res]]++;
    }
    ll C = 6LL*(Q-1) - 3LL*1; // base for n=3, Lp=1
    for (int j = 2; j <= Q; j++) C += (3LL*(Q-j) - Q) * eta[j];
    out.C = C; out.ok = 1;
    return out;
}

int main(int argc, char** argv) {
    int mmax = argc > 1 ? atoi(argv[1]) : 1500;
    int D = argc > 2 ? atoi(argv[2]) : 3;
    // optimizer ratios from q=9 L=(1,2) full CAD
    // alpha = 50567/54405, x1 = 1919/54405, x2 = -755879/870480
    double alpha = 50567.0/54405.0, x1 = 1919.0/54405.0, x2 = -755879.0/870480.0;
    ll bestC = (ll)4e18; int bm=0,br=0,bu0=0,bu1=0; ll cnt=0;
    for (int m = 16; m <= mmax; m++) {
        int rho = (int)llround(alpha*m);
        int u0 = (int)llround(x1*m);
        int u1 = (int)llround(x2*m);
        for (int dr = -0; dr <= 0; dr++) {
            if (rho+dr < 0 || rho+dr >= m) continue;
            for (int d0 = -D; d0 <= D; d0++) {
                for (int d1 = -D; d1 <= D; d1++) {
                    int uu0 = u0+d0, uu1 = u1+d1;
                    auto r = eval(m, rho+dr, uu0, uu1);
                    if (r.ok) {
                        cnt++;
                        if (r.C < bestC) { bestC = r.C; bm=m; br=rho+dr; bu0=uu0; bu1=uu1;
                            cout << "NEW BEST C=" << bestC << " m=" << m << " rho=" << br
                                 << " u0=" << bu0 << " u1=" << bu1 << "\n"; }
                    }
                }
            }
        }
    }
    cout << "done valid=" << cnt << " bestC=" << bestC << " at m=" << bm
         << " rho=" << br << " u0=" << bu0 << " u1=" << bu1 << "\n";
    return 0;
}
