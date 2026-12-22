// Exact search for n=2 non-concentrated minima of W0-rho using the
// formula W0-rho = 2(q-u) + sum_{r=2}^K (q - 2*ell_r),
// ell_r = floor((r*b + rho)/m), K = min(m/gcd(m,b)-1, floor((c+m-1)/b)),
// c = q*m - rho.
// Also tests the conjecture min = 2-q and prints minimizers.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int main(int argc, char** argv) {
    int QLO = 10, QHI = 12;
    ll M = 40;
    if (argc > 1) M = atoll(argv[1]);
    if (argc > 2) QLO = atoi(argv[2]);
    if (argc > 3) QHI = atoi(argv[3]);
    for (int q = QLO; q <= QHI; ++q) {
        ll best = (ll)4e18;
        ll bm = 0, brho = 0, bb = 0, bu = 0;
        ll bestu1 = (ll)4e18, bm1=0, brho1=0, bb1=0;
        map<ll, pair<ll, tuple<ll,ll,ll>>> byrho; // rho -> (val, (m,b,u))
        for (ll m = 2; m <= M; ++m) {
            for (ll rho = 0; rho <= m - 2; ++rho) {
                ll c = q * m - rho;
                for (ll b = m + 1; b < c; ++b) {
                    if (b % m == 0) continue;
                    bool c1_in = false;
                    for (ll k = 0; k * b <= c - 1; ++k) {
                        if ((c - 1 - k * b) % m == 0) { c1_in = true; break; }
                    }
                    if (c1_in) continue;
                    ll u = (b + rho) / m;
                    if (u < 1 || u > q - 1) continue;
                    ll g = std::gcd(m, b);
                    ll mp = m / g;
                    ll cap = (c + m - 1) / b;
                    ll K = min(mp - 1, cap);
                    if (K < 2) continue;
                    // Apéry levels: ensure b is primitive below c? n=2 automatically
                    // if <m,b> has no other primitive below c; for n=2 we need no other
                    // generators below c, which holds for S=<m,b> U [c,inf) by construction.
                    ll val = 2 * (q - u);
                    for (ll r = 2; r <= K; ++r) {
                        ll ell = (r * b + rho) / m;
                        if (ell > q) { val = (ll)4e18; break; }
                        val += (q - 2 * ell);
                    }
                    if (val < best) { best = val; bm = m; brho = rho; bb = b; bu = u; }
                    if (u == 1 && val < bestu1) { bestu1 = val; bm1 = m; brho1 = rho; bb1 = b; }
                    auto it = byrho.find(rho);
                    if (it == byrho.end() || val < it->second.first)
                        byrho[rho] = {val, make_tuple(m, b, u)};
                }
            }
        }
        cout << "q=" << q << " M=" << M << " best=" << best
             << " witness m=" << bm << " rho=" << brho << " b=" << bb
             << " u=" << bu << " (2-q=" << 2-q << ")  bestu1=" << bestu1
             << " at m=" << bm1 << " rho=" << brho1 << " b=" << bb1
             << " (Phi=" << 4-q << ")\n";
        // count how many rho attain < best+? print worst rho cells
        vector<pair<ll,ll>> cells;
        for (auto &kv : byrho) cells.push_back({kv.second.first, kv.first});
        sort(cells.begin(), cells.end());
        cout << "  lowest rho-cells:";
        for (int i = 0; i < min<int>(8, cells.size()); ++i)
            cout << " (" << cells[i].second << ":" << cells[i].first << ")";
        cout << "\n";
    }
    return 0;
}
