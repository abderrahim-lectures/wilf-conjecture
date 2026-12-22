// Check the reduced inequality 2N >= qK+2 for n=2 (all u>=1), and
// classify slack by u, d=b-m.
// N = #{(r,j): 0<=r<=K0, j>=0, r*b+j*m<c}, c=q*m-rho.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int main(int argc, char** argv) {
    int QLO = 10, QHI = 12;
    ll M = 60;
    if (argc > 1) M = atoll(argv[1]);
    if (argc > 2) QLO = atoi(argv[2]);
    if (argc > 3) QHI = atoi(argv[3]);
    for (int q = QLO; q <= QHI; ++q) {
        ll minslack = (ll)4e18, minN = (ll)4e18;
        ll wm=0, wrho=0, wb=0, wu=0;
        map<ll,ll> minbyu;
        for (ll m = 2; m <= M; ++m) {
            for (ll rho = 0; rho <= m - 2; ++rho) {
                ll c = q * m - rho;
                for (ll b = m + 1; b < c; ++b) {
                    if (b % m == 0) continue;
                    // exact conductor c: c-1 not in <m,b>
                    bool c1_in = false;
                    for (ll k = 0; k * b <= c - 1; ++k)
                        if ((c - 1 - k * b) % m == 0) { c1_in = true; break; }
                    if (c1_in) continue;
                    ll u = (b + rho) / m;
                    if (u < 1 || u > q - 1) continue;
                    ll g = std::gcd(m, b);
                    ll mp = m / g;
                    ll K = min(mp - 1, (c + m - 1) / b);
                    if (K < 1) continue;
                    ll K0 = min(mp - 1, (c - 1) / b);
                    ll N = 0;
                    for (ll r = 0; r <= K0; ++r) {
                        // count j>=0 with r*b + j*m < c
                        ll rem = c - 1 - r * b;
                        if (rem >= 0) N += rem / m + 1;
                    }
                    // W0-rho by invariant formula should equal 2(N-q)-q(K-1)
                    ll W0r = 2 * (q - u);
                    for (ll r = 2; r <= K; ++r) {
                        ll ell = (r * b + rho) / m;
                        W0r += (q - 2 * ell);
                    }
                    ll W0r2 = 2 * (N - q) - q * (K - 1);
                    if (W0r != W0r2) { cout << "MISMATCH q="<<q<<" m="<<m<<" rho="<<rho<<" b="<<b<<" K="<<K<<" K0="<<K0<<" N="<<N<<" W0r="<<W0r<<" vs "<<W0r2<<"\n"; return 1; }
                    ll slack = 2 * N - q * (K0 + 1) - 2;
                    if (slack < minslack) { minslack = slack; minN = N; wm=m; wrho=rho; wb=b; wu=u; }
                    auto it = minbyu.find(u);
                    if (it == minbyu.end() || slack < it->second) minbyu[u] = slack;
                }
            }
        }
        cout << "q=" << q << " M=" << M << " min slack(2N-q(K0+1)-2)=" << minslack
             << " at m=" << wm << " rho=" << wrho << " b=" << wb << " u=" << wu
             << " N=" << minN << "\n  min slack by u:";
        for (auto &kv : minbyu) cout << " u" << kv.first << ":" << kv.second;
        cout << "\n";
    }
    return 0;
}
