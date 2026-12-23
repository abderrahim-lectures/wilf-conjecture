// Exact exhaustive finite verification for support-{1,2}, n=3, arbitrary depth Q.
// Enumerates all semigroups S = (<m,b0,b1> cap [0,c)) union [c,inf),
// c = Q*m - rho, P cap L = {m,b0,b1}, b_i = l_i*m+u_i.
// All arithmetic exact 64-bit integers.
#include <bits/stdc++.h>
#include <cassert>
#include <numeric>
using namespace std;
typedef long long ll;
const ll INF = (ll)4e18;
static int Qglob;

struct Res { bool ok; ll W0, L; int d_q, p_q; vector<int> eta; };

static ll minval[512];
static int minsize[512], minlev[512];

Res eval_fast(int m, int rho, int l0, int u0, int l1, int u1, int a, int b) {
    const int Q = Qglob;
    ll b0 = (ll)l0 * m + u0, b1 = (ll)l1 * m + u1;
    ll c = (ll)Q * m - rho;
    if (b0 >= c || b1 >= c || b0 <= 0 || b1 <= 0) return {false,0,0,0,0,{}};
    if (std::gcd((long long)m, std::gcd(b0, b1)) != 1) return {false,0,0,0,0,{}};
    for (int r = 0; r < m; r++) { minval[r] = INF; minsize[r] = 100; minlev[r] = 0; }
    minval[0] = 0; minsize[0] = 0; minlev[0] = 0;
    bool prim0 = true, prim1 = true;
    for (int r = 1; r <= Q; r++) {
        for (int c1 = 0; c1 <= r; c1++) {
            int c0 = r - c1;
            ll val = (ll)c0 * b0 + (ll)c1 * b1;
            int lev = (int)((val + rho) / m);
            if (lev <= Q) {
                int res = (int)(val % m);
                if (val < minval[res] || (val == minval[res] && r < minsize[res])) {
                    minval[res] = val; minsize[res] = r; minlev[res] = lev;
                }
            }
            if (r >= 2) {
                if (val == b0) prim0 = false;
                if (val == b1) prim1 = false;
            }
        }
    }
    if (!prim0 || !prim1) return {false,0,0,0,0,{}};
    int rescm1 = (int)((c - 1) % m);
    if (minval[rescm1] <= c - 1) return {false,0,0,0,0,{}};
    struct Mod { int res; ll val; int sz, lev; };
    vector<Mod> mod;
    mod.reserve(m);
    for (int r = 1; r < m; r++) {
        if (minval[r] < c) mod.push_back({r, minval[r], minsize[r], minlev[r]});
    }
    int nXbelow = 1 + (int)mod.size();
    // covered residues = D cap I_q ; A = {(0,m)} union mod
    struct AEl { int res; ll val; };
    vector<AEl> A;
    A.reserve(mod.size() + 1);
    A.push_back({0, (ll)m});
    for (auto &z : mod) A.push_back({z.res, z.val});
    // sort by value for early break
    sort(A.begin(), A.end(), [](const AEl& x, const AEl& y){ return x.val < y.val; });
    static bool covered[512];
    for (int r = 0; r < m; r++) covered[r] = false;
    ll lim = c + m - 1;
    int na = (int)A.size();
    for (int i = 0; i < na; i++) {
        ll vi = A[i].val;
        if (vi + A[0].val > lim) break;
        int ri = A[i].res;
        for (int j = 0; j < na; j++) {
            if (vi + A[j].val > lim) break;
            int r = ri + A[j].res;
            if (r >= m) r -= m;
            covered[r] = true;
        }
    }
    int d_q = 0;
    for (int r = 0; r < m; r++) if (covered[r]) d_q++;
    int p_q = m - d_q;
    Res R; R.ok = true; R.eta.assign(Q + 1, 0);
    ll L = (ll)Q;
    for (auto &z : mod) {
        if (z.lev < 1 || z.lev >= Q) return {false,0,0,0,0,{}};
        L += (ll)(Q - z.lev);
        if (z.sz >= 2) R.eta[z.lev]++;
    }
    R.eta[Q] = d_q - nXbelow;
    if (R.eta[Q] < 0) return {false,0,0,0,0,{}};
    R.W0 = 3 * L - (ll)Q * d_q + rho;
    R.L = L; R.d_q = d_q; R.p_q = p_q;
    ll chk = rho + 3LL * ((Q - 1) * a + (Q - 2) * b);
    for (int j = 2; j <= Q; j++) chk += (3LL * (Q - j) - Q) * R.eta[j];
    if (chk != R.W0) { cerr << "IDENTITY FAIL\n"; exit(2); }
    return R;
}

int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: finite_support Q M\n"; return 1; }
    int Q = atoi(argv[1]);
    int M = atoi(argv[2]);
    Qglob = Q;
    ll best[3] = {INF, INF, INF};
    int bm[3] = {0}, brho[3] = {0}, bu[3] = {0}, bv[3] = {0};
    ll counts[3] = {0, 0, 0};
    vector<int> beta[3];
    for (int id = 0; id < 3; id++) beta[id].assign(Q + 1, 0);
    for (int m = 2; m <= M; m++) {
        for (int rho = 0; rho < m; rho++) {
            int top = m - rho - 1;
            auto upd = [&](int id, int m, int rho, int u, int v, Res &R) {
                counts[id]++;
                if (R.W0 < best[id] || (R.W0 == best[id] && m < bm[id])) {
                    best[id] = R.W0; bm[id] = m; brho[id] = rho; bu[id] = u; bv[id] = v;
                    for (int j = 0; j <= Q; j++) beta[id][j] = R.eta[j];
                }
            };
            // prof0: (a,b)=(2,0), both generators level 1
            for (int u = 1; u < top; u++) for (int v = u + 1; v <= top; v++) {
                Res R = eval_fast(m, rho, 1, u, 1, v, 2, 0);
                if (R.ok) upd(0, m, rho, u, v, R);
            }
            // prof1: (a,b)=(1,1), levels 1 and 2
            for (int u = 1; u <= top; u++) for (int v = -rho; v <= top; v++) {
                if (v == 0) continue;
                if (((v - u) % m + m) % m == 0) continue;
                Res R = eval_fast(m, rho, 1, u, 2, v, 1, 1);
                if (R.ok) upd(1, m, rho, u, v, R);
            }
            // prof2: (a,b)=(0,2), both generators level 2
            for (int v1 = -rho; v1 <= top; v1++) {
                if (v1 == 0) continue;
                for (int v2 = v1 + 1; v2 <= top; v2++) {
                    if (v2 == 0) continue;
                    Res R = eval_fast(m, rho, 2, v1, 2, v2, 0, 2);
                    if (R.ok) upd(2, m, rho, v1, v2, R);
                }
            }
        }
    }
    cout << "q=" << Q << " n=3 exhaustive over coprime-generator gcd(m,b0,b1)=1 support-{1,2} configurations with m <= " << M << "\n";
    for (int id = 0; id < 3; id++) {
        cout << "prof" << id << " count=" << counts[id] << " min_W0=" << best[id]
             << " m=" << bm[id] << " rho=" << brho[id] << " u=" << bu[id] << " v=" << bv[id] << " eta";
        for (int j = 0; j <= Q; j++) cout << " " << beta[id][j];
        cout << "\n";
    }
    ll gmin = min(best[0], min(best[1], best[2]));
    cout << "global_min_W0=" << gmin << "\n";
    if (Q == 6 && M >= 47) {
        assert(best[0] == -3 && best[1] == 2 && best[2] == -1 && gmin == -3);
    }
    if (Q == 4 && M >= 18) {
        assert(best[0] == -1 && best[1] == 2 && best[2] == 0 && gmin == -1);
    }
    if (Q == 5 && M >= 49) {
        assert(best[0] == -1 && best[1] == 3 && best[2] == 0 && gmin == -1);
    }
    if (Q == 7 && M >= 90) {
        assert(best[0] == -3 && best[1] == 5 && best[2] == -1 && gmin == -3);
    }
    cout << "FINITE SUPPORT CHECK PASSED\n";
    return 0;
}
