// Random-search sampler for support-{1,2}, n=3, profile 0 (a=2,b=0),
// depth Q, fixed rho (or range), multiplicities in [mlo,mhi].
// Exact 64-bit integer evaluator copied from finite_support.cpp (audited).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const ll INF = (ll)4e18;
static int Qglob;
struct Res { bool ok; ll W0, L; int d_q, p_q; vector<int> eta; };
static ll minval[200005];
static int minsize[200005], minlev[200005];

Res eval_fast(int m, int rho, int l0, int u0, int l1, int u1, int a, int b) {
    const int Q = Qglob;
    ll b0 = (ll)l0 * m + u0, b1 = (ll)l1 * m + u1;
    ll c = (ll)Q * m - rho;
    if (b0 >= c || b1 >= c || b0 <= 0 || b1 <= 0) return {false,0,0,0,0,{}};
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
    struct AEl { int res; ll val; };
    vector<AEl> A;
    A.reserve(mod.size() + 1);
    A.push_back({0, (ll)m});
    for (auto &z : mod) A.push_back({z.res, z.val});
    sort(A.begin(), A.end(), [](const AEl& x, const AEl& y){ return x.val < y.val; });
    static bool covered[200005];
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
    if (argc < 6) { cerr << "usage: sample_support Q mlo mhi rholo rhohi [N] [seed]\n"; return 1; }
    int Q = atoi(argv[1]);
    int mlo = atoi(argv[2]), mhi = atoi(argv[3]);
    int rholo = atoi(argv[4]), rhohi = atoi(argv[5]);
    long long N = argc > 6 ? atoll(argv[6]) : 1000000;
    unsigned long long seed = argc > 7 ? strtoull(argv[7], 0, 10) : 123456789ULL;
    Qglob = Q;
    mt19937_64 rng(seed);
    ll best = INF; int bm=0, brho=0, bu=0, bv=0;
    ll bestC = INF; int bmC=0, brhoC=0, buC=0, bvC=0;
    ll cnt=0, valid=0;
    vector<int> beta, betaC;
    for (ll it = 0; it < N; it++) {
        int m = mlo + (int)(rng() % (unsigned long long)(mhi - mlo + 1));
        int rho_max = min(rhohi, m-1);
        if (rholo > rho_max) continue;
        int rho = rholo + (int)(rng() % (unsigned long long)(rho_max - rholo + 1));
        int top = m - rho - 1;
        if (top < 2) continue;
        int u = 1 + (int)(rng() % (unsigned long long)(top - 1));
        int v = u + 1 + (int)(rng() % (unsigned long long)(top - u));
        cnt++;
        Res R = eval_fast(m, rho, 1, u, 1, v, 2, 0);
        if (!R.ok) continue;
        valid++;
        if (R.W0 < best) { best = R.W0; bm = m; brho = rho; bu = u; bv = v; beta = R.eta; }
        if (R.W0 - rho < bestC) { bestC = R.W0 - rho; bmC = m; brhoC = rho; buC = u; bvC = v; betaC = R.eta; }
    }
    cout << "Q=" << Q << " m=[" << mlo << "," << mhi << "] rho=[" << rholo << "," << rhohi
         << "] sampled=" << cnt << " valid=" << valid << " minW0=" << best
         << " at m=" << bm << " rho=" << brho << " u=" << bu << " v=" << bv << " eta";
    for (int j=0;j<(int)beta.size();j++) cout << " " << beta[j];
    cout << "\n";
    cout << "  minC=" << bestC << " at m=" << bmC << " rho=" << brhoC << " u=" << buC << " v=" << bvC << " eta";
    for (int j=0;j<(int)betaC.size();j++) cout << " " << betaC[j];
    cout << "\n";
    return 0;
}
