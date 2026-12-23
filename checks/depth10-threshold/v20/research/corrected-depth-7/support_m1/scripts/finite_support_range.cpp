// Exact exhaustive finite verification for support-{1,2}, n=3, arbitrary depth Q.
// Optimized/parallel version (exact 64-bit integers; local arrays, no per-call heap).
// Enumerates all semigroups S = (<m,b0,b1> cap [0,c)) union [c,inf),
// c = Q*m - rho, P cap L = {m,b0,b1}, b_i = l_i*m+u_i.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std;
typedef long long ll;
const ll INF = (ll)4e18;
static int Qglob;
static bool WANT[3]={true,true,true};

struct Res { bool ok; ll W0, L; int d_q, p_q; int eta[16]; };

static Res eval_fast(int m, int rho, int l0, int u0, int l1, int u1, int a, int b) {
    const int Q = Qglob;
    ll b0 = (ll)l0 * m + u0, b1 = (ll)l1 * m + u1;
    ll c = (ll)Q * m - rho;
    Res R; R.ok=false;
    if (b0 >= c || b1 >= c || b0 <= 0 || b1 <= 0) return R;
    ll minval[512];
    int minsize[512], minlev[512];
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
    if (!prim0 || !prim1) return R;
    ll minval_cm1 = minval[(c - 1) % m];
    if (minval_cm1 <= c - 1) return R;
    struct Mod { int res; int sz, lev; ll val; };
    Mod mod[512];
    int nmod = 0;
    for (int r = 1; r < m; r++) {
        if (minval[r] < c) mod[nmod++] = {r, minsize[r], minlev[r], minval[r]};
    }
    int nXbelow = 1 + nmod;
    struct AEl { ll val; int res; };
    AEl A[513];
    A[0] = {(ll)m, 0};
    for (int i = 0; i < nmod; i++) A[i + 1] = {mod[i].val, mod[i].res};
    sort(A, A + nmod + 1, [](const AEl& x, const AEl& y){ return x.val < y.val; });
    static thread_local bool covered[512];
    for (int r = 0; r < m; r++) covered[r] = false;
    ll lim = c + m - 1;
    int na = nmod + 1;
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
    R.ok = true;
    for (int j = 0; j < 16; j++) R.eta[j] = 0;
    ll L = (ll)Q;
    for (int i = 0; i < nmod; i++) {
        int lev = mod[i].lev;
        if (lev < 1 || lev >= Q) return Res{false,0,0,0,0,{}};
        L += (ll)(Q - lev);
        if (mod[i].sz >= 2) R.eta[lev]++;
    }
    R.eta[Q] = d_q - nXbelow;
    if (R.eta[Q] < 0) return Res{false,0,0,0,0,{}};
    R.W0 = 3 * L - (ll)Q * d_q + rho;
    R.L = L; R.d_q = d_q; R.p_q = p_q;
    ll chk = rho + 3LL * ((Q - 1) * a + (Q - 2) * b);
    for (int j = 2; j <= Q; j++) chk += (3LL * (Q - j) - Q) * R.eta[j];
    if (chk != R.W0) { cerr << "IDENTITY FAIL\n"; exit(2); }
    return R;
}

struct Best {
    ll best[3]; int bm[3], brho[3], bu[3], bv[3]; ll counts[3]; int beta[3][16];
};
static void merge_best(Best &dst, const Best &src) {
    for (int id = 0; id < 3; id++) {
        dst.counts[id] += src.counts[id];
        if (src.best[id] < dst.best[id] || (src.best[id] == dst.best[id] && src.bm[id] < dst.bm[id] && src.bm[id] != 0)) {
            dst.best[id] = src.best[id];
            dst.bm[id] = src.bm[id]; dst.brho[id] = src.brho[id];
            dst.bu[id] = src.bu[id]; dst.bv[id] = src.bv[id];
            for (int j = 0; j <= Qglob; j++) dst.beta[id][j] = src.beta[id][j];
        }
    }
}
int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: finite_support_omp Q M [threads]\n"; return 1; }
    int Q = atoi(argv[1]);
    int M = atoi(argv[2]);
    int nthr = argc >= 4 ? atoi(argv[3]) : 4;
    if (argc >= 5) { for (int i=0;i<3;i++) WANT[i]=false; for (char *c=argv[4]; *c; c++) if (*c>='0'&&*c<='2') WANT[*c-'0']=true; }
    int mlo_arg = argc >= 6 ? atoi(argv[5]) : 2;
    if (mlo_arg < 2) mlo_arg = 2;
    Qglob = Q;
    auto work = [&](int mlo, int mhi) -> Best {
        Best B;
        for (int id = 0; id < 3; id++) {
            B.best[id] = INF; B.bm[id] = 0; B.brho[id] = 0; B.bu[id] = 0; B.bv[id] = 0;
            B.counts[id] = 0;
            for (int j = 0; j < 16; j++) B.beta[id][j] = 0;
        }
        auto upd = [&](int id, int m, int rho, int u, int v, Res &R) {
            B.counts[id]++;
            if (R.W0 < B.best[id] || (R.W0 == B.best[id] && (B.bm[id] == 0 || m < B.bm[id]))) {
                B.best[id] = R.W0; B.bm[id] = m; B.brho[id] = rho;
                B.bu[id] = u; B.bv[id] = v;
                for (int j = 0; j <= Q; j++) B.beta[id][j] = R.eta[j];
            }
        };
        for (int m = mlo; m <= mhi; m++) {
            for (int rho = 0; rho < m; rho++) {
                int top = m - rho - 1;
                if (WANT[0]) for (int u = 1; u < top; u++) for (int v = u + 1; v <= top; v++) {
                    Res R = eval_fast(m, rho, 1, u, 1, v, 2, 0);
                    if (R.ok) upd(0, m, rho, u, v, R);
                }
                if (WANT[1]) for (int u = 1; u <= top; u++) for (int v = -rho; v <= top; v++) {
                    if (v == 0) continue;
                    if (((v - u) % m + m) % m == 0) continue;
                    Res R = eval_fast(m, rho, 1, u, 2, v, 1, 1);
                    if (R.ok) upd(1, m, rho, u, v, R);
                }
                if (WANT[2]) for (int v1 = -rho; v1 <= top; v1++) {
                    if (v1 == 0) continue;
                    for (int v2 = v1 + 1; v2 <= top; v2++) {
                        if (v2 == 0) continue;
                        Res R = eval_fast(m, rho, 2, v1, 2, v2, 0, 2);
                        if (R.ok) upd(2, m, rho, v1, v2, R);
                    }
                }
            }
        }
        return B;
    };
    // contiguous chunks, one per thread
    if (nthr > M - 1) nthr = max(1, M - 1);
    vector<Best> res(nthr);
    vector<thread> th;
    int lo = mlo_arg;
    int total = M - mlo_arg + 1;
    for (int t = 0; t < nthr; t++) {
        int cnt = (total + nthr - 1 - t) / nthr;
        int a = lo + (total / nthr) * t + min(t, total % nthr);
        int b = a + cnt - 1;
        th.emplace_back([&, t, a, b]() { res[t] = work(a, b); });
    }
    for (auto &x : th) x.join();
    Best B = res[0];
    for (int t = 1; t < nthr; t++) merge_best(B, res[t]);
    cout << "q=" << Q << " n=3 exhaustive over all valid support-{1,2} semigroups with m in [" << mlo_arg << ", " << M << "]\n";
    for (int id = 0; id < 3; id++) {
        cout << "prof" << id << " count=" << B.counts[id] << " min_W0=" << B.best[id]
             << " m=" << B.bm[id] << " rho=" << B.brho[id] << " u=" << B.bu[id] << " v=" << B.bv[id] << " eta";
        for (int j = 0; j <= Q; j++) cout << " " << B.beta[id][j];
        cout << "\n";
    }
    ll gmin = min(B.best[0], min(B.best[1], B.best[2]));
    cout << "global_min_W0=" << gmin << "\n";
    cout << "FINITE SUPPORT CHECK PASSED\n";
    return 0;
}
