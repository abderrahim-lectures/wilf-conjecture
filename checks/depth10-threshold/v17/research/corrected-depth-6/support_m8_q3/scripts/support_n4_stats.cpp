// Exact exhaustive support-{1,2}, n=4, any depth Q.
// S = (<m,b1,b2,b3> cap [0,c)) U [c,inf), c=Q*m-rho.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const ll INF = (ll)4e18;
static int Qglob;

struct Res { bool ok; ll W0, L; int d_q, p_q; vector<int> eta; };

static vector<ll> minval;
static vector<int> minsize, minlev;

Res eval_fast(int m, int rho, const int* lev, const int* u, int a, int b) {
    const int Q = Qglob;
    int N = a + b; // =3 for n=4
    int n = N + 1;
    ll c = (ll)Q * m - rho;
    ll gens[3];
    for (int i = 0; i < N; i++) {
        gens[i] = (ll)lev[i] * m + u[i];
        if (gens[i] >= c || gens[i] <= m) return {false,0,0,0,0,{}};
    }
    // distinct nonzero residues mod m among generators
    for (int i = 0; i < N; i++) {
        int ri = (int)(gens[i] % m);
        if (ri == 0) return {false,0,0,0,0,{}};
        for (int j = i+1; j < N; j++) {
            int rj = (int)(gens[j] % m);
            if (ri == rj) return {false,0,0,0,0,{}};
        }
    }
    if ((int)minval.size() < m) { minval.resize(m); minsize.resize(m); minlev.resize(m); }
    for (int r = 0; r < m; r++) { minval[r] = INF; minsize[r] = 100; minlev[r] = 0; }
    minval[0] = 0; minsize[0] = 0; minlev[0] = 0;
    bool primitive[3] = {true,true,true};
    // enumerate multisets of sizes 1..Q over N generators
    int cnt[3] = {0,0,0};
    function<void(int,int,int,ll,int)> rec = [&](int idx, int rem, int sz, ll val, int lsum) {
        if (idx == N) {
            if (sz >= 1) {
                int levl = (int)((val + rho) / m);
                if (levl <= Q) {
                    int res = (int)(val % m);
                    if (val < minval[res] || (val == minval[res] && sz < minsize[res])) {
                        minval[res] = val; minsize[res] = sz; minlev[res] = levl;
                    }
                }
                if (sz >= 2) {
                    for (int i = 0; i < N; i++) if (val == gens[i]) primitive[i] = false;
                }
            }
            return;
        }
        for (int k = 0; k <= rem; k++) {
            cnt[idx] = k;
            rec(idx+1, rem-k, sz+k, val + k*gens[idx], lsum + k*lev[idx]);
        }
        cnt[idx] = 0;
    };
    rec(0, Q, 0, 0, 0);
    for (int i = 0; i < N; i++) if (!primitive[i]) return {false,0,0,0,0,{}};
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
    vector<char> covered(m, 0);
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
            covered[r] = 1;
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
    R.W0 = (ll)n * L - (ll)Q * d_q + rho;
    R.L = L; R.d_q = d_q; R.p_q = p_q;
    ll chk = rho + (ll)n * ((ll)(Q - 1) * a + (ll)(Q - 2) * b);
    for (int j = 2; j <= Q; j++) chk += ((ll)n * (Q - j) - Q) * R.eta[j];
    if (chk != R.W0) { cerr << "IDENTITY FAIL\n"; exit(2); }
    return R;
}


int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: support_n4_stats Q M\n"; return 1; }
    int Q = atoi(argv[1]);
    int M = atoi(argv[2]);
    Qglob = Q;
    const int A[4] = {2,1,0,3}, B[4] = {1,2,3,0};
    const int RPR = min(M-1, 60);
    ll best[4] = {INF,INF,INF,INF};
    int bm[4]={0}, brho[4]={0}, bu[4][3]={{0}};
    ll counts[4]={0,0,0,0};
    vector<int> beta[4];
    for (int id=0; id<4; id++) beta[id].assign(Q+1,0);
    // per rho min W0 and min C
    vector<vector<ll>> minW_rho(4, vector<ll>(RPR+1, INF));
    vector<vector<ll>> minC_rho(4, vector<ll>(RPR+1, INF));
    vector<vector<int>> argm_rho(4, vector<int>(RPR+1, 0));
    ll minC[4] = {INF,INF,INF,INF}; int minCm[4]={0}, minCrho[4]={0};
    // alpha cells: list bps a/b, 0<=a<=b, 1<=b<=Q-1
    vector<pair<int,int>> bps;
    bps.push_back({0,1});
    for (int b=1;b<=Q-1;b++) for (int a=0;a<=b;a++) {
        bool dup=false;
        for (auto &pr: bps) if ((ll)pr.first*b == (ll)a*pr.second) { dup=true; break; }
        if (!dup) bps.push_back({a,b});
    }
    sort(bps.begin(), bps.end(), [](const pair<int,int>&x, const pair<int,int>&y){
        return (ll)x.first*y.second < (ll)y.first*x.second; });
    // cells: point then open interval; index 0..2*len-2? cells(q) from python gives for i in range(len-1): (B[i],B[i]) and (B[i],B[i+1]) => 2*(len-1) cells
    int nb=bps.size(); int NC=2*(nb-1);
    vector<vector<ll>> cellcnt(4, vector<ll>(NC,0));
    vector<vector<ll>> cellminW(4, vector<ll>(NC,INF));
    vector<vector<ll>> cellminC(4, vector<ll>(NC,INF));
    auto cell_of = [&](int rho, int m)->int {
        // if rho/m equals bps[k] exactly -> point cell 2*k (for k<nb-1) or last point? cells only includes points B[0..nb-2]; final B[nb-1]=1 not a point cell in python cells()
        // open (B[i],B[i+1]) -> 2*i+1
        for (int k=0;k<nb;k++) {
            if ((ll)rho*bps[k].second == (ll)m*bps[k].first) {
                if (k<nb-1) return 2*k; else return NC-1;
            }
            if ((ll)rho*bps[k].second < (ll)m*bps[k].first) {
                return 2*(k-1)+1;
            }
        }
        return NC-1;
    };
    for (int m = 2; m <= M; m++) {
        minval.assign(m, INF); minsize.assign(m, 100); minlev.assign(m, 0);
        for (int rho = 0; rho < m; rho++) {
            int top = m - rho - 1;
            int cidx = cell_of(rho, m);
            auto upd = [&](int id, int m, int rho, const int* u, Res &R) {
                counts[id]++;
                cellcnt[id][cidx]++;
                ll C = R.W0 - rho;
                if (R.W0 < cellminW[id][cidx]) cellminW[id][cidx] = R.W0;
                if (C < cellminC[id][cidx]) cellminC[id][cidx] = C;
                if (rho <= RPR) {
                    if (R.W0 < minW_rho[id][rho]) { minW_rho[id][rho]=R.W0; minC_rho[id][rho]=C; argm_rho[id][rho]=m; }
                    else if (C < minC_rho[id][rho]) { minC_rho[id][rho]=C; argm_rho[id][rho]=m; }
                }
                if (C < minC[id] || (C==minC[id] && m<minCm[id])) { minC[id]=C; minCm[id]=m; minCrho[id]=rho; }
                if (R.W0 < best[id] || (R.W0 == best[id] && m < bm[id])) {
                    best[id] = R.W0; bm[id] = m; brho[id] = rho;
                    for (int t=0;t<3;t++) bu[id][t] = u[t];
                    for (int j=0;j<=Q;j++) beta[id][j] = R.eta[j];
                }
            };
            if (top >= 2) {
                int lev[3] = {1,1,2};
                for (int u1=1; u1<=top; u1++) for (int u2=u1; u2<=top; u2++) {
                    if (u2 == u1) continue;
                    for (int v=-rho; v<=top; v++) {
                        if (v==0) continue;
                        int ri = ((v - u1)%m + m)%m; if (ri==0) continue;
                        ri = ((v - u2)%m + m)%m; if (ri==0) continue;
                        int u[3]={u1,u2,v};
                        Res R = eval_fast(m, rho, lev, u, 2, 1);
                        if (R.ok) upd(0,m,rho,u,R);
                    }
                }
            }
            {
                int lev[3] = {1,2,2};
                for (int u=1; u<=top; u++) for (int v1=-rho; v1<=top; v1++) {
                    if (v1==0) continue;
                    if (((v1-u)%m + m)%m == 0) continue;
                    for (int v2=v1+1; v2<=top; v2++) {
                        if (v2==0) continue;
                        if (((v2-u)%m + m)%m == 0) continue;
                        if (((v2-v1)%m + m)%m == 0) continue;
                        int uu[3]={u,v1,v2};
                        Res R = eval_fast(m, rho, lev, uu, 1, 2);
                        if (R.ok) upd(1,m,rho,uu,R);
                    }
                }
            }
            {
                int lev[3] = {2,2,2};
                for (int v1=-rho; v1<=top; v1++) {
                    if (v1==0) continue;
                    for (int v2=v1+1; v2<=top; v2++) {
                        if (v2==0) continue;
                        if (((v2-v1)%m + m)%m == 0) continue;
                        for (int v3=v2+1; v3<=top; v3++) {
                            if (v3==0) continue;
                            if (((v3-v1)%m + m)%m == 0) continue;
                            if (((v3-v2)%m + m)%m == 0) continue;
                            int uu[3]={v1,v2,v3};
                            Res R = eval_fast(m, rho, lev, uu, 0, 3);
                            if (R.ok) upd(2,m,rho,uu,R);
                        }
                    }
                }
            }
            if (top >= 3) {
                int lev[3] = {1,1,1};
                for (int u1=1; u1<=top; u1++) for (int u2=u1+1; u2<=top; u2++)
                for (int u3=u2+1; u3<=top; u3++) {
                    int uu[3]={u1,u2,u3};
                    Res R = eval_fast(m, rho, lev, uu, 3, 0);
                    if (R.ok) upd(3,m,rho,uu,R);
                }
            }
        }
    }
    cout << "q=" << Q << " n=4 exhaustive support-{1,2} m <= " << M << "\n";
    for (int id=0; id<4; id++) {
        cout << "prof" << id << " (a="<<A[id]<<",b="<<B[id]<<") count=" << counts[id]
             << " min_W0=" << best[id] << " m=" << bm[id] << " rho=" << brho[id]
             << " u=" << bu[id][0] << "," << bu[id][1] << "," << bu[id][2] << " eta";
        for (int j=0;j<=Q;j++) cout << " " << beta[id][j];
        cout << "\n";
    }
    ll gmin = *min_element(best, best+4);
    cout << "global_min_W0=" << gmin << "\n";
    for (int id=0; id<4; id++) {
        cout << "STATS prof" << id << " minC=" << minC[id] << " at m=" << minCm[id] << " rho=" << minCrho[id] << "\n";
        cout << "RHO prof" << id;
        for (int r=0;r<=RPR;r++) {
            if (minW_rho[id][r] < INF) cout << " " << r << ":" << minW_rho[id][r] << ":" << minC_rho[id][r] << ":" << argm_rho[id][r];
        }
        cout << "\n";
    }
    for (int id=0; id<4; id++) {
        cout << "CELL prof" << id;
        for (int c=0;c<NC;c++) {
            cout << " " << c << ":" << cellcnt[id][c] << ":" << (cellminW[id][c]<INF?cellminW[id][c]:-999) << ":" << (cellminC[id][c]<INF?cellminC[id][c]:-999);
        }
        cout << "\n";
    }
    cout << "BPS";
    for (auto &pr: bps) cout << " " << pr.first << "/" << pr.second;
    cout << "\n";
    return 0;
}
