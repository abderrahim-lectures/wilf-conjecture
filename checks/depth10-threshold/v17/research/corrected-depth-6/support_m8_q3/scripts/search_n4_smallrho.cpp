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


static unsigned long long rng_state = 88172645463325252ULL;
static inline unsigned long long xr() {
    rng_state ^= rng_state << 7; rng_state ^= rng_state >> 9; return rng_state;
}
int main(int argc, char** argv) {
    if (argc < 5) { cerr << "usage: search_n4 Q mmax trials seed\n"; return 1; }
    int Q = atoi(argv[1]); int MMAX = atoi(argv[2]); long long TRIALS = atoll(argv[3]); rng_state = atoll(argv[4]); int RMAX = (argc>5)?atoi(argv[5]):1000000;
    Qglob = Q;
    const int A[4] = {2,1,0,3}, B[4] = {1,2,3,0};
    ll best[4] = {INF,INF,INF,INF};
    int bm[4]={0}, brho[4]={0}, bu[4][3]={{0}};
    ll bestC[4] = {INF,INF,INF,INF}; int bCm[4]={0}, bCrho[4]={0}; int bCu[4][3]={{0}};
    ll cnt[4]={0,0,0,0};
    // per cell best W0 and C: cells from bps(Q)
    vector<pair<int,int>> bps; bps.push_back({0,1});
    for (int b=1;b<=Q-1;b++) for (int a=0;a<=b;a++) {
        bool dup=false; for (auto&pr:bps) if ((ll)pr.first*b==(ll)a*pr.second){dup=true;break;}
        if(!dup) bps.push_back({a,b});
    }
    sort(bps.begin(),bps.end(),[](auto&x,auto&y){return (ll)x.first*y.second<(ll)y.first*x.second;});
    int nb=bps.size(); int NC=2*(nb-1);
    vector<ll> cellbestW[4], cellbestC[4];
    for(int id=0;id<4;id++){cellbestW[id].assign(NC,INF); cellbestC[id].assign(NC,INF);}
    auto cell_of=[&](int rho,int m){for(int k=0;k<nb;k++){ if((ll)rho*bps[k].second==(ll)m*bps[k].first){ return k<nb-1?2*k:NC-1;} if((ll)rho*bps[k].second<(ll)m*bps[k].first) return 2*(k-1)+1;} return NC-1;};
    for (long long t=0;t<TRIALS;t++) {
        int m = 3 + (int)(xr() % (MMAX-2));
        int rlim = min(m-1, RMAX); int rho = (int)(xr() % (rlim+1));
        int top = m - rho - 1;
        if (top < 3) continue;
        int id = (int)(xr() % 4);
        int lev[3]; int u[3];
        if (id==0) { lev[0]=1;lev[1]=1;lev[2]=2; u[2]=(int)(xr()%(top+rho+1))-rho; }
        else if (id==1) { lev[0]=1;lev[1]=2;lev[2]=2; u[1]=(int)(xr()%(top+rho+1))-rho; u[2]=(int)(xr()%(top+rho+1))-rho; }
        else if (id==2) { lev[0]=2;lev[1]=2;lev[2]=2; u[0]=(int)(xr()%(top+rho+1))-rho; u[1]=(int)(xr()%(top+rho+1))-rho; u[2]=(int)(xr()%(top+rho+1))-rho; }
        else { lev[0]=1;lev[1]=1;lev[2]=1; }
        if (id==0) { u[0]=1+(int)(xr()%top); u[1]=1+(int)(xr()%top); }
        else if (id==1) { u[0]=1+(int)(xr()%top); }
        else if (id==3) { u[0]=1+(int)(xr()%top); u[1]=1+(int)(xr()%top); u[2]=1+(int)(xr()%top); }
        Res R = eval_fast(m,rho,lev,u,A[id],B[id]);
        if (!R.ok) continue;
        cnt[id]++;
        ll C=R.W0-rho;
        int ci=cell_of(rho,m);
        if (R.W0<cellbestW[id][ci]) cellbestW[id][ci]=R.W0;
        if (C<cellbestC[id][ci]) cellbestC[id][ci]=C;
        if (R.W0<best[id]) { best[id]=R.W0; bm[id]=m; brho[id]=rho; for(int q=0;q<3;q++) bu[id][q]=u[q]; }
        if (C<bestC[id]) { bestC[id]=C; bCm[id]=m; bCrho[id]=rho; for(int q=0;q<3;q++) bCu[id][q]=u[q]; }
    }
    cout << "Q="<<Q<<" MMAX="<<MMAX<<" trials="<<TRIALS<<"\n";
    for(int id=0;id<4;id++){
        cout<<"prof"<<id<<" (a="<<A[id]<<",b="<<B[id]<<") valid="<<cnt[id]
            <<" ok="<<best[id]<<" m="<<bm[id]<<" rho="<<brho[id]<<" u="<<bu[id][0]<<","<<bu[id][1]<<","<<bu[id][2]
            <<" | okC="<<bestC[id]<<" m="<<bCm[id]<<" rho="<<bCrho[id]<<" u="<<bCu[id][0]<<","<<bCu[id][1]<<","<<bCu[id][2]<<"\n";
        cout<<"  cellW"; for(int c=0;c<NC;c++) cout<<" "<<c<<":"<<(cellbestW[id][c]<INF?cellbestW[id][c]:-999)<<":"<<(cellbestC[id][c]<INF?cellbestC[id][c]:-999);
        cout<<"\n";
    }
    return 0;
}
