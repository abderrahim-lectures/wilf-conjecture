// Random-search oracle (exact integer evaluation) for support-{1,2} profiles.
// S = (<m,b_1..b_{n-1}> cap [0,c)) U [c,inf), c = Q*m - rho.
// Exact 64-bit integer arithmetic; used only to find witnesses / explore.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const ll INF = (ll)4e18;
static int Qglob;
static unsigned long long rng_state;
static inline unsigned long long xr(){ rng_state^=rng_state<<7; rng_state^=rng_state>>9; return rng_state; }

struct Res { bool ok; ll W0, L; int d_q,p_q; vector<int> eta; };
static vector<ll> minval;
static vector<int> minsize, minlev;

Res eval_fast(int m, int rho, const vector<int>& lev, const vector<int>& u, int a, int b) {
    const int Q = Qglob;
    int N = a + b; int n = N + 1;
    ll c = (ll)Q * m - rho;
    vector<ll> gens(N);
    for (int i=0;i<N;i++){
        gens[i]=(ll)lev[i]*m+u[i];
        if (gens[i]>=c || gens[i]<=m) return {false,0,0,0,0,{}};
    }
    for (int i=0;i<N;i++){
        int ri=(int)(gens[i]%m);
        if (ri==0) return {false,0,0,0,0,{}};
        for(int j=i+1;j<N;j++) if ((int)(gens[j]%m)==ri) return {false,0,0,0,0,{}};
    }
    minval.assign(m, INF); minsize.assign(m, 100); minlev.assign(m, 0);
    minval[0]=0; minsize[0]=0;
    vector<char> primitive(N,1);
    vector<int> cnt(N,0);
    function<void(int,int,int,ll)> rec = [&](int idx,int rem,int sz,ll val){
        if (idx==N){
            if (sz>=1){
                int levl=(int)((val+rho)/m);
                if (levl<=Q){
                    int res=(int)(val%m);
                    if (val<minval[res] || (val==minval[res] && sz<minsize[res])){
                        minval[res]=val; minsize[res]=sz; minlev[res]=levl;
                    }
                }
                if (sz>=2){ for (int i=0;i<N;i++) if (val==gens[i]) primitive[i]=0; }
            }
            return;
        }
        for (int k=0;k<=rem;k++){ cnt[idx]=k; rec(idx+1,rem-k,sz+k,val+(ll)k*gens[idx]); }
        cnt[idx]=0;
    };
    rec(0,Q,0,0);
    for (int i=0;i<N;i++) if (!primitive[i]) return {false,0,0,0,0,{}};
    int rescm1=(int)((c-1)%m);
    if (minval[rescm1]<=c-1) return {false,0,0,0,0,{}};
    struct Mod{int res;ll val;int sz,lev;};
    vector<Mod> mod;
    for (int r=1;r<m;r++) if (minval[r]<c) mod.push_back({r,minval[r],minsize[r],minlev[r]});
    int nXbelow=1+(int)mod.size();
    struct AEl{int res;ll val;};
    vector<AEl> A; A.reserve(mod.size()+1); A.push_back({0,(ll)m});
    for (auto &z:mod) A.push_back({z.res,z.val});
    sort(A.begin(),A.end(),[](const AEl&x,const AEl&y){return x.val<y.val;});
    vector<char> covered(m,0);
    ll lim=c+m-1; int na=A.size();
    for (int i=0;i<na;i++){
        ll vi=A[i].val; if (vi+A[0].val>lim) break;
        int ri=A[i].res;
        for (int j=0;j<na;j++){
            if (vi+A[j].val>lim) break;
            int r=ri+A[j].res; if (r>=m) r-=m;
            covered[r]=1;
        }
    }
    int d_q=0; for (int r=0;r<m;r++) if (covered[r]) d_q++;
    int p_q=m-d_q;
    Res R; R.ok=true; R.eta.assign(Q+1,0);
    ll L=(ll)Q;
    for (auto &z:mod){
        if (z.lev<1 || z.lev>=Q) return {false,0,0,0,0,{}};
        L+=(ll)(Q-z.lev);
        if (z.sz>=2) R.eta[z.lev]++;
    }
    R.eta[Q]=d_q-nXbelow;
    if (R.eta[Q]<0) return {false,0,0,0,0,{}};
    R.W0=(ll)n*L-(ll)Q*d_q+rho;
    R.L=L; R.d_q=d_q; R.p_q=p_q;
    ll chk=rho+(ll)n*((ll)(Q-1)*a+(ll)(Q-2)*b);
    for (int j=2;j<=Q;j++) chk+=((ll)n*(Q-j)-Q)*R.eta[j];
    if (chk!=R.W0){ cerr<<"IDENTITY FAIL\n"; exit(2); }
    return R;
}

int main(int argc,char**argv){
    if (argc<9){ cerr<<"usage: support_generic Q n a b mmax trials rho_max seed\n"; return 1; }
    int Q=atoi(argv[1]), n=atoi(argv[2]), a=atoi(argv[3]), b=atoi(argv[4]);
    int MMAX=atoi(argv[5]); ll TRIALS=atoll(argv[6]); int RMAX=atoi(argv[7]);
    rng_state=atoll(argv[8]); Qglob=Q;
    if (a+b!=n-1){ cerr<<"bad profile\n"; return 1; }
    int N=n-1;
    ll bestW=INF, bestC=INF; int bm=0,brho=0; vector<int> bu;
    ll cnt=0;
    for (ll t=0;t<TRIALS;t++){
        int m=3+(int)(xr()%(MMAX-2));
        int rlim=min(m-1,RMAX); int rho=(int)(xr()%(rlim+1));
        int top=m-rho-1; if (top<1) continue;
        vector<int> lev(N), u(N);
        for (int i=0;i<a;i++){ lev[i]=1; u[i]=1+(int)(xr()%top); }
        for (int i=a;i<N;i++){ lev[i]=2; u[i]=(int)(xr()%(top+rho+1))-rho; }
        Res R=eval_fast(m,rho,lev,u,a,b);
        if (!R.ok) continue;
        cnt++;
        ll C=R.W0-rho;
        if (R.W0<bestW || (R.W0==bestW && m<bm)){ bestW=R.W0; bm=m; brho=rho; bu=u; }
        if (C<bestC) bestC=C;
    }
    cout<<"Q="<<Q<<" n="<<n<<" a="<<a<<" b="<<b<<" valid="<<cnt
        <<" bestW="<<bestW<<" m="<<bm<<" rho="<<brho<<" u=";
    for (size_t i=0;i<bu.size();i++){ if(i) cout<<","; cout<<bu[i]; }
    cout<<" bestC="<<bestC<<"\n";
    return 0;
}
