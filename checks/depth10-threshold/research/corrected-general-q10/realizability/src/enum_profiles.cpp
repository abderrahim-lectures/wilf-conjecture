// Exact Kunz enumeration by multiplicity m and depth Q; records (profile, Farey cell) min G etc.
// Usage: enum_profiles Q mlo mhi nthr outfile [maxsupp]
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
static int Q=9, M=0;
static inline ll Cbin(ll N,int K){ if(K<0||K>N) return 0; ll r=1; for(int i=1;i<=K;i++) r=r*(N-i+1)/i; return r; }
static inline ll PhiQ(int n){ return (ll)n*n - Cbin(n+Q-2,Q-1); }
static inline ll Bq(int n){ ll B=LLONG_MAX; for(int k=1;k<=Q;k++){ ll v=(ll)(Q-k)*((ll)n*n - Cbin(n+k-1,k)); if(v<B)B=v; } return B; }
struct Cell { int a,b; bool open; }; // reduced a/b or interval
static Cell cell_of(ll rho, ll m){
    ll g=std::gcd(rho,m); ll a=rho/g,b=m/g;
    if(b<=Q-1) return {(int)a,(int)b,false};
    // Farey neighbors in F_{Q-1}
    ll lo_a=0,lo_b=1,hi_a=1,hi_b=1;
    for(int den=1;den<=Q-1;den++){
        ll num=(a*den)/b; // floor
        if(num*lo_b > lo_a*den){ lo_a=num; lo_b=den; }
        ll num2=(a*den+b-1)/b; // ceil
        if(num2*hi_b < hi_a*den){ hi_a=num2; hi_b=den; }
    }
    return {(int)lo_a,(int)lo_b,true};
}
struct Key { array<int,16> p; int n; int a,b; bool open; bool operator==(Key const&o) const {
    if(n!=o.n||a!=o.a||b!=o.b||open!=o.open) return false;
    for(int i=1;i<=Q;i++) if(p[i]!=o.p[i]) return false; return true; } };
struct KeyHash { size_t operator()(Key const&k) const { size_t h=1469598103934665603ULL; auto mix=[&](ll x){ h^=(size_t)x; h*=1099511628211ULL; };
    mix(k.n); mix(k.a); mix(k.b); mix(k.open); for(int i=1;i<=Q;i++) mix(k.p[i]); return h; } };
struct Rec { ll minG=LLONG_MAX, minW0=LLONG_MAX, minW0B=LLONG_MAX; ll cnt=0; int exm=0; ll exrho=0; vector<int> exx; };
static int MAXSUPP=3;
static void leaf_fast(const int *xarr, unordered_map<Key,Rec,KeyHash> &mp){
    int m=M;
    int qmax=0; for(int i=1;i<m;i++) if(xarr[i]>qmax) qmax=xarr[i];
    if(qmax!=Q) return;
    // w
    static thread_local vector<ll> w; w.assign(m,0);
    for(int i=1;i<m;i++) w[i]=(ll)i+(ll)m*xarr[i];
    int imax=0; for(int i=1;i<m;i++) if(w[i]>w[imax]) imax=i;
    ll c=w[imax]-(ll)m+1;
    ll rho=(ll)Q*m-c;
    // decomposable flags
    static thread_local vector<char> dec; dec.assign(m,0);
    // for each pair a<=b compute sum and check in X via w lookup
    // use hash? w residues: s%m
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){
        ll s=w[a]+w[b]; int r=(int)(s%m);
        if(r!=0 && w[r]==s) dec[r]=1;
    }
    int n=1; int p[17]={0};
    for(int i=1;i<m;i++) if(!dec[i]){
        int j=(int)((w[i]+rho)/m);
        if(j>=0 && j<=Q) p[j]++;
        if(w[i]<c) n++;
    }
    p[1]++;
    if(n<3) return;
    int supp=0; for(int j=1;j<Q;j++) if(p[j]>0) supp++;
    if(supp>MAXSUPP) return;
    ll L=(ll)Q; // 0 contributes level 0 weight Q
    for(int i=1;i<m;i++){ int j=(int)((w[i]+rho)/m); if(j>=0&&j<Q) L+=(ll)(Q-j); }
    int pq=p[Q];
    ll dq=(ll)m-pq;
    ll W0=(ll)n*L-(ll)Q*dq+rho;
    ll G=W0-PhiQ(n);
    Key k; k.n=n; for(int i=0;i<16;i++) k.p[i]=0; for(int i=1;i<=Q;i++) k.p[i]=p[i];
    Cell cl=cell_of(rho,m); k.a=cl.a; k.b=cl.b; k.open=cl.open;
    auto &R=mp[k]; R.cnt++;
    if(G<R.minG){ R.minG=G; R.minW0=W0; R.minW0B=W0-Bq(n); R.exm=m; R.exrho=rho; R.exx.assign(xarr+1,xarr+m); }
}
static void rec(int i, unordered_map<Key,Rec,KeyHash> &mp, int *xarr){
    if(i==M){ leaf_fast(xarr,mp); return; }
    for(int v=1;v<=Q;v++){
        xarr[i]=v; bool good=true;
        for(int a=1;a<=i/2;a++) if(xarr[a]+xarr[i-a]<v){good=false;break;}
        if(good) for(int a=1;a<=i;a++) if(a+i>=M && xarr[a]+v+1<xarr[a+i-M]){good=false;break;}
        if(good) rec(i+1,mp,xarr);
    }
}
int main(int argc,char**argv){
    int m0=4,m1=11,nthr=4;
    if(argc>=2) Q=atoi(argv[1]);
    if(argc>=3) m0=atoi(argv[2]);
    if(argc>=4) m1=atoi(argv[3]);
    if(argc>=5) nthr=atoi(argv[4]);
    string out = argc>=6? argv[5] : "out.txt";
    if(argc>=7) MAXSUPP=atoi(argv[6]);
    for(M=m0; M<=m1; M++){
        vector<unordered_map<Key,Rec,KeyHash>> maps(nthr);
        vector<thread> ths; auto t0=chrono::steady_clock::now();
        for(int t=0;t<nthr;t++) ths.emplace_back([&,t](){
            // each thread separate map
            int xarr[128]={0};
            for(int v1=1+t; v1<=Q; v1+=nthr){ xarr[1]=v1; rec(2,maps[t],xarr); }
        });
        for(auto &th:ths) th.join();
        unordered_map<Key,Rec,KeyHash> T;
        for(auto &mp:maps) for(auto &kv:mp){
            auto &R=T[kv.first]; R.cnt+=kv.second.cnt;
            if(kv.second.minG<R.minG){ R=kv.second; }
        }
        auto t1=chrono::steady_clock::now();
        double dt=chrono::duration<double>(t1-t0).count();
        cerr<<"m="<<M<<" q="<<Q<<" distinct_keys="<<T.size()<<" time="<<dt<<"\n";
        ofstream fo(out, ios::app);
        for(auto &kv:T){
            Key const&k=kv.first; Rec const&R=kv.second;
            fo<<Q<<","<<M<<","<<k.n<<",";
            for(int j=1;j<Q;j++) fo<<k.p[j]<<":";
            fo<<","<<k.a<<","<<k.b<<","<<(k.open?1:0)<<","<<R.minG<<","<<R.minW0<<","<<R.minW0B<<","<<R.cnt<<","<<R.exrho<<",[";
            for(size_t t=0;t<R.exx.size();t++){ if(t)fo<<","; fo<<R.exx[t]; }
            fo<<"]\n";
        }
    }
    return 0;
}
