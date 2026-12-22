// Exact enumeration of numerical semigroups by multiplicity m and depth Q via Kunz vectors x_i in [1,Q].
// Outputs records for profiles p with p_{Q-1}=0 and residual n=7..Q.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
static int Q=11, M=0;
static inline ll Cbin(ll N,int K){ if(K<0||K>N) return 0; ll r=1; for(int i=1;i<=K;i++) r=r*(N-i+1)/i; return r; }
static inline ll PhiQ(int n){ return (ll)n*n - Cbin(n+Q-2,Q-1); }
static inline ll Bq(int n){ ll B=LLONG_MAX; for(int k=1;k<=Q;k++){ ll v=(ll)(Q-k)*((ll)n*n - Cbin(n+k-1,k)); if(v<B)B=v; } return B; }
struct Res { ll cnt=0; ll minG=LLONG_MAX,minW0=LLONG_MAX,minW0B=LLONG_MAX; ll exm=0,exrho=0; vector<int> exx; int exn=0; array<int,16> exp{}; };
static Res GR;
static mutex MT;
static inline void handle(const int* x){
    int m=M;
    vector<ll> w(m,0);
    for(int i=1;i<m;i++) w[i]=(ll)i+(ll)m*x[i];
    int imax=0; for(int i=1;i<m;i++) if(w[i]>w[imax]) imax=i;
    ll c=w[imax]-(ll)m+1;
    ll rho=(ll)Q*m-c;
    if(rho<0||rho>=m) return;
    // verify depth exactly Q: max level of Apéry = Q automatically? compute levels
    // check conductor c-1 not in S
    // decomposable Apéry elements: sums of two nonzero Apéry elements equal to w[r]
    vector<char> dec(m,0);
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){
        ll s=w[a]+w[b]; int r=(int)(s%m);
        if(r!=0 && w[r]==s) dec[r]=1;
    }
    // primitives = m plus nonzero Apéry elements not decomposable (as sums of two nonzero Apéry elements? wait primitive iff not sum of two nonzero elements of S, which for w<=max Apéry equivalent not sum of two nonzero Apéry elements? Since any x in S <= maxAp is >= Apéry(residue); if w= y+z with y,z>0 in S, replace y by w_a<=y, then w_r? w-(w_a+w_b) multiple m >=0; if >0 then w-m in S, contradict minimality? For Apéry w_i, w_i-m not in S; so sum must equal w_i. Yes.)
    int p[17]={0};
    p[0]=1; // 0 is not primitive; but count p1 includes m
    for(int i=1;i<m;i++) if(!dec[i]){
        int j=(int)((w[i]+rho)/m);
        if(j>=0&&j<=Q) p[j]++;
    }
    p[1]++; // m at level 1
    int n=0; for(int j=1;j<Q;j++) n+=p[j];
    if(p[Q-1]!=0) return;
    if(n<7 || n>Q) return;
    // compute |L| etc
    ll L=0;
    for(int i=0;i<m;i++){ int j=(int)((w[i]+rho)/m); if(j<Q) L+=(ll)(Q-j); }
    int pq=p[Q];
    ll dq=(ll)m-pq;
    ll W0=(ll)n*L-(ll)Q*dq+rho;
    ll G=W0-PhiQ(n);
    ll W0B=W0-Bq(n);
    ll w0=W0;
    lock_guard<mutex> lk(MT);
    GR.cnt++;
    if(G<GR.minG){ GR.minG=G; GR.minW0=w0; GR.minW0B=W0B; GR.exm=m; GR.exrho=rho; GR.exn=n; GR.exx.assign(x+1,x+m); for(int j=0;j<16;j++) GR.exp[j]=p[j]; }
}
static void rec(int i, int* x){
    if(i==M){ handle(x); return; }
    for(int v=1;v<=Q;v++){
        x[i]=v; bool ok=true;
        for(int a=1;a<=i/2;a++) if(x[a]+x[i-a]<v){ok=false;break;}
        if(ok) for(int a=1;a<=i;a++) if(a+i>=M && x[a]+v+1<x[a+i-M]){ok=false;break;}
        if(ok) rec(i+1,x);
    }
}
int main(int argc,char**argv){
    if(argc>=2) Q=atoi(argv[1]);
    int m0=argc>=3?atoi(argv[2]):4, m1=argc>=4?atoi(argv[3]):4;
    int nthr=argc>=5?atoi(argv[4]):4;
    for(M=m0;M<=m1;M++){
        GR=Res();
        auto t0=chrono::steady_clock::now();
        vector<thread> th;
        for(int t=1;t<=nthr;t++) th.emplace_back([t,nthr](){
            int x[64]={0};
            for(int v1=t; v1<=Q; v1+=nthr){ x[1]=v1; if(M>2) rec(2,x); else handle(x); }
        });
        for(auto &thr:th) thr.join();
        double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        cout<<Q<<","<<M<<","<<GR.cnt<<","<<GR.minG<<","<<GR.minW0B<<","<<GR.exm<<","<<GR.exrho<<","<<GR.exn<<",";
        for(int j=1;j<Q;j++) cout<<GR.exp[j]<<":";
        cout<<",[";
        for(size_t i=0;i<GR.exx.size();i++){ if(i)cout<<","; cout<<GR.exx[i]; }
        cout<<"],time="<<dt<<"\n"<<flush;
    }
}
