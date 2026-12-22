// Exact exhaustive enumeration of numerical semigroups by multiplicity m and
// Kunz coordinates, restricted to depth q=9, profile p_8=0, n=|P cap L| in 3..8.
// All arithmetic is exact integer arithmetic; no floating point.
//
// A numerical semigroup of multiplicity m corresponds bijectively to its Kunz
// vector x_1..x_{m-1} (x_i = (w_i - i)/m, w_i = min(Ap(S,m) cap (i mod m))).
// Conditions: 1 <= x_i <= q; x_i+x_j >= x_{i+j} (i+j<m);
// x_i+x_j+1 >= x_{i+j-m} (i+j>=m).  Depth q = max_i x_i.
#include <bits/stdc++.h>
#include <thread>
using namespace std;
using ll = long long;
static int Q=9, M=0;
static inline ll Cbin(ll N,int K){ if(K<0||K>N) return 0; ll r=1; for(int i=1;i<=K;i++) r=r*(N-i+1)/i; return r; }
static inline ll PhiQ(int n){ return (ll)n*n - Cbin(n+Q-2,Q-1); }
static inline ll Bq(int n){ ll B=LLONG_MAX; for(int k=1;k<=Q;k++){ ll v=(ll)(Q-k)*((ll)n*n - Cbin(n+k-1,k)); if(v<B)B=v; } return B; }
static inline ll Cq(int n){ return (ll)n*n - Cbin(n+Q-1,Q-1); }
struct Best { ll minW0=LLONG_MAX,minStrong=LLONG_MAX,minGap=LLONG_MAX,minStGap=LLONG_MAX,minBgap=LLONG_MAX,minCgap=LLONG_MAX; int mW0=0,rW0=0,mS=0,rS=0; vector<int> xS; };
struct Stat {
    ll total=0, kept=0;
    ll cnt[16]={0}, zero[16]={0}, neg[16]={0};
    ll violB[16]={0}, violPhi[16]={0}, violC[16]={0};
    ll minW0[16], minStrong[16], minGap[16], minStGap[16], minBgap[16], minCgap[16]; // gap = W0-Phi etc
    int argW0m[16], argW0r[16], argSm[16], argSr[16];
    vector<int> argSx[16];
    Stat(){ for(int i=0;i<16;i++){minW0[i]=minStrong[i]=minGap[i]=minStGap[i]=minBgap[i]=minCgap[i]=LLONG_MAX;argW0m[i]=argW0r[i]=argSm[i]=argSr[i]=-1;} }
};
static void leaf(Stat &st, const int *xarr){
    st.total++;
    int m=M;
    int qmax=0; for(int i=1;i<m;i++) if(xarr[i]>qmax) qmax=xarr[i];
    if(qmax!=Q) return;
    ll w[128]; w[0]=0;
    for(int i=1;i<m;i++) w[i]=(ll)i+(ll)m*xarr[i];
    int imax=0; for(int i=1;i<m;i++) if(w[i]>w[imax]) imax=i;
    ll c=w[imax]-(ll)m+1;
    ll rho=(ll)Q*m-c;
    // decomposable Apéry elements: w_i is a sum of two positive S elements iff
    // w_i = w_a + w_b for some 1<=a,b<=m-1 (proof: reduce summands mod m).
    bool dec[128]={false};
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){
        ll s=w[a]+w[b]; int r=(int)(s%m);
        if(r!=0 && w[r]==s) dec[r]=true;
    }
    int n=1; // m itself is a primitive in P cap L
    int p[32]={0};
    for(int i=1;i<m;i++) if(!dec[i]){
        int j=(int)((w[i]+rho)/m);
        if(j>=0 && j<32) p[j]++;
        if(w[i]<c) n++;
    }
    p[1]++; // m lies in I_1
    if(n<3 || n>8) return;
    if(p[Q-1]!=0) return; // profile p_{q-1}=0
    // alpha_i = |X cap I_i| for i<=q-1; 0 contributes alpha_0=1
    ll L=(ll)Q; // contribution of 0 (level 0)
    for(int i=1;i<m;i++){ int j=(int)((w[i]+rho)/m); if(j>=0&&j<Q) L+=(ll)(Q-j); }
    int pq=p[Q];
    ll dq=(ll)m - pq;
    ll W0=(ll)n*L-(ll)Q*dq+rho;
    ll strong=W0-rho;
    ll phi=PhiQ(n), b=Bq(n), cc=Cq(n);
    st.kept++; st.cnt[n]++;
    if(W0==0) st.zero[n]++;
    if(W0<0) st.neg[n]++;
    if(W0<b) st.violB[n]++;
    if(W0<phi) st.violPhi[n]++;
    if(W0<cc) st.violC[n]++;
    if(W0<st.minW0[n]){ st.minW0[n]=W0; st.argW0m[n]=m; st.argW0r[n]=(int)rho; }
    if(strong<st.minStrong[n]){ st.minStrong[n]=strong; st.argSm[n]=m; st.argSr[n]=(int)rho; st.argSx[n].assign(xarr+1,xarr+m); }
    if(W0-phi<st.minGap[n]) st.minGap[n]=W0-phi;
    if(strong-phi<st.minStGap[n]) st.minStGap[n]=strong-phi;
    if(W0-b<st.minBgap[n]) st.minBgap[n]=W0-b;
    if(W0-cc<st.minCgap[n]) st.minCgap[n]=W0-cc;
}
static void rec(int i, Stat &st, int *xarr){
    if(i==M){ leaf(st,xarr); return; }
    for(int v=1; v<=Q; v++){
        xarr[i]=v;
        bool good=true;
        for(int a=1;a<=i/2;a++) if(xarr[a]+xarr[i-a]<v){good=false;break;}
        if(good) for(int a=1;a<=i;a++) if(a+i>=M && xarr[a]+v+1<xarr[a+i-M]){good=false;break;}
        if(good) rec(i+1,st,xarr);
    }
}
int main(int argc,char**argv){
    int m0=4,m1=11,nthr=4;
    if(argc>=2) m0=atoi(argv[1]);
    if(argc>=3) m1=atoi(argv[2]);
    if(argc>=4) Q=atoi(argv[3]);
    if(argc>=5) nthr=atoi(argv[4]);
    Stat G;
    for(M=m0; M<=m1; M++){
        vector<Stat> stats(nthr);
        vector<thread> ths;
        auto t0=chrono::steady_clock::now();
        for(int t=0;t<nthr;t++) ths.emplace_back([&,t](){
            int xarr[128]={0};
            for(int v1=1+t; v1<=Q; v1+=nthr){ xarr[1]=v1; rec(2,stats[t],xarr); }
        });
        for(auto &th:ths) th.join();
        auto t1=chrono::steady_clock::now();
        Stat T;
        for(auto &st:stats){
            T.total+=st.total; T.kept+=st.kept;
            for(int n=3;n<=8;n++){
                T.cnt[n]+=st.cnt[n]; T.zero[n]+=st.zero[n]; T.neg[n]+=st.neg[n];
                T.violB[n]+=st.violB[n]; T.violPhi[n]+=st.violPhi[n]; T.violC[n]+=st.violC[n];
                if(st.minW0[n]<T.minW0[n]){T.minW0[n]=st.minW0[n];T.argW0m[n]=st.argW0m[n];T.argW0r[n]=st.argW0r[n];}
                if(st.minStrong[n]<T.minStrong[n]){T.minStrong[n]=st.minStrong[n];T.argSm[n]=st.argSm[n];T.argSr[n]=st.argSr[n];T.argSx[n]=st.argSx[n];}
                T.minGap[n]=min(T.minGap[n],st.minGap[n]);
                T.minStGap[n]=min(T.minStGap[n],st.minStGap[n]);
                T.minBgap[n]=min(T.minBgap[n],st.minBgap[n]);
                T.minCgap[n]=min(T.minCgap[n],st.minCgap[n]);
            }
        }
        double dt=chrono::duration<double>(t1-t0).count();
        cout<<"m="<<M<<" q="<<Q<<" total_Kunz="<<T.total<<" kept="<<T.kept<<" time="<<dt<<"\n";
        for(int n=3;n<=8;n++) if(T.cnt[n]){
            cout<<"  n="<<n<<" count="<<T.cnt[n]<<" minW0="<<T.minW0[n]<<" (m,rho)="<<T.argW0m[n]<<","<<T.argW0r[n]
                <<" minStrong="<<T.minStrong[n]<<" (m,rho)="<<T.argSm[n]<<","<<T.argSr[n]
                <<" Phi9="<<PhiQ(n)<<" B9="<<Bq(n)<<" C9="<<Cq(n)
                <<" minGap="<<T.minGap[n]<<" minStGap="<<T.minStGap[n]
                <<" violB="<<T.violB[n]<<" violPhi="<<T.violPhi[n]<<" violC="<<T.violC[n]
                <<" W0eq0="<<T.zero[n]<<" W0neg="<<T.neg[n]<<"\n";
            if(!T.argSx[n].empty()){
                cout<<"      strongWitness x=[";
                for(size_t k=0;k<T.argSx[n].size();k++){ if(k)cout<<","; cout<<T.argSx[n][k]; }
                cout<<"]\n";
            }
        }
        cout.flush();
    }
    return 0;
}
