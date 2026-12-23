// Exact exhaustive scan of all Kunz vectors of exact depth q and multiplicity m.
// Computes Apéry set, primitive set, profile, |L|, d_q, W0, W from definitions
// and checks W0 >= B_q(n) and W >= 0.  Exact 64-bit/__int128 integers only.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef __int128 i128;
static int M, QQ;
static int kk[20];
static ll total=0, negW0=0, failB=0, negW=0;
static ll minSlack=(ll)4e18, minW0=(ll)4e18, maxW0=-(ll)4e18;
static ll minW=(ll)4e18;
static vector<ll> bynCount, bynMinSlack, bynMinW0;
static vector<string> bestDesc; // not needed
static vector<ll> profCount;

static bool valid_partial(int i){
    for(int a=1;a<=i;a++) for(int b=a;b<=i;b++){
        int s=a+b;
        if(s<=i){ if(kk[a]+kk[b] < kk[s]) return false; }
        else if(s>=M){ int r=s-M; if(r>=1 && r<=i){ if(kk[a]+kk[b]+1 < kk[r]) return false; } }
    }
    return true;
}
static inline i128 binom_small(int n,int k){
    if(k<0||k>n) return 0;
    if(k>n-k) k=n-k;
    i128 r=1;
    for(int i=1;i<=k;i++){ r=r*(n-k+i)/i; }
    return r;
}
static ll Bq(int q,int n){
    i128 best=0; bool first=true;
    for(int kk2=1;kk2<=q;kk2++){
        i128 c=binom_small(n+kk2-1,kk2);
        i128 val=(i128)(q-kk2)*((i128)n*n - c);
        if(first || val<best){ best=val; first=false; }
    }
    return (ll)best;
}
static void process_leaf(){
    // determine depth q and rho
    int maxk=0, istar=0;
    for(int i=1;i<M;i++){ if(kk[i]>maxk){ maxk=kk[i]; istar=i; } else if(kk[i]==maxk && i>istar) istar=i; }
    if(maxk!=QQ) return;
    total++;
    int q=QQ;
    int rho=M-1-istar;
    ll w[20]; w[0]=0;
    for(int i=1;i<M;i++) w[i]=(ll)kk[i]*M + i;
    ll maxw=0; for(int i=1;i<M;i++) maxw=max(maxw,w[i]);
    ll F=maxw-M, c=F+1;
    // check conductor-depth consistency
    if((c+M-1)/M != q) return;
    // primitive set: candidate m and each Apéry w_i not sum of two positive S elements
    ll mu[20]; mu[0]=M; for(int i=1;i<M;i++) mu[i]=w[i];
    ll L=c; for(int i=1;i<M;i++) L -= kk[i]; // |L|=c-genus
    int n=0, pq=0;
    vector<int> prof(q-1,0);
    int alpha[64]; memset(alpha,0,sizeof(alpha)); alpha[0]=1;
    // m primitive level 1 (must lie in I1)
    int lv_m=(int)(((ll)M+rho)/M); if(lv_m<1||lv_m>q-1) return;
    n++; prof[lv_m-1]++;
    for(int i=1;i<M;i++){
        ll x=w[i];
        int lv=(int)((x+rho)/M);
        if(lv<1||lv>q) return;
        bool dec=false;
        for(int j=0;j<M;j++){
            int k2=i-j; if(k2<0) k2+=M;
            if(mu[j]+mu[k2] <= x){ dec=true; break; }
        }
        if(x<c){
            alpha[lv]++;
            if(!dec){ n++; prof[lv-1]++; }
        } else if(x<c+M){
            if(lv!=q) return;
            if(dec) alpha[q]++;
            else pq++;
        } else return;
    }
    int dq=M-pq;
    // verify sum alpha = dq and L identity
    int sa=0; for(int l=0;l<=q;l++) sa+=alpha[l];
    if(sa!=dq){ cerr<<"dq identity fail m="<<M<<" q="<<q<<"\n"; exit(2); }
    ll L2=0; for(int l=0;l<=q-1;l++) L2+=(ll)(q-l)*alpha[l];
    if(L2!=L){ cerr<<"L identity fail\n"; exit(2); }
    ll W0=(ll)n*L-(ll)q*dq+rho;
    ll B=Bq(q,n);
    ll slack=W0-B;
    if(slack<0){ failB++; if(failB<=20) cerr<<"FAIL B m="<<M<<" q="<<q<<" W0="<<W0<<" B="<<B<<" n="<<n<<"\n"; }
    if(W0<0) negW0++;
    // embedding dim e = n + pq (no primitives beyond c+m)
    int e=n+pq;
    ll W=(ll)e*L-c;
    if(W<0) negW++;
    if(slack<minSlack) minSlack=slack;
    if(W0<minW0) minW0=W0;
    if(W0>maxW0) maxW0=W0;
    if(W<minW) minW=W;
    if((int)bynCount.size()<=n){ bynCount.resize(n+1,0); bynMinSlack.resize(n+1,(ll)4e18); bynMinW0.resize(n+1,(ll)4e18);}
    bynCount[n]++;
    if(slack<bynMinSlack[n]) bynMinSlack[n]=slack;
    if(W0<bynMinW0[n]) bynMinW0[n]=W0;
}
static void rec(int i){
    if(i==M){ process_leaf(); return; }
    for(int v=1;v<=QQ;v++){
        kk[i]=v;
        if(valid_partial(i)) rec(i+1);
    }
    kk[i]=0;
}
int main(int argc,char**argv){
    if(argc<3){ cerr<<"usage: kunz_scan q mmax [mmin]\n"; return 1; }
    QQ=atoi(argv[1]); int mmax=atoi(argv[2]); int mmin=argc>3?atoi(argv[3]):2;
    cout<<"# kunz_scan exact depth q="<<QQ<<" m="<<mmin<<".."<<mmax<<"\n";
    for(M=mmin; M<=mmax; M++){
        total=negW0=failB=negW=0; minSlack=minW0=maxW0=minW=(M==0?(ll)4e18:(ll)4e18); maxW0=-(ll)4e18;
        bynCount.assign(20,0); bynMinSlack.assign(20,(ll)4e18); bynMinW0.assign(20,(ll)4e18);
        rec(1);
        cout<<"m="<<M<<" q="<<QQ<<" count="<<total<<" minSlack(W0-B)="<<minSlack<<" minW0="<<minW0<<" maxW0="<<maxW0<<" minW="<<minW<<" negW0="<<negW0<<" failB="<<failB<<" negW="<<negW<<"\n";
        for(int n=1;n<20;n++) if(bynCount[n]) cout<<"  n="<<n<<" count="<<bynCount[n]<<" minSlack="<<bynMinSlack[n]<<" minW0="<<bynMinW0[n]<<"\n";
        cout.flush();
    }
    return 0;
}
