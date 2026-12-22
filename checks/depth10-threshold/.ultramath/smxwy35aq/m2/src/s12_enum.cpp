// Exact enumeration of numerical semigroups with support {1,2}, p_2>=1.
// Kunz coordinates x_1..x_{m-1}, depth q=max x_i. Integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
static int M=10, QMAX=12;
static ll cntAll=0, cntS12=0;
static ll minW0=LLONG_MAX; static int bestM=0,bestQ=0,bestRho=0; static vector<int> bestX; static vector<int> bestP;
static map<tuple<int,int,int>,ll> minByMQQ; // (m,q,n) -> min W0
static map<tuple<int,int,int>,ll> cntByMQQ;
static vector<int> bestXByMQQ;

static void leaf(const int *xarr){
    cntAll++;
    int m=M;
    int qmax=0; for(int i=1;i<m;i++) qmax=max(qmax,xarr[i]);
    int q=qmax;
    if(q<2) return;
    ll w[64]; w[0]=0;
    for(int i=1;i<m;i++) w[i]=(ll)i+(ll)m*xarr[i];
    int imax=0; for(int i=1;i<m;i++) if(w[i]>w[imax]) imax=i;
    ll c=w[imax]-(ll)m+1;
    if(c<=0) return;
    ll rho=(ll)q*m-c;
    if(rho<0||rho>=m) return;
    // decomposable Apéry elements
    bool dec[64]={false};
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){
        ll s=w[a]+w[b]; int r=(int)(s%m);
        if(r!=0 && w[r]==s) dec[r]=true; // r as index? careful: w indexed by residue not sorted by value; w[r] is Apéry of residue r
    }
    // above: w array indexed by residue i, not sorted; w[r]==s means decomposable
    // primitives below c:
    int p[64]={0};
    int n=0;
    for(int i=1;i<m;i++) if(!dec[i]){
        ll wi=w[i];
        int j=(int)((wi+rho)/m);
        if(j>=0&&j<64) p[j]++;
        if(wi<c) n++;
    }
    p[1]++; n++; // m is primitive, m in I_1
    // check support {1,2}: p_j=0 for 3<=j<=q-1, p_2>=1
    if(p[2]<1) return;
    for(int j=3;j<=q-1;j++) if(p[j]!=0) return;
    cntS12++;
    // alpha counts
    ll alpha[64]={0};
    for(int i=0;i<m;i++){ int j=(int)((w[i]+rho)/m); if(j>=0&&j<64) alpha[j]++; }
    int pq=p[q];
    ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll W0=(ll)n*L-(ll)q*((ll)m-pq)+rho;
    // cross-check formula W0=n|L|-c+q*pq
    if(W0 != (ll)n*L - c + (ll)q*pq){ cerr<<"formula mismatch\n"; exit(1); }
    auto key=make_tuple(m,q,n);
    if(!cntByMQQ.count(key) || W0 < minByMQQ[key]){
        minByMQQ[key]=W0; cntByMQQ[key]++;
    } else cntByMQQ[key]++;
    if(W0<minW0){ minW0=W0; bestM=m; bestQ=q; bestRho=(int)rho; bestX.assign(xarr+1,xarr+m); bestP.assign(p,p+q+1); }
}
static void rec(int i, int *xarr){
    if(i==M){ leaf(xarr); return; }
    for(int v=1; v<=QMAX; v++){
        xarr[i]=v;
        bool good=true;
        for(int a=1;a<=i/2;a++) if(xarr[a]+xarr[i-a]<v){good=false;break;}
        if(good) for(int a=1;a<=i;a++) if(a+i>=M && xarr[a]+v+1<xarr[a+i-M]){good=false;break;}
        if(good) rec(i+1,xarr);
    }
}
int main(int argc,char**argv){
    int m0=4,m1=10; QMAX=12;
    if(argc>=2) m0=atoi(argv[1]);
    if(argc>=3) m1=atoi(argv[2]);
    if(argc>=4) QMAX=atoi(argv[3]);
    for(M=m0;M<=m1;M++){
        cntAll=cntS12=0;
        int xarr[64]={0};
        auto t0=chrono::steady_clock::now();
        rec(1,xarr);
        auto t1=chrono::steady_clock::now();
        double dt=chrono::duration<double>(t1-t0).count();
        cerr<<"m="<<M<<" total="<<cntAll<<" s12="<<cntS12<<" time="<<dt<<"\n";
    }
    cout<<"GLOBAL minW0="<<minW0<<" at m="<<bestM<<" q="<<bestQ<<" rho="<<bestRho<<" x=[";
    for(size_t i=0;i<bestX.size();i++){ if(i)cout<<","; cout<<bestX[i]; }
    cout<<"] p=[";
    for(size_t i=0;i<bestP.size();i++){ if(i)cout<<","; cout<<bestP[i]; }
    cout<<"]\n";
    cout<<"By (m,q,n):\n";
    for(auto &kv: minByMQQ){
        auto [m,q,n]=kv.first;
        cout<<"m="<<m<<" q="<<q<<" n="<<n<<" count="<<cntByMQQ[kv.first]<<" minW0="<<kv.second<<"\n";
    }
    return 0;
}
