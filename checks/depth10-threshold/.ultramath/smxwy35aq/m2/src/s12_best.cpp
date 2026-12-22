#include <bits/stdc++.h>
using namespace std;
using ll = long long;
static int M=10, QMAX=12;
struct Best{ ll W0=LLONG_MAX; int rho=0; vector<int> x; vector<int> p; ll cnt=0; };
static map<pair<int,int>,Best> byQN; // (q,n)
static void leaf(const int *xarr){
    int m=M;
    int q=0; for(int i=1;i<m;i++) q=max(q,xarr[i]);
    if(q<2) return;
    ll w[64]; w[0]=0;
    for(int i=1;i<m;i++) w[i]=(ll)i+(ll)m*xarr[i];
    int imax=0; for(int i=1;i<m;i++) if(w[i]>w[imax]) imax=i;
    ll c=w[imax]-(ll)m+1; if(c<=0) return;
    ll rho=(ll)q*m-c; if(rho<0||rho>=m) return;
    bool dec[64]={false};
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){
        ll s=w[a]+w[b]; int r=(int)(s%m);
        if(r!=0 && w[r]==s) dec[r]=true;
    }
    int p[64]={0}; int n=0;
    for(int i=1;i<m;i++) if(!dec[i]){ int j=(int)((w[i]+rho)/m); p[j]++; if(w[i]<c) n++; }
    p[1]++; n++;
    if(p[2]<1) return;
    for(int j=3;j<=q-1;j++) if(p[j]!=0) return;
    ll alpha[64]={0};
    for(int i=0;i<m;i++) alpha[(w[i]+rho)/m]++;
    int pq=p[q];
    ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll W0=(ll)n*L-(ll)q*((ll)m-pq)+rho;
    auto key=make_pair(q,n);
    auto &B=byQN[key];
    B.cnt++;
    if(W0<B.W0){ B.W0=W0; B.rho=(int)rho; B.x.assign(xarr+1,xarr+m); B.p.assign(p,p+q+1); }
}
static void rec(int i, int *xarr){
    if(i==M){ leaf(xarr); return; }
    for(int v=1; v<=QMAX; v++){
        xarr[i]=v; bool good=true;
        for(int a=1;a<=i/2;a++) if(xarr[a]+xarr[i-a]<v){good=false;break;}
        if(good) for(int a=1;a<=i;a++) if(a+i>=M && xarr[a]+v+1<xarr[a+i-M]){good=false;break;}
        if(good) rec(i+1,xarr);
    }
}
int main(int argc,char**argv){
    int m0=4,m1=9; QMAX=12;
    if(argc>=2) m0=atoi(argv[1]); if(argc>=3) m1=atoi(argv[2]); if(argc>=4) QMAX=atoi(argv[3]);
    for(M=m0;M<=m1;M++){ int xarr[64]={0}; rec(1,xarr); }
    for(auto &kv: byQN){
        auto [q,n]=kv.first; auto &B=kv.second;
        if(n<2) continue;
        cout<<"q="<<q<<" n="<<n<<" minW0="<<B.W0<<" rho="<<B.rho<<" cnt="<<B.cnt<<" x=[";
        for(size_t i=0;i<B.x.size();i++){ if(i)cout<<","; cout<<B.x[i]; }
        cout<<"] p=[";
        for(size_t i=1;i<B.p.size();i++){ if(i>1)cout<<","; cout<<B.p[i]; }
        cout<<"]\n";
    }
}
