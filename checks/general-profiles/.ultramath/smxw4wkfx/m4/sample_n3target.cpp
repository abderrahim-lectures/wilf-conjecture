#include <bits/stdc++.h>
using namespace std; using i64=long long; const i64 INF=4e18;
int main(int argc,char**argv){
  int iters=argc>1?atoi(argv[1]):200000; int MMAX=argc>2?atoi(argv[2]):1000;
  mt19937_64 rng(24680);
  i64 minG=LLONG_MAX,minGc=LLONG_MAX; string exG,exGc;
  for(int it=0;it<iters;it++){
    int m=8+rng()%MMAX;
    int rho=1+rng()%(m-2);
    int bmax=m-rho-1; // b <= m-rho-1
    if(bmax<2) continue;
    int delta=1+rng()%min(5,bmax-1);
    int b=bmax-delta+1; // b close to m-rho-1
    if(b<2) continue;
    int a=1+rng()%(b-1);
    int Q=8+rng()%80;
    i64 c0=(i64)Q*m-rho, x=m+a,y=m+b;
    if(x>=c0||y>=c0) continue;
    vector<i64> dist(m,INF); dist[0]=0;
    priority_queue<pair<i64,int>,vector<pair<i64,int>>,greater<>> pq; pq.push({0,0});
    while(!pq.empty()){auto [d,r]=pq.top();pq.pop();if(d!=dist[r])continue;for(i64 g:{x,y}){int nr=(r+g)%m;i64 nd=d+g;if(nd<dist[nr]){dist[nr]=nd;pq.push({nd,nr});}}}
    vector<i64> w(m); i64 maxX=0;
    for(int r=0;r<m;r++){i64 top=c0+((r-(int)(c0%m)+m)%m); i64 wr=min(dist[r],top); w[r]=wr;maxX=max(maxX,wr);}
    i64 c=maxX-m+1; int q=(int)((c+m-1)/m); int rhoa=(int)((i64)q*m-c);
    if(q<8) continue;
    if(!(m<x && x<y && y<2LL*m-rhoa && y<c)) continue; // concentrated n=3
    i64 L=0; for(int r=0;r<m;r++){int lev=(int)((w[r]+rhoa)/m); if(lev<=q-1) L+=q-lev;}
    unordered_map<i64,int> minr; minr.reserve(4*q*q+100);
    for(int r=2;r<=q;r++) for(int i=0;i<=r;i++){i64 val=i*x+(r-i)*y; if(val>maxX) continue; if(w[val%m]!=val) continue; auto it=minr.find(val); if(it==minr.end()) minr[val]=r; else if(r<it->second) it->second=r;}
    i64 D=minr.size(); i64 W0=3*L-(i64)q*(3+D)+rhoa; i64 Phi=9-(i64)q*(q+1)/2; i64 G=W0-Phi,Gc=G-rhoa;
    if(G<minG){minG=G;char buf[256];snprintf(buf,sizeof buf,"m=%d a=%d b=%d rho=%d q=%d rhoa=%d L=%lld D=%lld W0=%lld Phi=%lld G=%lld Gc=%lld",m,a,b,rho,q,rhoa,L,D,W0,Phi,G,Gc);exG=buf;}
    if(Gc<minGc){minGc=Gc;char buf[256];snprintf(buf,sizeof buf,"m=%d a=%d b=%d rho=%d q=%d rhoa=%d L=%lld D=%lld W0=%lld Phi=%lld G=%lld Gc=%lld",m,a,b,rho,q,rhoa,L,D,W0,Phi,G,Gc);exGc=buf;}
  }
  cout<<"min G="<<minG<<" ["<<exG<<"]\n"; cout<<"min Gc="<<minGc<<" ["<<exGc<<"]\n";
}
