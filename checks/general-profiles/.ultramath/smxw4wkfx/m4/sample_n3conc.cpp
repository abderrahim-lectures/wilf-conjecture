#include <bits/stdc++.h>
using namespace std;
using i64=long long;
const i64 INF=4e18;
int main(int argc,char**argv){
  int iters = argc>1? atoi(argv[1]):20000;
  int MMAX = argc>2? atoi(argv[2]):500;
  mt19937_64 rng(987654321);
  i64 minOrd=LLONG_MAX, minConc=LLONG_MAX; string exO,exC;
  for(int it=0; it<iters; it++){
    int m=6+rng()%MMAX;
    int rho=1+rng()%(m-2);
    if(m-rho-1<=2) continue;
    int a=1+rng()%(m-rho-2);
    int b=a+1+rng()%(m-rho-1-a);
    // ensure b<m-rho
    int Q=8+rng()%40;
    i64 c0=(i64)Q*m-rho;
    i64 x=m+a, y=m+b;
    if(x>=c0||y>=c0) continue;
    // Dijkstra on residues mod m for <m,x,y>
    vector<i64> dist(m,INF); dist[0]=0;
    priority_queue<pair<i64,int>, vector<pair<i64,int>>, greater<>> pq; pq.push({0,0});
    while(!pq.empty()){
      auto [d,r]=pq.top(); pq.pop(); if(d!=dist[r]) continue;
      for(i64 g:{x,y}){
        int nr=(r+g)%m; i64 nd=d+g;
        if(nd<dist[nr]){ dist[nr]=nd; pq.push({nd,nr}); }
      }
    }
    // Apéry of S=<gens> U [c0,inf)
    vector<i64> w(m); i64 maxX=0;
    for(int r=0;r<m;r++){
      i64 top = c0 + ((r - (int)(c0 % m) + m)%m);
      i64 wr=min(dist[r], top);
      w[r]=wr; maxX=max(maxX,wr);
    }
    i64 c=maxX-m+1;
    int q=(int)((c+m-1)/m);
    int rhoa=(int)((i64)q*m-c);
    // require concentrated n=3: x,y < 2m-rhoa and >m and <c
    if(q<8) continue; if(!(m<x && x<y && y<2LL*m-rhoa && y<c)) continue;
    // |L| from Apéry levels
    i64 L=0;
    for(int r=0;r<m;r++){
      int lev=(int)((w[r]+rhoa)/m);
      if(lev<=q-1) L += q-lev;
    }
    // D exact sums of B={x,y}: map value -> min r
    unordered_map<i64,int> minr;
    minr.reserve(4*q*q+100);
    for(int r=2;r<=q;r++){
      for(int i=0;i<=r;i++){
        i64 val=i*x+(r-i)*y;
        if(val>maxX) continue;
        // check val in X: val %m residue, w[res]==val
        if(w[val % m]!=val) continue;
        auto it=minr.find(val);
        if(it==minr.end()) minr[val]=r;
        else it->second=min(it->second,r);
      }
    }
    i64 D=minr.size();
    i64 W0=3*L-(i64)q*(3+D)+rhoa;
    i64 Phi=9-(i64)q*(q+1)/2;
    i64 G=W0-Phi, Gc=G-rhoa;
    if(G<minOrd){minOrd=G; char buf[256]; snprintf(buf,sizeof buf,"m=%d a=%d b=%d rho=%d q=%d rhoa=%d L=%lld D=%lld W0=%lld Phi=%lld G=%lld Gc=%lld",m,a,b,rho,q,rhoa,L,D,W0,Phi,G,Gc); exO=buf;}
    if(Gc<minConc){minConc=Gc; char buf[256]; snprintf(buf,sizeof buf,"m=%d a=%d b=%d rho=%d q=%d rhoa=%d L=%lld D=%lld W0=%lld Phi=%lld G=%lld Gc=%lld",m,a,b,rho,q,rhoa,L,D,W0,Phi,G,Gc); exC=buf;}
  }
  cout<<"min G="<<minOrd<<" ["<<exO<<"]\n";
  cout<<"min Gc="<<minConc<<" ["<<exC<<"]\n";
}
