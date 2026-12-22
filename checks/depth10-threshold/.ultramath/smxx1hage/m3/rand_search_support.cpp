#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const ll INF=4e18;
int main(int argc,char**argv){
 int TRIALS=argc>1?atoi(argv[1]):200000;
 int MMAX=argc>2?atoi(argv[2]):120;
 int BMAX=argc>3?atoi(argv[3]):5;
 mt19937_64 rng(12345);
 map<pair<int,int>, tuple<ll,int,int,vector<int>,vector<int>,ll>> best; // (q,b) -> W0...
 for(int it=0;it<TRIALS;it++){
  int m=5+rng()%(MMAX-4);
  int rho=rng()%max(1,m-1);
  int tau=m-rho;
  int b=1+rng()%BMAX;
  int a=rng()%(min(BMAX,6)); // p1-1 level1
  if(a+b+1<2) continue;
  // choose distinct residues/offsets from allowed ranges, biased mix uniform and near -rho / near tau
  vector<int> pool1, pool2;
  for(int u=1;u<=tau-1;u++) pool1.push_back(u);
  for(int v=-rho;v<=tau-1;v++) if(v!=0) pool2.push_back(v);
  if((int)pool1.size()<a || (int)pool2.size()<b) continue;
  vector<int> U1,U2;
  // sample
  for(int t=0;t<a;t++){
    int u=pool1[rng()%pool1.size()];
    if(find(U1.begin(),U1.end(),u)!=U1.end()){t--;continue;}
    U1.push_back(u);
  }
  for(int t=0;t<b;t++){
    int v=pool2[rng()%pool2.size()];
    if(find(U2.begin(),U2.end(),v)!=U2.end() || find(U1.begin(),U1.end(), ((v%m)+m)%m)!=U1.end()){t--;continue;}
    // ensure U1 and U2 residues disjoint
    int rv=((v%m)+m)%m;
    bool clash=false; for(int u:U1) if(u%m==rv) clash=true;
    if(clash){t--;continue;}
    U2.push_back(v);
  }
  // Dijkstra dist
  vector<ll> dist(m,INF); dist[0]=0;
  priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
  vector<pair<int,ll>> gs;
  for(int u:U1) gs.push_back({u%m,(ll)m+u});
  for(int v:U2) gs.push_back({((v%m)+m)%m,(ll)2*m+v});
  while(!pq.empty()){auto [d,u]=pq.top();pq.pop(); if(d!=dist[u])continue;
    for(auto [r,g]:gs){int vv=(u+r)%m; ll nd=d+g; if(nd<dist[vv]){dist[vv]=nd;pq.push({nd,vv});}}
  }
  int rstar=tau-1;
  for(int q=4;q<=5;q++){
    ll c=(ll)q*m-rho;
    if(dist[rstar]<c+m-1) continue;
    // check B minimal: dist[res]==g
    bool ok=true;
    for(int u:U1) if(dist[u]!=m+u) ok=false;
    for(int v:U2){int r=((v%m)+m)%m; if(dist[r]!=2*m+v) ok=false;}
    if(!ok) continue;
    // build X, alpha counts, top primitives
    vector<ll> alpha(q+1,0); alpha[0]=1;
    int pqcount=0; ll mx=c+m-1;
    for(int i=1;i<m;i++){
      ll top=c+(((ll)i-c)%m+m)%m;
      ll x=min(dist[i],top);
      int lev=(int)((x+rho)/m); if(lev>q){ok=false;break;}
      alpha[lev]++;
      // primitive test: top-fill if dist[i]==INF or dist[i]>mx -> top primitive
      if(dist[i]>mx) pqcount++;
    }
    if(!ok) continue;
    // Need p_q actual top primitives = residues with dist>mx; but also if dist>mx and x=top yes.
    // if dist<=mx then X reached by B => decomposable (size>=? could be size1 B below c level1/2; accounted primitives p1,p2)
    int p1=1+a,p2=b;
    if(q==4||q==5){
      int pq=q; // use variable naming conflict
      ll dq=m-pqcount;
      ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
      ll W0=(ll)(p1+p2)*L-(ll)q*dq+rho;
      auto key=make_pair(q,b);
      if(!best.count(key)||W0<get<0>(best[key])) best[key]={W0,m,rho,U1,U2,W0-rho};
    }
  }
 }
 for(auto &kv:best){ auto [q,b]=kv.first; auto [W0,m,rho,U1,U2,W0r]=kv.second; cout<<"q="<<q<<" b="<<b<<" minW0="<<W0<<" W0rho="<<W0r<<" m="<<m<<" rho="<<rho<<" U1="; for(int x:U1)cout<<x<<","; cout<<" U2="; for(int x:U2)cout<<x<<","; cout<<"\n"; }
}
