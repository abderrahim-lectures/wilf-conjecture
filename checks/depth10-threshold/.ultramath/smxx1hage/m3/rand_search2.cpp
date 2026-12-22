#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const ll INF=4e18;
int main(int argc,char**argv){
 int TRIALS=argc>1?atoi(argv[1]):200000;
 int MMAX=argc>2?atoi(argv[2]):100;
 int BMAX=argc>3?atoi(argv[3]):4;
 mt19937_64 rng(98765);
 map<pair<int,int>, tuple<ll,ll,int,int,int,vector<int>,vector<int>>> best; // (q,b)->W0,W0rho,m,rho,a,U2
 for(int it=0;it<TRIALS;it++){
  int m=5+rng()%(MMAX-4);
  int rho=rng()%max(1,m-1);
  int tau=m-rho;
  int b=1+rng()%BMAX;
  int a=rng()%(min(BMAX,4)+1);
  if(a+b>m-1) continue;
  vector<int> res(m-1); iota(res.begin(),res.end(),1);
  shuffle(res.begin(),res.end(),rng);
  // choose b level2 residues, a level1 residues from remaining with r<=tau-1
  vector<int> U1,U2; vector<int> used;
  bool fail=false;
  for(int t=0;t<b;t++){
    // pick random unused
    bool found=false;
    for(int tries=0;tries<m;tries++){
      int r=res[rng()%(m-1)];
      if(find(used.begin(),used.end(),r)!=used.end()) continue;
      used.push_back(r); U2.push_back(r<=tau-1? r : r-m); found=true; break;
    }
    if(!found){fail=true;break;}
  }
  if(fail) continue;
  for(int t=0;t<a;t++){
    bool found=false;
    for(int tries=0;tries<5*m;tries++){
      int r=1+rng()%(tau-1);
      if(find(used.begin(),used.end(),r)!=used.end()) continue;
      used.push_back(r); U1.push_back(r); found=true; break;
    }
    if(!found){fail=true;break;}
  }
  if(fail) continue;
  // Dijkstra
  vector<pair<int,ll>> gs;
  for(int u:U1) gs.push_back({u,(ll)m+u});
  for(int v:U2) gs.push_back({((v%m)+m)%m,(ll)2*m+v});
  vector<ll> dist(m,INF); dist[0]=0;
  priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
  while(!pq.empty()){auto [d,u]=pq.top();pq.pop(); if(d!=dist[u])continue;
    for(auto [r,g]:gs){int vv=(u+r)%m; ll nd=d+g; if(nd<dist[vv]){dist[vv]=nd;pq.push({nd,vv});}}
  }
  int rstar=tau-1;
  for(int q=4;q<=6;q++){
    ll c=(ll)q*m-rho;
    if(dist[rstar]<c+m-1) continue;
    bool ok=true;
    for(int u:U1) if(dist[u]!=m+u) ok=false;
    for(int v:U2){int r=((v%m)+m)%m; if(dist[r]!=2*m+v) ok=false;}
    if(!ok) continue;
    vector<ll> alpha(q+1,0); alpha[0]=1; int pqcount=0; ll mx=c+m-1;
    for(int i=1;i<m;i++){
      ll top=c+(((ll)i-c)%m+m)%m; ll x=min(dist[i],top);
      int lev=(int)((x+rho)/m); if(lev>q){ok=false;break;}
      alpha[lev]++;
      if(dist[i]>mx) pqcount++;
    }
    if(!ok) continue;
    ll dq=m-pqcount; ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll n=1+a+b; ll W0=n*L-(ll)q*dq+rho;
    auto key=make_pair(q,b);
    if(!best.count(key)||W0<get<0>(best[key])) best[key]={W0,W0-rho,m,rho,a,U2,U1};
  }
 }
 for(auto &kv:best){auto [q,b]=kv.first; auto [W0,W0r,m,rho,a,U2,U1]=kv.second; cout<<"q="<<q<<" b="<<b<<" W0="<<W0<<" W0rho="<<W0r<<" m="<<m<<" rho="<<rho<<" a="<<a<<" U1=";for(int x:U1)cout<<x<<",";cout<<" U2=";for(int x:U2)cout<<x<<",";cout<<"\n";}
}
