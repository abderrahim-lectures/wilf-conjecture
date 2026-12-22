#include <bits/stdc++.h>
using namespace std;
using ll=long long; const ll INF=4e18;
int main(int argc,char**argv){
 int TRIALS=argc>1?atoi(argv[1]):500000;
 int MMAX=argc>2?atoi(argv[2]):200;
 int QLO=argc>3?atoi(argv[3]):4, QHI=argc>4?atoi(argv[4]):6;
 mt19937_64 rng(424242);
 map<pair<int,int>, tuple<ll,ll,int,int,int,vector<int>,vector<int>>> best;
 for(int it=0;it<TRIALS;it++){
  int m=8+rng()%(MMAX-7);
  int rho;
  if(rng()%2) rho=m-2-(rng()%min(5,m-3)); else rho=rng()%max(1,m-1);
  int tau=m-rho;
  int b=1+rng()%5;
  int a=rng()%3;
  if(a+b>m-1) continue;
  vector<int> U1,U2; set<int> used;
  bool fail=false;
  // sample U2 either near -rho or near tau-1 or uniform offset
  for(int t=0;t<b;t++){
   bool found=false;
   for(int tries=0;tries<100;tries++){
    int v;
    int mode=rng()%4;
    if(mode==0){ v=-rho + (rng()%min(20,max(1,tau+rho))); }
    else if(mode==1){ v=tau-1 - (rng()%min(20,max(1,tau+rho))); }
    else if(mode==2){ v=rand()%2? (rng()%5): -(rng()%5); }
    else v=-rho + rng()%(tau+rho);
    if(v<-rho||v>tau-1||v==0) continue;
    int r=((v%m)+m)%m;
    if(used.count(r)) continue;
    used.insert(r); U2.push_back(v); found=true; break;
   }
   if(!found){fail=true;break;}
  }
  if(fail) continue;
  for(int t=0;t<a;t++){
   bool found=false;
   for(int tries=0;tries<100;tries++){
    int u=1+rng()%(tau-1);
    if(used.count(u)) continue;
    used.insert(u); U1.push_back(u); found=true; break;
   }
   if(!found){fail=true;break;}
  }
  if(fail) continue;
  vector<pair<int,ll>> gs;
  for(int u:U1) gs.push_back({u,(ll)m+u});
  for(int v:U2) gs.push_back({((v%m)+m)%m,(ll)2*m+v});
  vector<ll> dist(m,INF); dist[0]=0;
  priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
  while(!pq.empty()){auto [d,u]=pq.top();pq.pop(); if(d!=dist[u])continue;
   for(auto [r,g]:gs){int vv=(u+r)%m; ll nd=d+g; if(nd<dist[vv]){dist[vv]=nd;pq.push({nd,vv});}}
  }
  int rstar=tau-1;
  for(int q=QLO;q<=QHI;q++){
   ll c=(ll)q*m-rho;
   if(dist[rstar]<c+m-1) continue;
   bool ok=true;
   for(int u:U1) if(dist[u]!=m+u) ok=false;
   for(int v:U2){int r=((v%m)+m)%m; if(dist[r]!=2*m+v) ok=false;}
   if(!ok) continue;
   vector<ll> alpha(q+1,0); alpha[0]=1; int pqc=0; ll mx=c+m-1;
   for(int i=1;i<m;i++){ll top=c+(((ll)i-c)%m+m)%m; ll x=min(dist[i],top); int lev=(int)((x+rho)/m); if(lev>q){ok=false;break;} alpha[lev]++; if(dist[i]>mx)pqc++;}
   if(!ok) continue;
   ll dq=m-pqc,L=0; for(int i=0;i<q;i++)L+=(ll)(q-i)*alpha[i];
   ll n=1+a+b; ll W0=n*L-(ll)q*dq+rho;
   auto key=make_pair(q,b);
   if(!best.count(key)||W0<get<0>(best[key])) best[key]={W0,W0-rho,m,rho,a,U1,U2};
  }
 }
 for(auto &kv:best){auto [q,b]=kv.first;auto [W0,W0r,m,rho,a,U1,U2]=kv.second;cout<<"q="<<q<<" b="<<b<<" W0="<<W0<<" W0rho="<<W0r<<" m="<<m<<" rho="<<rho<<" a="<<a<<" U1=";for(int x:U1)cout<<x<<",";cout<<" U2=";for(int x:U2)cout<<x<<",";cout<<"\n";}
}
