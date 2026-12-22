#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
 int MMAX=argc>1?atoi(argv[1]):100;
 int QMAX=argc>2?atoi(argv[2]):30;
 vector<tuple<int,int,int,int,ll>> best; // q, m, v1,v2,W0
 map<pair<int,int>, tuple<ll,int,int,int,int>> bestByQN; // (q,n) -> W0,m,rho,v1,v2
 for(int m=4;m<=MMAX;m++){
  for(int rho=0;rho<=m-2;rho++){
   int tau=m-rho;
   vector<int> pool;
   for(int v=-rho;v<=tau-1;v++) if(v!=0) pool.push_back(v);
   int L=pool.size();
   for(int i=0;i<L;i++) for(int j=i+1;j<L;j++){
    int v1=pool[i],v2=pool[j];
    // dijkstra on residues with two generators g=2m+v (residue v mod m)
    int g1=2*m+v1, g2=2*m+v2;
    int r1=((v1%m)+m)%m, r2=((v2%m)+m)%m;
    const ll INF=4e18;
    vector<ll> dist(m,INF); dist[0]=0;
    priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
    while(!pq.empty()){auto [d,u]=pq.top();pq.pop(); if(d!=dist[u])continue;
      int vv=(u+r1)%m; ll nd=d+g1; if(nd<dist[vv]){dist[vv]=nd;pq.push({nd,vv});}
      vv=(u+r2)%m; nd=d+g2; if(nd<dist[vv]){dist[vv]=nd;pq.push({nd,vv});}
    }
    ll mx=*max_element(dist.begin(),dist.end());
    if(mx>=INF/2) continue;
    ll c=mx-m+1; if(c<=0) continue;
    int q=(int)((c+m-1)/m); if(q>QMAX) continue;
    int rho2=q*m-(int)c; // c int
    if(rho2!=rho) continue;
    // conductor check already max dist; build X=dist
    // compute primitive residues by pair sums
    vector<char> dec(m,0);
    for(int a=1;a<m;a++) for(int b=a;b<m;b++){
      ll s=dist[a]+dist[b]; if(s>mx) break; int r=s%m; if(dist[r]==s) dec[r]=1;
    }
    int p[64]={0}; p[1]=1; // m
    int n=1;
    bool ok=true;
    for(int a=1;a<m;a++) if(!dec[a]){
      int lev=(int)((dist[a]+rho)/m);
      if(lev<=q) p[lev]++; else ok=false;
      if(dist[a]<c) n++;
      if(lev>=3 && lev<=q-1) ok=false;
    }
    if(!ok || p[2]!=2) continue; // support {1,2}, b=2 exactly
    // alpha counts X_i for i<=q-1
    ll alpha[64]={0}; alpha[0]=1;
    for(int a=1;a<m;a++){int lev=(int)((dist[a]+rho)/m); if(lev<=q-1) alpha[lev]++;}
    int dq=m-p[q];
    ll Lsz=0; for(int i=0;i<q;i++) Lsz+=(ll)(q-i)*alpha[i];
    ll W0=(ll)n*Lsz-(ll)q*dq+rho;
    auto key=make_pair(q,3);
    if(!bestByQN.count(key) || W0<get<0>(bestByQN[key])) bestByQN[key]={W0,m,rho,v1,v2};
   }
  }
 }
 for(auto &kv:bestByQN){auto [q,n]=kv.first; auto [W0,m,rho,v1,v2]=kv.second; cout<<"q="<<q<<" n="<<n<<" minW0="<<W0<<" m="<<m<<" rho="<<rho<<" v=["<<v1<<","<<v2<<"]\n";}
}
