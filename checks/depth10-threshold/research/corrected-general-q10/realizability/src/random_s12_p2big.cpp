#include <bits/stdc++.h>
using namespace std; using ll=long long;
int main(int argc,char**argv){
  int trials = argc>1? atoi(argv[1]) : 30000;
  mt19937_64 rng(98765);
  ll minRatioNum=LLONG_MAX; int minq=0,minn=0,minm=0; ll minDiff=LLONG_MAX;
  ll count=0; map<pair<int,int>,ll> minW0; map<pair<int,int>,ll> minNLc; ll negNLc=0;
  for(int t=0;t<trials;t++){
    int m = 8 + (int)(rng()%1500);
    int k = 1 + (int)(rng()%9);
    vector<int> gens; gens.push_back(m);
    for(int i=0;i<k;i++) gens.push_back(m+1 + (int)(rng()%(2*m-1)));
    vector<pair<int,ll>> steps;
    for(int g:gens) if(g%m) steps.push_back({g%m,g});
    sort(steps.begin(),steps.end()); vector<pair<int,ll>> st2;
    for(auto &p:steps) if(st2.empty()||st2.back().first!=p.first) st2.push_back(p);
    vector<ll> dist(m, LLONG_MAX); dist[0]=0;
    priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
    while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
      for(auto &[r,w]:st2){ int v=(u+r)%m; ll nd=d+w; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
    bool ok=true; for(int i=0;i<m;i++) if(dist[i]==LLONG_MAX){ok=false;break;} if(!ok) continue;
    vector<int> x(m,0); int q=0;
    for(int i=1;i<m;i++){ x[i]=(int)((dist[i]-i)/m); if(x[i]<1){ok=false;break;} q=max(q,x[i]); }
    if(!ok||q<4) continue;
    for(int i=1;i<m&&ok;i++) for(int j=1;j<m;j++){ int s=i+j; if(s<m){ if(x[i]+x[j]<x[s]){ok=false;break;} } else { if(x[i]+x[j]+1<x[s-m]){ok=false;break;} } }
    if(!ok) continue;
    ll maxw=*max_element(dist.begin(),dist.end()); ll c=maxw-m+1; ll rho=(ll)q*m-c;
    if(rho<0||rho>=m) continue;
    vector<char> dec(m,0);
    for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=dist[a]+dist[b]; int r=(int)(s%m); if(r!=0&&dist[r]==s) dec[r]=1; }
    int n=1; vector<int> p(q+1,0);
    for(int i=1;i<m;i++) if(!dec[i]){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=q) p[lev]++; if(dist[i]<c) n++; }
    p[1]++;
    bool supp12=true; for(int lev=3;lev<=q-1;lev++) if(p[lev]){supp12=false;break;}
    if(!supp12||n<3||p[2]<1) continue;
    vector<ll> alpha(q+1,0); for(int i=0;i<m;i++){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=q) alpha[lev]++; }
    ll dq=m-p[q]; ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i]; ll W0=(ll)n*L-(ll)q*dq+rho;
    count++;
    auto key=make_pair(q,n);
    if(!minW0.count(key)||W0<minW0[key]) minW0[key]=W0;
    ll diff=(ll)n*L-c;
    if(!minNLc.count(key)||diff<minNLc[key]) minNLc[key]=diff;
    if(diff<0){ negNLc++; if(negNLc<5) cout<<"NEG nL-c: q="<<q<<" n="<<n<<" m="<<m<<" rho="<<rho<<" W0="<<W0<<" diff="<<diff<<"\n"; }
    if(W0<0) cout<<"NEG W0 q="<<q<<" n="<<n<<" m="<<m<<" W0="<<W0<<"\n";
  }
  cout<<"count="<<count<<" neg(nL-c)="<<negNLc<<"\n";
  for(auto &kv:minNLc) if(kv.second<0) cout<<"neg at q="<<kv.first.first<<" n="<<kv.first.second<<" diff="<<kv.second<<"\n";
  // print min diff and min W0 overall
  ll md=LLONG_MAX,mw=LLONG_MAX; pair<int,int> kd,kw;
  for(auto &kv:minNLc) if(kv.second<md){md=kv.second;kd=kv.first;}
  for(auto &kv:minW0) if(kv.second<mw){mw=kv.second;kw=kv.first;}
  cout<<"min(nL-c)="<<md<<" at q,n="<<kd.first<<","<<kd.second<<" minW0="<<mw<<" at q,n="<<kw.first<<","<<kw.second<<"\n";
}
