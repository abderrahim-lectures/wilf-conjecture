#include <bits/stdc++.h>
using namespace std; using ll=long long;
int main(int argc,char**argv){
  int trials = argc>1? atoi(argv[1]) : 200000;
  mt19937_64 rng(12345);
  ll bestW0=LLONG_MAX; int bestm=0,bestq=0,bestn=0; vector<int> bestx;
  ll count=0, neg=0;
  map<int,ll> minW0byq;
  for(int t=0;t<trials;t++){
    int m = 8 + (int)(rng()%250);
    int k = 1 + (int)(rng()%7);
    vector<int> gens;
    gens.push_back(m);
    for(int i=0;i<k;i++){ int g = m+1 + (int)(rng()%(2*m-1)); gens.push_back(g); }
    // Dijkstra
    vector<ll> dist(m, LLONG_MAX); dist[0]=0;
    priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
    vector<pair<int,ll>> steps;
    for(int g:gens) if(g%m) steps.push_back({g%m,g});
    // dedup residues keep min weight
    sort(steps.begin(),steps.end()); vector<pair<int,ll>> st2;
    for(auto &p:steps) if(st2.empty()||st2.back().first!=p.first) st2.push_back(p);
    while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
      for(auto &[r,w]:st2){ int v=(u+r)%m; ll nd=d+w; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
    bool ok=true; for(int i=0;i<m;i++) if(dist[i]==LLONG_MAX){ok=false;break;} if(!ok) continue;
    vector<int> x(m,0); int q=0;
    for(int i=1;i<m;i++){ x[i]=(int)((dist[i]-i)/m); if(x[i]<1){ok=false;break;} q=max(q,x[i]); }
    if(!ok) continue;
    // Kunz check
    for(int i=1;i<m&&ok;i++) for(int j=1;j<m;j++){ int s=i+j; if(s<m){ if(x[i]+x[j]<x[s]){ok=false;break;} } else { if(x[i]+x[j]+1<x[s-m]){ok=false;break;} } }
    if(!ok) continue;
    if(q<4) continue;
    ll maxw=*max_element(dist.begin(),dist.end()); ll c=maxw-m+1; ll rho=(ll)q*m-c;
    if(rho<0||rho>=m) continue;
    // decomposable
    vector<char> dec(m,0);
    for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=dist[a]+dist[b]; int r=(int)(s%m); if(r!=0&&dist[r]==s) dec[r]=1; }
    int n=1; vector<int> p(q+1,0);
    for(int i=1;i<m;i++) if(!dec[i]){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=q) p[lev]++; if(dist[i]<c) n++; }
    p[1]++;
    bool supp12=true; for(int lev=3;lev<=q-1;lev++) if(p[lev]){supp12=false;break;}
    if(!supp12) continue; if(n<3) continue;
    vector<ll> alpha(q+1,0); for(int i=0;i<m;i++){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=q) alpha[lev]++; }
    ll dq=m-p[q]; ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i]; ll W0=(ll)n*L-(ll)q*dq+rho;
    count++;
    if(W0<0){ neg++; cout<<"NEG q="<<q<<" n="<<n<<" m="<<m<<" rho="<<rho<<" p=("<<p[1]<<","<<p[2]<<") W0="<<W0<<"\n"; }
    if(W0<bestW0){ bestW0=W0; bestm=m; bestq=q; bestn=n; bestx=x; 
      if(W0<20) cout<<"low W0="<<W0<<" q="<<q<<" n="<<n<<" m="<<m<<" rho="<<rho<<" p=("<<p[1]<<","<<p[2]<<") W0="<<W0<<"\n"; }
    if(!minW0byq.count(q)||W0<minW0byq[q]) minW0byq[q]=W0;
  }
  cout<<"trials="<<trials<<" supp12_count="<<count<<" neg="<<neg<<" bestW0="<<bestW0<<" q="<<bestq<<" n="<<bestn<<" m="<<bestm<<"\n";
  for(auto &kv:minW0byq) cout<<"q="<<kv.first<<" minW0="<<kv.second<<"\n";
}
