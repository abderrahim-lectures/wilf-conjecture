#include <bits/stdc++.h>
using namespace std; using ll=long long;
int main(int argc,char**argv){
  int h=5; vector<int> Gamma={16013,16014,16033,16413};
  int m=10008;
  int q0=8, rho0=8006;
  int I2lo=2*m-rho0, I2hi=3*m-rho0;
  int64_t bestW0=LLONG_MAX, bestg=-1; int neg=0, cnt=0; vector<int> bestprof;
  int step = argc>1?atoi(argv[1]):50;
  for(int g=I2lo; g<I2hi; g+=step){
    if(g<=m) continue;
    vector<int> gens=Gamma; gens.push_back(g);
    vector<int> gs; vector<ll> gw;
    for(int z:gens) if(z%m){ gs.push_back(z%m); gw.push_back(z); }
    // dedup by residue min weight
    vector<pair<int,ll>> st; for(size_t t=0;t<gs.size();t++) st.push_back({gs[t],gw[t]});
    sort(st.begin(),st.end());
    vector<pair<int,ll>> st2; for(auto &pp:st) if(st2.empty()||st2.back().first!=pp.first) st2.push_back(pp);
    vector<ll> dist(m, LLONG_MAX); dist[0]=0;
    priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
    while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
      for(auto &[r,w]:st2){ int v=(u+r)%m; ll nd=d+w; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
    bool ok=true; for(int i=0;i<m;i++) if(dist[i]==LLONG_MAX){ok=false;break;} if(!ok) continue;
    ll maxap=*max_element(dist.begin(),dist.end()); ll cc=maxap-m+1; int qq=(int)((cc+m-1)/m); ll rho=(ll)qq*m-cc;
    // decomposable Apéry set
    vector<char> dec(m,0);
    // naive O(m^2) too slow; use sums: for each a,b residues? m=10008 =>100M per g too slow.
    // Instead use representatives wset hash of 64-bit; still m^2. For test only compute if needed?
    // We can identify primitive Apéry elements via: w_i decomposable iff w_i = w_a + w_b for some a,b (residue equality). O(m^2).
    // But for support12 check, perhaps use generators: minimal generators subset of gens (since S'=<m,gens>); plus no top truncation now.
    // Compute P by checking each gen decomposable using dist (isS via dist residue: x in S' iff dist[x%m] <= x).
    auto inS=[&](ll x)->bool{ if(x<0) return false; return dist[x%m] <= x; };
    vector<ll> P;
    for(int z:gens){ bool d=false; for(int z2:gens){ if(z2<z && inS(z-z2)){d=true;break;} } if(!d) P.push_back(z); }
    P.push_back(m);
    sort(P.begin(),P.end()); P.erase(unique(P.begin(),P.end()),P.end());
    int n=0; vector<int> prof(qq+1,0);
    for(ll pp:P) if(pp<cc){ int j=(int)((pp+rho)/m); if(j>=1&&j<=qq) prof[j]++; n++; }
    // alpha from dist
    vector<ll> alpha(qq+1,0);
    for(int r=0;r<m;r++){ int j=(int)((dist[r]+rho)/m); if(j>=0&&j<=qq) alpha[j]++; }
    int pqcnt=0; for(ll pp:P) if(pp>=cc) pqcnt++;
    ll dq=m-pqcnt; ll L=0; for(int i=0;i<qq;i++) L+=(ll)(qq-i)*alpha[i];
    ll W0=(ll)n*L-(ll)qq*dq+rho;
    bool supp12=true; for(int j=3;j<=qq-1;j++) if(prof[j]) supp12=false;
    if(!supp12) continue;
    cnt++;
    if(W0<bestW0){bestW0=W0;bestg=g;bestprof=prof;}
    if(W0<0){ neg++; if(neg<=3) cout<<"NEG g="<<g<<" q="<<qq<<" n="<<n<<" W0="<<W0<<"\n"; }
  }
  cout<<"cnt="<<cnt<<" neg="<<neg<<" bestW0="<<bestW0<<" at g="<<bestg<<" prof:"; for(int x:bestprof) cout<<x<<":"; cout<<"\n";
}
