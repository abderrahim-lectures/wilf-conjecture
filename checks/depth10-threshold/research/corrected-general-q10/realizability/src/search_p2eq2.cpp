#include <bits/stdc++.h>
using namespace std; using ll=long long;
int Q=9;
struct Cell{int a,b;bool open;};
Cell cell_of(ll rho,ll m){
  ll g=std::gcd(rho,m); ll a=rho/g,b=m/g;
  if(b<=Q-1) return {(int)a,(int)b,false};
  ll lo_a=0,lo_b=1,hi_a=1,hi_b=1;
  for(int den=1;den<=Q-1;den++){
    ll num=(a*den)/b; if(num*lo_b>lo_a*den){lo_a=num;lo_b=den;}
    ll num2=(a*den+b-1)/b; if(num2*hi_b<hi_a*den){hi_a=num2;hi_b=den;}
  }
  return {(int)lo_a,(int)lo_b,true};
}
string ck(Cell c){ return to_string(c.a)+"/"+to_string(c.b)+(c.open?"o":"c"); }
int main(int argc,char**argv){
  int mmax=argc>1?atoi(argv[1]):80;
  set<tuple<int,int,string>> found;
  for(int k=1;k<=5;k++){
    int p1=k+1;
    for(int m=8;m<=mmax;m++){
      for(int j1=1;j1<m;j1++) for(int j2=j1+1;j2<m;j2++){
        vector<int> gs; vector<ll> gw;
        for(int u=1;u<=k;u++){ gs.push_back((m+u)%m); gw.push_back(m+u); }
        gs.push_back((2*m+j1)%m); gw.push_back(2*m+j1);
        gs.push_back((2*m+j2)%m); gw.push_back(2*m+j2);
        // dedup not needed; Dijkstra
        vector<ll> dist(m, LLONG_MAX); dist[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
          for(size_t t=0;t<gs.size();t++){ int v=(u+gs[t])%m; ll nd=d+gw[t]; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
        ll maxw=0; int qmax=0; bool ok=true;
        for(int i=1;i<m;i++){ if(dist[i]==LLONG_MAX||(dist[i]-i)%m){ok=false;break;} int x=(int)((dist[i]-i)/m); if(x<1){ok=false;break;} qmax=max(qmax,x); if(dist[i]>maxw)maxw=dist[i]; }
        if(!ok||qmax!=Q) continue;
        ll c=maxw-m+1; ll rho=(ll)Q*m-c;
        if(rho<0||rho>=m) continue;
        Cell cl=cell_of(rho,m);
        // quick filter target cells only
        string cks=ck(cl);
        static const set<string> targets={"0/1o","1/8c","1/8o","1/7c","1/7o"};
        if(!targets.count(cks)) continue;
        // Kunz check
        vector<int> x(m,0); for(int i=1;i<m;i++) x[i]=(int)((dist[i]-i)/m);
        for(int i=1;i<m&&ok;i++) for(int jj=1;jj<m;jj++){ int s=i+jj; if(s<m){ if(x[i]+x[jj]<x[s]){ok=false;break;} } else { if(x[i]+x[jj]+1<x[s-m]){ok=false;break;} } }
        if(!ok) continue;
        vector<char> dec(m,0);
        for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=dist[a]+dist[b]; int r=(int)(s%m); if(r!=0&&dist[r]==s) dec[r]=1; }
        int n=1; vector<int> p(Q+1,0);
        for(int i=1;i<m;i++) if(!dec[i]){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=Q) p[lev]++; if(dist[i]<c) n++; }
        p[1]++;
        if(p[1]!=p1||p[2]!=2) continue;
        bool good=true; for(int lev=3;lev<=Q-1;lev++) if(p[lev]) good=false;
        if(!good) continue;
        auto key=make_tuple(p1,2,cks);
        if(!found.count(key)){ found.insert(key); cout<<"FOUND p=("<<p1<<",2) cell="<<cks<<" m="<<m<<" rho="<<rho<<" j1="<<j1<<" j2="<<j2<<" k="<<k<<"\n"; }
      }
    }
  }
  cout<<"total p2=2 found "<<found.size()<<"\n";
}
