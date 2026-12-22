#include <bits/stdc++.h>
using namespace std; using ll=long long;
int Q=9;
struct Cell{int a,b;bool open;};
Cell cell_of(ll rho,ll m){ ll g=std::gcd(rho,m); ll a=rho/g,b=m/g; if(b<=Q-1) return {(int)a,(int)b,false};
  ll lo_a=0,lo_b=1,hi_a=1,hi_b=1;
  for(int den=1;den<=Q-1;den++){ ll num=(a*den)/b; if(num*lo_b>lo_a*den){lo_a=num;lo_b=den;} ll num2=(a*den+b-1)/b; if(num2*hi_b<hi_a*den){hi_a=num2;hi_b=den;} }
  return {(int)lo_a,(int)lo_b,true}; }
string ck(Cell c){ return to_string(c.a)+"/"+to_string(c.b)+(c.open?"o":"c"); }
int main(int argc,char**argv){
  int mmax=argc>1?atoi(argv[1]):100;
  set<string> targets={"1/8c","1/8o","1/6c","1/6o","1/4c","1/4o","2/7c","2/7o","1/7c","1/7o","1/5c","1/5o"};
  map<string,string> found;
  for(int m=8;m<=mmax;m++){
    // precompute for each i,j? do loop
    for(int i=1;i<m;i++){
      for(int typ=0;typ<2;typ++) for(int j=1;j<m;j++){
        vector<int> gens={m,m+i,typ==0?2*m+j:m+j};
        if(gens[2]>=3*m) continue;
        vector<ll> dist(m, LLONG_MAX); dist[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        vector<pair<int,ll>> steps={{i%m,m+i},{gens[2]%m,gens[2]}};
        if(steps[0].first==steps[1].first) continue;
        while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
          for(auto &[r,w]:steps){ int v=(u+r)%m; ll nd=d+w; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
        bool ok=true; int qmax=0; ll maxw=0;
        for(int a=0;a<m;a++) if(dist[a]==LLONG_MAX){ok=false;break;} if(!ok) continue;
        for(int a=1;a<m;a++){ if((dist[a]-a)%m){ok=false;break;} int x=(int)((dist[a]-a)/m); if(x<1){ok=false;break;} qmax=max(qmax,x); maxw=max(maxw,dist[a]); }
        if(!ok||qmax!=Q) continue;
        ll c=maxw-m+1; ll rho=(ll)Q*m-c;
        if(rho<0||rho>=m) continue;
        Cell cl=cell_of(rho,m); string cks=ck(cl);
        if(!targets.count(cks)) continue;
        vector<int> x(m,0); for(int a=1;a<m;a++) x[a]=(int)((dist[a]-a)/m);
        for(int a=1;a<m&&ok;a++) for(int b=1;b<m;b++){ int s=a+b; if(s<m){ if(x[a]+x[b]<x[s]){ok=false;break;} } else { if(x[a]+x[b]+1<x[s-m]){ok=false;break;} } }
        if(!ok) continue;
        vector<char> dec(m,0);
        for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=dist[a]+dist[b]; int r=(int)(s%m); if(r!=0&&dist[r]==s) dec[r]=1; }
        int n=1; vector<int> p(Q+1,0);
        for(int a=1;a<m;a++) if(!dec[a]){ int lev=(int)((dist[a]+rho)/m); if(lev>=0&&lev<=Q) p[lev]++; if(dist[a]<c) n++; }
        p[1]++;
        if(p[1]!=2||p[2]!=1) continue;
        bool good=true; for(int lev=3;lev<=Q-1;lev++) if(p[lev]) good=false;
        if(!good) continue;
        if(!found.count(cks)){ found[cks]="m="+to_string(m)+" rho="+to_string(rho)+" i="+to_string(i)+" typ="+to_string(typ)+" j="+to_string(j); cout<<"FOUND p=(2,1) cell="<<cks<<" "<<found[cks]<<"\n"; }
      }
    }
  }
  cout<<"found "<<found.size()<<"\n";
}
