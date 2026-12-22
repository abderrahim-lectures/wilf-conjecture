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
string cell_key(Cell c){ return to_string(c.a)+"/"+to_string(c.b)+(c.open?"o":"c"); }
int main(int argc,char**argv){
  int mmax = argc>1? atoi(argv[1]):120;
  int p2max= argc>2? atoi(argv[2]):1;
  set<tuple<int,int,string>> found;
  for(int p2=1;p2<=p2max;p2++){
    for(int k=1;k<=6;k++){
      int p1=k+1;
      for(int m=8;m<=mmax;m++){
        for(int j=1;j<m;j++){
          vector<int> j2s = p2==1? vector<int>{0} : vector<int>();
          if(p2==2){ /* handled separately below */ }
          if(p2==1){
            for(int variant=0; variant<2; variant++){ // variant 0: 2m+j, variant 1: m+j? but level2 via V needs j>=R; try generator 2m+j only
              vector<int> gens; gens.push_back(m);
              for(int u=1;u<=k;u++) gens.push_back(m+u);
              gens.push_back(2*m+j);
              // Dijkstra
              vector<ll> dist(m, LLONG_MAX); dist[0]=0;
              priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
              vector<pair<int,ll>> steps; for(int g:gens) if(g%m) steps.push_back({g%m,g});
              sort(steps.begin(),steps.end()); vector<pair<int,ll>> st2;
              for(auto &pp:steps) if(st2.empty()||st2.back().first!=pp.first) st2.push_back(pp);
              while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
                for(auto &[r,w]:st2){ int v=(u+r)%m; ll nd=d+w; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
              bool ok=true; for(int i=0;i<m;i++) if(dist[i]==LLONG_MAX){ok=false;break;} if(!ok) continue;
              vector<int> x(m,0); int qmax=0;
              for(int i=1;i<m;i++){ x[i]=(int)((dist[i]-i)/m); if(x[i]<1){ok=false;break;} qmax=max(qmax,x[i]); }
              if(!ok||qmax!=Q) continue;
              for(int i=1;i<m&&ok;i++) for(int jj=1;jj<m;jj++){ int s=i+jj; if(s<m){ if(x[i]+x[jj]<x[s]){ok=false;break;} } else { if(x[i]+x[jj]+1<x[s-m]){ok=false;break;} } }
              if(!ok) continue;
              ll maxw=*max_element(dist.begin(),dist.end()); ll c=maxw-m+1; ll rho=(ll)Q*m-c;
              if(rho<0||rho>=m) continue;
              vector<char> dec(m,0);
              for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=dist[a]+dist[b]; int r=(int)(s%m); if(r!=0&&dist[r]==s) dec[r]=1; }
              int n=1; vector<int> p(Q+1,0);
              for(int i=1;i<m;i++) if(!dec[i]){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=Q) p[lev]++; if(dist[i]<c) n++; }
              p[1]++;
              if(p[1]!=p1||p[2]!=p2) continue;
              bool good=true; for(int lev=3;lev<=Q-1;lev++) if(p[lev]) good=false;
              if(!good) continue;
              Cell cl=cell_of(rho,m);
              auto key=make_tuple(p1,p2,cell_key(cl));
              if(!found.count(key)){ found.insert(key); cout<<"FOUND p=("<<p1<<","<<p2<<") cell="<<cell_key(cl)<<" m="<<m<<" rho="<<rho<<" j="<<j<<" k="<<k<<" gens=[";
                for(size_t t=0;t<gens.size();t++){ if(t)cout<<","; cout<<gens[t]; } cout<<"]\n"; }
            }
          }
        }
      }
    }
  }
  cout<<"total found keys "<<found.size()<<"\n";
}
