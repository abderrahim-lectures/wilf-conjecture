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
  int mmax=argc>1?atoi(argv[1]):120;
  set<string> targets={"1/8c","1/8o","1/6c","1/6o","1/4c","1/4o","2/7c","2/7o"};
  map<pair<int,string>,string> found;
  for(int k=1;k<=3;k++){ // p1=k+1, b1=k: use generators m+1..m+k (U={1..k}) plus one v
    int p1=k+1;
    for(int m=10;m<=mmax;m++){
      for(int typ=0;typ<2;typ++){
        for(int j=1;j<m;j++){
          vector<int> gens; gens.push_back(m);
          for(int u=1;u<=k;u++) gens.push_back(m+u);
          gens.push_back(typ==0? 2*m+j : m+j);
          if(gens.back()>=m*(3)) continue;
          vector<ll> dist(m, LLONG_MAX); dist[0]=0;
          priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
          vector<pair<int,ll>> steps; for(int g:gens) if(g%m) steps.push_back({g%m,g});
          sort(steps.begin(),steps.end()); vector<pair<int,ll>> st2;
          for(auto &pp:steps) if(st2.empty()||st2.back().first!=pp.first) st2.push_back(pp);
          while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
            for(auto &[r,w]:st2){ int v=(u+r)%m; ll nd=d+w; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
          bool ok=true; int qmax=0; ll maxw=0;
          for(int i=0;i<m;i++) if(dist[i]==LLONG_MAX){ok=false;break;}
          if(!ok) continue;
          for(int i=1;i<m;i++){ if((dist[i]-i)%m){ok=false;break;} int x=(int)((dist[i]-i)/m); if(x<1){ok=false;break;} qmax=max(qmax,x); maxw=max(maxw,dist[i]); }
          if(!ok||qmax!=Q) continue;
          ll c=maxw-m+1; ll rho=(ll)Q*m-c;
          if(rho<0||rho>=m) continue;
          Cell cl=cell_of(rho,m); string cks=ck(cl);
          if(!targets.count(cks)) continue;
          vector<int> x(m,0); for(int i=1;i<m;i++) x[i]=(int)((dist[i]-i)/m);
          for(int i=1;i<m&&ok;i++) for(int jj=1;jj<m;jj++){ int s=i+jj; if(s<m){ if(x[i]+x[jj]<x[s]){ok=false;break;} } else { if(x[i]+x[jj]+1<x[s-m]){ok=false;break;} } }
          if(!ok) continue;
          vector<char> dec(m,0);
          for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=dist[a]+dist[b]; int r=(int)(s%m); if(r!=0&&dist[r]==s) dec[r]=1; }
          int n=1; vector<int> p(Q+1,0);
          for(int i=1;i<m;i++) if(!dec[i]){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=Q) p[lev]++; if(dist[i]<c) n++; }
          p[1]++;
          if(p[1]!=p1||p[2]!=1) continue;
          bool good=true; for(int lev=3;lev<=Q-1;lev++) if(p[lev]) good=false;
          if(!good) continue;
          pair<int,string> key={p1,cks};
          if(!found.count(key)){ string gs="["+to_string(m); for(int u=1;u<=k;u++) gs+=","+to_string(m+u); gs+=","+(typ==0?to_string(2*m+j):to_string(m+j))+"]";
            found[key]="m="+to_string(m)+" rho="+to_string(rho)+" typ="+to_string(typ)+" j="+to_string(j)+" k="+to_string(k)+" gens="+gs;
            cout<<"FOUND p=("<<p1<<",1) cell="<<cks<<" "<<found[key]<<"\n"; }
        }
      }
    }
  }
  cout<<"found "<<found.size()<<"\n";
}
