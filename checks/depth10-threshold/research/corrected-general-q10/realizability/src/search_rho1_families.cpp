#include <bits/stdc++.h>
using namespace std; using ll=long long;
int main(){
  for(int q=9;q<=14;q++){
    for(int k=1;k<=6;k++){
      bool found=false;
      for(int m=q+1;m<=200 && !found;m++){
        // rho=1 => c=q*m-1 => conductor c; compute Apéry with gens and check
        for(int j=1;j<m && !found;j++){
          vector<int> gens; gens.push_back(m); for(int u=1;u<=k;u++) gens.push_back(m+u); gens.push_back(2*m+j);
          vector<ll> dist(m, LLONG_MAX); dist[0]=0;
          priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
          vector<pair<int,ll>> steps; for(int g:gens) if(g%m) steps.push_back({g%m,g});
          sort(steps.begin(),steps.end()); vector<pair<int,ll>> st2;
          for(auto &pp:steps) if(st2.empty()||st2.back().first!=pp.first) st2.push_back(pp);
          while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
            for(auto &[r,w]:st2){ int v=(u+r)%m; ll nd=d+w; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
          bool ok=true; ll maxw=0; int qmax=0;
          for(int i=0;i<m;i++) if(dist[i]==LLONG_MAX){ok=false;break;}
          if(!ok) continue;
          for(int i=1;i<m;i++){ if((dist[i]-i)%m){ok=false;break;} int x=(int)((dist[i]-i)/m); if(x<1){ok=false;break;} qmax=max(qmax,x); maxw=max(maxw,dist[i]); }
          if(!ok||qmax!=q) continue;
          ll c=maxw-m+1; ll rho=(ll)q*m-c; if(rho!=1) continue;
          // Need profile support12 with p=(k+1,1): check primitives
          vector<char> dec(m,0);
          for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=dist[a]+dist[b]; int r=(int)(s%m); if(r!=0&&dist[r]==s) dec[r]=1; }
          int n=1; vector<int> p(q+1,0);
          for(int i=1;i<m;i++) if(!dec[i]){ int lev=(int)((dist[i]+1)/m); if(lev>=0&&lev<=q) p[lev]++; if(dist[i]<c) n++; }
          p[1]++;
          if(p[1]==k+1 && p[2]==1){ bool good=true; for(int lev=3;lev<=q-1;lev++) if(p[lev]) good=false; if(good){ found=true; cout<<"q="<<q<<" k="<<k<<" m="<<m<<" j="<<j<<" mformula="<<(m-(q*k))<<" p=("<<p[1]<<","<<p[2]<<") n="<<n<<"\n"; } }
        }
      }
    }
  }
}
