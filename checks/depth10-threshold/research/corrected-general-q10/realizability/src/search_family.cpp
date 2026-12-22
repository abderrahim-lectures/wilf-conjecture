#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
  int qtarget=9;
  for(int k=1;k<=5;k++){
    bool found=false;
    for(int m=10;m<=70 && !found;m++){
      for(int j1=1;j1<m && !found;j1++) for(int j2=j1+1;j2<m && !found;j2++){
        // Dijkstra on residues with generators m+1..m+k, 2m+j1, 2m+j2
        vector<ll> dist(m, LLONG_MAX); dist[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        vector<int> gs; for(int u=1;u<=k;u++) gs.push_back((m+u)%m);
        gs.push_back((2*m+j1)%m); gs.push_back((2*m+j2)%m);
        vector<ll> gw; for(int u=1;u<=k;u++) gw.push_back(m+u); gw.push_back(2*m+j1); gw.push_back(2*m+j2);
        while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
          for(size_t t=0;t<gs.size();t++){ int v=(u+gs[t])%m; ll nd=d+gw[t]; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
        // x
        vector<int> x(m,0); bool ok=true; int qmax=0;
        for(int i=1;i<m;i++){ if(dist[i]==LLONG_MAX || (dist[i]-i)%m){ok=false;break;} x[i]=(int)((dist[i]-i)/m); if(x[i]<1){ok=false;break;} qmax=max(qmax,x[i]); }
        if(!ok||qmax!=qtarget) continue;
        // Kunz check
        for(int i=1;i<m&&ok;i++) for(int j=1;j<m;j++){ int s=i+j; if(s<m){ if(x[i]+x[j]<x[s]){ok=false;break;} } else { if(x[i]+x[j]+1<x[s-m]){ok=false;break;} } }
        if(!ok) continue;
        ll maxw=0; for(int i=0;i<m;i++) maxw=max(maxw,dist[i]);
        ll c=maxw-m+1; ll rho=(ll)qtarget*m-c;
        if(!(rho>0 && rho*8<m)) continue;
        // decomposable
        vector<char> dec(m,0); vector<ll> w=dist;
        for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=w[a]+w[b]; int r=(int)(s%m); if(r!=0 && w[r]==s) dec[r]=1; }
        int n=1; vector<int> p(qtarget+1,0);
        for(int i=1;i<m;i++) if(!dec[i]){ int j=(int)((w[i]+rho)/m); if(j>=0&&j<=qtarget) p[j]++; if(w[i]<c) n++; }
        p[1]++;
        if(p[1]==k+1 && p[2]==2){ bool good=true; for(int j=3;j<=qtarget-1;j++) if(p[j]) good=false; if(good){
          cout<<"k="<<k<<" p=("<<k+1<<",2) m="<<m<<" j1="<<j1<<" j2="<<j2<<" rho="<<rho<<" n="<<n<<" x=[";
          for(int i=1;i<m;i++){ if(i>1)cout<<","; cout<<x[i]; } cout<<"]\n"; found=true;
        }}
      }
    }
  }
}
