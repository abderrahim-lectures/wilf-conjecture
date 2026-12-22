#include <bits/stdc++.h>
using namespace std; using ll=long long;
int main(int argc,char**argv){
  int qmin=9,qmax=14,mmax=200;
  if(argc>1) qmin=atoi(argv[1]); if(argc>2) qmax=atoi(argv[2]); if(argc>3) mmax=atoi(argv[3]);
  map<tuple<int,int,int>,ll> found; // (q,p1,p2) -> example m,j
  for(int q=qmin;q<=qmax;q++){
    for(int k=1;k<=8;k++) for(int m=10;m<=mmax;m++) for(int j=1;j<m;j++){
      vector<int> gs; vector<ll> gw;
      for(int u=1;u<=k;u++){ gs.push_back((m+u)%m); gw.push_back(m+u); }
      gs.push_back((2*m+j)%m); gw.push_back(2*m+j);
      vector<ll> dist(m, LLONG_MAX); dist[0]=0;
      priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
      while(!pq.empty()){ auto [d,u]=pq.top(); pq.pop(); if(d!=dist[u]) continue;
        for(size_t t=0;t<gs.size();t++){ int v=(u+gs[t])%m; ll nd=d+gw[t]; if(nd<dist[v]){dist[v]=nd; pq.push({nd,v});} } }
      int qmaxx=0; bool ok=true;
      for(int i=1;i<m;i++){ if(dist[i]==LLONG_MAX||(dist[i]-i)%m){ok=false;break;} int x=(int)((dist[i]-i)/m); if(x<1){ok=false;break;} qmaxx=max(qmaxx,x); }
      if(!ok||qmaxx!=q) continue;
      for(int i=1;i<m&&ok;i++){ int xi=(int)((dist[i]-i)/m); for(int j2=1;j2<m;j2++){ int s=i+j2; int xj=(int)((dist[j2]-j2)/m); if(s<m){ if(xi+xj<(int)((dist[s]-s)/m)){ok=false;break;} } else { if(xi+xj+1<(int)((dist[s-m]-(s-m))/m)){ok=false;break;} } } }
      if(!ok) continue;
      ll maxw=*max_element(dist.begin(),dist.end()); ll c=maxw-m+1; ll rho=(ll)q*m-c;
      if(rho<0||rho>=m) continue;
      vector<char> dec(m,0);
      for(int a=1;a<m;a++) for(int b=1;b<m;b++){ ll s=dist[a]+dist[b]; int r=(int)(s%m); if(r!=0 && dist[r]==s) dec[r]=1; }
      int n=1; vector<int> p(q+1,0);
      for(int i=1;i<m;i++) if(!dec[i]){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=q) p[lev]++; if(dist[i]<c) n++; }
      p[1]++;
      bool supp12=true; for(int lev=3;lev<=q-1;lev++) if(p[lev]) supp12=false;
      if(!supp12) continue;
      auto key=make_tuple(q,p[1],p[2]);
      if(!found.count(key)){ found[key]=1; 
        // compute W0
        vector<ll> alpha(q+1,0); for(int i=0;i<m;i++){ int lev=(int)((dist[i]+rho)/m); if(lev>=0&&lev<=q) alpha[lev]++; }
        ll dq=m-p[q]; ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i]; ll W0=(ll)n*L-(ll)q*dq+rho;
        cout<<"q="<<q<<" p=("<<p[1]<<","<<p[2]<<") n="<<n<<" m="<<m<<" j="<<j<<" k="<<k<<" rho="<<rho<<" W0="<<W0<<"\n"; 
      }
    }
  }
}
