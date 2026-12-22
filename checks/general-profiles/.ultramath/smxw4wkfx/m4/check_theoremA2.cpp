#include <bits/stdc++.h>
using namespace std; using i64=long long; const i64 INF=4e18;
int main(){ mt19937_64 rng(555); i64 worst=LLONG_MAX; string ex; long long cnt=0;
 for(int it=0;it<200000;it++){
  int m=6+rng()%400; int rho=rng()%m; if(m-rho<=3) continue;
  int a=1+rng()%(m-rho-2); int b=a+1+rng()%(m-rho-1-a);
  if(b>=m-rho) continue;
  int Q=8+rng()%50; i64 c0=(i64)Q*m-rho; i64 x=m+a,y=m+b; if(x>=c0||y>=c0) continue;
  vector<i64> dist(m,INF); dist[0]=0; priority_queue<pair<i64,int>,vector<pair<i64,int>>,greater<>> pq; pq.push({0,0});
  while(!pq.empty()){auto [d,r]=pq.top();pq.pop();if(d!=dist[r])continue;for(i64 g:{x,y}){int nr=(r+g)%m;i64 nd=d+g;if(nd<dist[nr]){dist[nr]=nd;pq.push({nd,nr});}}}
  vector<i64> w(m); i64 maxX=0; for(int r=0;r<m;r++){i64 top=c0+((r-(int)(c0%m)+m)%m); i64 wr=min(dist[r],top); w[r]=wr;maxX=max(maxX,wr);}
  i64 c=maxX-m+1; int q=(int)((c+m-1)/m); int rhoa=(int)((i64)q*m-c);
  if(q<8) continue; if(!(m<x&&x<y&&y<2LL*m-rhoa&&y<c)) continue; // concentrated
  i64 L=0; for(int r=0;r<m;r++){int lev=(int)((w[r]+rhoa)/m); if(lev<=q-1) L+=q-lev;}
  unordered_map<i64,int> minr; minr.reserve(4*q*q+100);
  for(int r=2;r<=q;r++) for(int i=0;i<=r;i++){i64 val=i*x+(r-i)*y; if(val>maxX) continue; if(w[val%m]!=val) continue; auto it=minr.find(val); if(it==minr.end()) minr[val]=r; else if(r<it->second) it->second=r;}
  i64 D=minr.size(); i64 W0=3*L-(i64)q*(3+D)+rhoa;
  // allsum F
  i64 F=6LL*(q-1)+rhoa; int d=b-a;
  unordered_set<i64> seen;
  for(int r=2;r<=q;r++) for(int i=0;i<=r;i++){ i64 val=i*x+(r-i)*y; if(val>=c+m) continue; int j=(int)((val+rhoa)/m); if(j<=q && seen.insert(val).second) F += 2LL*q-3LL*j; }
  cnt++; if(W0-F<worst){worst=W0-F;char buf[256];snprintf(buf,sizeof buf,"m=%d a=%d b=%d rho=%d q=%d rhoa=%d W0=%lld F=%lld diff=%lld",m,a,b,rho,q,rhoa,W0,F,W0-F);ex=buf;}
 }
 cout<<"cnt="<<cnt<<" worst W0-F="<<worst<<" ["<<ex<<"]\n";
}
