#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll INF=(ll)4e18; int Q=9;
int main(int argc,char**argv){
  int m=atoi(argv[1]),rho=atoi(argv[2]),u0=atoi(argv[3]),u1=atoi(argv[4]);
  ll b0=(ll)m+u0,b1=2LL*m+u1,c=(ll)Q*m-rho;
  if(b0<=0||b1<=0||b0>=c||b1>=c){cout<<"bad gens\n";return 0;}
  if(u0<0||u0+rho>=m||u1<-rho||u1+rho>=m){cout<<"bad levels\n";return 0;}
  vector<ll> dist(m,INF); dist[0]=0;
  priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
  int a0=b0%m,a1=b1%m;
  while(!pq.empty()){auto [d,r]=pq.top();pq.pop(); if(d!=dist[r])continue;
    int nr=r+a0; if(nr>=m)nr-=m; ll nd=d+b0; if(nd<dist[nr]){dist[nr]=nd;pq.push({nd,nr});}
    nr=r+a1; if(nr>=m)nr-=m; nd=d+b1; if(nd<dist[nr]){dist[nr]=nd;pq.push({nd,nr});}
  }
  cout<<"conductor check dist[c-1]="<<dist[(c-1)%m]<<" c-1="<<c-1<<" valid="<<(dist[(c-1)%m]>c-1)<<"\n";
  vector<ll> minv(m,INF); vector<int> minsz(m,1000),minlev(m,0); minv[0]=0;minsz[0]=0;
  bool p0=true,p1=true;
  for(int r=1;r<=Q;r++)for(int c1=0;c1<=r;c1++){int c0=r-c1;ll val=(ll)c0*b0+(ll)c1*b1;int l=(int)((val+rho)/m);
    if(l<=Q){int res=val%m;if(val<minv[res]||(val==minv[res]&&r<minsz[res])){minv[res]=val;minsz[res]=r;minlev[res]=l;}}
    if(r>=2){if(val==b0)p0=false;if(val==b1)p1=false;}}
  cout<<"prims "<<p0<<" "<<p1<<"\n";
  vector<int> eta(Q+1,0); for(int res=1;res<m;res++) if(minv[res]<INF&&minsz[res]>=2&&minlev[res]>=2&&minlev[res]<=Q) eta[minlev[res]]++;
  ll C=6LL*(Q-1)-3; for(int j=2;j<=Q;j++)C+=(3LL*(Q-j)-Q)*eta[j];
  cout<<"eta"; for(int j=2;j<=Q;j++)cout<<" "<<eta[j]; cout<<"\nC="<<C<<"\n";
}
