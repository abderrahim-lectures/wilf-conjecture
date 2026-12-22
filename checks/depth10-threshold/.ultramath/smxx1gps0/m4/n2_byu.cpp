#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int argc,char**argv){
 int Q=atoi(argv[1]); ll M=atoll(argv[2]);
 vector<ll> best(Q+1, (ll)4e18), bm(Q+1),br(Q+1),bb(Q+1);
 for(ll m=2;m<=M;++m) for(ll rho=0;rho<=m-2;++rho){ ll c=Q*m-rho;
  for(ll b=m+1;b<c;++b){ if(b%m==0) continue;
   bool c1=false; for(ll k=0;k*b<=c-1;++k) if((c-1-k*b)%m==0){c1=true;break;} if(c1) continue;
   ll u=(b+rho)/m; if(u<1||u>Q-1) continue;
   ll g=std::gcd(m,b), mp=m/g; ll K=min(mp-1,(c+m-1)/b); if(K<1) continue;
   ll val=2*(Q-u); for(ll r=2;r<=K;++r) val+= Q-2*((r*b+rho)/m);
   if(val<best[u]){best[u]=val;bm[u]=m;br[u]=rho;bb[u]=b;}
  }}
 cout<<"q="<<Q<<" M="<<M<<"\n";
 for(int u=1;u<=Q-1;++u) if(best[u]<(ll)4e18)
   cout<<" u="<<u<<" min="<<best[u]<<" at m="<<bm[u]<<" rho="<<br[u]<<" b="<<bb[u]<<"\n";
 return 0;}
