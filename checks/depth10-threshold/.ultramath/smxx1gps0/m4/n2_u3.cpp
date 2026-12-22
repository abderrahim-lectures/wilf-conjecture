#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(){
 const ll M=200;
 for(int q=5;q<=18;q++){
  vector<ll> best(q+1,(ll)4e18); vector<int> bm(q+1),br(q+1),bb(q+1);
  for(ll m=2;m<=M;m++) for(ll rho=0;rho<=m-2;rho++){ ll c=1LL*q*m-rho;
   for(ll b=m+1;b<c;b++){ if(b%m==0) continue;
    bool c1=false; for(ll k=0;k*b<=c-1;k++) if((c-1-k*b)%m==0){c1=true;break;} if(c1) continue;
    ll u=(b+rho)/m; if(u<1||u>q-1) continue;
    ll g=std::gcd(m,b), mp=m/g; ll K=min(mp-1,(c+m-1)/b); if(K<1) continue;
    ll val=2LL*(q-u); for(ll r=2;r<=K;r++) val+=q-2*((r*b+rho)/m);
    if(val<best[u]){best[u]=val;bm[u]=m;br[u]=rho;bb[u]=b;}
   }}
  cout<<"q="<<q;
  for(int u=1;u<=min(q-1,7);u++) if(best[u]<(ll)4e18) cout<<" u"<<u<<":"<<best[u]<<"("<<bm[u]<<","<<br[u]<<","<<bb[u]<<")";
  cout<<"\n";
 }
 return 0;}
