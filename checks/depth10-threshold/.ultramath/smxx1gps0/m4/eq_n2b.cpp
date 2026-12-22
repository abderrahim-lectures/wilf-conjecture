#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int argc,char**argv){int q=atoi(argv[1]); ll M=atoll(argv[2]); int cnt=0;
 for(ll m=2;m<=M&&cnt<60;++m) for(ll rho=0;rho<=m-2;++rho){ ll c=q*m-rho;
  for(ll b=m+1;b<c&&cnt<60;++b){ if(b%m==0) continue;
   bool c1=false; for(ll k=0;k*b<=c-1;++k) if((c-1-k*b)%m==0){c1=true;break;} if(c1) continue;
   ll u=(b+rho)/m; if(u<1||u>q-1) continue;
   ll g=std::gcd(m,b), mp=m/g; ll K0=min(mp-1,(c-1)/b);
   ll N=0; for(ll r=0;r<=K0;++r){ ll rem=c-1-r*b; if(rem>=0) N+=rem/m+1; }
   ll sl=2*N-q*(K0+1)-2-(u==1?2:0);
   if(sl==0 && K0>=2){ cout<<"q="<<q<<" m="<<m<<" rho="<<rho<<" b="<<b<<" d="<<(b-m)<<" u="<<u<<" K0="<<K0<<" N="<<N<<"\n"; ++cnt; }
  }}
 return 0;}
