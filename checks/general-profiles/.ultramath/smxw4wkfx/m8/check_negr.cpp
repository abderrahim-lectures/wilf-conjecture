#include <bits/stdc++.h>
using namespace std; using ll=long long;
ll comb(int a,int b){ if(b<0||b>a)return 0; ll r=1; for(int i=1;i<=b;i++) r=r*(a-b+i)/i; return r;}
ll Phi(int q,int n){ ll v=-comb(n,3); for(int r=4;r<=q-1;r++) v-=comb(n+r-2,r); return v;}
ll negRaw(int q,int m,int rho,int u,int v){ ll tot=6LL*(q-1); for(int r=2;r<=q;r++) for(int a=0;a<=r;a++){int b=r-a; ll z=(ll)a*(m+u)+(ll)b*(m+v); if(z+rho>=(ll)(q+1)*m) continue; int j=(int)((z+rho)/m); ll c=2LL*q-3*j; if(c<0) tot+=c;} return tot;}
int main(){ for(int q=8;q<=10;q++){ ll mn=LLONG_MAX; int bm=0,br=0,bu=0,bv=0; for(int m=3;m<=40;m++)for(int rho=0;rho<m;rho++){int hi=m-rho-1; for(int u=1;u<=hi-1;u++)for(int v=u+1;v<=hi;v++){ll r=negRaw(q,m,rho,u,v); if(r<mn){mn=r;bm=m;br=rho;bu=u;bv=v;}}} cout<<"q "<<q<<" minNegRaw "<<mn<<" Phi "<<Phi(q,3)<<" at "<<bm<<","<<br<<","<<bu<<","<<bv<<"\n";} }
