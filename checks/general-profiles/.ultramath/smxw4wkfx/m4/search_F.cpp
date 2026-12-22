#include <bits/stdc++.h>
using namespace std; using i64=long long;
int main(){ mt19937_64 rng(777); i64 worst=LLONG_MAX; string wex;
 for(int it=0;it<3000000;it++){
  int q=8+rng()%60; int m=10+rng()%2000; int rho=rng()%m; if(m-rho<=3) continue;
  int b=2+rng()%(m-rho-2); int a=1+rng()%(b-1); int d=b-a;
  i64 F=6LL*(q-1)+rho;
  for(int r=2;r<=q;r++){
    // sum over i=0..r of weight for j=r+floor((r*b+rho-i*d)/m)<=q
    for(int i=0;i<=r;i++){
      int j=r+(int)(((i64)r*b+rho-(i64)i*d)/m);
      if(j<=q) F+=2LL*q-3LL*j;
    }
  }
  i64 Phi=9-(i64)q*(q+1)/2; i64 G=F-Phi;
  if(G<worst){worst=G;char buf[256];snprintf(buf,sizeof buf,"q=%d m=%d a=%d b=%d rho=%d F=%lld Phi=%lld G=%lld",q,m,a,b,rho,F,Phi,G);wex=buf;}
 }
 cout<<"worst="<<worst<<" ["<<wex<<"]\n";
}
