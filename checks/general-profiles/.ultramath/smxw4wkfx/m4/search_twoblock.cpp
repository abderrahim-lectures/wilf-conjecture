#include <bits/stdc++.h>
using namespace std; using i64=long long;
int main(){
  long long bestG=LLONG_MAX; string ex; long long cnt=0;
  for(int R1=8; R1<=150; R1++){
    int q=2*R1+2; long long Phi=9-(long long)q*(q+1)/2;
    for(int b=2;b<=30;b++){
      for(int m=(int)((long long)R1*b*0.8); m<=(long long)R1*b*1.3+5; m++){
        if(m<=b+2) continue;
        for(int a=(b+1)/2;a<b;a++){
          long long L=max({(long long)0, (long long)m-2LL*a, 2LL*m-(long long)(R1+1)*a, 3LL*m-(long long)(2*R1+1)*a});
          long long U=min({2LL*m-(long long)R1*b, 3LL*m-(long long)2*R1*b, (long long)m-b})-1;
          if(L>U) continue;
          for(long long rho=L; rho<=min<long long>(U,L+2); rho++){
            long long d0=m-rho-1; bool badCond=false;
            if(d0>=0){
              vector<int> ell(d0+1,1e9); ell[0]=0;
              for(long long x=0;x<=d0;x++) if(ell[x]<1e9){ if(x+a<=d0) ell[x+a]=min(ell[x+a],ell[x]+1); if(x+b<=d0) ell[x+b]=min(ell[x+b],ell[x]+1);}
              if(ell[d0]<=q-1) badCond=true;
            }
            if(badCond) continue;
            cnt++;
            long long W=6LL*(q-1);
            for(int r=2;r<=R1;r++){int j=r+1; W+=(long long)(r+1)*(2LL*q-3LL*j);}
            for(int r=R1+1;r<=2*R1;r++){int j=r+2; W+=(long long)(r+1)*(2LL*q-3LL*j);}
            long long Gc=W-Phi, G=Gc+rho;
            if(G<bestG){bestG=G;char buf[256];snprintf(buf,sizeof buf,"R1=%d q=%d m=%d a=%d b=%d rho=%lld W=%lld Phi=%lld Gc=%lld G=%lld",R1,q,m,a,b,rho,W,Phi,Gc,G);ex=buf;}
          }
        }
      }
    }
  }
  cout<<"cnt="<<cnt<<" bestG="<<bestG<<" ["<<ex<<"]\n";
}
