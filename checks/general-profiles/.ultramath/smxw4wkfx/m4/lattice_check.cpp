#include <bits/stdc++.h>
using namespace std;
int main(){
  int Qmax=12; long long worst=LLONG_MIN; long long worstTr=LLONG_MIN; string wexTr;; string wex;
  for(int M=3;M<=60;M++){
    for(int ap=1;ap<M;ap++) for(int bp=ap+1;bp<M;bp++){
      if(std::gcd(ap,bp)!=1) continue;
      for(int rho=0;rho<M;rho++){
        if(bp+rho>=M) continue; // b<m-rho -> b'+rho<M (g=1)
        for(int q=8;q<=Qmax;q++){
          // exact: A=1+ap/M, B=1+bp/M, s=rho/M
          // u=floor(( (M+ap)*i + (M+bp)*k + rho)/M)
          long long Sall=0, Str=0; int cntall=0,cnttr=0;
          for(int i=0;i<=q;i++) for(int k=0;k<=q;k++){
            if(i+k<2) continue;
            long long u=((long long)(M+ap)*i+(long long)(M+bp)*k+rho)/M;
            if(u<=q){ Sall+=3*u-2*q; cntall++;
              if(i<bp){ Str+=3*u-2*q; cnttr++; }
            }
          }
          long long rhs=((long long)q*q+13*q-30)/2;
          if(Sall-rhs>worst){ worst=Sall-rhs; char buf[256]; snprintf(buf,sizeof buf,"M=%d ap=%d bp=%d rho=%d q=%d Sall=%lld cnt=%d Str=%lld cnttr=%d rhs=%lld",M,ap,bp,rho,q,Sall,cntall,Str,cnttr,rhs); wex=buf; }
          if(Str-rhs>worstTr){ worstTr=Str-rhs; char buf[256]; snprintf(buf,sizeof buf,"M=%d ap=%d bp=%d rho=%d q=%d Sall=%lld cnt=%d Str=%lld cnttr=%d rhs=%lld",M,ap,bp,rho,q,Sall,cntall,Str,cnttr,rhs); wexTr=buf; }
        }
      }
    }
  }
  cout<<"worst Sall-rhs="<<worst<<" ["<<wex<<"]\n"; cout<<"worst Str-rhs="<<worstTr<<" ["<<wexTr<<"]\n";
}
