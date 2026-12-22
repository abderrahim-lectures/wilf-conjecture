#include <bits/stdc++.h>
using namespace std;
int main(){
  int QMAX=22; long long worst=LLONG_MIN; string wex;
  for(int M=3;M<=25;M++) for(int ap=1;ap<M-1;ap++) for(int bp=ap+1;bp<M;bp++){
    if(std::gcd(ap,bp)!=1) continue;
    vector<int> ell(M+1,999); ell[0]=0;
    for(int x=0;x<=M;x++) if(ell[x]<999){ if(x+ap<=M) ell[x+ap]=min(ell[x+ap],ell[x]+1); if(x+bp<=M) ell[x+bp]=min(ell[x+bp],ell[x]+1); }
    for(int g=1;g<=20;g++){
      int rho_max=g*(M-bp);
      // restrict rho: either rho != -1 mod g (auto cond), or d0'=M-(rho+1)/g has ell>=q etc
      for(int rho=0;rho<rho_max;rho++){
        int d0=g*M-rho-1;
        int d=-1; if(d0%g==0) d=d0/g;
        int ell_d = (d>=0&&d<=M)?ell[d]:999;
        for(int q=13;q<=QMAX;q++){
          if(ell_d<=q-1) continue;
          long long S=0;
          int maxi=min(bp-1,q);
          for(int i=0;i<=maxi;i++) for(int k=0;k<=q;k++){
            if(i+k<2) continue;
            long long num=(long long)g*((long long)(M+ap)*i+(long long)(M+bp)*k) + (long long)rho;
            long long den=(long long)M*g;
            long long u=num/den;
            if(u<=q) S+=3*u-2*q;
          }
          long long rhs=((long long)q*q+13*q-30)/2;
          if(S-rhs>worst){worst=S-rhs; char buf[256]; snprintf(buf,sizeof buf,"M=%d ap=%d bp=%d g=%d rho=%d q=%d S=%lld rhs=%lld",M,ap,bp,g,rho,q,S,rhs); wex=buf;}
        }
      }
    }
  }
  cout<<"worst="<<worst<<" ["<<wex<<"]\n";
}
