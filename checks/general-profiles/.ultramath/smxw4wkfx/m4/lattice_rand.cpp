#include <bits/stdc++.h>
using namespace std;
int main(){
  mt19937_64 rng(12345);
  long long worst=LLONG_MIN; string wex;
  for(int iter=0; iter<200000; iter++){
    int M=4+rng()%40;
    int ap=1+rng()%(M-2); int bp=ap+1+rng()%(M-1-ap);
    if(std::gcd(ap,bp)!=1) {iter--; continue;}
    // s in [0, 1-bp/M): choose D and rho
    int D=1+rng()%200;
    int maxrho=(D*(M-bp))/M; if(maxrho<=0) continue;
    int rr=rng()%maxrho;
    int q=8+rng()%8;
    // u=floor((D*(M+ap)*i + D*(M+bp)*k + rr)/(M*D))? s=rr/D, A=1+ap/M
    // u = floor(i + ap*i/M + k + bp*k/M + rr/D)
    long long S=0;
    for(int i=0;i<bp && i<=q;i++) for(int k=0;k<=q;k++){
      if(i+k<2) continue;
      long long num=(long long)(M*D+ (long long)ap*D)*0; // avoid overflow? M,D<=240, q<=15 fine
      // floor(i*(M+ap)/M + k*(M+bp)/M + rr/D)
      // common denom M*D
      long long nume=(long long)(M+ap)*i*D + (long long)(M+bp)*k*D + (long long)M*rr;
      long long den=(long long)M*D;
      long long u=nume/den;
      if(u<=q) S+=3*u-2*q;
    }
    long long rhs=((long long)q*q+13*q-30)/2;
    if(S-rhs>worst){worst=S-rhs; char b[256]; snprintf(b,sizeof b,"M=%d ap=%d bp=%d D=%d rr=%d q=%d S=%lld rhs=%lld",M,ap,bp,D,rr,q,S,rhs); wex=b;}
  }
  cout<<"worst="<<worst<<" ["<<wex<<"]\n";
}
