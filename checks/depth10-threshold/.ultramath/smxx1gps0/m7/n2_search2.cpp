#include <bits/stdc++.h>
using namespace std;
int main(){
  for(int q=10;q<=15;q++){
    long long mnW0=LLONG_MAX,mnSh=LLONG_MAX; int bmW0=0,baW0=0,bdW0=0,buW0=0,bmSh=0,baSh=0,bdSh=0,buSh=0;
    for(int m=2;m<=500;m++){
      for(int a=1;a<=m;a++){
        int rho=m-a, c=q*m-rho;
        for(int delta=0;delta<m;delta++){
          for(int u=2;u<q;u++){
            int L=u-1; int b=L*m+a+delta; int g=std::gcd(m,b);
            long long K=min((long long)(m/g-1),(long long)(c+m-1)/b);
            bool bad=false;
            for(long long r=0;r<=K;r++){ long long x=r*b; if(x>c-1)break; if((x-(c-1))%m==0){bad=true;break;} }
            if(bad)continue;
            long long W=2LL*(q-1)-2LL*L;
            for(long long r=2;r<=K;r++){ long long j=r*L+1+((r*(a+delta)-a)/m); W+=q-2*j; }
            long long W0=W+rho;
            long long Sh=W+2LL*L;
            if(W0<mnW0){mnW0=W0;bmW0=m;baW0=a;bdW0=delta;buW0=u;}
            if(Sh<mnSh){mnSh=Sh;bmSh=m;baSh=a;bdSh=delta;buSh=u;}
          }
        }
      }
    }
    cout<<"q="<<q<<" minW0="<<mnW0<<" (m="<<bmW0<<",a="<<baW0<<",d="<<bdW0<<",u="<<buW0<<")"
        <<" minW0rho+nLp="<<mnSh<<" (m="<<bmSh<<",a="<<baSh<<",d="<<bdSh<<",u="<<buSh<<")"
        <<" Phi="<<(4-q)<<"\n";
  }
}
