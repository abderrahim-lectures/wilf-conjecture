#include <bits/stdc++.h>
using namespace std;
int main(){
  for(int q=10;q<=15;q++){
    long long mn=LLONG_MAX; int bm=0,ba=0,bd=0,bu=0,bK=0;
    for(int m=2;m<=500;m++){
      for(int a=1;a<=m;a++){
        int rho=m-a, c=q*m-rho;
        for(int delta=0;delta<m;delta++){
          for(int u=2;u<q;u++){
            int L=u-1;
            int b=L*m+a+delta;
            int g=std::gcd(m,b);
            long long K=min((long long)(m/g-1),(long long)(c+m-1)/b);
            // conductor check: c-1 in S=<m,b>? exists r<=K with rb<=c-1 and rb≡c-1 mod m
            bool bad=false;
            for(long long r=0;r<=K;r++){
              long long x=r*b;
              if(x>c-1) break;
              if((x-(c-1))%m==0){bad=true;break;}
            }
            if(bad) continue;
            // also require max Apery = c+m-1? likely c-1 gap suffices for <m,b> with fill [c,inf]
            long long W=2LL*(q-1)-2LL*L;
            for(long long r=2;r<=K;r++){
              long long j=r*L+1+((r*(a+delta)-a)/m);
              W += q-2*j;
            }
            if(W<mn){mn=W;bm=m;ba=a;bd=delta;bu=u;bK=(int)K;}
          }
        }
      }
    }
    cout<<"q="<<q<<" min="<<mn<<" m="<<bm<<" a="<<ba<<" delta="<<bd<<" u="<<bu<<" K="<<bK<<"\n";
  }
}
