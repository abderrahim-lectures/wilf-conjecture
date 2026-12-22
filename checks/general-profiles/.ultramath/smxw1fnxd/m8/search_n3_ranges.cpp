#include <bits/stdc++.h>
using namespace std; using ll=long long;
#define main fast_main
#include "fast_n3_copy.cpp"
#undef main
int main(int argc,char**argv){
    mt19937_64 rng(98765);
    int trials=argc>1?atoi(argv[1]):500000;
    vector<int> qs={10,20,40,80,160};
    for(int Q:qs){
        ll best=LLONG_MAX; int bm=0,br=0,ba=0,bd=0; double bestratio=0;
        for(int t=0;t<trials;t++){
            int q=Q+(rng()%5)-2; if(q<6) continue;
            int m=3+(rng()%4000);
            int rho=rng()%m; int hi=m-rho-1; if(hi<2) continue;
            int a=1+(rng()%(hi-1)); int d=1+(rng()%(hi-a));
            auto o=eval3(q,m,rho,a,d);
            if(!o.valid) continue;
            if(o.W0<best){best=o.W0;bm=m;br=rho;ba=a;bd=d;}
        }
        cout<<"Q "<<Q<<" bestW0 "<<best<<" m "<<bm<<" rho "<<br<<" a "<<ba<<" d "<<bd<<" W0/q^2 "<<(double)best/(Q*Q)<<endl;
    }
}
