#include "semigroup2.hpp"
#include <random>
int main(int argc,char**argv){
    int qtar=atoi(argv[1]); int mmax=atoi(argv[2]); int samples=atoi(argv[3]); int seed=argc>4?atoi(argv[4]):1;
    mt19937_64 rng(seed);
    ll best=LLONG_MAX; vector<int> bestgens; int bestrho=0; int bestn=0,bestq=0;
    int found=0;
    for(int it=0; it<samples; it++){
        int m=20 + rng()%max(1,mmax-20);
        int rho;
        int typ=rng()%3;
        if(typ==0) rho=m-1-(rng()%min(m-1, 2*qtar+5));
        else if(typ==1) rho=rng()%m;
        else rho=m-1-(rng()%min(m-1, 200));
        if(rho<0) rho=0;
        int c=qtar*m-rho;
        int delta=rng()%m;
        int a=2*m-rho+delta;
        if(a<=m||a>=c) continue;
        int p=2+rng()%5; // 2..6
        int ka=((p*a)/m);
        // choose k so b in I_2 roughly: b=p*a-k*m in [2m-rho, 3m-rho)
        int kmin=(p*a-(3*m-rho))/m; if(kmin<1) kmin=1;
        int kmax=(p*a-(2*m-rho))/m; if(kmax<kmin) continue;
        int k=kmin + rng()%(kmax-kmin+1);
        int b=p*a-k*m;
        if(b<=m||b>=c||b==a) continue;
        // require b in I_2
        if(!(b+rho>=2*m && b+rho<3*m)) continue;
        vector<int> gens={m,a,b};
        auto S=invariants_fast(gens,c);
        if(S.q!=qtar||S.Lp<1||S.n<2) continue;
        found++;
        if(S.W0r<best){best=S.W0r;bestgens=gens;bestrho=rho;bestn=S.n;bestq=S.q;}
    }
    cout<<"qtar="<<qtar<<" samples="<<samples<<" found="<<found<<" best="<<best<<" n="<<bestn<<" rho="<<bestrho<<" gens=";
    for(int g:bestgens) cout<<g<<","; cout<<"\n";
}
