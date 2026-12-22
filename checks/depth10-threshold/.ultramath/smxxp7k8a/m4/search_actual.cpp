#include "semigroup2.hpp"
#include <random>

int main(int argc,char**argv){
    int qtar=atoi(argv[1]), ntar=atoi(argv[2]), mmax=atoi(argv[3]), samples=atoi(argv[4]);
    int seed=argc>5?atoi(argv[5]):1;
    int mode=argc>6?atoi(argv[6]):0; // 0 pstar, 1 generic levels
    int mmin=argc>7?atoi(argv[7]):2*ntar+2;
    mt19937_64 rng(seed);
    ll best=LLONG_MAX; vector<int> bestgens; int bestrho=0;
    int found=0;
    for(int it=0; it<samples; it++){
        int m = mmin + rng()%(max(1,mmax-mmin+1));
        int rho;
        int typ=rng()%10;
        if(typ<5){
            int d=1+rng()%min(m-1, max(1, 3*qtar));
            rho=m-d; // near m
        } else if(typ<7){
            rho=rng()%m;
        } else {
            rho=rng()%min(m, max(1, qtar*3));
        }
        int c=qtar*m-rho;
        vector<int> gens; gens.push_back(m);
        bool ok=true;
        for(int i=0;i<ntar-1;i++){
            int ui;
            if(mode==0) ui=2;
            else {
                // levels distribution
                int r=rng()%10;
                if(r<5) ui=2; else if(r<8) ui=1; else ui=2+rng()%(max(1,qtar-2));
            }
            int lo,hi;
            if(ui==1){ lo=m+1; hi=2*m-rho-1; }
            else { lo=ui*m-rho; hi=(ui+1)*m-rho-1; }
            if(lo>hi){ok=false;break;}
            int a=lo + rng()%(hi-lo+1);
            if(a>=c){ok=false;break;}
            gens.push_back(a);
        }
        if(!ok) continue;
        auto S=invariants_fast(gens,c);
        if(S.q!=qtar||S.n!=ntar||S.Lp<1) continue;
        found++;
        if(S.W0r<best){ best=S.W0r; bestgens=gens; bestrho=rho; }
    }
    cout<<"qtar="<<qtar<<" ntar="<<ntar<<" mode="<<mode<<" samples="<<samples<<" found="<<found<<" best="<<best<<" rho="<<bestrho<<" gens=";
    for(int g:bestgens) cout<<g<<","; cout<<"\n";
    return 0;
}
