#include "semigroup2.hpp"
#include <random>
int main(int argc,char**argv){
    int qtar=atoi(argv[1]), ntar=atoi(argv[2]), mmax=atoi(argv[3]), samples=atoi(argv[4]);
    int seed=argc>5?atoi(argv[5]):1;
    mt19937_64 rng(seed);
    ll best=LLONG_MAX; vector<int> bestgens; int bestrho=0;
    int found=0;
    for(int it=0; it<samples; it++){
        int m = 2*ntar+2 + rng()%max(1, mmax-2*ntar-2);
        int rho;
        int typ=rng()%4;
        
        (void)typ;
        // simpler
        int tp=rng()%10;
        if(tp<4){ int d=1+rng()%min(m-1, max(1, 2*qtar)); rho=m-d; }
        else if(tp<6){ rho=rng()%m; }
        else if(tp<8){ rho=m-1-(rng()%min(m-1, max(1,qtar*qtar))); }
        else { rho=rng()%min(m, max(1, 10*qtar)); }
        if(rho<0) rho=0;
        int c=qtar*m-rho;
        vector<int> gens; gens.push_back(m);
        int pattern=rng()%5;
        vector<int> deltas;
        if(pattern==0){
            int step=1+rng()%max(1,m/20);
            int off=rng()%max(1,m);
            for(int i=0;i<ntar-1;i++) deltas.push_back((off + i*step)%m);
        } else if(pattern==1){
            for(int i=0;i<ntar-1;i++) deltas.push_back(rng()%min(m, 1+2*qtar));
        } else {
            for(int i=0;i<ntar-1;i++) deltas.push_back(rng()%m);
        }
        // make distinct
        sort(deltas.begin(),deltas.end());
        bool dup=false; for(int i=1;i<(int)deltas.size();i++) if(deltas[i]==deltas[i-1]) dup=true;
        if(dup) continue;
        bool ok=true;
        for(int d: deltas){
            int a=2*m-rho+d;
            if(a<=m||a>=c){ok=false;break;}
            gens.push_back(a);
        }
        if(!ok) continue;
        auto S=invariants_fast(gens,c);
        if(S.q!=qtar||S.n!=ntar||S.Lp<1) continue;
        found++;
        if(S.W0r<best){best=S.W0r;bestgens=gens;bestrho=rho;}
    }
    cout<<"qtar="<<qtar<<" ntar="<<ntar<<" mmax="<<mmax<<" samples="<<samples<<" found="<<found<<" best="<<best<<" rho="<<bestrho<<" gens=";
    for(int g:bestgens) cout<<g<<","; cout<<"\n";
}
