#include "semigroup2.hpp"
int main(int argc,char**argv){
    int q=atoi(argv[1]); int mmax=atoi(argv[2]); int ntar=argc>3?atoi(argv[3]):3;
    ll best=LLONG_MAX; vector<int> bg; int brho=0; int bprof=0;
    for(int m=3;m<=mmax;m++){
        for(int rho=0;rho<m;rho++){
            int c=q*m-rho;
            if(ntar==3){
                for(int d1=0;d1<m;d1++){
                    int a=2*m-rho+d1; if(a<=m||a>=c) continue;
                    for(int d2=d1+1;d2<m;d2++){
                        int b=2*m-rho+d2; if(b<=m||b>=c) continue;
                        auto S=invariants_fast({m,a,b},c);
                        if(S.q!=q||S.n!=3||S.Lp<1) continue;
                        if(S.W0r<best){best=S.W0r;bg={m,a,b};brho=rho;}
                    }
                }
            }
        }
    }
    cout<<"q="<<q<<" n="<<ntar<<" mmax="<<mmax<<" best="<<best<<" rho="<<brho<<" gens=";
    for(int g:bg) cout<<g<<","; cout<<"\n";
}
