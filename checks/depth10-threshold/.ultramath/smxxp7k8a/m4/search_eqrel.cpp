#include "semigroup2.hpp"
int main(int argc,char**argv){
    int q=atoi(argv[1]); int mmax=atoi(argv[2]);
    ll best=LLONG_MAX; vector<int> bg; int brho=0; long long cnt=0;
    for(int m=10;m<=mmax;m++){
        for(int rho=0;rho<m;rho++){
            int c=q*m-rho;
            // 3a=2b -> a=2t,b=3t
            for(int t=1; t<=c/3; t++){
                int a=2*t,b=3*t;
                if(a<=m||b<=m||b>=c) continue;
                // both in I2
                if(a+rho<2*m||a+rho>=3*m) continue;
                if(b+rho<2*m||b+rho>=3*m) continue;
                auto S=invariants_fast({m,a,b},c);
                if(S.q!=q) continue;
                cnt++;
                if(S.n>=2&&S.Lp>=1 && S.W0r<best){best=S.W0r;bg={m,a,b};brho=rho;}
            }
        }
    }
    cout<<"q="<<q<<" mmax="<<mmax<<" cnt="<<cnt<<" best="<<best<<" rho="<<brho<<" gens=";
    for(int g:bg) cout<<g<<","; cout<<"\n";
}
