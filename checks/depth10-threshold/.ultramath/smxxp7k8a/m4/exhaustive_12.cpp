#include "semigroup2.hpp"
int main(int argc,char**argv){
    int q=atoi(argv[1]); int mmax=atoi(argv[2]);
    ll best=LLONG_MAX; vector<int> bg; int brho=0,bn=0,bLp=0; long long cnt=0, prof12=0;
    for(int m=5;m<=mmax;m++){
        for(int d=2;d<=m-1;d++){
            int rho=m-d; int c=q*m-rho;
            for(int k=1;k<d;k++){
                int a=m+k; if(a>=c) continue;
                for(int delta=0;delta<m;delta++){
                    int b=m+d+delta; if(b>=c) continue;
                    auto S=invariants_fast({m,a,b},c);
                    if(S.q!=q) continue;
                    cnt++;
                    if(S.n==3&&S.Lp==1) prof12++;
                    if(S.n>=2&&S.Lp>=1){
                        if(S.W0r<best){best=S.W0r;bg={m,a,b};brho=rho;bn=S.n;bLp=S.Lp;}
                    }
                }
            }
        }
    }
    cout<<"q="<<q<<" mmax="<<mmax<<" cnt="<<cnt<<" prof12="<<prof12<<" best="<<best<<" n="<<bn<<" Lp="<<bLp<<" rho="<<brho<<" gens=";
    for(int g:bg) cout<<g<<","; cout<<"\n";
}
