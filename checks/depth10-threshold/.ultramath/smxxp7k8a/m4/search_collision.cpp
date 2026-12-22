#include "semigroup2.hpp"
int main(int argc,char**argv){
    int qtar=atoi(argv[1]); int mmax=atoi(argv[2]);
    ll best=LLONG_MAX; vector<int> bg; int brho=0,bn=0,bLp=0; int found=0;
    for(int m=5;m<=mmax;m++){
        for(int d=2; d<=m-1; d++){ // rho=m-d, I1=[d,m+d)
            int rho=m-d;
            int c=qtar*m-rho;
            for(int k=1;k<d;k++){
                int a=m+k;
                if(a>=c) continue;
                // relation b mod m = t*k mod m for t=2..8
                for(int t=2;t<=8;t++){
                    int res=( (long long)t*k ) % m;
                    // b = m+d+delta, delta = (res - d) mod m
                    int delta=( (res - d)%m + m)%m;
                    int b=m+d+delta;
                    if(b<=m||b>=c||b==a) continue;
                    // require b in level2: b+rho in [2m,3m)
                    if(b+rho<2*m||b+rho>=3*m) continue;
                    auto S=invariants_fast({m,a,b},c);
                    if(S.q!=qtar||S.Lp<1||S.n<2) continue;
                    found++;
                    if(S.W0r<best){best=S.W0r;bg={m,a,b};brho=rho;bn=S.n;bLp=S.Lp;}
                }
                // symmetric: a mod m = t*(d+delta) mod m? iterate delta small maybe skip
            }
        }
    }
    cout<<"qtar="<<qtar<<" mmax="<<mmax<<" found="<<found<<" best="<<best<<" n="<<bn<<" Lp="<<bLp<<" rho="<<brho<<" gens=";
    for(int g:bg) cout<<g<<","; cout<<"\n";
}
