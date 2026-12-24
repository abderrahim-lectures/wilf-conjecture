#include <bits/stdc++.h>
#include "n3_eval.hpp"
using namespace std;
int main(int argc,char**argv){
    int qmax=argc>1?atoi(argv[1]):20;
    int M=argc>2?atoi(argv[2]):400;
    bool allow_rho=argc>3?atoi(argv[3]):0;
    for(int q=4;q<=qmax;q++){
        long long best=LLONG_MAX; tuple<int,int,int,int,int> bp;
        for(int b=1;b<=q;b++){
            int t=q+1-b;
            for(int m=4;m<=M;m++){
                int rmax=allow_rho?m-2:0;
                for(int rho=0;rho<=rmax;rho++){
                    long long num=1LL*t*m-rho-1;
                    if(num<=0) continue;
                    if(num % b) continue;
                    long long vv=num/b;
                    if(vv<2||vv>=m) continue;
                    int v=(int)vv, u=v-1;
                    // require u,v in [-rho,m-rho)
                    if(u < -rho || v >= m-rho) continue;
                    Res R=eval(m,rho,u,v,q,false);
                    if(!R.ok) continue;
                    if(R.W0<best){best=R.W0;bp={m,rho,u,v,b};}
                }
            }
        }
        if(best<LLONG_MAX){auto[bm,br,bu,bv,bb]=bp; cout<<"q="<<q<<" best="<<best<<" m="<<bm<<" rho="<<br<<" u="<<bu<<" v="<<bv<<" b="<<bb<<"\n";}
        else cout<<"q="<<q<<" none\n";
    }
}
