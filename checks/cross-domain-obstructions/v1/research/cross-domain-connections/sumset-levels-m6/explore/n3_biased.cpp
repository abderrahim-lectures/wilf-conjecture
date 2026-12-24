#include <bits/stdc++.h>
#include "n3_eval.hpp"
using namespace std;
int main(int argc,char**argv){
    int q=atoi(argv[1]); int M=atoi(argv[2]); long long trials=atoll(argv[3]);
    mt19937_64 rng(999+q);
    ll best=LLONG_MAX; tuple<int,int,int,int> bp; ll valid=0;
    for(ll it=0;it<trials;it++){
        int m=5+rng()%(M-4);
        int rho=rng()%(min(m-1,40)+1);
        if(rho>m-2) rho=m-2;
        int d=1+rng()%6;
        int lo=1, hi=m-rho-d;
        if(hi<=lo) continue;
        int u=lo + rng()%(hi-lo);
        int v=u+d;
        if(u==0||v==0) continue;
        if(u>v) swap(u,v);
        Res R=eval(m,rho,u,v,q,false);
        if(!R.ok) continue;
        valid++;
        if(R.W0<best){best=R.W0;bp={m,rho,u,v};
            cerr<<"best q="<<q<<" W0="<<best<<" m="<<m<<" rho="<<rho<<" u="<<u<<" v="<<v<<" L="<<R.absL<<" d="<<R.dq<<"\n";
        }
    }
    cout<<"q="<<q<<" valid="<<valid<<" best="<<best<<"\n";
}
