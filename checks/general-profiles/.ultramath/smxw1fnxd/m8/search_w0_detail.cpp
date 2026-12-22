#include <bits/stdc++.h>
using namespace std; using ll=long long;
#define main conc_main
#include "conc_search_copy.cpp"
#undef main
int main(int argc,char**argv){
    mt19937_64 rng(argc>2?stoull(argv[2]):777);
    int trials=argc>1?atoi(argv[1]):2000000;
    map<int, pair<ll,string>> best;
    for(int t=0;t<trials;t++){
        int q=6+(rng()%11);
        int nmax=min(q-1,8);
        int n=2+(rng()%(nmax-1));
        int m=3+(rng()%400);
        int rho=rng()%m;
        int hi=m-rho-1; if(hi<n-1) continue;
        set<int> st; while((int)st.size()<n-1){ int a=1+(rng()%hi); st.insert(a);} 
        vector<int> as(st.begin(),st.end());
        auto res=eval(q,m,rho,as);
        if(!res.valid) continue;
        if(!best.count(n) || res.W0<best[n].first){
            string s="W0="+to_string(res.W0)+" q="+to_string(q)+" m="+to_string(m)+" rho="+to_string(rho)+" as";
            for(int a:as) s+=" "+to_string(a);
            s+=" alpha"; for(int a:res.alpha) s+=" "+to_string(a);
            best[n]={res.W0,s};
        }
    }
    for(auto &kv:best){ cout<<"n "<<kv.first<<" minW0 "<<kv.second.first<<" "<<kv.second.second<<"\n"; }
}
