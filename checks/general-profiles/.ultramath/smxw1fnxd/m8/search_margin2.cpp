#include <bits/stdc++.h>
using namespace std; using ll=long long;
#define main conc_main
#include "conc_search_copy.cpp"
#undef main
int main(int argc,char**argv){
    mt19937_64 rng(argc>2?stoull(argv[2]):99);
    int trials=argc>1?atoi(argv[1]):500000;
    map<int, pair<ll,string>> best;
    for(int t=0;t<trials;t++){
        int q=6+(rng()%13);
        int nmax=min(q-1,9);
        int n=2+(rng()%(nmax-1));
        int m=3+(rng()%600);
        int rho=rng()%m;
        int hi=m-rho-1; if(hi<n-1) continue;
        set<int> st; while((int)st.size()<n-1){ int a=1+(rng()%hi); st.insert(a);} 
        vector<int> as(st.begin(),st.end());
        auto res=eval(q,m,rho,as);
        if(!res.valid) continue;
        ll margin = res.W0 + (ll)n*(n-2)*q;
        if(!best.count(n) || margin<best[n].first){
            char buf[1024]; string s;
            s="W0="+to_string(res.W0)+" q="+to_string(q)+" m="+to_string(m)+" rho="+to_string(rho)+" as";
            for(int a:as) s+=" "+to_string(a);
            s+=" alpha"; for(int a:res.alpha) s+=" "+to_string(a);
            best[n]={margin,s};
        }
    }
    for(auto &kv:best){ cout<<"n "<<kv.first<<" margin "<<kv.second.first<<" "<<kv.second.second<<"\n"; }
}
