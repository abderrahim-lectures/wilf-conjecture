#include <bits/stdc++.h>
using namespace std; using ll=long long;
// include eval from conc_search_copy.cpp by macro rename main
#define main conc_main
#include "conc_search_copy.cpp"
#undef main
int main(int argc,char**argv){
    mt19937_64 rng(argc>2?stoull(argv[2]):12345);
    int trials=argc>1?atoi(argv[1]):2000000;
    map<int, pair<ll,array<ll,5>>> best; // n -> (margin, {W0,q,m,rho,n})
    ll globalMin=LLONG_MAX; array<ll,6> gex{};
    for(int t=0;t<trials;t++){
        int q=6+(rng()%11);
        int nmax=min(q-1,9);
        int n=2+(rng()%(nmax-1));
        int m=3+(rng()%500);
        int rho=rng()%m;
        int hi=m-rho-1; if(hi<n-1) continue;
        set<int> st; while((int)st.size()<n-1){ int a=1+(rng()%hi); st.insert(a);} 
        vector<int> as(st.begin(),st.end());
        auto res=eval(q,m,rho,as);
        if(!res.valid) continue;
        ll margin = res.W0 + (ll)n*(n-1)/2 * q;
        if(!best.count(n) || margin<best[n].first) best[n]={margin,{(ll)res.W0,(ll)q,(ll)m,(ll)rho,(ll)n}};
        if(margin<globalMin){globalMin=margin;gex={(ll)res.W0,(ll)q,(ll)m,(ll)rho,(ll)n,0};}
    }
    for(auto &kv:best){auto &a=kv.second.second; cout<<"n "<<kv.first<<" minMargin "<<kv.second.first<<" W0 "<<a[0]<<" q "<<a[1]<<" m "<<a[2]<<" rho "<<a[3]<<"\n";}
    cout<<"GLOBAL "<<globalMin<<" W0 "<<gex[0]<<" q "<<gex[1]<<" m "<<gex[2]<<" rho "<<gex[3]<<" n "<<gex[4]<<"\n";
}
