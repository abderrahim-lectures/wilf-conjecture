// Random/exhaustive search over support-{1,2} profiles p=(1,n-1,0,...,0)
// for W0-rho below a_n(q)=Phi_q(n)-n(n-1).
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
    int q=argc>1?atoi(argv[1]):10;
    int n=argc>2?atoi(argv[2]):3;
    int samples=argc>3?atoi(argv[3]):20000;
    int Mmax=argc>4?atoi(argv[4]):300;
    unsigned long long seed=argc>5?stoull(argv[5]):12345;
    mt19937_64 rng(seed);
    auto comb=[&](int a,int b){ if(b<0||b>a)return 0LL; ll r=1; for(int i=0;i<b;i++){r=r*(a-i)/(i+1);} return r; };
    auto phi=[&](int n){ return (ll)n*n - comb(n+q-2,q-1); };
    ll target=phi(n)-(ll)n*(n-1);
    ll best=LLONG_MAX; vector<ll> bestpar;
    const ll INF=4e18;
    for(int it=0; it<samples; ++it){
        int m = 2 + (int)(rng()% (Mmax-1));
        int eps = 1 + (int)(rng()%(m-1));
        vector<int> B(n-1);
        // random distinct offsets in [0,m)
        vector<int> offs;
        while((int)offs.size()<n-1){ int d=rng()%m; if(find(offs.begin(),offs.end(),d)==offs.end()) offs.push_back(d);}
        sort(offs.begin(),offs.end());
        for(int i=0;i<n-1;i++) B[i]=m+eps+offs[i];
        ll c=(ll)(q-1)*m+eps;
        // Dijkstra apery
        vector<ll> w(m,INF); w[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        vector<int> gens; gens.push_back(m); for(int b:B) gens.push_back(b);
        while(!pq.empty()){
            auto [d,r]=pq.top(); pq.pop(); if(d!=w[r]) continue;
            for(int g:gens){ int nr=(r+g)%m; ll nd=d+g; if(nd<w[nr]){w[nr]=nd; pq.push({nd,nr});}}
        }
        for(int r=0;r<m;r++){ ll cand=c+((r-(int)(c%m)+m)%m); if(cand<w[r]) w[r]=cand; }
        ll c2=*max_element(w.begin(),w.end())-m+1;
        if(c2!=c) continue;
        ll rho=(ll)q*m-c;
        // enumerate multisets of B up to q, collect sums in X
        unordered_map<ll,int> minr;
        vector<int> cnt(n-1,0);
        function<void(int,int,ll,int)> rec = [&](int idx,int left,ll s,int r){
            if(left==0){
                if(w[s%m]==s && s<c+m){
                    auto it=minr.find(s); if(it==minr.end()||r<it->second) minr[s]=r;
                }
                return;
            }
            if(idx>=(int)B.size()) return;
            // choose k copies of B[idx]
            for(int k=0;k<=left;k++){
                rec(idx+1,left-k,s+(ll)k*B[idx],r);
            }
        };
        for(int r=2;r<=q;r++) rec(0,r,0,r);
        map<int,ll> bj;
        for(auto &[x,r]:minr){ if(r>=2){ int j=(int)((x+rho)/m); bj[j]++; } }
        // check profile p*: all b_i level2 already; primitives below c are m and B -> n
        ll K=(ll)n*(n-1)*(q-1) - (ll)n*(n-1); // Lp=n-1
        ll val=K;
        for(auto &[j,v]:bj) val += ((ll)n*(q-j)-q)*v;
        if(val<best){ best=val; bestpar.clear(); bestpar.push_back(m); bestpar.push_back(eps); for(int d:offs) bestpar.push_back(d);
            cerr<<"new best val="<<best<<" target="<<target<<" m="<<m<<" eps="<<eps<<" offs"; for(int d:offs)cerr<<" "<<d; cerr<<"\n";
        }
        if(val<target){ cout<<"COUNTEREXAMPLE val="<<val<<" target="<<target<<" m="<<m<<" eps="<<eps<<" offs"; for(int d:offs)cout<<" "<<d; cout<<"\n"; return 0; }
    }
    cout<<"q="<<q<<" n="<<n<<" samples="<<samples<<" Mmax="<<Mmax<<" best="<<best<<" target="<<target<<"\n";
    return 0;
}
