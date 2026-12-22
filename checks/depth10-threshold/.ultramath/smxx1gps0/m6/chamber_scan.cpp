// Search the single-level level-2 offset chamber objective for profile
// p*=(1,n-1,0^{q-3}) over e,x_i in [0,1).
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int q,n,s;
struct Vec { vector<vector<int>> comps; }; // comps[r] list of count vectors encoded arrays length s
vector<array<int,5>> comps[20];
void gen_comps(int left,int idx,int r,array<int,5>&cur){
    if(idx==s-1){ cur[idx]=left; comps[r].push_back(cur); return;}
    for(int k=0;k<=left;k++){ cur[idx]=k; gen_comps(left-k,idx+1,r,cur);} cur[idx]=0;
}
ll eval(const vector<ll>& e_x, ll D){
    // e_x[0]=e numerator, then s offsets sorted
    ll e=e_x[0];
    ll K=(ll)n*(n-1)*(q-2);
    ll tot=K;
    for(int r=2;r<=q-1;r++){
        for(auto &nu: comps[r]){
            ll sum=0; for(int i=0;i<s;i++) sum+=(ll)nu[i]*e_x[i+1];
            ll k=((ll)(r-1)*e+sum)/D;
            ll j=r+1+k;
            if(j<=q){
                ll c=(ll)n*(q-j)-q;
                tot+=c;
            }
        }
    }
    return tot;
}
int main(int argc,char**argv){
    q=argc>1?atoi(argv[1]):11;
    n=argc>2?atoi(argv[2]):4;
    int samples=argc>3?atoi(argv[3]):200000;
    unsigned long long seed=argc>4?stoull(argv[4]):1;
    s=n-1;
    array<int,5> cur{};
    for(int r=2;r<=q-1;r++) gen_comps(r,0,r,cur);
    mt19937_64 rng(seed);
    const ll D=2520; // divisible by many
    ll best=LLONG_MAX; vector<ll> bestpar;
    // random sampling with sorted offsets
    for(int it=0;it<samples;it++){
        vector<ll> p(s+1);
        p[0]=rng()%D;
        vector<ll> xs(s);
        for(int i=0;i<s;i++) xs[i]=rng()%D;
        sort(xs.begin(),xs.end());
        for(int i=0;i<s;i++) p[i+1]=xs[i];
        ll v=eval(p,D);
        if(v<best){best=v; bestpar=p;
            if(it%10000==0 || true){ /* too verbose? */ }
        }
    }
    // local refinement by random small perturbations
    double T=50; for(int it=0;it<200000;it++){
        vector<ll> p=bestpar;
        int idx=rng()%(s+1);
        ll delta=(ll)(rng()%21)-10;
        if(idx==0){ p[0]=max(0LL,min(D-1,p[0]+delta)); }
        else {
            p[idx]=max(0LL,min(D-1,p[idx]+delta));
            sort(p.begin()+1,p.end());
        }
        ll v=eval(p,D);
        if(v<=best){ best=v; bestpar=p; }
    }
    cout<<"q="<<q<<" n="<<n<<" best="<<best<<" target_a="<<(ll)n*n-0<<" params e="<<bestpar[0]<<"/"<<D;
    for(int i=1;i<=s;i++) cout<<" x"<<i<<"="<<bestpar[i]<<"/"<<D;
    cout<<"\n";
    return 0;
}
