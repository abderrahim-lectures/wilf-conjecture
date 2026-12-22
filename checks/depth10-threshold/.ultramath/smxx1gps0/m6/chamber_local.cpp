#include <bits/stdc++.h>
using namespace std; using ll=long long;
int q,n,s;
vector<array<int,5>> comps[20];
void gen(int left,int idx,int r,array<int,5>&cur){ if(idx==s-1){cur[idx]=left; comps[r].push_back(cur); return;} for(int k=0;k<=left;k++){cur[idx]=k; gen(left-k,idx+1,r,cur);} cur[idx]=0;}
ll eval(const vector<ll>&p,ll D){
    ll e=p[0], K=(ll)n*(n-1)*(q-2), tot=K;
    for(int r=2;r<=q-1;r++) for(auto&nu:comps[r]){
        ll sum=0; for(int i=0;i<s;i++) sum+=(ll)nu[i]*p[i+1];
        ll k=((ll)(r-1)*e+sum)/D;
        ll j=r+1+k; if(j<=q) tot+=(ll)n*(q-j)-q;
    }
    return tot;
}
int main(int argc,char**argv){
    q=atoi(argv[1]); n=atoi(argv[2]); s=n-1;
    ll D=argc>3?atoll(argv[3]):10000;
    ll en=argc>4?atoll(argv[4]):2;
    ll xn=argc>5?atoll(argv[5]):D/5;
    int iters=argc>6?atoi(argv[6]):500000;
    unsigned long long seed=argc>7?stoull(argv[7]):1;
    array<int,5> cur{};
    for(int r=2;r<=q-1;r++) gen(r,0,r,cur);
    vector<ll> p(s+1); p[0]=en; for(int i=1;i<=s;i++) p[i]=xn;
    ll best=eval(p,D);
    mt19937_64 rng(seed);
    vector<ll> bp=p;
    for(int it=0;it<iters;it++){
        vector<ll> np=bp;
        int idx=rng()%(s+1);
        ll step = (it%1000<500)? 200 : 20;
        ll delta=(ll)(rng()% (2*step+1))-step;
        if(idx==0) np[0]=max(0LL,min(D-1,np[0]+delta));
        else { np[idx]=max(0LL,min(D-1,np[idx]+delta)); sort(np.begin()+1,np.end()); }
        ll v=eval(np,D);
        if(v<=best){best=v;bp=np;}
    }
    cout<<"q="<<q<<" n="<<n<<" best="<<best<<" e="<<bp[0]<<"/"<<D<<" xs=";
    for(int i=1;i<=s;i++) cout<<bp[i]<<(i<s?",":"");
    cout<<"\n";
    return 0;
}
