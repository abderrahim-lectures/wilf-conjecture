// Random search for support profile p=(2,0,1,0,...): one level-1 primitive >m
// and one level-3 primitive.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
    int q=argc>1?atoi(argv[1]):10;
    int samples=argc>2?atoi(argv[2]):40000;
    int Mmax=argc>3?atoi(argv[3]):600;
    unsigned long long seed=argc>4?stoull(argv[4]):55;
    mt19937_64 rng(seed);
    int n=3,Lp=2;
    auto comb=[&](int a,int b){ if(b<0||b>a)return 0LL; ll r=1; for(int i=0;i<b;i++)r=r*(a-i)/(i+1); return r;};
    auto phi=[&](int nn){ return (ll)nn*nn-comb(nn+q-2,q-1);};
    ll best=LLONG_MAX;
    const ll INF=4e18;
    for(int it=0;it<samples;it++){
        int m=5+(int)(rng()%(Mmax-4));
        int eps=2+(int)(rng()%(m-2));
        int alpha=1+(int)(rng()%(eps-1));
        int delta=(int)(rng()%m);
        int b1=m+alpha, b3=2LL*m+eps+delta;
        ll c=(ll)(q-1)*m+eps, rho=(ll)q*m-c;
        if((b3+rho)/m!=3) continue;
        vector<int> B={b1,b3};
        vector<ll> w(m,INF); w[0]=0;
        priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
        vector<int> gens={m,b1,b3};
        while(!pq.empty()){auto [d,r]=pq.top();pq.pop(); if(d!=w[r])continue; for(int g:gens){int nr=(r+g)%m; ll nd=d+g; if(nd<w[nr]){w[nr]=nd;pq.push({nd,nr});}}}
        for(int r=0;r<m;r++){ll cand=c+((r-(int)(c%m)+m)%m); if(cand<w[r])w[r]=cand;}
        if(*max_element(w.begin(),w.end())-m+1!=c) continue;
        unordered_map<ll,int> minr;
        function<void(int,int,ll,int)> rec=[&](int idx,int left,ll s,int r){
            if(left==0){ if(w[s%m]==s && s<c+m){auto it=minr.find(s); if(it==minr.end()||r<it->second)minr[s]=r;} return;}
            if(idx>=2) return;
            for(int k=0;k<=left;k++) rec(idx+1,left-k,s+(ll)k*B[idx],r);
        };
        for(int r=2;r<=q;r++) rec(0,r,0,r);
        map<int,ll> bj; for(auto &[x,r]:minr) if(r>=2){int j=(int)((x+rho)/m); bj[j]++;}
        ll K=(ll)n*(n-1)*(q-1)-(ll)n*Lp;
        ll val=K; for(auto &[j,v]:bj) val+=((ll)n*(q-j)-q)*v;
        if(val<best){best=val; cerr<<"new best "<<best<<" m="<<m<<" eps="<<eps<<" alpha="<<alpha<<" delta="<<delta<<" bj"; for(auto&[j,v]:bj)cerr<<" ("<<j<<":"<<v<<")"; cerr<<"\n";}
    }
    cout<<"BEST q="<<q<<" support 1,3 n=3 Lp="<<Lp<<" val="<<best<<" Phi="<<phi(n)<<" shift="<<best+(ll)n*Lp<<"\n";
    return 0;
}
