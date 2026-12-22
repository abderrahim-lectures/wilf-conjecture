#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const ll INF=4e18;
ll comb_small(int N,int K){ if(K<0||K>N)return 0; K=min(K,N-K); __int128 r=1; for(int i=1;i<=K;i++) r=r*(N-K+i)/i; return (ll)r; }
ll Kval(int q,int n){ return 1LL*n*(n-1)*(q-1)+comb_small(n+q-2,q-1)-1LL*n*n; }
int main(int argc,char**argv){
    int N=atoi(argv[1]); int MMAX=atoi(argv[2]); int RHO_MAX=atoi(argv[3]); long long samples=atoll(argv[4]);
    int B=N-1;
    mt19937_64 rng(1234567);
    ll tested=0, neg=0; int best=1e9; tuple<int,int,vector<int>,int,ll> brec;
    for(ll it=0; it<samples; it++){
        int m=3 + rng()% (MMAX-2);
        int rhimax=min(m-1,RHO_MAX-1);
        int rho=rng()%(rhimax+1);
        int tmax=m-rho-1;
        if(tmax<B) continue;
        // random distinct t in 1..tmax, biased to evenly/gapped? uniform
        set<int> ss;
        vector<int> ts;
        while((int)ts.size()<B){ int t=1+rng()%tmax; if(ss.insert(t).second) ts.push_back(t); }
        sort(ts.begin(),ts.end());
        int g=m; for(int t:ts) g=std::gcd(g,t); if(g!=1) continue;
        vector<ll> W(m,INF); W[0]=0;
        using P=pair<ll,int>; priority_queue<P,vector<P>,greater<P>> pq; pq.push({0,0});
        while(!pq.empty()){ auto [d,r]=pq.top(); pq.pop(); if(d!=W[r])continue; for(int t:ts){int nr=(r+t)%m; ll nd=d+(m+t); if(nd<W[nr]){W[nr]=nd; pq.push({nd,nr});}}}
        int r0=(m-1-rho)%m; ll Wr0=r0==0?0:W[r0]; int qmax=(int)((Wr0+rho)/m);
        vector<char> isT(m,0); for(int t:ts) isT[t]=1;
        for(int q=4;q<=qmax;q++){
            ll c=1LL*q*m-rho; if(Wr0<=c-1) continue;
            vector<int> b(q+2,0); ll cm=c+m;
            for(int r=1;r<m;r++){ if(isT[r])continue; ll w=W[r]; if(w<cm){int j=(int)((w+rho)/m); if(j>=2&&j<=q)b[j]++;}}
            ll sg=Kval(q,N); for(int j=2;j<=q;j++) sg+=(1LL*N*(q-j)-q)*b[j];
            tested++;
            if(sg<0){ neg++; if(rho<best){ best=rho; brec={rho,m,ts,q,sg}; cout<<"NEW rho="<<rho<<" m="<<m<<" ts="; for(int t:ts)cout<<t<<","; cout<<" q="<<q<<" sg="<<sg<<endl; } }
        }
    }
    cout<<"DONE samples="<<samples<<" tested="<<tested<<" neg="<<neg<<" best="<<best<<endl;
    if(neg){ auto [rho,m,ts,q,sg]=brec; cout<<"BEST rho="<<rho<<" m="<<m<<" ts="; for(int t:ts)cout<<t<<","; cout<<" q="<<q<<" sg="<<sg<<endl; }
}
