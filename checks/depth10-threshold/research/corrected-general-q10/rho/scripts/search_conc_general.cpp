#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const ll INF=4e18;
ll comb_small(int N,int K){ if(K<0||K>N)return 0; K=min(K,N-K); __int128 r=1; for(int i=1;i<=K;i++) r=r*(N-K+i)/i; return (ll)r; }
ll Kval(int q,int n){ return 1LL*n*(n-1)*(q-1)+comb_small(n+q-2,q-1)-1LL*n*n; }

int MMAX,RHO_MAX,QMIN,N;
ll tested=0, strongneg=0, strongonly=0;
int best_so=1e9, best_any=1e9;
tuple<int,int,vector<int>,int,ll> best_so_rec,best_any_rec;

void process(int m,int rho,vector<int>& ts, vector<ll>& W){
    int r0=(m-1-rho)%m;
    ll Wr0 = r0==0?0:W[r0];
    int qmax=(int)((Wr0+rho)/m);
    if(qmax<QMIN) return;
    vector<char> isT(m,0); for(int t:ts) isT[t]=1;
    for(int q=QMIN;q<=qmax;q++){
        ll c=1LL*q*m-rho;
        if(Wr0<=c-1) continue;
        vector<int> b(q+2,0);
        ll cm=c+m;
        for(int r=1;r<m;r++){
            if(isT[r]) continue;
            ll w=W[r];
            if(w<cm){ int j=(int)((w+rho)/m); if(j>=2&&j<=q) b[j]++; }
        }
        ll sg=Kval(q,N);
        for(int j=2;j<=q;j++) sg += (1LL*N*(q-j)-q)*b[j];
        tested++;
        if(sg<0){
            strongneg++;
            if(rho<best_any){ best_any=rho; best_any_rec={rho,m,ts,sg,q}; }
            ll G=sg+rho;
            if(G>=0){
                strongonly++;
                if(rho<best_so){ best_so=rho; best_so_rec={rho,m,ts,sg,q}; cout<<"NEW MIN STRONGONLY rho="<<rho<<" m="<<m<<" ts="; for(int t:ts)cout<<t<<","; cout<<" q="<<q<<" sg="<<sg<<" G="<<G<<endl; }
            }
        }
    }
}

void rec_ts(int idx,int m,int tmax,vector<int>& ts, vector<ll>& W){
    if(idx==N-1){
        // gcd check
        int g=m; for(int t:ts) g=std::gcd(g,t);
        if(g!=1) return;
        // dijkstra
        fill(W.begin(),W.end(),INF); W[0]=0;
        using P=pair<ll,int>; priority_queue<P,vector<P>,greater<P>> pq; pq.push({0,0});
        while(!pq.empty()){
            auto [d,r]=pq.top(); pq.pop(); if(d!=W[r]) continue;
            for(int t:ts){ int nr=(r+t)%m; ll nd=d+(m+t); if(nd<W[nr]){ W[nr]=nd; pq.push({nd,nr}); } }
        }
        process(m,0,ts,W); // rho placeholder overwritten? no
        return;
    }
    int start = ts.empty()?1:ts.back()+1;
    int need=(N-1)-idx;
    for(int t=start;t<=tmax-need+1;t++){ ts.push_back(t); rec_ts(idx+1,m,tmax,ts,W); ts.pop_back(); }
}

int main(int argc,char**argv){
    MMAX=atoi(argv[1]); RHO_MAX=atoi(argv[2]); QMIN=atoi(argv[3]); N=atoi(argv[4]);
    int B=N-1;
    for(int m=3;m<=MMAX;m++){
        vector<ll> W(m);
        int rhimax=min(m-1,RHO_MAX-1);
        for(int rho=0;rho<=rhimax;rho++){
            int tmax=m-rho-1;
            if(tmax<B) continue;
            // enumerate combinations via lambda capturing rho
            vector<int> ts;
            function<void(int)> rec=[&](int idx){
                if(idx==B){
                    int g=m; for(int t:ts) g=std::gcd(g,t);
                    if(g!=1) return;
                    fill(W.begin(),W.end(),INF); W[0]=0;
                    using P=pair<ll,int>; priority_queue<P,vector<P>,greater<P>> pq; pq.push({0,0});
                    while(!pq.empty()){
                        auto [d,r]=pq.top(); pq.pop(); if(d!=W[r]) continue;
                        for(int t:ts){ int nr=(r+t)%m; ll nd=d+(m+t); if(nd<W[nr]){ W[nr]=nd; pq.push({nd,nr}); } }
                    }
                    process(m,rho,ts,W);
                    return;
                }
                int start=ts.empty()?1:ts.back()+1; int need=B-idx;
                for(int t=start;t<=tmax-need+1;t++){ ts.push_back(t); rec(idx+1); ts.pop_back(); }
            };
            rec(0);
        }
        if(m%5==0) cerr<<"m="<<m<<" tested="<<tested<<" strongneg="<<strongneg<<" so="<<strongonly<<" best_so="<<best_so<<" best_any="<<best_any<<endl;
    }
    cout<<"DONE n="<<N<<" m<="<<MMAX<<" rho<"<<RHO_MAX<<" q>="<<QMIN<<" tested="<<tested<<" strongneg="<<strongneg<<" strongonly="<<strongonly<<" best_so="<<best_so<<" best_any="<<best_any<<endl;
    if(strongonly){ auto [rho,m,ts,sg,q]=best_so_rec; cout<<"BEST_SO rho="<<rho<<" m="<<m<<" ts="; for(int t:ts) cout<<t<<","; cout<<" q="<<q<<" sg="<<sg<<endl; }
    if(strongneg){ auto [rho,m,ts,sg,q]=best_any_rec; cout<<"BEST_ANY rho="<<rho<<" m="<<m<<" ts="; for(int t:ts) cout<<t<<","; cout<<" q="<<q<<" sg="<<sg<<endl; }
}
