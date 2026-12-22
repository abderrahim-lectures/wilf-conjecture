#include <bits/stdc++.h>
using namespace std;
using ll=long long;
const ll INF=4e18;

ll comb_small(int N,int K){ // C(N,K)
    if(K<0||K>N) return 0;
    K=min(K,N-K);
    __int128 res=1;
    for(int i=1;i<=K;i++){ res = res*(N-K+i)/i; }
    return (ll)res;
}
ll Kval(int q,int n){
    return 1LL*n*(n-1)*(q-1) + comb_small(n+q-2,q-1) - 1LL*n*n;
}
int main(int argc,char**argv){
    int MMAX = argc>1? atoi(argv[1]) : 60;
    int RHO_MAX = argc>2? atoi(argv[2]) : 278; // search rho < RHO_MAX
    int QMIN = argc>3? atoi(argv[3]) : 10;
    int N = argc>4? atoi(argv[4]) : 3;
    if(N!=3){ cerr<<"only n=3\n"; return 1; }
    ll tested=0, strongneg=0, strongonly=0;
    int best_so = 1e9; tuple<int,int,int,int,ll> best_so_rec;
    int best_any = 1e9; tuple<int,int,int,int,ll> best_any_rec;
    for(int m=3;m<=MMAX;m++){
        int rhimax=min(m-1,RHO_MAX-1);
        for(int rho=0;rho<=rhimax;rho++){
            int tmax=m-rho-1;
            for(int t1=1;t1<=tmax;t1++){
                for(int t2=t1+1;t2<=tmax;t2++){
                    if(std::gcd(std::gcd(m,t1),t2)!=1) continue;
                    // dij
                    vector<ll> W(m, INF);
                    using P=pair<ll,int>;
                    priority_queue<P,vector<P>,greater<P>> pq;
                    W[0]=0; pq.push({0,0});
                    while(!pq.empty()){
                        auto [d,r]=pq.top(); pq.pop();
                        if(d!=W[r]) continue;
                        for(int t: {t1,t2}){
                            int nr=(r+t)%m; ll nd=d+(m+t);
                            if(nd<W[nr]){ W[nr]=nd; pq.push({nd,nr}); }
                        }
                    }
                    int r0=(m-1-rho)%m;
                    ll Wr0 = r0==0?0:W[r0];
                    int qmax=(int)((Wr0+rho)/m);
                    if(qmax<QMIN) continue;
                    // precompute W values/residues list sorted? just loop r each q slow; at most m=60 okay
                    // For each q evaluate
                    for(int q=QMIN;q<=qmax;q++){
                        ll c=1LL*q*m-rho;
                        if(Wr0<=c-1) continue;
                        // b_j
                        vector<int> b(q+2,0);
                        ll cm=c+m;
                        for(int r=1;r<m;r++){
                            if(r==t1||r==t2) continue;
                            ll w=W[r];
                            if(w<cm){
                                int j=(int)((w+rho)/m);
                                if(j>=2&&j<=q) b[j]++;
                            }
                        }
                        ll sg=Kval(q,3);
                        for(int j=2;j<=q;j++) sg += (1LL*3*(q-j)-q)*b[j];
                        tested++;
                        if(sg<0){
                            strongneg++;
                            if(rho<best_any){ best_any=rho; best_any_rec={rho,m,t1,t2,sg}; }
                            ll G=sg+rho;
                            if(G>=0){
                                strongonly++;
                                if(rho<best_so){ best_so=rho; best_so_rec={rho,m,t1,t2,sg}; cout<<"NEW MIN STRONGONLY rho="<<rho<<" m="<<m<<" t1="<<t1<<" t2="<<t2<<" q="<<q<<" sg="<<sg<<" G="<<G<<endl; }
                            }
                        }
                    }
                }
            }
        }
        if(m%10==0) cerr<<"m="<<m<<" tested="<<tested<<" strongneg="<<strongneg<<" so="<<strongonly<<" best_so="<<best_so<<endl;
    }
    cout<<"DONE m<="<<MMAX<<" rho<"<<RHO_MAX<<" tested="<<tested<<" strongneg="<<strongneg<<" strongonly="<<strongonly<<" best_so="<<best_so<<" best_any="<<best_any<<endl;
    if(strongonly){ auto [rho,m,t1,t2,sg]=best_so_rec; cout<<"BEST_SO rho="<<rho<<" m="<<m<<" t=("<<t1<<","<<t2<<") sg="<<sg<<endl; }
    if(strongneg){ auto [rho,m,t1,t2,sg]=best_any_rec; cout<<"BEST_ANY rho="<<rho<<" m="<<m<<" t=("<<t1<<","<<t2<<") sg="<<sg<<endl; }
}
