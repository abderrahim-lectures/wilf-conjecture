// Exact deterministic random-generator scan for C1 in the open regime.
// Exact 64-bit integer arithmetic only; no floating point.
// LCG seeded fixed. Generates numerical semigroups from m and e-1 random
// non-multiple generators, computes Ap(S,m) by Dijkstra, verifies all Kunz
// inequalities, recomputes e,s,q,rho,D_q, C1 slack, and records statistics.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <queue>
#include <set>
#include <algorithm>
#include <numeric>
#include <climits>
using namespace std;
typedef long long ll;
static unsigned long long seed=88172645463325252ULL;
static inline unsigned long long rnd(){ seed^=seed<<13; seed^=seed>>7; seed^=seed<<17; return seed; }
static ll gcdll(ll a,ll b){ while(b){ll t=a%b;a=b;b=t;} return a; }
struct Stats{ ll total=0, valid=0, open=0, open_q4=0, open_q5p=0, viol=0, violOpen=0, bandOpen=0, Wneg=0; ll minSlackOpen=LLONG_MAX; vector<int> argOpen; };
static bool analyze(const vector<ll>& gens, Stats& st, bool count){
    int m=(int)*min_element(gens.begin(),gens.end());
    const ll INF=(ll)4e18;
    vector<ll> dist(m,INF); dist[0]=0;
    priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<pair<ll,int>>> pq;
    pq.push({0,0});
    vector<ll> gs; for(ll g:gens) if(g%m!=0) gs.push_back(g);
    while(!pq.empty()){
        auto [d,r]=pq.top(); pq.pop();
        if(d!=dist[r]) continue;
        for(ll g:gs){ int nr=(int)((r+g)%m); ll nd=d+g; if(nd<dist[nr]){ dist[nr]=nd; pq.push({nd,nr}); } }
    }
    for(int r=0;r<m;r++) if(dist[r]>=INF) return false;
    vector<int> k(m,0);
    for(int r=1;r<m;r++){ if(dist[r]<r || (dist[r]-r)%m!=0) return false; k[r]=(int)((dist[r]-r)/m); if(k[r]<1) return false; }
    // full Kunz validity
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int s=i+j;
        if(s<m){ if(k[i]+k[j]<k[s]) return false; }
        else if(s>m){ if(k[i]+k[j]+1<k[s-m]) return false; }
    }
    int q=0; for(int r=1;r<m;r++) q=max(q,k[r]);
    ll maxw=0; for(int r=1;r<m;r++) maxw=max(maxw,dist[r]);
    ll c=maxw-m+1;
    if((c+m-1)/m!=q) return false;
    int rho=(int)((ll)q*m-c);
    // decomposable nonzero Apery elements
    vector<char> dec(m,0);
    for(int a=1;a<m;a++){ if(2*dist[a]>maxw) break;
        for(int b=a;b<m;b++){ ll ss=dist[a]+dist[b]; if(ss>maxw) break; int r=(int)(ss%m); if(r && dist[r]==ss) dec[r]=1; }
    }
    int sdec=0; for(int r=1;r<m;r++) sdec+=dec[r];
    int e=m-sdec;
    ll Dq=0; for(int r=1;r<m;r++) Dq += q-k[r];
    ll L=c; ll g=0; for(int r=1;r<m;r++) g+=k[r]; L=c-g;
    ll W=(ll)e*L-c;
    ll slack=(ll)e*Dq-(ll)sdec*q;
    ll id1=W+(ll)(e-1)*rho;
    ll id2=(ll)e*L-(ll)q*m+(ll)e*rho;
    if(slack!=id1 || slack!=id2){ printf("identity fail\n"); exit(3); }
    if(sdec>=2){ if(Dq<q){ printf("Dq>=q bound fail\n"); exit(4);} if(Dq<q-1+rho){ printf("Delta>=q-1 bound fail\n"); exit(5);} }
    if(!count) return true;
    st.total++; st.valid++;
    if(slack<0) st.viol++;
    if(W<0) st.Wneg++;
    bool isOpen=(sdec>=2 && e<sdec && e>=5 && m>3*e && q>=4);
    if(isOpen){
        st.open++;
        if(q==4) st.open_q4++; else if(q>=5) st.open_q5p++;
        if(slack<0) st.violOpen++;
        if(rho>=1 && (ll)e*(q-1+rho)>=(ll)sdec*q) st.bandOpen++;
        if(slack<st.minSlackOpen){ st.minSlackOpen=slack; st.argOpen={m,q,rho,e,sdec,(int)Dq}; }
    }
    return true;
}
int main(int argc,char**argv){
    long long trials = argc>1 ? atoll(argv[1]) : 100000;
    Stats st;
    for(long long t=0;t<trials;t++){
        int m = 16 + (int)(rnd()%135); // 16..150
        int ng = 2 + (int)(rnd()%12); // 2..13 nonzero gens
        if(ng>=m) ng=m-1;
        vector<ll> gens; gens.push_back(m);
        int scaleSel=(int)(rnd()%5);
        ll scale = scaleSel==0?2:(scaleSel==1?3:(scaleSel==2?5:(scaleSel==3?10:30)));
        for(int i=0;i<ng;i++){
            ll lo=m+1, hi=(ll)m*scale+1;
            ll g=lo+(ll)(rnd()%(unsigned long long)(hi-lo+1));
            gens.push_back(g);
        }
        sort(gens.begin(),gens.end()); gens.erase(unique(gens.begin(),gens.end()),gens.end());
        ll gg=0; for(ll g:gens) gg=gcdll(gg,g);
        if(gg!=1) continue;
        analyze(gens,st,true);
    }
    printf("RANDOM_GEN_SCAN trials=%lld total=%lld valid=%lld open=%lld open_q4=%lld open_q5p=%lld viol=%lld violOpen=%lld bandOpen=%lld Wneg=%lld minOpenSlack=%lld argOpen(m,q,rho,e,s,Dq)=",
        trials,st.total,st.valid,st.open,st.open_q4,st.open_q5p,st.viol,st.violOpen,st.bandOpen,st.Wneg,st.minSlackOpen);
    if(st.argOpen.size()==6) printf("%d,%d,%d,%d,%d,%d\n",st.argOpen[0],st.argOpen[1],st.argOpen[2],st.argOpen[3],st.argOpen[4],st.argOpen[5]);
    else printf("none\n");
    return 0;
}
