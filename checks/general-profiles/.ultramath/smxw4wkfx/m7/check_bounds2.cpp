#include <bits/stdc++.h>
using namespace std; using ll=long long;
static int Q,M;
static int xs[64];
ll combll(int n,int k){if(k<0||k>n)return 0; ll r=1; for(int i=0;i<k;i++) r=r*(n-i)/(i+1); return r;}
ll PhiV(int n,int q){ return (ll)n*n - combll(n+q-2,q-1); }

struct Inv{int n,q,rho; ll W0,G,L,dq; vector<int> P;};

Inv compute_from_gens(const vector<int>& gens,int c,int m,bool &ok){
    ok=false; int lim=c+m+1;
    vector<int> dist(m, INT_MAX); dist[0]=0;
    // Dijkstra on residues mod m with edges gens; also tail >=c means every residue r has candidate c+((r-c)%m+m)%m
    priority_queue<pair<int,int>, vector<pair<int,int>>, greater<pair<int,int>>> pq;
    pq.push({0,0});
    while(!pq.empty()){
        auto [d,u]=pq.top(); pq.pop();
        if(d!=dist[u]) continue;
        for(int g:gens){
            int v=(u+g)%m; int nd=d+g;
            if(nd<dist[v] && nd<lim){ dist[v]=nd; pq.push({nd,v}); }
        }
    }
    int mx=0;
    for(int r=0;r<m;r++){
        int tail=c+((r - c%m + m)%m);
        if(dist[r]==INT_MAX || tail<dist[r]) dist[r]=tail;
        mx=max(mx,dist[r]);
    }
    if(mx!=c+m-1) return {};
    // check c-1 not reachable: dist[(c-1)%m] > c-1
    if(dist[(c-1)%m] <= c-1) return {};
    // membership function via dist: x in S iff dist[x%m] <= x (since then x=dist+km)
    auto inS=[&](int x){ return x>=0 && dist[x%m] <= x; };
    // primitive: x in S, x>=m, x<c? include up to c+m
    vector<int> P;
    for(int x=m; x<c+m; x++){
        if(!inS(x)) continue;
        bool prim=true;
        for(int a=m; a<=x/2; a++) if(inS(a)&&inS(x-a)){prim=false;break;}
        if(prim) P.push_back(x);
    }
    int n=0; for(int p:P) if(p<c) n++;
    ll alpha[64]={0}; int pqcnt=0;
    for(int r=0;r<m;r++){ int x=dist[r]; if(x==0) {alpha[0]++; continue;} int j=(x+c?0:0); j=(x + (Q*m-c))/m; // rho from c
        int rho=Q*m-c; j=(x+rho)/m;
        if(j<=Q-1) alpha[j]++;
        else if(j==Q){ if(!binary_search(P.begin(),P.end(),x)) alpha[Q]++; }
        else return {};
    }
    ll L=0; for(int i=0;i<Q;i++) L+=(ll)(Q-i)*alpha[i];
    ll dq=0; for(int i=0;i<=Q;i++) dq+=alpha[i];
    ll W0=(ll)n*L-(ll)Q*dq+(Q*m-c);
    ok=true;
    return {n,Q,Q*m-c,W0,W0-PhiV(n,Q),L,dq,P};
}

ll total=0, fail=0, samec=0, worstv=0; ll maxDpMinusB=-1e18; ll minBoundSlack=1e18; 
void process(int m){
    int w[64]; w[0]=0; int mx=0;
    for(int r=1;r<m;r++){ w[r]=r+m*xs[r]; mx=max(mx,w[r]); }
    int q=0; for(int r=1;r<m;r++) q=max(q,xs[r]);
    if(q!=Q) return;
    int rstar=0; for(int r=1;r<m;r++) if(xs[r]==q) rstar=max(rstar,r);
    int rho=m-1-rstar; int c=q*m-rho;
    if(mx != c+m-1) return;
    // primitives via Apéry w (just to get Pcap)
    vector<int> P;
    // minimal gens: w[r] if not decomposable as w[i]+w[j] with w[...] equality? best use inS check; w gives membership and dist is w
    // Build primitive check using w: x=w[r] primitive iff no a,b in S positive sum x; for Apéry x, iff no nonzero Apéry sum equals x
    vector<char> isP(m,0);
    for(int r=1;r<m;r++){
        int wr=w[r]; bool dec=false;
        for(int i=1;i<m && !dec;i++){
            int wi=w[i]; if(wi>=wr) continue;
            int j=(r-i+m)%m; if(j==0) continue; // w[0]=0 would mean wi=wr
            // need w[j]=wr-wi
            if(w[j]==wr-wi){dec=true;break;}
        }
        if(!dec) isP[r]=1;
    }
    for(int r=1;r<m;r++) if(isP[r] && w[r]<c) P.push_back(w[r]);
    // m is primitive below c
    P.push_back(m);
    sort(P.begin(),P.end());
    int n=P.size();
    ll L=0; int alpha[64]={0}; for(int r=0;r<m;r++){int j=(w[r]+rho)/m; if(j<=q) alpha[j]++; }
    for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
    ll W0=(ll)n*L-(ll)q*m + (ll)q*(m - 0); // wrong
    // dq = m - pq; compute pq primitives >=c
    int pqcnt=0; for(int r=1;r<m;r++) if(isP[r] && w[r]>=c && w[r]<c+m) pqcnt++;
    ll dq=m-pqcnt;
    W0=(ll)n*L-(ll)q*dq+rho;
    ll G=W0-PhiV(n,q);
    total++;
    if(n<=1) return;
    bool found=false; int bestdG=-1e9;
    // choose max level generator(s), tie max value
    int maxlev=-1;
    for(int p:P){ if(p==m) continue; int j=(p+rho)/m; maxlev=max(maxlev,j); }
    for(int i=0;i<(int)P.size();i++){
        if(P[i]==m) continue;
        int j=(P[i]+rho)/m;
        if(j!=maxlev) continue;
        vector<int> Qg=P; Qg.erase(Qg.begin()+i);
        bool ok=false; Inv invT=compute_from_gens(Qg,c,m,ok);
        if(!ok) continue;
        vector<int> Pcap; for(int p:invT.P) if(p<c) Pcap.push_back(p);
        if(Pcap!=Qg) continue;
        samec++;
        int dG=(int)(G-invT.G);
        bestdG=max(bestdG,dG);
        // compute Dp = dqS-dqT, DL=LS-LT, B=comb(n+q-3,q-2)
        int nS = n; // P size includes all primitives; Pcap count = n
        // dqS: we didn't compute; derive from P? p_q = count primitives >=c; dq=m-pq
        int pqS=0; for(int p:P) if(p>=c) pqS++;
        int pqT=0; for(int p:invT.P) if(p>=c) pqT++;
        ll dqS=m-pqS, dqT=m-pqT;
        ll Dp=dqS-dqT;
        ll B=combll(nS+Q-3,Q-2);
        if(nS>=3 && Dp-B>maxDpMinusB) maxDpMinusB=Dp-B;
        if(nS>=3){
            ll DL=L-invT.L;
            ll boundSlack = L + 3*DL - ((Q-1)*B + 2*nS - 1); // wait nS=n, L_T+nD_L: process L is S L, need invT.L
            ll bs = invT.L + (ll)nS*DL - ((ll)(Q-1)*B + 2*nS - 1);
            if(bs<minBoundSlack) minBoundSlack=bs;
        }
        // need L of S from alpha? compute L via W0 identity? we can recalc from w? skip
        if(dG>=0){found=true;break;}
    }
    if(!found){ // only count if at least one valid deletion existed
        if(bestdG>-1e9){ fail++; if(n>=3 || fail<=20){ printf("FAIL m=%d q=%d rho=%d n=%d G=%lld bestdG=%d P=[",m,q,rho,n,G,bestdG); for(int p:P) printf("%d,",p); printf("]\n"); } }
    }
}

void rec(int k,int m){
    if(k==m){process(m);return;}
    int LB=1,UB=Q;
    for(int j=1;j<k;j++) if(k+j>m) LB=max(LB, xs[k+j-m]-xs[j]-1);
    if(2*k>m) LB=max(LB, xs[2*k-m]/2);
    for(int i=1;i<k;i++){int j=k-i; if(j>=1) UB=min(UB, xs[i]+xs[j]);}
    for(int val=LB; val<=UB; val++){ xs[k]=val; rec(k+1,m);} xs[k]=0;
}
int main(int argc,char**argv){
    Q=atoi(argv[1]); M=atoi(argv[2]);
    for(int m=3;m<=M;m++){ memset(xs,0,sizeof(xs)); rec(1,m); printf("m=%d total=%lld fail=%lld valid_deletions=%lld\n",m,total,fail,samec); fflush(stdout);}    
    printf("DONE Q=%d M=%d total=%lld fail=%lld valid_deletions=%lld maxDpMinusB=%lld minBoundSlack=%lld\n",Q,M,total,fail,samec,maxDpMinusB,minBoundSlack);
}
