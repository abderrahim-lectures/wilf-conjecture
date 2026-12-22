// Random concentrated q=4 semigroups: S = <m> ∪ A ∪ [4m, infty), A subset (m,2m), |A|=a.
// Exact invariants via Dijkstra on residues; checks criterion (C).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <queue>
#include <algorithm>
using namespace std;
const int INF=1e9;
int main(int argc,char**argv){
  long long trials=atoll(argv[1]); int seed=argc>2?atoi(argv[2]):1; int mmax=argc>3?atoi(argv[3]):100;
  int amax=argc>4?atoi(argv[4]):8;
  mt19937_64 rng(seed);
  long long tested=0, viol=0; long long bestSlack=(1LL<<60); vector<int> bestA; int bestm=0;
  for(long long tr=0;tr<trials;tr++){
    int m = 8 + (int)(rng()%(mmax-7));
    int a = 2 + (int)(rng()%(amax-1));
    if(a > m-2) a = m-2;
    vector<int> A;
    { vector<int> cand; for(int x=m+1;x<2*m;x++) cand.push_back(x);
      shuffle(cand.begin(),cand.end(),rng); A.assign(cand.begin(),cand.begin()+a); sort(A.begin(),A.end()); }
    // Dijkstra on residues mod m with generators A
    vector<int> dist(m,INF); dist[0]=0;
    priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>> pq;
    pq.push({0,0});
    while(!pq.empty()){
      auto [d,r]=pq.top(); pq.pop();
      if(d!=dist[r]) continue;
      if(d>=4*m+m) continue;
      for(int x:A){ int nr=(r+x)%m; int nd=d+x; if(nd<dist[nr] && nd<5*m){ dist[nr]=nd; pq.push({nd,nr}); } }
    }
    vector<int> w(m);
    for(int r=0;r<m;r++){ w[r]=min(dist[r], 4*m + r); }
    int maxw=0; for(int r=0;r<m;r++) maxw=max(maxw,w[r]);
    int c=maxw-m+1; if(c<=0) continue;
    int q=(c+m-1)/m; if(q!=4) continue;
    int rho=q*m-c;
    tested++;
    // decomposability
    vector<char> dec(m,0);
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){ int s=w[i]+w[j]; if(s>maxw) continue; int r=s%m; if(w[r]==s) dec[r]=1; }
    int alpha[5]={1,0,0,0,0}; int e=1,pq2=0;
    for(int r=1;r<m;r++){ int lev=(w[r]+rho)/m; if(lev<=3) alpha[lev]++; else if(dec[r]) alpha[4]++; if(!dec[r]){e++; if(lev==4) pq2++;} }
    int n=e-pq2; int D=2*alpha[1]+alpha[2]; int aq=alpha[4];
    long long slack=(long long)e*D+4LL*(n-1)+rho-4LL*aq;
    if(slack<0){ viol++; if(viol<=5){ printf("VIOL m=%d c=%d rho=%d e=%d n=%d pq=%d D=%d aq=%d slack=%lld A=",m,c,rho,e,n,pq2,D,aq,slack); for(int x:A)printf("%d,",x); printf("\n"); } }
    if(slack<bestSlack && n>=2){ bestSlack=slack; bestA=A; bestm=m; 
      printf("best slack=%lld m=%d c=%d rho=%d e=%d n=%d pq=%d D=%d aq=%d a=(%d,%d,%d) A=",slack,m,c,rho,e,n,pq2,D,aq,alpha[1],alpha[2],alpha[3]);
      for(int x:A)printf("%d,",x); printf("\n"); fflush(stdout);
    }
  }
  printf("tested=%lld viol=%lld bestSlack=%lld bestm=%d\n",tested,viol,bestSlack,bestm);
  return 0;
}
