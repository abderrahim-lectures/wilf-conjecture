// Search q=4 concentrated profiles: P cap L = {m} ∪ A with A in I_1 = [m-rho, 2m-rho).
// S = <m, A> ∪ [c, infty), c = 4m - rho. Compute exact invariants, check criterion (C).
#include <cstdio>
#include <functional>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int m,rho; long long cnt=0, viol=0; long long bestSlack=(1LL<<60);
vector<int> bestA; int bestInv[16];
long long totSemis=0;
void eval(const vector<int>& A){
  int c=4*m-rho;
  // Apéry set w.r.t. m of S = <m, A> ∪ [c,∞): compute by DP shortest path / Dijkstra on residues
  // w[r] = min element of S in class r. S = <m>∪A∪[c,∞).
  // compute min over combinations of A with sum ≡ r mod m, capped at c+m-1; else top fill.
  const int INF=1e9;
  vector<int> w(m, INF); w[0]=0;
  // Dijkstra-like relaxation using generators in A (and m doesn't change residue)
  // simple Bellman-Ford over residues with weights A
  bool ch=true;
  while(ch){ ch=false; for(int a: A){ for(int r=0;r<m;r++){ if(w[r]<INF){ int nr=(r+a)%m; int nv=w[r]+a; if(nv<w[nr] && nv<c+m){ w[nr]=nv; ch=true; } } } } }
  // top fill: any element >= c is in S
  for(int r=0;r<m;r++){
    int t = c + ((r - c)%m + m)%m; // smallest >= c with residue r
    if(t<w[r]) w[r]=t;
  }
  int maxw=0; for(int r=0;r<m;r++) maxw=max(maxw,w[r]);
  int cc = maxw - m + 1;
  int q = (cc + m -1)/m; int rr = q*m - cc;
  if(q!=4) return;
  totSemis++;
  // decomposability
  vector<char> dec(m,0);
  for(int a=1;a<m;a++) for(int b=a;b<m;b++){ int s=w[a]+w[b]; if(s>maxw) continue; int r=s%m; if(w[r]==s) dec[r]=1; }
  int alpha[5]={1,0,0,0,0}; int e=1,pq=0;
  for(int r=1;r<m;r++){ int lev=(w[r]+rr)/m; if(lev<=3) alpha[lev]++; else if(dec[r]) alpha[4]++; if(!dec[r]){e++; if(lev==4)pq++;} }
  int n=e-pq; int D=2*alpha[1]+alpha[2]; int aq=alpha[4];
  long long slack=(long long)e*D+4LL*(n-1)+rr-4LL*aq;
  cnt++;
  if(slack<0){ viol++; if(viol<=10){ printf("VIOL m=%d rho=%d rr=%d e=%d n=%d pq=%d D=%d aq=%d alpha=(%d,%d,%d) W=%lld A=",m,rho,rr,e,n,pq,D,aq,alpha[1],alpha[2],alpha[3],(long long)e*(4+alpha[1]*3+alpha[2]*2+alpha[3])-c); for(int a:A)printf("%d,",a); printf("\n"); } }
  if(slack<bestSlack){ bestSlack=slack; bestA=A; bestInv[0]=e;bestInv[1]=n;bestInv[2]=pq;bestInv[3]=D;bestInv[4]=aq;bestInv[5]=rr;bestInv[6]=alpha[1];bestInv[7]=alpha[2];bestInv[8]=alpha[3]; }
}
int main(int argc,char**argv){
  int MMAX=atoi(argv[1]); int AMAX=atoi(argv[2]);
  for(m=5;m<=MMAX;m++) for(rho=0;rho<m;rho++){
    // candidate generators in (m, 2m-rho)
    vector<int> cand;
    for(int x=m+1;x<2*m-rho;x++) cand.push_back(x);
    int nc=cand.size();
    // enumerate subsets of size 1..AMAX
    vector<int> A;
    // recursive
    function<void(int,int)> rec=[&](int idx,int pick){
      if((int)A.size()>=1){ vector<int> B=A; B.push_back(m); sort(B.begin(),B.end()); eval(B); }
      if((int)A.size()>=AMAX) return;
      for(int i=idx;i<nc;i++){ A.push_back(cand[i]); rec(i+1,pick); A.pop_back(); }
    };
    rec(0,0);
  }
  printf("semis=%lld counted=%lld viol=%lld bestSlack=%lld (e=%d n=%d pq=%d D=%d aq=%d rho=%d a=(%d,%d,%d)) A=",totSemis,cnt,viol,bestSlack,bestInv[0],bestInv[1],bestInv[2],bestInv[3],bestInv[4],bestInv[5],bestInv[6],bestInv[7],bestInv[8]);
  for(int a:bestA) printf("%d,",a); printf("\n");
  return 0;
}
