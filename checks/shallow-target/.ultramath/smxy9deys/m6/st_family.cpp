// st_family.cpp -- exact refutation of the alternative reading D_alt = m - e of criterion (C).
// Family S_t = <9, 9t+1, 9t+3, 9t+4> (t >= 6): m=9, q=2t, rho=0, e=n=4, s=5, alpha_t=3, alpha_q=5,
// D=3(t-1).  Then q*alpha_q = 10t > 20+6t = e*(m-e) + q*(n-1) + rho, while the completion-note
// criterion (C) holds: q*alpha_q = 10t <= 4*3(t-1) + 6t = 18t - 12 for t >= 6.
// All arithmetic is exact integer arithmetic.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include "lib_inv.h"
using namespace std;
int main(int argc,char**argv){
  int T0 = argc>1?atoi(argv[1]):6, T1 = argc>2?atoi(argv[2]):40;
  int bad=0;
  for(int t=T0;t<=T1;t++){
    int m=9;
    vector<int> gens={9, 9*t+1, 9*t+3, 9*t+4};
    const int INF=1000000000;
    vector<int> w(m,INF); w[0]=0;
    bool ch=true;
    while(ch){ ch=false;
      for(int a:gens) for(int r=0;r<m;r++) if(w[r]<INF && w[r]+a<w[(r+a)%m]){ w[(r+a)%m]=w[r]+a; ch=true; }
    }
    // Kunz vector k_r = (w_r - r)/m ; cross-check with lib_inv slack_of
    vector<int> k(m,0); for(int r=1;r<m;r++){ if((w[r]-r)%m!=0){printf("bad apery\n"); return 1;} k[r]=(w[r]-r)/m; }
    if(!kunz_valid(k)){ printf("kunz invalid t=%d\n",t); return 1; }
    Inv inv; long long slackC = slack_of(k,&inv);
    long long q=inv.q, rho=inv.rho, e=inv.e, n=inv.n, D=inv.D, aq=inv.aq, L=inv.absL, ss=inv.m-inv.e;
    long long qa=q*aq;
    long long altRHS = e*ss + q*(n-1) + rho;
    long long CRHS = e*D + q*(n-1) + rho;
    long long CRHS0 = q*D + q*(n-1) + rho;            // (C_0) right-hand side
    long long deficit = e*(L-q+rho) - ss*q;            // slack of the rho-free deficit inequality
    bool altRefuted = qa > altRHS;
    bool Cholds = qa <= CRHS;
    bool C0holds = qa <= CRHS0;
    if(!altRefuted || !Cholds || !C0holds){ bad++; printf("UNEXPECTED t=%d qa=%lld alt=%lld C=%lld C0=%lld\n",t,qa,altRHS,CRHS,CRHS0); }
    if(t<=8 || t==T1){
      printf("t=%2d m=9 q=%lld rho=%lld e=%lld n=%lld s=%lld D=%lld alpha_q=%lld |L|=%lld : q*alpha_q=%lld ; e(m-e)+q(n-1)+rho=%lld (REFUTED) ; eD+q(n-1)+rho=%lld (C holds, slack %lld) ; qD+q(n-1)+rho=%lld (C_0) ; deficit slack=%lld\n",
             t,q,rho,e,n,ss,D,aq,L,qa,altRHS,CRHS,CRHS-qa,CRHS0,deficit);
    }
    // structural identities claimed for the family: q=2t, rho=0, e=n=4, s=5, D=3(t-1), alpha_q=5
    if(q!=2*t || rho!=0 || e!=4 || n!=4 || ss!=5 || D!=3*(t-1) || aq!=5){ bad++; printf("STRUCT MISMATCH t=%d q=%lld rho=%lld e=%lld n=%lld s=%lld D=%lld aq=%lld\n",t,q,rho,e,n,ss,D,aq); }
  }
  if(bad){ printf("FAILURE\n"); return 1; }
  printf("st_family: t=%d..%d OK: for every t>=6 the alternative reading D_alt=m-e is REFUTED (q*alpha_q=10t > 20+6t) while the completion-note (C) and (C_0) both hold.\n",T0,T1);
  return 0;
}
