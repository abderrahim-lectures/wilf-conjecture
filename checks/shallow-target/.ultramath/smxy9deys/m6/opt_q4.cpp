// opt_q4.cpp -- exact exhaustive enumeration of all numerical semigroups with
// multiplicity m and depth q = 4 (all valid Kunz vectors k_1..k_{m-1} in {1,2,3,4}
// whose level-maximum is 4).  Exact integer arithmetic only.
//
// For every semigroup it checks
//   (ID)  the completion profile identity  W = (e-q)*Sigma + e*D + q*(n-1-alpha_q) + rho
//   (C)   q*alpha_q <= e*D + q*(n-1) + rho          [criterion (C), D = sum_{i=1}^{q-2}(q-1-i)alpha_i]
//   (C')  alpha_q <= D + n - 1 + floor(rho/q)        [strengthening; implies (C) when e>=q]
//   (W)   W >= 0
// and reports the number of semigroups and the number of failures.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int m; int kk_[64];
long long cnt=0, failID=0, violC=0, violC2=0, violW=0, violN2=0, nle2=0, failImpHier=0, violDef=0;
long long minSlack=(1LL<<60), minDiff=(1LL<<60), minW=(1LL<<60);
int argS[64], argD[64];
inline void leaf(){
  int rmax=0;
  for(int r=1;r<m;r++) if(kk_[r]==4) rmax=r;
  if(rmax==0) return;                       // depth q < 4
  int rho=m-1-rmax;
  int w[64]; int maxw=0;
  for(int r=0;r<m;r++){ w[r] = (r==0)?0:kk_[r]*m+r; if(w[r]>maxw)maxw=w[r]; }
  int c=maxw-m+1;
  if((c+m-1)/m!=4){ printf("internal q mismatch\n"); exit(1); }
  // decomposability of each nonzero w_r: w_r = w_a + w_b
  bool dec[64]; for(int r=0;r<m;r++) dec[r]=false;
  for(int a=1;a<m;a++){ if(w[a]+w[a]>maxw) break;
    for(int b=a;b<m;b++){ int s=w[a]+w[b]; if(s>maxw) break; int r=s%m; if(w[r]==s) dec[r]=true; }
  }
  int alpha[5]={1,0,0,0,0};
  int e=1, pq=0;
  for(int r=1;r<m;r++){
    int lev = kk_[r] + (r>rmax?1:0);
    if(lev<=3) alpha[lev]++; else { if(dec[r]) alpha[4]++; }
    if(!dec[r]){ e++; if(lev==4) pq++; }
  }
  int n = e - pq;
  int Sigma = alpha[1]+alpha[2]+alpha[3];
  int D = 2*alpha[1] + alpha[2];
  int aq = alpha[4];
  // |L| = c - g, g = sum k_r
  int g=0; for(int r=1;r<m;r++) g+=kk_[r];
  int L = c - g;
  if(L != 4 + Sigma + D) { printf("L identity failure\n"); exit(1); }
  if(m != 1 + Sigma + aq + pq) { printf("m identity failure\n"); exit(1); }
  long long W = (long long)e*L - c;
  long long slack = (long long)e*D + 4LL*(n-1) + rho - 4LL*aq;
  long long Wrhs = (long long)(e-4)*Sigma + (long long)e*D + 4LL*(n-1-aq) + rho;
  if(W != Wrhs) failID++;
  if(W != (long long)(e-4)*Sigma + slack) failID++;
  if(slack<0){ violC++; }
  if(slack<minSlack){ minSlack=slack; for(int r=0;r<m;r++)argS[r]=kk_[r]; }
  long long diff = (long long)aq - (D + n - 1 + rho/4);
  if(diff>0) violC2++;
  if(diff<minDiff){ minDiff=diff; for(int r=0;r<m;r++)argD[r]=kk_[r]; }
  if(W<0) violW++;
  if(W<minW) minW=W;
  if(n<=2){ nle2++; if(aq>1) violN2++; }
  // hierarchy identity: deficit_slack = C_slack + (e-q)*Sigma + (e-1)*rho
  long long deficitSlack = (long long)e*(Sigma + D + rho) - (long long)(m-e)*4;   // e*D_q - s*q, q=4
  if(deficitSlack != slack + (long long)(e-4)*Sigma + (long long)(e-1)*rho) failImpHier++;
  if(e>=4 && deficitSlack < 0) violDef++;    // (C) => deficit when e>=q
  cnt++;
}
void dfs(int r){
  if(r==m){ leaf(); return; }
  for(int v=1;v<=4;v++){
    bool ok=true;
    for(int i=1;i<r&&ok;i++) if(i+r>=m){ if(kk_[i]+v+1<kk_[i+r-m]) ok=false; }
    if(ok&&2*r>=m&&2*r-m>=1&&2*r-m<r){ if(2*v+1<kk_[2*r-m]) ok=false; }
    if(ok) for(int i=1;i<r&&ok;i++){ int j=r-i; if(j>=1&&j<r&&j>=i){ if(kk_[i]+kk_[j]<v) ok=false; } }
    if(!ok) continue;
    kk_[r]=v; dfs(r+1);
  }
}
int main(int argc,char**argv){
  m=atoi(argv[1]);
  dfs(1);
  printf("m=%2d  semigroups(q=4)=%10lld  id_fail=%lld  viol_C=%lld  viol_Cprime=%lld  W<0:%lld  n<=2:%lld alpha_q>1:%lld  hier_fail=%lld  deficit<0:%lld  minSlack=%lld  minDiff=%lld  minW=%lld\n",
         m,cnt,failID,violC,violC2,violW,nle2,violN2,failImpHier,violDef,minSlack,minDiff,minW);
  if(failID||violC||violC2||violW||violN2||failImpHier||violDef) { printf("FAILURE\n"); return 1; }
  return 0;
}
