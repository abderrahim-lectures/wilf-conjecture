// check_box.cpp -- exact check of (C), (C') and the completion profile identity over a
// Kunz box: all valid Kunz vectors k_1..k_{m-1} with 1 <= k_r <= Q, restricted to depth q>=4.
// Exact integer arithmetic only.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int m,Q; int kk_[64];
long long cnt=0, failID=0, violC=0, violC2=0, violW=0, violN2=0, nle2=0, failImpHier=0, violDef=0;
long long minSlack=(1LL<<60), minDiff=(1LL<<60);
inline void leaf(){
  int maxk=0; for(int r=1;r<m;r++) maxk=max(maxk,kk_[r]);
  if(maxk<4) return;
  int rmax=0; for(int r=1;r<m;r++) if(kk_[r]==maxk) rmax=r;
  int q=maxk, rho=m-1-rmax;
  int w[64]; int maxw=0;
  for(int r=0;r<m;r++){ w[r]=(r==0)?0:kk_[r]*m+r; if(w[r]>maxw)maxw=w[r]; }
  int c=maxw-m+1;
  if((c+m-1)/m!=q) { printf("q mismatch\n"); exit(1); }
  if(q*m-c != rho) { printf("rho mismatch\n"); exit(1); }
  bool dec[64]; for(int r=0;r<m;r++) dec[r]=false;
  for(int a=1;a<m;a++){ if(w[a]+w[a]>maxw) break;
    for(int b=a;b<m;b++){ int s=w[a]+w[b]; if(s>maxw) break; int r=s%m; if(w[r]==s) dec[r]=true; }
  }
  int e=1,pq=0;
  vector<int> alpha(q+1,0); alpha[0]=1;
  for(int r=1;r<m;r++){
    int lev=kk_[r]+(r>rmax?1:0);
    if(lev<q) alpha[lev]++; else if(lev==q && dec[r]) alpha[q]++;
    if(!dec[r]){ e++; if(lev==q) pq++; }
  }
  int n=e-pq;
  int Sigma=0,D=0;
  for(int j=1;j<=q-1;j++) Sigma+=alpha[j];
  for(int j=1;j<=q-2;j++) D+=(q-1-j)*alpha[j];
  int g=0; for(int r=1;r<m;r++) g+=kk_[r];
  int L=c-g;
  if(L!=q+Sigma+D){ printf("L identity failure\n"); exit(1); }
  if(m!=1+Sigma+alpha[q]+pq){ printf("m identity failure\n"); exit(1); }
  long long W=(long long)e*L-c;
  long long slack=(long long)e*D+(long long)q*(n-1)+rho-(long long)q*alpha[q];
  long long Wrhs=(long long)(e-q)*Sigma+(long long)e*D+(long long)q*(n-1-alpha[q])+rho;
  if(W!=Wrhs) failID++;
  if(W!=(long long)(e-q)*Sigma+slack) failID++;
  if(W<0) violW++;
  if(slack<0) violC++;
  if(slack<minSlack) minSlack=slack;
  long long diff=(long long)alpha[q]-(D+n-1+rho/q);
  if(diff>0) violC2++;
  if(diff<minDiff) minDiff=diff;
  if(n<=2){ nle2++; if(alpha[q]>1) violN2++; }
  // hierarchy identity: deficit_slack = C_slack + (e-q)*Sigma + (e-1)*rho
  long long deficitSlack = (long long)e*(Sigma + D + rho) - (long long)(m-e)*(long long)q;
  if(deficitSlack != slack + (long long)(e-q)*Sigma + (long long)(e-1)*rho) failImpHier++;
  if(e>=q && deficitSlack < 0) violDef++;
  cnt++;
}
void dfs(int r){
  if(r==m){ leaf(); return; }
  for(int v=1;v<=Q;v++){
    bool ok=true;
    for(int i=1;i<r&&ok;i++) if(i+r>=m){ if(kk_[i]+v+1<kk_[i+r-m]) ok=false; }
    if(ok&&2*r>=m&&2*r-m>=1&&2*r-m<r){ if(2*v+1<kk_[2*r-m]) ok=false; }
    if(ok) for(int i=1;i<r&&ok;i++){ int j=r-i; if(j>=1&&j<r&&j>=i){ if(kk_[i]+kk_[j]<v) ok=false; } }
    if(!ok) continue;
    kk_[r]=v; dfs(r+1);
  }
}
int main(int argc,char**argv){
  m=atoi(argv[1]); Q=atoi(argv[2]);
  dfs(1);
  printf("box m=%2d Q=%d  q>=4 count=%9lld  id_fail=%lld  viol_C=%lld  viol_Cprime=%lld  W<0:%lld  n<=2:%lld alpha_q>1:%lld  hier_fail=%lld  deficit<0:%lld  minSlack=%lld  minDiff=%lld\n",
     m,Q,cnt,failID,violC,violC2,violW,nle2,violN2,failImpHier,violDef,minSlack,minDiff);
  if(failID||violC||violC2||violW||violN2||failImpHier||violDef){ printf("FAILURE\n"); return 1; }
  return 0;
}
