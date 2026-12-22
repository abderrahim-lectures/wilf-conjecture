// Test the alternative reading D_alt = m - e = s in criterion (C):
// q*alpha_q <= e*(m-e) + q*(n-1) + rho  versus the verified reading D = sum (q-1-i) alpha_i.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include "lib_inv.h"
using namespace std;
int m,Q; int kk_[64];
long long cnt=0, violAlt=0, violOrig=0, minAlt=(1LL<<60);
int argA[64];
void leaf(){
  vector<int> k(kk_, kk_+m);
  Inv inv; long long s=slack_of(k,&inv);
  if(inv.q<4) return;
  cnt++;
  long long q=inv.q;
  long long Dalt = inv.m - inv.e; // = s
  long long slackAlt = (long long)inv.e*Dalt + q*(inv.n-1) + inv.rho - q*inv.aq;
  if(slackAlt<0){ violAlt++; if(violAlt<=5){ printf("VIOL_ALT q=%d m=%d rho=%d e=%d n=%d D=%d aq=%d slackAlt=%lld k=",inv.q,m,inv.rho,inv.e,inv.n,inv.D,inv.aq,slackAlt); for(int r=1;r<m;r++)printf("%d,",kk_[r]); printf("\n"); } }
  if(s<0) violOrig++;
  if(slackAlt<minAlt){ minAlt=slackAlt; for(int r=0;r<m;r++) argA[r]=kk_[r]; }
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
  printf("m=%d Q=%d count=%lld violOrig=%lld violAlt=%lld minAlt=%lld argmin k=",m,Q,cnt,violOrig,violAlt,minAlt);
  for(int r=1;r<m;r++)printf("%d,",argA[r]); printf("\n");
  return 0;
}
