// Random exact tests on Kunz vectors with entries in {2,3,4} (always valid) and in {1..4} (rejection),
// for large m; checks (C), (C') and the deficit inequality.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
#include "lib_inv.h"
using namespace std;
int main(int argc,char**argv){
  int trials=atoi(argv[1]); int seed=argc>2?atoi(argv[2]):1; int mmax=argc>3?atoi(argv[3]):50;
  int mode=argc>4?atoi(argv[4]):0; // 0: {2,3,4}, 1: {1..4} rejection
  mt19937_64 rng(seed);
  long long tested=0, valid=0, violC=0, violCp=0, violDef=0, minSlack=(1LL<<60), minDiff=(1LL<<60), minDef=(1LL<<60);
  int argm=0, argq=0;
  for(int tr=0;tr<trials;tr++){
    int m = 4 + (int)(rng()%(mmax-3));
    vector<int> k(m,0);
    if(mode==0){ for(int r=1;r<m;r++){ int u=rng()%3; k[r]=2+u; } }
    else { for(int r=1;r<m;r++) k[r]=1+(int)(rng()%4); if(!kunz_valid(k)) continue; }
    if(mode==0 && !kunz_valid(k)) { printf("unexpected invalid\n"); return 1; }
    valid++;
    Inv inv; long long s=slack_of(k,&inv);
    if(inv.q<4) continue;
    tested++;
    long long diff=(long long)inv.aq - (inv.D+inv.n-1+inv.rho/inv.q);
    long long defq=(long long)inv.e*(inv.absL-inv.q+inv.rho) - (long long)(inv.m-inv.e)*inv.q;
    if(s<0){ violC++; if(violC<4) printf("VIOLC m=%d q=%d rho=%d n=%d e=%d D=%d aq=%d slack=%lld\n",m,inv.q,inv.rho,inv.n,inv.e,inv.D,inv.aq,s); }
    if(diff>0){ violCp++; if(violCp<4) printf("VIOLCp m=%d q=%d rho=%d n=%d e=%d D=%d aq=%d diff=%lld\n",m,inv.q,inv.rho,inv.n,inv.e,inv.D,inv.aq,diff); }
    if(defq<0){ violDef++; if(violDef<4) printf("VIOLDEF m=%d q=%d rho=%d n=%d e=%d D=%d aq=%d defq=%lld\n",m,inv.q,inv.rho,inv.n,inv.e,inv.D,inv.aq,defq); }
    if(s<minSlack){minSlack=s; argm=m; argq=inv.q;}
    if(diff<minDiff) minDiff=diff;
    if(defq<minDef) minDef=defq;
  }
  printf("mode=%d valid=%lld tested=%lld violC=%lld violCp=%lld violDef=%lld minSlack=%lld (m=%d q=%d) minDiff=%lld minDef=%lld\n",mode,valid,tested,violC,violCp,violDef,minSlack,argm,argq,minDiff,minDef);
  return 0;
}
