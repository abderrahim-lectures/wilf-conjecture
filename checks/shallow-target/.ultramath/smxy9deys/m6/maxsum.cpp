// For fixed (a,m): maximise alpha_4 = |{s in [1,m) : s = a_i+a_j (i<=j), s not in A}|
// over A subset [1,m-1], |A|=a.  Backtracking with pruning.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int a,m;
int A[20]; bool inA[256], inSum[256];
int bestCnt=-1, bestA[20];
long long nodes=0;
inline int remaining_pairs(int idx){ // pairs still addable if we pick a-idx more elements from idx..a-1
  // each new element at position t adds at most t+1 new sums (including its double)
  int s=0; for(int t=idx;t<a;t++) s+=t+1; return s;
}
void rec(int idx,int start,int cnt){
  nodes++;
  if(cnt + remaining_pairs(idx) <= bestCnt) return;
  if(idx==a){ if(cnt>bestCnt){bestCnt=cnt; for(int i=0;i<a;i++) bestA[i]=A[i];} return; }
  for(int v=start; v<m; v++){
    if(inA[v]) continue;
    // quick bound: adding v now gives at most idx+1 new sums
    if(cnt + (idx+1) + remaining_pairs(idx+1) <= bestCnt) break; // no: v grows, might still... do not break, continue
    // apply
    int wasSum = inSum[v];
    int added[64]; int na=0;
    int newcnt = cnt - (wasSum?1:0);
    if(wasSum) inSum[v]=false; // temporarily treat v as "in A" (not counted)
    bool ok=true;
    for(int i=0;i<idx && ok;i++){
      int s=A[i]+v; if(s>=m) continue;
      if(inSum[s]) continue;
      if(inA[s] || s==v) { continue; } // sum lands in A or in v: not counted
      inSum[s]=true; added[na++]=s; newcnt++;
    }
    if(ok){
      int s=2*v; if(s<m && !inSum[s] && !inA[s]){ inSum[s]=true; added[na++]=s; newcnt++; }
    }
    inA[v]=true; A[idx]=v;
    rec(idx+1,v+1,newcnt);
    inA[v]=false;
    for(int i=0;i<na;i++) inSum[added[i]]=false;
    if(wasSum) inSum[v]=true;
  }
}
int main(int argc,char**argv){
  a=atoi(argv[1]); m=atoi(argv[2]);
  for(int i=0;i<m;i++){inA[i]=false;inSum[i]=false;}
  rec(0,1,0);
  long long slack = (long long)a*m + 4LL*a - (long long)bestCnt*(a+4);
  printf("a=%d m=%d maxAlpha4=%d slack=%lld A=",a,m,bestCnt,slack);
  for(int i=0;i<a;i++) printf("%d,",bestA[i]); printf("  nodes=%lld\n",nodes);
  return 0;
}
