// Independent small K=12 brute control enumerator.
// Enumerates all 12-element Delta subsets of [1,tau-2] satisfying the
// conductor condition tau-1 not in Delta u 2Delta u 3Delta (same necessary
// condition as the exact search), computes the exact leaf signature
// (a2,a3,a4,p4) from level definitions at (m=tau+rho, rho), and prints
// signature counts. No pruning from signature bounds or allow tuples.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int K=12, tau_,m_,rho_;
int cur[16];
ll leaves=0, valid=0;
map<tuple<int,int,int,int>, ll> sigcnt;
map<tuple<int,int,int,int>, vector<int>> example;

bool can_add(int k,int v){
    if(v==tau_-1) return false;
    // new pair sums
    if(2*v==tau_-1) return false;
    for(int i=0;i<k;i++) if(v+cur[i]==tau_-1) return false;
    // new triple sums
    if(3*v==tau_-1) return false;
    for(int i=0;i<k;i++) if(2*v+cur[i]==tau_-1) return false;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) if(v+cur[i]+cur[j]==tau_-1) return false;
    return true;
}
void evaluate(){
    leaves++;
    static unsigned char lev[1024];
    for(int r=0;r<m_;r++) lev[r]=99;
    lev[rho_%m_]=0;
    for(int i=0;i<K;i++){ int s=cur[i]; int j=1+(s+rho_)/m_; if(j<=4){int idx=(s+rho_)%m_; if(j<lev[idx]) lev[idx]=j;} }
    for(int i=0;i<K;i++) for(int j=i;j<K;j++){ int s=cur[i]+cur[j]; int lv=2+(s+rho_)/m_; if(lv<=4){int idx=(s+rho_)%m_; if(lv<lev[idx]) lev[idx]=lv;} }
    for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int l=j;l<K;l++){ int s=cur[i]+cur[j]+cur[l]; int lv=3+(s+rho_)/m_; if(lv<=4){int idx=(s+rho_)%m_; if(lv<lev[idx]) lev[idx]=lv;} }
    for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int l=j;l<K;l++) for(int q=l;q<K;q++){ int s=cur[i]+cur[j]+cur[l]+cur[q]; int lv=4+(s+rho_)/m_; if(lv<=4){int idx=(s+rho_)%m_; if(lv<lev[idx]) lev[idx]=lv;} }
    int a2=0,a3=0,a4=0,p4=0;
    for(int r=0;r<m_;r++){ int j=lev[r]; if(j==2)a2++; else if(j==3)a3++; else if(j==4)a4++; else if(j>4)p4++; }
    if(1+K+a2+a3+a4+p4!=m_){ fprintf(stderr,"sum mismatch\n"); exit(1); }
    auto key=make_tuple(a2,a3,a4,p4);
    sigcnt[key]++; valid++;
    if(!example.count(key)) example[key]=vector<int>(cur,cur+K);
}
void dfs(int k){
    if(k==K){ evaluate(); return; }
    int rem=K-k;
    int low=k?cur[k-1]+1:1;
    int high=tau_-2-(rem-1);
    for(int v=low;v<=high;v++){
        if(!can_add(k,v)) continue;
        cur[k]=v;
        dfs(k+1);
    }
}
int main(int argc,char**argv){
    tau_=argc>1?atoi(argv[1]):28;
    rho_=argc>2?atoi(argv[2]):1;
    m_=tau_+rho_;
    dfs(0);
    printf("tau=%d rho=%d m=%d leaves=%lld valid=%lld nsigs=%zu\n",tau_,rho_,m_,leaves,valid,sigcnt.size());
    for(auto &kv:sigcnt){
        int a2,a3,a4,p4; tie(a2,a3,a4,p4)=kv.first;
        printf("SIG %d %d %d %d count=%lld example=",a2,a3,a4,p4,kv.second);
        for(int i=0;i<K;i++) printf("%d%s",example[kv.first][i],i+1<K?",":"\n");
    }
    return 0;
}
