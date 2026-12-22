#include <bits/stdc++.h>
using namespace std;
int m,rho,tau; int K=9;
long long cnt[100][100][100][20]; // a2,a3,a4,p4 safe up to? use map
map<array<int,4>, long long> mp;
int curget[10];
void eval(){
    int T=2*m-rho;
    // conductor: tau-1 not in Delta, D2, D3
    for(int i=0;i<9;i++) if(curget[i]==tau-1) return;
    for(int i=0;i<9;i++) for(int j=i;j<9;j++) if(curget[i]+curget[j]==tau-1) return;
    for(int i=0;i<9;i++) for(int j=i;j<9;j++) for(int l=j;l<9;l++) if(curget[i]+curget[j]+curget[l]==tau-1) return;
    static unsigned char lev[256];
    for(int i=0;i<m;i++) lev[i]=99;
    lev[(rho)%m]=0;
    for(int i=0;i<9;i++){ int s=curget[i]; int j=1+(s+rho)/m; if(j<=4){ int idx=(s+rho)%m; if(j<lev[idx]) lev[idx]=j; } }
    for(int i=0;i<9;i++) for(int j=i;j<9;j++){ int s=curget[i]+curget[j]; int lv=2+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
    for(int i=0;i<9;i++) for(int j=i;j<9;j++) for(int l=j;l<9;l++){ int s=curget[i]+curget[j]+curget[l]; int lv=3+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
    for(int i=0;i<9;i++) for(int j=i;j<9;j++) for(int l=j;l<9;l++) for(int q=l;q<9;q++){ int s=curget[i]+curget[j]+curget[l]+curget[q]; int lv=4+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
    if(lev[m-1]<=3) return;
    int a2=0,a3=0,a4=0,p4=0;
    for(int r=0;r<m;r++){ int j=lev[r]; if(j==2)a2++; else if(j==3)a3++; else if(j==4)a4++; else if(j>4)p4++; }
    mp[{a2,a3,a4,p4}]++;
}
void rec(int start,int depth){
    if(depth==9){ eval(); return; }
    int maxv=tau-2-(8-depth);
    for(int v=start; v<=maxv; v++){ curget[depth]=v; rec(v+1,depth+1); }
}
int main(int argc,char**argv){
    m=atoi(argv[1]); rho=atoi(argv[2]); tau=m-rho;
    rec(1,0);
    for(auto &kv: mp){
        auto k=kv.first;
        // infer m from signature and check
        int mcheck=10+k[0]+k[1]+k[2]+k[3];
        if(mcheck!=m){ fprintf(stderr,"MISMATCH m=%d k=(%d,%d,%d,%d) mcheck=%d\n",m,k[0],k[1],k[2],k[3],mcheck); continue; }
        printf("%d %d %d %d %d %lld\n",k[0],k[1],k[2],rho,k[3],kv.second);
    }
    return 0;
}
