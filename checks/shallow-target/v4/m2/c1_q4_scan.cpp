// Exact exhaustive q=4 Kunz scanner for C1: e*D_q >= s*q.
// All arithmetic is exact 64-bit integer arithmetic; no floating point.
// Usage: ./c1_q4_scan m
// Enumerates all valid proper Kunz vectors k_1..k_{m-1} in {1,2,3,4}
// with max_r k_r = 4 (equivalently q=4), recomputes all invariants from
// the Apéry list w_r = r + m k_r, verifies the exact identities
//   D_q = Delta + rho,  W = e|L| - c,  C1slack = W + (e-1)rho,
//   D_q >= q and Delta >= q-1 for s >= 2,
// and reports C1 violations / equalities and open-regime (s>=2, e<s,
// e>=5, m>3e) statistics including the new sufficient band
//   rho>=1 and e*(q-1+rho) >= s*q.
#include <cstdio>
#include <cstdlib>
#include <climits>
using namespace std;
int m; int kk[64];
long long cnt=0, violC1=0, eqC1=0, eqT=0, eqE2=0, eqOther=0;
long long violDqGeQ=0, violDeltaGeQm1=0;
long long openCnt=0, openViol=0, openEq=0, openBand=0, openEqOther=0;
long long minSlack=LLONG_MAX, minOpenSlack=LLONG_MAX, minOpenDq=LLONG_MAX;
int argMin[64], argOpen[64];
inline void leaf(){
    int rmax=0; for(int r=1;r<m;r++) if(kk[r]==4) rmax=r;
    if(rmax==0) return; // q<4
    int rho=m-1-rmax;
    int w[64]; int maxw=0;
    for(int r=1;r<m;r++){ w[r]=r+kk[r]*m; if(w[r]>maxw)maxw=w[r]; }
    int c=maxw-m+1;
    if((c+m-1)/m!=4){ printf("q mismatch\n"); exit(2); }
    bool dec[64]; for(int r=0;r<m;r++) dec[r]=false;
    for(int a=1;a<m;a++){ if(w[a]+w[a]>maxw) break;
        for(int b=a;b<m;b++){ int ss=w[a]+w[b]; if(ss>maxw) break; int r=ss%m; if(w[r]==ss) dec[r]=true; }
    }
    int s=0,e=1; for(int r=1;r<m;r++){ if(dec[r]) s++; else e++; }
    long long Dq=0,g=0; for(int r=1;r<m;r++){ Dq += 4-kk[r]; g+=kk[r]; }
    long long L=c-g, Delta=L-4;
    long long slack=(long long)e*Dq-(long long)s*4;
    if(Dq!=Delta+rho){ printf("Dq identity fail\n"); exit(2); }
    long long W=(long long)e*L-c;
    if(slack!=W+(long long)(e-1)*rho){ printf("C1 identity fail\n"); exit(2); }
    if(slack!=(long long)e*L-(long long)4*m+(long long)e*rho){ printf("C1 identity2 fail\n"); exit(2); }
    if(s>=2){ if(Dq<4) violDqGeQ++; if(Delta<3) violDeltaGeQm1++; }
    cnt++;
    if(slack<minSlack){ minSlack=slack; for(int r=1;r<m;r++) argMin[r]=kk[r]; }
    if(slack<0) violC1++;
    if(slack==0){
        eqC1++;
        if(s==0 && Dq==0) eqT++;
        else if(e==2 && rho==0) eqE2++;
        else eqOther++;
    }
    bool isOpen=(s>=2 && e<s && e>=5 && m>3*e);
    if(isOpen){
        openCnt++;
        if(slack<0) openViol++;
        if(Dq<minOpenDq) minOpenDq=Dq;
        if(slack<minOpenSlack){ minOpenSlack=slack; for(int r=1;r<m;r++) argOpen[r]=kk[r]; }
        if(slack==0){ openEq++; if(!(e==2&&rho==0)) openEqOther++; }
        if(rho>=1 && (long long)e*(3+rho)>=(long long)s*4) openBand++;
    }
}
void dfs(int r){
    if(r==m){ leaf(); return; }
    for(int v=1;v<=4;v++){
        bool ok=true;
        for(int i=1;i<r&&ok;i++) if(i+r>=m){ if(kk[i]+v+1<kk[i+r-m]) ok=false; }
        if(ok && 2*r>=m && 2*r-m>=1 && 2*r-m<r){ if(2*v+1<kk[2*r-m]) ok=false; }
        if(ok) for(int i=1;i<r&&ok;i++){ int j=r-i; if(j>=1&&j<r&&j>=i){ if(kk[i]+kk[j]<v) ok=false; } }
        if(!ok) continue;
        kk[r]=v; dfs(r+1);
    }
    kk[r]=0;
}
int main(int argc,char**argv){
    if(argc<2){ printf("usage: %s m\n",argv[0]); return 2; }
    m=atoi(argv[1]);
    dfs(1);
    printf("m=%d q4_rows=%lld C1_viol=%lld C1_eq=%lld eq_T=%lld eq_e2rho0=%lld eq_other=%lld minSlack=%lld argmin=",
        m,cnt,violC1,eqC1,eqT,eqE2,eqOther,minSlack);
    for(int r=1;r<m;r++) printf("%d%s",argMin[r],r+1==m?"\n":",");
    printf("BOUNDS viol_Dq_ge_q=%lld viol_Delta_ge_qm1=%lld\n",violDqGeQ,violDeltaGeQm1);
    printf("OPEN total=%lld viol=%lld eq=%lld eq_other=%lld band=%lld minSlack=%lld minDq=%lld argmin=",
        openCnt,openViol,openEq,openEqOther,openBand,minOpenSlack,minOpenDq);
    for(int r=1;r<m;r++) printf("%d%s",argOpen[r],r+1==m?"\n":",");
    return 0;
}
