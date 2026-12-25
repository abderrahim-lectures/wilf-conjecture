// Random exact leaf evaluator scanner for K=13 concentrated depth-4 realizations
// (small m). Uses only exact integer operations identical to definition.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
    int K=argc>1?atoi(argv[1]):13;
    int m_lo=argc>2?atoi(argv[2]):24, m_hi=argc>3?atoi(argv[3]):40;
    long long tries=argc>4?atoll(argv[4]):100000;
    unsigned seed=argc>5?(unsigned)atoll(argv[5]):12345;
    mt19937_64 rng(seed);
    static unsigned char lev[4096];
    for(int m=m_lo;m<=m_hi;m++){
      for(int rho=0; rho<=min(6,m-(K+2)); rho++){
        int tau=m-rho, maxel=tau-2;
        if(maxel<K) continue;
        for(long long t=0;t<tries;t++){
          // sample K distinct from 1..maxel
          static int perm[4096]; for(int i=0;i<maxel;i++) perm[i]=i+1;
          for(int i=0;i<K;i++){ int j=i+(int)(rng()%(maxel-i)); swap(perm[i],perm[j]); }
          int d[16]; for(int i=0;i<K;i++) d[i]=perm[i]; sort(d,d+K);
          for(int i=0;i<m;i++) lev[i]=99; lev[rho%m]=0;
          for(int i=0;i<K;i++){ int s=d[i]; int j=1+(s+rho)/m; if(j<=4){ int idx=(s+rho)%m; if(j<lev[idx]) lev[idx]=j; } }
          for(int i=0;i<K;i++) for(int j=i;j<K;j++){ int s=d[i]+d[j]; int lv=2+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
          for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int l=j;l<K;l++){ int s=d[i]+d[j]+d[l]; int lv=3+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
          for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int l=j;l<K;l++) for(int q=l;q<K;q++){ int s=d[i]+d[j]+d[l]+d[q]; int lv=4+(s+rho)/m; if(lv<=4){ int idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=lv; } }
          if(lev[m-1]<=3) continue;
          int a2=0,a3=0,a4=0,p4=0;
          for(int r=0;r<m;r++){ int j=lev[r]; if(j==2)a2++; else if(j==3)a3++; else if(j==4)a4++; else if(j>4)p4++; }
          if(m!=(K+1)+a2+a3+a4+p4){ fprintf(stderr,"id fail\n"); return 3; }
          printf("VALID K=%d m=%d rho=%d a2=%d a3=%d a4=%d p4=%d def=%d D=(",K,m,rho,a2,a3,a4,p4, 3*(K+1)*K+(K+1)*K*(K-1)/6 + (2*K-2)*a2+(K-3)*a3-4*a4);
          for(int i=0;i<K;i++) printf("%d%s",d[i],i+1<K?",":"");
          printf(")\n"); fflush(stdout);
          return 0;
        }
      }
    }
    printf("NONE K=%d m=%d..%d tries=%lld\n",K,m_lo,m_hi,tries);
    return 0;
}
