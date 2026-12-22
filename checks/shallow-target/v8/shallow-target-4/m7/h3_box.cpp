// Exact finite box check for the h=3 profile theorem.
// Enumerates m<=MAXM, 0<=rho<=m-2, 4<=q<=MAXQ, H={a<b<c}, and all deficits
// 1<=d_r<=b_r-1.  Uses the exact profile criterion (proved in report.md)
// w_{i+j mod m}=w_i+w_j  <=>  d_i+d_j-d_{target}=q+floor((u_i+u_j-rho)/m).
// All arithmetic is exact integer arithmetic; no floating point is used.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int MAXM=argc>1?atoi(argv[1]):21;
  int MAXQ=argc>2?atoi(argv[2]):9;
  long long profiles=0, cand_le0=0, valid_le0=0, valid_region_viol=0;
  long long total_valid_checked=0;
  long long minF=LLONG_MAX; int minT=-1,minAlpha=-1,minm=-1,minq=-1,minrho=-1;
  vector<array<int,12>> examples;
  for(int m=4;m<=MAXM;m++) for(int rho=0;rho<=m-2;rho++){
    int r0=m-1-rho;
    for(int q=4;q<=MAXQ;q++){
      for(int a=1;a<m;a++) for(int b=a+1;b<m;b++) for(int c=b+1;c<m;c++){
        int H[3]={a,b,c};
        int br[3],u[3];
        for(int t=0;t<3;t++){ br[t]=(H[t]<=r0? q:q-1); u[t]=(H[t]+rho)%m; }
        int dmax[3]; bool skip=false;
        for(int t=0;t<3;t++){ dmax[t]=br[t]-1; if(dmax[t]<1) skip=true; }
        if(skip) continue;
        int kap[3][3],tr[3][3],tgtidx[3][3];
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
          int num=u[i]+u[j]-rho;
          kap[i][j]= num>=0? num/m : -((-num+m-1)/m);
          int r=(H[i]+H[j])%m; tr[i][j]=r; tgtidx[i][j]=-1;
          for(int t=0;t<3;t++) if(H[t]==r) tgtidx[i][j]=t;
        }
        for(int x=1;x<=dmax[0];x++)for(int y=1;y<=dmax[1];y++)for(int z=1;z<=dmax[2];z++){
          int d[3]={x,y,z};
          bool Tset[3]={false,false,false}; int Qmask=0;
          for(int i=0;i<3;i++)for(int j=i;j<3;j++){
            int r=tr[i][j]; if(r==0) continue;
            int ti=tgtidx[i][j]; int dr=(ti>=0? d[ti]:0);
            if(d[i]+d[j]-dr == q+kap[i][j]){
              if(ti>=0) Tset[ti]=true; else Qmask |= (1<<r);
            }
          }
          int T=(int)Tset[0]+Tset[1]+Tset[2];
          int alpha=__builtin_popcount(Qmask);
          int Delta=x+y+z; int n=4-T; int s=T+alpha; int pq=(m-4)-alpha;
          long long F=(long long)n*Delta - (long long)q*s + rho + pq;
          profiles++;
          bool in_region = (T<=1 && alpha>=3 && pq>=0);
          bool need_check = (F<=0) || (in_region && F<=20);
          if(!need_check) continue;
          // Exact Kunz validity test for the represented semigroup:
          // rho is consistent iff r0 not in H; k_r=b_r-d_r must be >=1 and satisfy Kunz inequalities.
          bool ok = (r0!=H[0] && r0!=H[1] && r0!=H[2]);
          int k[64],dres[64]; for(int r=0;r<m;r++){dres[r]=0;k[r]=0;}
          for(int t=0;t<3;t++) dres[H[t]]=d[t];
          for(int r=1;r<m&&ok;r++){ int bb=(r<=r0?q:q-1); k[r]=bb-dres[r]; if(k[r]<1) ok=false; }
          for(int i=1;i<m&&ok;i++) for(int j=i;j<m;j++){
            if(i+j<m){ if(k[i]+k[j]<k[i+j]) ok=false; }
            else if(i+j>m){ if(k[i]+k[j]+1<k[i+j-m]) ok=false; }
          }
          if(!ok) continue;
          total_valid_checked++;
          if(F<=0){
            cand_le0++;
            if(in_region) valid_region_viol++;
            valid_le0++;
            if(examples.size()<20) examples.push_back({m,q,rho,H[0],H[1],H[2],x,y,z,(int)F,T,alpha});
          }
          if(in_region && F<minF){
            minF=F; minT=T; minAlpha=alpha; minm=m; minq=q; minrho=rho;
          }
        }
      }
    }
  }
  printf("profiles=%lld valid_le0=%lld valid_region_viol=%lld total_valid_checked=%lld\n",
         profiles,valid_le0,valid_region_viol,total_valid_checked);
  printf("minF_region=%lld minT=%d minAlpha=%d at m=%d q=%d rho=%d\n",
         minF,minT,minAlpha,minm,minq,minrho);
  for(auto &e:examples)
    printf("LE0 m=%d q=%d rho=%d H=%d,%d,%d d=%d,%d,%d F=%d T=%d alpha=%d\n",
           e[0],e[1],e[2],e[3],e[4],e[5],e[6],e[7],e[8],e[9],e[10],e[11]);
  return 0;
}
