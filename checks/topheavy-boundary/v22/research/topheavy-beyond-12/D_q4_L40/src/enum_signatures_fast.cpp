// Fast exact C++ mirror of enum_signatures.py (general q, identical order/format).
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
static int Q, M;
static int av[16];
static i64 Phi(int q,int n){ i64 r=1; for(int i=1;i<=q-1;i++){ r = r*(n+q-1-i)/i; } return (i64)n*n - r; }
static i64 floordiv(i64 a,i64 b){ // b>0, Python //
  i64 q=a/b, r=a%b; if(r!=0 && ((r<0)!=(b<0))) q--; return q;
}
static i64 ceildiv(i64 a,i64 b){ return -floordiv(-a,b); }
static i64 caps_q(int i,int rho,int m,const int*a){
  int Lm=rho, L0=m, Lp=max(0,m-rho-1);
  i64 tot=0;
  for(int kap=-1;kap<=1;kap++){
    i64 s=0;
    for(int j=1;j<Q;j++){
      int k=i-kap-j;
      if(k<j || k>Q-1 || k<1) continue;
      if(kap==-1 && (j==1 || k==1)) continue;
      i64 x=a[j], y=a[k];
      s += (j==k ? x*(x+1)/2 : x*y);
    }
    if(s==0) continue;
    int ln = kap==-1 ? Lm : (kap==0 ? L0 : Lp);
    tot += min((i64)ln, s);
  }
  return tot;
}
static FILE*out=nullptr; static long long rowcount=0;
static void emit(int L,const int*a,const int*p2,int n,int D,int delta,int alpha,int p,int m,int e,int rho){
  fprintf(out,"%d",L);
  for(int i=1;i<Q;i++) fprintf(out," %d",a[i]);
  for(int i=2;i<Q;i++) fprintf(out," %d",p2[i]);
  fprintf(out," %d %d %d %d %d %d %d %d 0 0\n",n,D,delta,alpha,p,m,e,rho);
  rowcount++;
}
static void process_alpha(int L,int* a){
  int H=1; for(int i=1;i<Q;i++) H+=a[i];
  int delta=0; for(int i=1;i<Q-1;i++) delta+=(Q-1-i)*a[i];
  if(delta < Q/2 - 1) return;
  int p2[16]={0};
  function<void(int)> gen_p = [&](int i){
    if(i==Q){
      int n=a[1]+1; for(int t=2;t<Q;t++) n+=p2[t];
      if(n<5) return;
      int D=0; for(int t=2;t<Q;t++) D+=a[t]-p2[t];
      i64 raw=0;
      for(int j=1;j<Q;j++) for(int k=j;k<Q;k++)
        if(abs(j+k-Q)<=1) raw += (j==k ? (i64)a[j]*(a[j]+1)/2 : (i64)a[j]*a[k]);
      if(raw==0) return;
      for(int alpha=1; alpha<=raw; alpha++){
        if((i64)alpha*(Q+delta) <= (i64)(n-1)*H) continue;
        i64 A0=(i64)(Q-n)*D + (i64)Q*alpha - (i64)n*(n-1+delta);
        i64 B0=(i64)(Q-1)*D - (i64)(n+alpha)*delta;
        i64 pmax1=floordiv(A0-1, H+delta-1);
        i64 pmax2=floordiv(A0-B0-1, H-1);
        i64 num=B0-H-alpha+1;
        i64 pmin=max((i64)0, ceildiv(num, delta+1));
        i64 pmax3=floordiv((i64)H+alpha-3*n-1, 2);
        i64 pmax=min(pmax1, min(pmax2, pmax3));
        if(pmin>pmax) continue;
        for(i64 pp=pmin; pp<=pmax; pp++){
          int p=(int)pp;
          int m=H+alpha+p; int e=n+p;
          if(m<20 || 3*e>=m) continue;
          i64 A=A0 - (i64)p*(H+delta-1);
          i64 B=B0 - (i64)p*delta;
          i64 lo=max((i64)0,B); i64 hi=min(A-1, (i64)m-1); hi=min(hi,(i64)m-2);
          if(lo>hi) continue;
          lo=max(lo, A0+Phi(Q,n));
          if(lo>hi) continue;
          int nT=n-p2[Q-1];
          if(nT<2) continue;
          int pT=p2[Q-1]+p+alpha;
          lo=max(lo, B + (i64)pT*delta + Phi(Q-1,nT));
          if(lo>hi) continue;
          for(i64 rho=lo; rho<=hi; rho++){
            int rstar=m-1-(int)rho;
            if(a[1]>rstar) continue;
            bool ok=true;
            for(int i2=2;i2<=Q;i2++){
              i64 cap=caps_q(i2,(int)rho,m,a);
              if(i2<Q){ if(a[i2]-p2[i2] > cap){ ok=false; break; } }
              else { if(alpha > cap){ ok=false; break; } }
            }
            if(!ok) continue;
            emit(L,a,p2,n,D,delta,alpha,p,m,e,(int)rho);
          }
        }
      }
      return;
    }
    for(int v=0; v<=a[i]; v++){ p2[i]=v; gen_p(i+1); }
  };
  gen_p(2);
}
static void gen_alpha(int i,int rem,int L,int*a){
  if(i==Q){
    if(rem==0) process_alpha(L,a);
    return;
  }
  int w=Q-i;
  for(int v=0; v<=rem/w; v++){
    a[i]=v; gen_alpha(i+1, rem-v*w, L, a);
  }
  a[i]=0;
}
int main(int argc,char**argv){
  if(argc!=4){ fprintf(stderr,"usage: enum_signatures_fast q L out\n"); return 2; }
  Q=atoi(argv[1]); int L=atoi(argv[2]);
  out=fopen(argv[3],"w");
  int a[16]={0};
  gen_alpha(1, L-Q, L, a);
  fclose(out);
  printf("q=%d L=%d rows=%lld\n",Q,L,rowcount);
  return 0;
}
