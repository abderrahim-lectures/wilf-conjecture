// Exact exhaustive Kunz-vector checker for member m6 (swarm smxyums1w).
// Boxes: 2<=m<=M1 with 1<=k_r<=K1, and optionally a second interval with K2.
// All arithmetic is exact 64-bit integer arithmetic; no floating point in any assertion.
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using u64 = unsigned long long;

struct Stats {
  long long rows=0;
  long long strict_fail=0, witness_pairs=0;
  long long id_fail=0;
  long long t0_rows=0, t0_bound_fail=0, t0_eq_rows=0, t0_eq_bad=0;
  long long kappa_bad=0, kappa_neg_viol=0, K_lower_viol=0;
  long long lb2_fail=0;
  long long target_viol=0;
  long long min_slack=LLONG_MAX;
  long long h5_elig=0, h5_min_slack=LLONG_MAX, h5_t0=0, h5_lb2_neg=0;
  long long h4_t0=0, dqm2_rho0_rows=0, dqm2_rho0_viol=0;
  long long total_dec=0;
  u64 hash=1469598103934665603ULL;
};

int m,Kmax;
vector<int> kk;
Stats st;

static inline void mix(u64 &h, u64 x){
  h ^= x + 0x9e3779b97f4a7c15ULL + (h<<6) + (h>>2);
}

void process(){
  vector<i64> w(m,0);
  for(int r=1;r<m;r++) w[r]=(i64)r+(i64)m*kk[r];
  i64 mx=0; for(int r=1;r<m;r++) mx=max(mx,w[r]);
  i64 c=mx-m+1;
  int q=0; for(int r=1;r<m;r++) q=max(q,kk[r]);
  i64 rho=(i64)q*m-c;
  if(rho<0 || rho>m-2) { st.id_fail++; return; }
  vector<i64> d(m,0);
  i64 Delta=0;
  for(int r=1;r<m;r++){
    i64 b=(r<=m-1-(int)rho)? q : q-1;
    d[r]=b-kk[r];
    if(d[r]<0) st.id_fail++;
    Delta+=d[r];
  }
  vector<char> dec(m,0);
  vector<pair<int,int>> firstw(m,{-1,-1});
  vector<char> hasw(m,0);
  for(int a=1;a<m;a++) for(int b=a;b<m;b++){
    i64 val=w[a]+w[b];
    int r=(int)(val % m);
    if(r!=0 && w[r]==val){
      if(!hasw[r]){ hasw[r]=1; firstw[r]={a,b}; }
      dec[r]=1;
      st.witness_pairs++;
      i64 da=d[a], db=d[b], dr=d[r];
      if(da<dr+1 || db<dr+1) st.strict_fail++;
      i64 C=da+db-dr;
      bool okC = (C==q-1 || C==q || C==q+1);
      if(rho==0) okC = (C==q || C==q+1);
      if(!okC) st.strict_fail++;
    }
  }
  int e=1;
  for(int r=1;r<m;r++) if(!dec[r]) e++;
  int s=m-e;
  int decount=0; for(int r=1;r<m;r++) decount+=dec[r];
  if(decount!=s) st.id_fail++;
  st.total_dec+=decount;
  int pq=0;
  for(int r=1;r<m;r++){
    if(!dec[r] && d[r]==0) pq++;
    // level check
    i64 lev=(w[r]+rho)/m;
    if((lev==q) != (d[r]==0)) st.id_fail++;
  }
  i64 ell_direct=0;
  for(i64 x=0;x<c;x++){
    if(x>=w[(int)(x%m)]) ell_direct++;
  }
  i64 ell_formula=q+Delta;
  if(ell_direct!=ell_formula) st.id_fail++;
  int n=1;
  for(int r=1;r<m;r++) if(!dec[r] && w[r]<c) n++;
  i64 W0=(i64)n*ell_direct-(i64)q*(m-pq)+rho;
  i64 W=(i64)e*ell_direct-c;
  if(W!=W0+(i64)pq*Delta) st.id_fail++;
  int h=0,T=0,alpha=0;
  i64 D=0;
  for(int r=1;r<m;r++){
    if(d[r]>0){
      h++;
      D+=d[r]-1;
      if(dec[r]) T++;
    } else if(dec[r]) alpha++;
  }
  if(T+alpha!=s) st.id_fail++;
  if(1+h-T!=n) st.id_fail++;
  if(1+h+pq+alpha!=m) st.id_fail++;
  if(Delta-h!=D) st.id_fail++;
  // carry lemma on one chosen witness pair per decomposable target
  i64 Ksum=0; int aneg=0;
  i64 V_T=0;
  for(int r=1;r<m;r++){
    if(!dec[r]) continue;
    if(d[r]>0) V_T+=d[r];
    int a=firstw[r].first, b=firstw[r].second;
    i64 kap=d[a]+d[b]-d[r]-q;
    bool okkap = (kap>=-1 && kap<=1);
    if(rho==0 && kap<0) okkap=false;
    if(!okkap) st.kappa_bad++;
    Ksum+=kap;
    if(kap==-1){
      aneg++;
      i64 ur=((i64)r+rho)%m;
      if(rho<=0 || ur < (i64)m-rho || ur > m-1) st.kappa_neg_viol++;
    }
  }
  if(aneg>rho) st.kappa_neg_viol++;
  if(Ksum < -rho) st.K_lower_viol++;
  i64 sigma=W0+pq;
  if(sigma<0) st.target_viol++;
  if(sigma<st.min_slack) st.min_slack=sigma;
  // LB2
  i64 LB2 = (i64)n*h*(h+1)+(i64)n*V_T-(i64)s*((i64)T*q+2LL*n)+(i64)T*rho+(i64)(h+1)*pq;
  if((i64)(h+1)*sigma < LB2) st.lb2_fail++;
  // T=0 theorem check
  if(T==0){
    st.t0_rows++;
    i64 bound=(i64)n*(n-1)-2LL*s+pq;
    if(sigma<bound) st.t0_bound_fail++;
    if(W0 < (i64)n*(n-1)-2LL*s) st.t0_bound_fail++;
    if(sigma==0){
      st.t0_eq_rows++;
      if(!(m==3 && e==2 && s==1 && n==2 && h==1 && pq==0)) st.t0_eq_bad++;
    }
    if(h==4) st.h4_t0++;
  }
  if(q>=4 && s>=2 && n<s && D==q-2 && rho==0){ st.dqm2_rho0_rows++; if(T>0) st.dqm2_rho0_viol++; }
  if(q>=4 && s>=2 && n>=3 && n<s && h>=5){
    st.h5_elig++;
    if(sigma<st.h5_min_slack) st.h5_min_slack=sigma;
    if(T==0) st.h5_t0++;
    if(LB2<0) st.h5_lb2_neg++;
  }
  // hash over canonical data
  mix(st.hash,(u64)m);
  for(int r=1;r<m;r++) mix(st.hash,(u64)(kk[r]+1000003*r));
  mix(st.hash,(u64)(sigma+1000000007LL));
  mix(st.hash,(u64)(s*1000003+T*10007+alpha*101+h));
  mix(st.hash,(u64)(pq*1009+n*101+Delta*13+D));
  st.rows++;
}

void dfs(int r){
  if(r==m){ process(); return; }
  for(int x=1;x<=Kmax;x++){
    kk[r]=x;
    bool ok=true;
    for(int i=1;i<=r&&ok;i++) for(int j=i;j<=r;j++){
      int ssum=i+j;
      if(ssum<m){ if(ssum<=r && kk[i]+kk[j]<kk[ssum]) { ok=false; break; } }
      else if(ssum>m){ int t=ssum-m; if(t<=r && kk[i]+kk[j]+1<kk[t]) { ok=false; break; } }
    }
    if(ok) dfs(r+1);
  }
}

int main(int argc,char**argv){
  if(argc<4){ fprintf(stderr,"usage: %s m0 m1 Kmax\n",argv[0]); return 2; }
  int m0=atoi(argv[1]), m1=atoi(argv[2]); Kmax=atoi(argv[3]);
  for(m=m0;m<=m1;m++){
    kk.assign(m,0);
    dfs(1);
  }
  printf("{\"m0\":%d,\"m1\":%d,\"Kmax\":%d,\"rows\":%lld,\"strict_fail\":%lld,\"witness_pairs\":%lld,\"id_fail\":%lld,\"t0_rows\":%lld,\"t0_bound_fail\":%lld,\"t0_eq_rows\":%lld,\"t0_eq_bad\":%lld,\"kappa_bad\":%lld,\"kappa_neg_viol\":%lld,\"K_lower_viol\":%lld,\"lb2_fail\":%lld,\"target_viol\":%lld,\"min_slack\":%lld,\"h5_elig\":%lld,\"h5_min_slack\":%lld,\"h5_t0\":%lld,\"h5_lb2_neg\":%lld,\"h4_t0\":%lld,\"dqm2_rho0_rows\":%lld,\"dqm2_rho0_viol\":%lld,\"total_dec\":%lld,\"hash\":\"%016llx\"}\n",
    m0,m1,Kmax,st.rows,st.strict_fail,st.witness_pairs,st.id_fail,st.t0_rows,st.t0_bound_fail,st.t0_eq_rows,st.t0_eq_bad,st.kappa_bad,st.kappa_neg_viol,st.K_lower_viol,st.lb2_fail,st.target_viol,st.min_slack,st.h5_elig,st.h5_min_slack,st.h5_t0,st.h5_lb2_neg,st.h4_t0,st.dqm2_rho0_rows,st.dqm2_rho0_viol,st.total_dec,st.hash);
  return 0;
}
