// Independent exact audit enumerator for the 31 finite equality layers of
// shallow-target-3 m6.  Uses the same necessary profile reduction (specified in
// the audit report) but a separately written implementation. Exact integers.
#include <bits/stdc++.h>
using namespace std;

static int Q, DEL;
static long long cand_n=0, assign_n=0, kunz_valid_n=0, eq_n=0, eq_std_n=0, eq_nonstd_n=0;
static int max_m=0;
static vector<int> lam_cur;
static int Tv_arr[32];

static bool kunz_ok(int m, const vector<int>& k){
  for(int r=1;r<m;r++){
    for(int i=1;i<m;i++){
      int j=r-i; if(j<0) j+=m; if(j==0) continue;
      int carry=(i+j>=m)?1:0;
      if(k[r] > k[i]+k[j]+carry) return false;
    }
  }
  return true;
}

static void test_assign(int m, int rho, const vector<int>& lam_asc, const vector<int>& residues){
  int h=lam_asc.size();
  vector<int> p=lam_asc;
  int rmaxB=m-1-rho;
  vector<int> d(m,0), k(m,0);
  do {
    assign_n++;
    fill(d.begin(),d.end(),0);
    for(int a=0;a<h;a++) d[residues[a]]=p[a];
    bool ok=true;
    for(int r=1;r<m;r++){
      int b=(r<=rmaxB)?Q:Q-1;
      k[r]=b-d[r];
      if(k[r]<1){ ok=false; break; }
    }
    if(!ok) continue;
    int mx=0; for(int r=1;r<m;r++) mx=max(mx,k[r]);
    if(mx!=Q) continue;
    int lastq=0; for(int r=1;r<m;r++) if(k[r]==Q) lastq=r;
    if(m-1-lastq!=rho) continue;
    if(!kunz_ok(m,k)) continue;
    kunz_valid_n++;
    vector<int> w(m,0); int maxw=0;
    for(int r=1;r<m;r++){ w[r]=r+m*k[r]; maxw=max(maxw,w[r]); }
    int c=maxw-m+1;
    if(c!=Q*m-rho){ printf("INTERNAL c mismatch\n"); exit(3); }
    vector<char> dec(m,0);
    for(int a=1;a<m;a++){
      if(2*w[a]>maxw) continue;
      for(int b=a;b<m;b++){
        int ss=w[a]+w[b];
        if(ss>maxw) break;
        int rr=ss%m;
        if(rr!=0 && w[rr]==ss) dec[rr]=1;
      }
    }
    int e=1, alpha=0, pq=0, n=1;
    for(int r=1;r<m;r++){
      int lev=(w[r]+rho)/m;
      if(!dec[r]) e++;
      if(lev<=Q-1){ if(!dec[r]) n++; }
      else { if(dec[r]) alpha++; else pq++; }
    }
    long long g_dummy=0; // exact genus sum
    for(int r=1;r<m;r++) g_dummy+=k[r];
    long long L=c-g_dummy;
    long long W0=(long long)n*L - (long long)Q*(m-pq) + rho;
    long long W=(long long)e*L - c;
    long long slack=W0+pq;
    if(W != W0 + (long long)pq*(L-Q)){ printf("INTERNAL W id fail\n"); exit(3); }
    if(W0 != (long long)n*(L-Q) - (long long)Q*(m-e) + rho){ printf("INTERNAL W0 id fail\n"); exit(3); }
    if(slack==0){
      eq_n++;
      bool std=(e==2 && pq==0 && m>=3);
      if(std) eq_std_n++; else {
        eq_nonstd_n++;
        printf("NONSTD_EQ q=%d Delta=%d m=%d rho=%d k=(",Q,DEL,m,rho);
        for(int r=1;r<m;r++) printf("%d%s",k[r],(r+1<m)?",":"");
        printf(") n=%d pq=%d e=%d L=%lld W0=%lld\n",n,pq,e,L,W0);
      }
    }
  } while(next_permutation(p.begin(),p.end()));
}

static void process_candidate(int h, int rho, int pq, int alpha, const vector<int>& lam_asc){
  int m=1+h+pq+alpha;
  if(m<2 || h>m-1) return;
  if(rho>m-2) return;
  cand_n++;
  if(m>max_m) max_m=m;
  vector<int> res(h);
  function<void(int,int)> rec=[&](int idx,int start){
    if(idx==h){ test_assign(m,rho,lam_asc,res); return; }
    for(int r=start; r<=m-h+idx; r++){ res[idx]=r; rec(idx+1,r+1); }
  };
  rec(0,1);
}

static void enumerate_for_lambda(const vector<int>& lam){
  int h=lam.size();
  vector<int> lam_asc=lam; sort(lam_asc.begin(),lam_asc.end()); // ascending
  int mult[32]={0};
  for(int v:lam) if(v<32) mult[v]++;
  vector<pair<int,int>> pairs;
  for(int i=0;i<h;i++) for(int j=i;j<h;j++) pairs.push_back({lam[i],lam[j]});
  int Ncnt=pairs.size();
  // two regimes: rho_zero=true means rho==0 exactly; false means rho>=1
  for(int rz=0; rz<2; rz++){
    bool rho_zero=(rz==0);
    vector<int> Cs = rho_zero ? vector<int>{Q,Q+1} : vector<int>{Q-1,Q,Q+1};
    vector<unsigned long long> adm(Ncnt,0);
    for(int p=0;p<Ncnt;p++){
      int a=pairs[p].first, b=pairs[p].second;
      for(int C: Cs){
        int v=a+b-C;
        if(v<0 || v>Q-2) continue;
        if(a<v+1 || b<v+1) continue;
        if(v==0 || mult[v]>0) adm[p] |= (1ULL<<v);
      }
    }
    vector<int> vkeys; for(int v=1;v<=Q-2;v++) if(mult[v]>0) vkeys.push_back(v);
    int nv=vkeys.size();
    function<void(int,int)> recT=[&](int idx,int Tsum){
      if(idx==nv){
        // Hall subsets over poss = {0} U vkeys
        int poss[32], np=1; poss[0]=0; for(int v:vkeys) poss[np++]=v;
        for(int alpha=0; alpha<=Ncnt; alpha++){
          if(Tsum+alpha==0) continue;
          int n=1+h-Tsum;
          if(n<3) continue;
          // demand function
          int demarr[32]={0}; demarr[0]=alpha;
          for(int k=0;k<nv;k++) demarr[k+1]=Tv_arr[k];
          bool hall=true;
          int total_masks=1<<np;
          for(int mask=1; mask<total_masks; mask++){
            int dem=0; unsigned long long bits=0;
            for(int k=0;k<np;k++) if(mask>>k &1){ dem+=demarr[k]; bits |= (1ULL<<poss[k]); }
            if(bits==0) continue;
            int cnt=0; for(int p=0;p<Ncnt;p++) if(adm[p]&bits) cnt++;
            if(cnt<dem){ hall=false; break; }
          }
          if(!hall) continue;
          int s=Tsum+alpha;
          long long rp=(long long)Q*s - (long long)n*DEL;
          if(rp<0) continue;
          int constm=1+h+(int)rp+alpha;
          if(rho_zero){
            process_candidate(h,0,(int)rp,alpha,lam_asc);
          } else {
            int R=min((long long)rp, (long long)((constm-2)/2));
            for(int rho=1; rho<=R; rho++){
              int pq=(int)rp-rho;
              process_candidate(h,rho,pq,alpha,lam_asc);
            }
          }
        }
        return;
      }
      int v=vkeys[idx];
      for(int tv=0; tv<=mult[v] && Tsum+tv<=h-2; tv++){
        Tv_arr[idx]=tv; recT(idx+1,Tsum+tv);
      }
    };
    recT(0,0);
  }
}

static void gen_parts(int rem,int maxp,vector<int>& cur){
  if(rem==0){ enumerate_for_lambda(cur); return; }
  for(int p=min(rem,maxp); p>=1; p--){
    cur.push_back(p); gen_parts(rem-p,p,cur); cur.pop_back();
  }
}

int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage: %s q Delta\n",argv[0]); return 1; }
  Q=atoi(argv[1]); DEL=atoi(argv[2]);
  if(Q>30){ printf("q too large\n"); return 2; }
  vector<int> cur;
  gen_parts(DEL,Q-1,cur);
  printf("q=%d Delta=%d candidates=%lld max_m=%d assignments=%lld kunz_valid=%lld eq_all=%lld eq_std=%lld eq_nonstd=%lld\n",
         Q,DEL,cand_n,max_m,assign_n,kunz_valid_n,eq_n,eq_std_n,eq_nonstd_n);
  return (eq_n==0)?0:2;
}
