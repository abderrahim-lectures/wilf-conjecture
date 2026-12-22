// prof_check.cpp -- exact profile-based exclusion of equality W0 = -p_q (n>=3)
// for fixed depth q and deficit sum Delta. Enumerates all combinatorial
// profiles satisfying the strict-parent admissible-pair necessary conditions
// and the equality equation, then exhaustively tests whether any valid Kunz
// vector realizes a profile. Exact integers only.
#include <bits/stdc++.h>
using namespace std;

static int Q, DEL;
static long long cand_count=0, assign_count=0, kunz_valid=0, eq_std=0, eq_nonstd=0;
static int max_cand_m=0;
static vector<int> lam;
static vector<vector<pair<int,int>>> all_pairs_by_h; // unused

struct Cand { vector<int> lam; int Tv[16]; int alpha,n,s,rho,pq,m; int rho_zero; };

static bool valid_kunz(int m, const vector<int>& k){
  for(int r=1;r<m;r++) for(int i=1;i<m;i++){ int j=r-i; if(j<0) j+=m; if(j==0) continue; int carry=(i+j>=m)?1:0; if(k[r]>k[i]+k[j]+carry) return false; }
  return true;
}

static void test_candidate(const Cand& C){
  int m=C.m, rho=C.rho, q=Q;
  int h=C.lam.size();
  if(m<2 || h>m-1) return;
  // values sorted descending; generate unique permutations
  vector<int> vals=C.lam; sort(vals.begin(),vals.end());
  // choose h residues among 1..m-1, then assign multiset permutations
  vector<int> res(h);
  function<void(int,int)> rec_res = [&](int idx,int start){
    if(idx==h){
      // iterate unique permutations of vals in ascending order (vals sorted ascending)
      vector<int> p=vals;
      do {
        assign_count++;
        vector<int> k(m,0); bool ok=true;
        int rmaxB=m-1-rho;
        // map residue -> deficit
        // use arrays d(m,0)
        static int d[64]; fill(d,d+m,0);
        for(int a=0;a<h;a++) d[res[a]]=p[a];
        for(int r=1;r<m;r++){
          int b=(r<=rmaxB)?q:q-1;
          int kr=b-d[r];
          if(kr<1){ ok=false; break; }
          k[r]=kr;
        }
        if(!ok) continue;
        int mx=0; for(int r=1;r<m;r++) mx=max(mx,k[r]);
        if(mx!=q) continue;
        int rmax=0; for(int r=1;r<m;r++) if(k[r]==q) rmax=r;
        if(m-1-rmax!=rho) continue;
        if(!valid_kunz(m,k)) continue;
        kunz_valid++;
        // compute invariants from k exactly
        vector<int> w(m,0); int maxw=0;
        for(int r=1;r<m;r++){ w[r]=r+m*k[r]; maxw=max(maxw,w[r]); }
        int c=maxw-m+1;
        if(c!=q*m-rho){ printf("internal c mismatch\n"); exit(1); }
        bool dec[64]; memset(dec,0,sizeof(dec));
        vector<int> ord; for(int r=1;r<m;r++) ord.push_back(r);
        sort(ord.begin(),ord.end(),[&](int a,int b){return w[a]<w[b];});
        for(int ia=0; ia<(int)ord.size(); ia++){
          int a=ord[ia]; if(2*w[a]>maxw) break;
          for(int ib=ia; ib<(int)ord.size(); ib++){
            int b=ord[ib]; int s=w[a]+w[b]; if(s>maxw) break;
            int r=s%m; if(w[r]==s) dec[r]=true;
          }
        }
        int alpha_q=0, pq=0, n=1;
        for(int r=1;r<m;r++){
          int lev=(w[r]+rho)/m;
          if(lev<=q-1){ if(!dec[r]) n++; }
          else { if(dec[r]) alpha_q++; else pq++; }
        }
        int e=1; for(int r=1;r<m;r++) if(!dec[r]) e++;
        int g=0; for(int r=1;r<m;r++) g+=k[r];
        int L=c-g;
        long long W0=(long long)n*L - (long long)q*(m-pq) + rho;
        long long W=(long long)e*L-c;
        long long s=m-e;
        long long slack=W0+pq;
        if(W!=W0+(long long)pq*(L-q)){ printf("W id fail\n"); exit(1); }
        if(W0!=(long long)n*(L-q)- (long long)q*s + rho){ printf("W0 id fail\n"); exit(1); }
        if(slack==0){
          bool std=(e==2 && pq==0 && m>=3);
          if(std) eq_std++;
          else {
            eq_nonstd++;
            printf("NONSTD_EQ q=%d Delta=%d m=%d rho=%d k=(",q,DEL,m,rho);
            for(int r=1;r<m;r++) printf("%d%s",k[r],r+1<m?",":"");
            printf(") n=%d pq=%d e=%d L=%d DeltaK=%d W0=%lld s=%lld\n",n,pq,e,L,L-q,W0,s);
          }
        }
      } while(next_permutation(p.begin(),p.end()));
      return;
    }
    for(int r=start; r<=m-h+idx; r++){ res[idx]=r; rec_res(idx+1,r+1); }
  };
  rec_res(0,1);
}

static void enumerate_candidates_for_lambda(const vector<int>& lamv, int rho_zero){
  int h=lamv.size();
  int mult[16]={0}; for(int v: lamv) if(v>=0 && v<16) mult[v]++;
  vector<pair<int,int>> pairs;
  for(int i=0;i<h;i++) for(int j=i;j<h;j++) pairs.push_back({lamv[i],lamv[j]});
  int Ncnt=pairs.size();
  int Cs[3], nC=0;
  if(rho_zero){ Cs[nC++]=Q; Cs[nC++]=Q+1; } else { Cs[nC++]=Q-1; Cs[nC++]=Q; Cs[nC++]=Q+1; }
  vector<unsigned long long> adm(Ncnt,0);
  // bit v for target deficit v
  for(int p=0;p<Ncnt;p++){
    int a=pairs[p].first, b=pairs[p].second;
    for(int ci=0;ci<nC;ci++){
      int Cdef=Cs[ci]; int v=a+b-Cdef;
      if(v<0||v>Q-2) continue;
      if(a<v+1||b<v+1) continue;
      if(v==0 || mult[v]>0) adm[p] |= (1ULL<<v);
    }
  }
  vector<int> vkeys; for(int v=1;v<=Q-2;v++) if(mult[v]>0) vkeys.push_back(v);
  int Tv[16]={0};
  function<void(int,int)> recT = [&](int idx,int Tsum){
    if(idx==(int)vkeys.size()){
      for(int alpha=0; alpha<=Ncnt; alpha++){
        if(Tsum+alpha==0) continue;
        int n=1+h-Tsum;
        if(n<3) continue;
        int s=Tsum+alpha;
        // demands per v
        int demand[16]={0}; demand[0]=alpha;
        for(int k=0;k<(int)vkeys.size();k++) demand[vkeys[k]]=Tv[k];
        // Hall over subsets of possible deficits poss
        vector<int> poss; poss.push_back(0); for(int v:vkeys) poss.push_back(v);
        bool ok=true;
        for(int mask=1; mask<(1<<(int)poss.size()); mask++){
          unsigned long long Sbits=0; int dem=0;
          for(int k=0;k<(int)poss.size();k++) if(mask>>k&1){ Sbits |= (1ULL<<poss[k]); dem += demand[poss[k]]; }
          if(Sbits==0) continue;
          int cnt=0; for(int p=0;p<Ncnt;p++) if(adm[p] & Sbits) cnt++;
          if(cnt<dem){ ok=false; break; }
        }
        if(!ok) continue;
        long long rp=(long long)Q*s - (long long)n*DEL;
        if(rp<0) continue;
        for(int rho=0; rho<=rp && rho<=100000; rho++){
          if((rho==0) != (rho_zero!=0)) continue;
          int pq=(int)(rp-rho);
          int m=1+h+pq+alpha;
          if(rho>m-2) continue;
          cand_count++;
          max_cand_m=max(max_cand_m,m);
          Cand C; C.lam=lamv; for(int k=0;k<16;k++) C.Tv[k]=demand[k]; C.alpha=alpha; C.n=n; C.s=s; C.rho=rho; C.pq=pq; C.m=m; C.rho_zero=rho_zero;
          test_candidate(C);
        }
      }
      return;
    }
    int v=vkeys[idx];
    for(int t=0;t<=mult[v];t++){
      if(Tsum+t>h-2) break;
      Tv[idx]=t; recT(idx+1,Tsum+t);
    }
  };
  recT(0,0);
}

// generate partitions of n with parts <= maxp, nonincreasing
static void gen_partitions(int n,int maxp,vector<int>& cur){
  if(n==0){
    for(int rho_zero=0; rho_zero<=1; rho_zero++) enumerate_candidates_for_lambda(cur,rho_zero);
    return;
  }
  for(int p=min(n,maxp); p>=1; p--){
    cur.push_back(p); gen_partitions(n-p,p,cur); cur.pop_back();
  }
}

int main(int argc,char**argv){
  if(argc<3){ printf("usage: %s q Delta\n",argv[0]); return 1; }
  if(atoi(argv[1])>60){ printf("q too large for 64-bit deficit mask\n"); return 2; }
  Q=atoi(argv[1]); DEL=atoi(argv[2]);
  vector<int> cur;
  gen_partitions(DEL, Q-1, cur);
  printf("q=%d Delta=%d candidates=%lld max_m=%d assignments=%lld kunz_valid=%lld eq_std=%lld eq_nonstd=%lld\n",
         Q,DEL,cand_count,max_cand_m,assign_count,kunz_valid,eq_std,eq_nonstd);
  if(eq_nonstd>0) return 2;
  return 0;
}
