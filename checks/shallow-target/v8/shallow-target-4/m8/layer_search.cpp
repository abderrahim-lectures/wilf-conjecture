// Exact exhaustive profile/Kunz layer search for equality W0 = -p_q (n>=3).
// Given q and Delta, enumerates all combinatorial profiles (same necessary
// conditions as prof_check.cpp), groups them by (m,rho,lambda), and for each
// group exhaustively tests all residue placements of the deficit multiset via
// a level-by-level search (higher deficits placed first), checking exact
// decomposability counts (T, alpha_q) and then all Kunz inequalities and all
// invariants from definition. Exact integers only.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;

static int Q, DEL;
static ll raw_cand_count=0;
static int raw_max_m=0;

struct Cand {
  int m, rho, h, T, alpha, n, s, pq;
  string lam;
};

// ---------- profile enumeration (mirrors prof_check.cpp) ----------
static vector<Cand> cands;

static void enumerate_for_lambda(const vector<int>& lamv, int rho_zero){
  int h=lamv.size();
  int mult[128]={0}; for(int v: lamv) if(v>=0 && v<128) mult[v]++;
  vector<pair<int,int>> pairs;
  for(int i=0;i<h;i++) for(int j=i;j<h;j++) pairs.push_back({lamv[i],lamv[j]});
  int Ncnt=pairs.size();
  int Cs[3], nC=0;
  if(rho_zero){ Cs[nC++]=Q; Cs[nC++]=Q+1; } else { Cs[nC++]=Q-1; Cs[nC++]=Q; Cs[nC++]=Q+1; }
  vector<unsigned long long> adm(Ncnt,0);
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
  vector<int> poss; poss.push_back(0); for(int v:vkeys) poss.push_back(v);
  int nposs=poss.size();
  vector<int> Tv(vkeys.size(),0);
  function<void(int,int)> recT = [&](int idx,int Tsum){
    if(idx==(int)vkeys.size()){
      for(int alpha=0; alpha<=Ncnt; alpha++){
        if(Tsum+alpha==0) continue;
        int n=1+h-Tsum;
        if(n<3) continue;
        int s=Tsum+alpha;
        int demand[128]={0}; demand[0]=alpha;
        for(int k=0;k<(int)vkeys.size();k++) demand[vkeys[k]]=Tv[k];
        bool ok=true;
        for(int mask=1; mask<(1<<nposs); mask++){
          unsigned long long Sbits=0; int dem=0;
          for(int k=0;k<nposs;k++) if(mask>>k&1){ Sbits |= (1ULL<<poss[k]); dem += demand[poss[k]]; }
          if(Sbits==0) continue;
          int cnt=0; for(int p=0;p<Ncnt;p++) if(adm[p] & Sbits) cnt++;
          if(cnt<dem){ ok=false; break; }
        }
        if(!ok) continue;
        ll rp=(ll)Q*s - (ll)n*DEL;
        if(rp<0) continue;
        for(int rho=0; rho<=rp && rho<=100000; rho++){
          if((rho==0) != (rho_zero!=0)) continue;
          int pq=(int)(rp-rho);
          int m=1+h+pq+alpha;
          if(rho>m-2) continue;
          raw_cand_count++;
          raw_max_m=max(raw_max_m,m);
          Cand C; C.m=m; C.rho=rho; C.h=h; C.T=Tsum; C.alpha=alpha; C.n=n; C.s=s; C.pq=pq;
          string ls; for(int v: lamv) ls.push_back(char('0'+v)); C.lam=ls;
          cands.push_back(C);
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

static void gen_partitions(int n,int maxp,vector<int>& cur){
  if(n==0){
    for(int rho_zero=0; rho_zero<=1; rho_zero++) enumerate_for_lambda(cur,rho_zero);
    return;
  }
  for(int p=min(n,maxp); p>=1; p--){
    cur.push_back(p); gen_partitions(n-p,p,cur); cur.pop_back();
  }
}

// ---------- exact group search ----------
struct Group {
  int m, rho, h;
  vector<int> lam; // nonincreasing
  vector<pair<int,int>> allowed; // (T,alpha)
  ll leaves=0, profile_matches=0, kunz_valid=0, eq_count=0;
  bool found_counter=false;
};

static int g_m, g_rho, g_M, g_q, g_del;
static vector<int> g_lam;
static int g_h;
static vector<pair<int,int>> g_allowed;
static int g_maxT, g_maxAlpha;
static bool g_tAllowed[16];
static int g_minTAllowed, g_maxTAllowed;
static ll g_leaves, g_matches, g_kunz, g_eq;

static int placedR[16], placedD[16];
static int occD[256]; // deficit at residue, 0 if none
static bool usedRad[256];

// check Kunz and compute invariants from definition for a full placement
static void check_full(int Tactual, int alphaActual){
  int m=g_m, rho=g_rho, q=g_q, M=g_M;
  vector<int> k(m,0);
  for(int r=1;r<m;r++){
    int b=(r<=M)?q:q-1;
    int d=occD[r];
    k[r]=b-d;
    if(k[r]<1) return;
  }
  int mx=0; for(int r=1;r<m;r++) mx=max(mx,k[r]);
  if(mx!=q) return;
  int rmax=0; for(int r=1;r<m;r++) if(k[r]==q) rmax=r;
  if(m-1-rmax!=rho) return;
  // Kunz inequalities
  for(int r=1;r<m;r++) for(int i=1;i<m;i++){
    int j=r-i; if(j<0) j+=m; if(j==0) continue;
    int carry=(i+j>=m)?1:0;
    if(k[r]>k[i]+k[j]+carry){
      static bool printed=false;
      if(getenv("U8DEBUG") && !printed){
        printed=true;
        printf("KUNZFAIL q=%d Delta=%d m=%d rho=%d r=%d i=%d j=%d k_r=%d k_i=%d k_j=%d carry=%d occ:",q,g_del,m,rho,r,i,j,k[r],k[i],k[j],carry);
        for(int x=1;x<m;x++) if(k[x]<((x<=M)?q:q-1)) printf(" %d:%d",x,((x<=M)?q:q-1)-k[x]);
        printf("\n");
      }
      return;
    }
  }
  g_kunz++;
  // invariants from definition (mirrors prof_check.cpp)
  vector<int> w(m,0); int maxw=0;
  for(int r=1;r<m;r++){ w[r]=r+m*k[r]; maxw=max(maxw,w[r]); }
  int c=maxw-m+1;
  if(c!=q*m-rho){ printf("INTERNAL c mismatch\n"); exit(1); }
  bool dec[256]; memset(dec,0,sizeof(dec));
  vector<int> ord; for(int r=1;r<m;r++) ord.push_back(r);
  sort(ord.begin(),ord.end(),[&](int a,int b){return w[a]<w[b];});
  for(int ia=0; ia<(int)ord.size(); ia++){
    int a=ord[ia]; if(2*w[a]>maxw) break;
    for(int ib=ia; ib<(int)ord.size(); ib++){
      int b=ord[ib]; int sm=w[a]+w[b]; if(sm>maxw) break;
      int r=sm%m; if(r!=0 && w[r]==sm) dec[r]=true;
    }
  }
  int alpha_q=0, pq=0, n=1, Tcnt=0;
  for(int r=1;r<m;r++){
    int d=occD[r];
    int lev=(w[r]+rho)/m;
    if(lev<=q-1){
      if(!dec[r]) n++;
      if(d>0 && dec[r]) Tcnt++;
    } else {
      if(dec[r]) alpha_q++; else pq++;
    }
  }
  if(Tcnt!=Tactual || alpha_q!=alphaActual){
    printf("INTERNAL T/alpha recompute mismatch T=%d/%d a=%d/%d\n",Tcnt,Tactual,alpha_q,alphaActual);
    exit(1);
  }
  int e=1; for(int r=1;r<m;r++) if(!dec[r]) e++;
  ll sumk=0; for(int r=1;r<m;r++) sumk+=k[r];
  int L=c-(int)sumk;
  ll W0=(ll)n*L - (ll)q*(m-pq) + rho;
  ll W=(ll)e*L-c;
  ll s=m-e;
  ll slack=W0+pq;
  if(W!=W0+(ll)pq*(L-q)){ printf("INTERNAL W id fail\n"); exit(1); }
  if(W0!=(ll)n*(L-q)-(ll)q*s+rho){ printf("INTERNAL W0 id fail\n"); exit(1); }
  if(slack==0){
    g_eq++;
    bool std=(e==2 && pq==0 && m>=3);
    printf("NONSTD_EQ q=%d Delta=%d m=%d rho=%d k=(",q,g_del,m,rho);
    for(int r=1;r<m;r++) printf("%d%s",k[r],r+1<m?",":"");
    printf(") n=%d pq=%d e=%d L=%d DeltaK=%d W0=%lld s=%lld std=%d\n",n,pq,e,L,L-q,W0,s,std?1:0);
    if(!std) g_leaves+=0;
  }
}

// level search state
static int Klev;
static vector<int> levV, levCnt;
static vector<int> Svec;
static vector<int> poolvec;
static int placedN;

static void choose_targets(const vector<int>& Sv, int need, int start, vector<int>& chosen, int levelIdx,
                           int partialT, vector<int>& pool);

static bool canReachAllowedT(int nt, int levelIdx){
  // upper bound on decomposable elements from levels > levelIdx
  int upto=g_minTAllowed, top=g_minTAllowed;
  int maxFuture=0;
  int placedBase=placedN;
  int extra=0;
  for(int j=levelIdx+1;j<Klev;j++){
    int P=placedBase + 0; // higher occurrences already placed (through levelIdx) -- conservative for later j? need include levels between
    // Actually for level j, higher placed count = placedN + extra (levels levelIdx+1..j-1) but those not committed yet.
    // Use max possible: placedN + extra where extra counts already processed future levels in this bound loop.
    long long pairs=(long long)(P+extra)*(P+extra+1)/2;
    int cap=(int)min<long long>(levCnt[j], pairs);
    maxFuture+=cap;
    extra+=levCnt[j];
  }
  int lo=max(nt,g_minTAllowed), hi=min(nt+maxFuture,g_maxTAllowed);
  for(int t=lo;t<=hi;t++) if(g_tAllowed[t]) return true;
  return false;
}

static void finish_level(const vector<int>& Sv, const vector<int>& pl, int levelIdx, int newT){
  if(levelIdx==Klev-1){
    g_leaves++;
    // recompute T and alpha exactly from all placed pairs
    uint64_t Tmask=0, Amask=0;
    int m=g_m, q=g_q, M=g_M;
    for(int i=0;i<placedN;i++){
      int ri=placedR[i], di=placedD[i]; int si=ri>M;
      for(int j=i;j<placedN;j++){
        int rj=placedR[j], dj=placedD[j]; int sj=rj>M;
        int sum=ri+rj; if(sum==m) continue;
        int c=(sum>m)?1:0; int t=c?sum-m:sum; if(t==0) continue;
        int st=t>M;
        int req=di+dj-q-c+si+sj-st;
        if(occD[t]>0){
          if(req==occD[t]) Tmask |= (1ULL<<t);
        } else {
          if(req==0) Amask |= (1ULL<<t);
        }
      }
    }
    int T=__builtin_popcountll(Tmask);
    int A=__builtin_popcountll(Amask);
    if(T!=newT){ printf("INTERNAL level T mismatch\n"); exit(1); }
    if(!g_tAllowed[T]) return;
    bool okpair=false;
    for(auto &pa: g_allowed) if(pa.first==T && pa.second==A){ okpair=true; break; }
    if(okpair){
      g_matches++;
      check_full(T,A);
    }
    return;
  }
  // proceed to next level
  // build S_v for next level
  int v=levV[levelIdx+1];
  vector<int> Sn;
  int m=g_m, q=g_q, M=g_M;
  bool seen[256]={false};
  for(int i=0;i<placedN;i++){
    int ri=placedR[i], di=placedD[i]; int si=ri>M;
    for(int j=i;j<placedN;j++){
      int rj=placedR[j], dj=placedD[j]; int sj=rj>M;
      int sum=ri+rj; if(sum==m) continue;
      int c=(sum>m)?1:0; int t=c?sum-m:sum; if(t==0) continue;
      if(t==M) continue;
      if(usedRad[t]) continue;
      if(v==q-1 && t>M) continue;
      int st=t>M;
      int req=di+dj-q-c+si+sj-st;
      if(req==v && !seen[t]){ seen[t]=true; Sn.push_back(t); }
    }
  }
  sort(Sn.begin(),Sn.end());
  // choose c targets
  int mult=levCnt[levelIdx+1];
  int maxc=min(mult,(int)Sn.size());
  int curT=newT;
  vector<int> chosen;
  // recursive choose targets count c
  function<void(int,int)> recC = [&](int c,int start){
    if(c<0) return;
    if(c==0){
      // build pool excluding Sn, used, M, level restriction
      vector<int> pv;
      for(int r=1;r<m;r++){
        if(r==M) continue;
        if(usedRad[r]) continue;
        if(seen[r]) continue;
        if(v==q-1 && r>M) continue;
        pv.push_back(r);
      }
      vector<int> pl; // chosen target residues
      // rec choose target subset
      function<void(int,int)> recTargets = [&](int idx,int need){
        if(need==0){
          // choose remaining pool elements count mult - c_target_total
          int needPool = mult - (int)pl.size();
          if((int)pv.size()<needPool) return;
          vector<int> pp;
          function<void(int,int)> recPool = [&](int pidx,int nneed){
            if(nneed==0){
              // commit both target set pl and pool set pp
              vector<int> added;
              for(int r: pl){ occD[r]=v; usedRad[r]=true; placedR[placedN]=r; placedD[placedN]=v; placedN++; added.push_back(r); }
              for(int r: pp){ occD[r]=v; usedRad[r]=true; placedR[placedN]=r; placedD[placedN]=v; placedN++; added.push_back(r); }
              int newT2=newT+(int)pl.size();
              finish_level(Sn, added, levelIdx+1, newT2);
              placedN-=added.size();
              for(int r: added){ occD[r]=0; usedRad[r]=false; }
              return;
            }
            if((int)pv.size()-pidx < nneed) return;
            // simple choose
            for(int qidx=pidx; qidx <= (int)pv.size()-nneed; qidx++){
              pp.push_back(pv[qidx]);
              recPool(qidx+1,nneed-1);
              pp.pop_back();
            }
          };
          recPool(0,needPool);
          return;
        }
        if(idx==(int)pl.size()) return; // unreachable
        // choose need elements from pl starting idx? We'll use separate recursion over Sn indices stored in chosen
        return;
      };
      // Use chosen list built in recC? Simplify: recChooseTargets on Sn
      // We'll implement below differently: chosenTargets vector passed via pl2
      return;
    }
    // enumerate choice counts; handled in recTargets outside
  };
  // Reorganize cleanly: choose targets subset of size c, then pool subset of size mult-c
  function<void(int,int)> recTargetSet = [&](int start,int need){
    if(need==0){
      // commit targets
      int nt=newT+(int)chosen.size();
      if(nt>g_maxT || !canReachAllowedT(nt, levelIdx+1)) return;
      for(int r: chosen){ occD[r]=v; usedRad[r]=true; placedR[placedN]=r; placedD[placedN]=v; placedN++; }
      // pool excludes Sn (seen), used (includes chosen), M, restriction
      vector<int> pv;
      for(int r=1;r<m;r++){
        if(r==M) continue;
        if(usedRad[r]) continue;
        if(seen[r]) continue;
        if(v==q-1 && r>M) continue;
        pv.push_back(r);
      }
      int needPool=mult-(int)chosen.size();
      if((int)pv.size()>=needPool){
        vector<int> pp;
        function<void(int,int)> recPool = [&](int pidx,int nneed){
          if(nneed==0){
            int addc=0;
            for(int r: pp){ occD[r]=v; usedRad[r]=true; placedR[placedN]=r; placedD[placedN]=v; placedN++; addc++; }
            finish_level(Sn, pp, levelIdx+1, nt);
            placedN-=addc;
            for(int r: pp){ occD[r]=0; usedRad[r]=false; }
            return;
          }
          if((int)pv.size()-pidx < nneed) return;
          for(int qi=pidx; qi <= (int)pv.size()-nneed; qi++){
            pp.push_back(pv[qi]); recPool(qi+1,nneed-1); pp.pop_back();
          }
        };
        recPool(0,needPool);
      }
      for(int r: chosen){ occD[r]=0; usedRad[r]=false; }
      placedN-=chosen.size();
      return;
    }
    if((int)Sn.size()-start < need) return;
    for(int i=start; i <= (int)Sn.size()-need; i++){
      chosen.push_back(Sn[i]);
      recTargetSet(i+1, need-1);
      chosen.pop_back();
    }
  };
  for(int c=maxc;c>=0;c--){
    int nt=newT+c;
    if(nt>g_maxT) continue;
    if(!canReachAllowedT(nt, levelIdx+1)) continue;
    chosen.clear();
    recTargetSet(0,c);
  }
}

static void run_group(Group& G){
  g_m=G.m; g_rho=G.rho; g_M=G.m-1-G.rho; g_q=Q; g_del=DEL;
  g_lam=G.lam; g_h=G.h; g_allowed=G.allowed;
  g_maxT=0; g_maxAlpha=0;
  memset(g_tAllowed,0,sizeof(g_tAllowed)); g_minTAllowed=100; g_maxTAllowed=-1;
  for(auto &pa:G.allowed){ g_maxT=max(g_maxT,pa.first); g_maxAlpha=max(g_maxAlpha,pa.second); g_tAllowed[pa.first]=true; g_minTAllowed=min(g_minTAllowed,pa.first); g_maxTAllowed=max(g_maxTAllowed,pa.first); }
  g_leaves=g_matches=g_kunz=g_eq=0;
  if(g_h > g_m-1) return;
  // levels descending
  levV.clear(); levCnt.clear();
  for(int i=0;i<g_h;){
    int v=g_lam[i]; int j=i; while(j<g_h && g_lam[j]==v) j++;
    levV.push_back(v); levCnt.push_back(j-i); i=j;
  }
  Klev=levV.size();
  placedN=0; memset(occD,0,sizeof(occD)); memset(usedRad,0,sizeof(usedRad));
  // place top level arbitrary from universe excluding M (and restriction if v=q-1)
  int v=levV[0];
  vector<int> topPool;
  for(int r=1;r<g_m;r++){
    if(r==g_M) continue;
    if(v==Q-1 && r>g_M) continue;
    topPool.push_back(r);
  }
  vector<int> chosen;
  int mult=levCnt[0];
  if((int)topPool.size()>=mult){
    function<void(int,int)> recTop = [&](int start,int need){
      if(need==0){
        for(int r: chosen){ occD[r]=v; usedRad[r]=true; placedR[placedN]=r; placedD[placedN]=v; placedN++; }
        // now next level (or finish if only one level): call finish_level with levelIdx=0 and newT=0
        finish_level(vector<int>(), chosen, 0, 0);
        for(int r: chosen){ occD[r]=0; usedRad[r]=false; }
        placedN-=chosen.size();
        return;
      }
      if((int)topPool.size()-start<need) return;
      for(int i=start;i<=(int)topPool.size()-need;i++){
        chosen.push_back(topPool[i]); recTop(i+1,need-1); chosen.pop_back();
      }
    };
    recTop(0,mult);
  }
  G.leaves=g_leaves; G.profile_matches=g_matches; G.kunz_valid=g_kunz; G.eq_count=g_eq;
}

int main(int argc,char**argv){
  if(argc>=2 && string(argv[1])==string("stdin")){
    int qq,mm,rr,TT,aa; 
    ll total_leaves=0,total_matches=0,total_kunz=0,total_eq=0,groups=0;
    string line;
    while(getline(cin,line)){
      if(line.empty()) continue;
      stringstream ss(line);
      ss>>qq>>mm>>rr>>TT>>aa;
      vector<int> lv; int x; while(ss>>x) lv.push_back(x);
      if(lv.empty()) continue;
      sort(lv.rbegin(),lv.rend());
      int del=0; for(int v:lv) del+=v;
      Q=qq; DEL=del;
      Group G; G.m=mm; G.rho=rr; G.h=lv.size(); G.lam=lv; G.allowed={{TT,aa}};
      run_group(G);
      total_leaves+=G.leaves; total_matches+=G.profile_matches; total_kunz+=G.kunz_valid; total_eq+=G.eq_count; groups++;
      if(G.profile_matches>0){
        printf("GROUPRES q=%d m=%d rho=%d lam=",qq,mm,rr);
        for(int i=0;i<(int)lv.size();i++) printf("%d%s",lv[i],i+1<lv.size()?",":"");
        printf(" T=%d alpha=%d leaves=%lld matches=%lld kunz=%lld eq=%lld\n",TT,aa,G.leaves,G.profile_matches,G.kunz_valid,G.eq_count);
      }
    }
    printf("STDINSUMMARY groups=%lld leaves=%lld profile_matches=%lld kunz_valid=%lld eq=%lld\n",groups,total_leaves,total_matches,total_kunz,total_eq);
    return total_eq>0?2:0;
  }
  if(argc>=4 && string(argv[1])==string("u8fail")){
    int qmin=atoi(argv[2]), qmax=atoi(argv[3]);
    bool verbose=(argc>=5 && string(argv[4])=="verbose");
    ll total_leaves=0,total_matches=0,total_kunz=0,total_eq=0,guards=0,groups=0;
    for(int q=qmin;q<=qmax;q++){
      // fail1
      {
        int Del=q+7;
        int R=min(q-28, (q-21)/2);
        for(int rho=1; rho<=R; rho++){
          int pq=q-28-rho; int m=q-19-rho;
          if(pq<0 || m<7) continue;
          if(m>=63){ printf("m too large\n"); return 3; }
          Group G; G.m=m; G.rho=rho; G.h=6; G.lam={q-2,3,2,2,1,1}; G.allowed={{3,2}};
          Q=q; DEL=Del;
          run_group(G);
          total_leaves+=G.leaves; total_matches+=G.profile_matches; total_kunz+=G.kunz_valid; total_eq+=G.eq_count; groups++;
          if(G.profile_matches>0 && verbose) printf("fail1 q=%d rho=%d m=%d matches=%lld kunz=%lld eq=%lld\n",q,rho,m,G.profile_matches,G.kunz_valid,G.eq_count);
        }
      }
      // fail2
      {
        int Del=q+7;
        int R=min(q-35, (q-26)/2);
        for(int rho=1; rho<=R; rho++){
          int pq=q-35-rho; int m=q-24-rho;
          if(pq<0 || m<8) continue;
          if(m>=63){ printf("m too large\n"); return 3; }
          Group G; G.m=m; G.rho=rho; G.h=7; G.lam={q-2,2,2,2,1,1,1}; G.allowed={{3,3}};
          Q=q; DEL=Del;
          run_group(G);
          total_leaves+=G.leaves; total_matches+=G.profile_matches; total_kunz+=G.kunz_valid; total_eq+=G.eq_count; groups++;
          if(G.profile_matches>0 && verbose) printf("fail2 q=%d rho=%d m=%d matches=%lld kunz=%lld eq=%lld\n",q,rho,m,G.profile_matches,G.kunz_valid,G.eq_count);
        }
      }
    }
    printf("U8FAIL qmin=%d qmax=%d groups=%lld leaves=%lld profile_matches=%lld kunz_valid=%lld eq=%lld\n",qmin,qmax,groups,total_leaves,total_matches,total_kunz,total_eq);
    return total_eq>0?2:0;
  }
  if(argc<3){ printf("usage: %s q Delta [quiet]\n",argv[0]); return 1; }
  Q=atoi(argv[1]); DEL=atoi(argv[2]);
  bool quiet = (argc>=4 && string(argv[3])=="quiet");
  vector<int> cur;
  gen_partitions(DEL,Q-1,cur);
  // group by (m,rho,lambda)
  map<tuple<int,int,string>, Group> gmap;
  for(auto &c: cands){
    auto key=make_tuple(c.m,c.rho,c.lam);
    auto it=gmap.find(key);
    if(it==gmap.end()){
      Group G; G.m=c.m; G.rho=c.rho; G.h=c.h;
      vector<int> lv; for(char ch:c.lam) lv.push_back(ch-'0');
      G.lam=lv; G.allowed.push_back({c.T,c.alpha});
      gmap[key]=G;
    } else {
      it->second.allowed.push_back({c.T,c.alpha});
    }
  }
  // sort allowed unique, validate identities and (if needed) dedup
  ll total_leaves=0,total_matches=0,total_kunz=0,total_eq=0,groups=0;
  for(auto &kv: gmap){
    Group &G=kv.second;
    sort(G.allowed.begin(),G.allowed.end());
    G.allowed.erase(unique(G.allowed.begin(),G.allowed.end()),G.allowed.end());
    // validate each allowed pair satisfies equality equation from candidate data
    for(auto &pa:G.allowed){
      int T=pa.first, A=pa.second;
      int n=1+G.h-T;
      int pq=G.m-1-G.h-A;
      ll lhs=(ll)Q*(T+A);
      ll rhs=(ll)n*DEL + G.rho + pq;
      if(n<3 || pq<0 || lhs!=rhs){
        printf("INTERNAL group identity fail m=%d rho=%d T=%d A=%d\n",G.m,G.rho,T,A); return 1;
      }
    }
    run_group(G);
    total_leaves+=G.leaves; total_matches+=G.profile_matches; total_kunz+=G.kunz_valid; total_eq+=G.eq_count;
    groups++;
    if(!quiet){
      string ls; for(int v:G.lam) ls.push_back(char('0'+v));
      printf("GROUP m=%d rho=%d lam=%s h=%d allowed=",G.m,G.rho,ls.c_str(),G.h);
      printf("[");
      for(size_t i=0;i<G.allowed.size();i++) printf("(%d,%d)%s",G.allowed[i].first,G.allowed[i].second,i+1<G.allowed.size()?",":"");
      printf("] leaves=%lld matches=%lld kunz=%lld eq=%lld\n",G.leaves,G.profile_matches,G.kunz_valid,G.eq_count);
    }
  }
  printf("SUMMARY q=%d Delta=%d candidates=%lld max_m=%d groups=%lld leaves=%lld profile_matches=%lld kunz_valid=%lld eq=%lld\n",
         Q,DEL,raw_cand_count,raw_max_m,groups,total_leaves,total_matches,total_kunz,total_eq);
  return total_eq>0 ? 2 : 0;
}
