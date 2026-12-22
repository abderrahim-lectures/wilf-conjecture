// Exact exhaustive Kunz-box verifier for member m4 (swarm smxyoavkc).
// Checks Kunz validity, exact identities, the deficit-localization lemma,
// C(S)>=0, and the equality classification C(S)=0.
// Pure 128/64-bit integer arithmetic; no floating point.
// Compile: g++ -O2 -std=c++17 scan_m4.cpp -o scan_m4
// Usage: ./scan_m4 mlo mhi QMAX
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

static int M, QMAX;
static vector<int> kk;
static i64 total=0, ident_fail=0, lemma_fail=0, lemma_checked=0;
static i64 lemma_a_checked=0, lemma_a_fail=0, lemma_b_checked=0, lemma_b_fail=0;
static i64 Cneg=0, Czero=0, Czero_nontriv=0, Czero_T=0;
static i64 delta_lt_q_s2=0, delta_lt_q_s2_sharp_Delta=0;
static vector<string> examples;

static bool partial_ok(int r){
  for(int i=1;i<r;i++){int j=r-i; if(j>=i && j<r && kk[i]+kk[j]<kk[r]) return false;}
  for(int i=1;i<r;i++){int j=r+M-i; if(i<=j && j<r && kk[i]+kk[j]+1<kk[r]) return false;}
  for(int j=1;j<=r;j++){int ss=r+j-M; if(ss>=1 && ss<=r && kk[r]+kk[j]+1<kk[ss]) return false;}
  return true;
}

static void process(){
  const int m=M;
  int q=0; for(int r=1;r<m;r++) q=max(q,kk[r]);
  for(int a=1;a<m;a++) for(int b=a;b<m;b++){
    int t=(a+b)%m; if(t==0) continue;
    int eps=(a+b>=m)?1:0;
    if(kk[a]+kk[b]+eps < kk[t]){ cerr<<"KUNZ_INVALID\n"; abort(); }
  }
  vector<int> w(m,0);
  for(int r=1;r<m;r++) w[r]=r+m*kk[r];
  int maxw=0; for(int r=1;r<m;r++) maxw=max(maxw,w[r]);
  int c=maxw-m+1;
  int rho=q*m-c;
  int rmax=0; for(int r=1;r<m;r++) if(kk[r]==q) rmax=r;
  if(rho != m-1-rmax) ident_fail++;
  vector<char> dec(m,0);
  for(int a=1;a<m;a++) for(int b=a;b<m;b++){
    int v=w[a]+w[b]; int r=v%m;
    if(r!=0 && v==w[r]) dec[r]=1;
  }
  int s=0; for(int r=1;r<m;r++) s+=dec[r];
  int e=m-s;
  i64 ell=0;
  for(int r=0;r<m;r++){
    int wr=(r==0)?0:w[r];
    if(wr<c) ell += (c-1-wr)/m + 1;
  }
  i64 Delta=ell-q;
  // exact identity Delta = sum d_r with b_r=q on r<=rmax and q-1 otherwise
  i64 Dsum=0;
  for(int r=1;r<m;r++){
    int br=(r<=rmax)?q:q-1;
    Dsum += br-kk[r];
  }
  if(Dsum != Delta) ident_fail++;
  i64 W=(i64)e*ell-c;
  i64 C=(i64)(m+e)*ell-2*c;
  total++;
  // Lemma 1.1 checks
  if(Delta <= q-2){
    lemma_a_checked++;
    if(s>1){ lemma_a_fail++; if((int)examples.size()<20){ostringstream ss;ss<<"LEM_A m="<<m<<" q="<<q<<" Delta="<<Delta<<" s="<<s<<" rho="<<rho;examples.push_back(ss.str());}}
  }
  if(Delta == q-1){
    lemma_b_checked++;
    if(s>3){ lemma_b_fail++; if((int)examples.size()<20){ostringstream ss;ss<<"LEM_B m="<<m<<" q="<<q<<" Delta="<<Delta<<" s="<<s;examples.push_back(ss.str());}}
  }
  if(Delta < q){
    lemma_checked++;
    if(s>=2 && !(Delta==q-1 && s<=3)){ lemma_fail++; if((int)examples.size()<20){ostringstream ss;ss<<"LEM_C m="<<m<<" q="<<q<<" Delta="<<Delta<<" s="<<s;examples.push_back(ss.str());}}
  }
  if(s>=2 && Delta<q){
    delta_lt_q_s2++;
    if(Delta==q-1 && s<=3) delta_lt_q_s2_sharp_Delta++;
  }
  if(C<0){Cneg++; if((int)examples.size()<20){ostringstream ss;ss<<"CNEG m="<<m<<" q="<<q<<" C="<<C;examples.push_back(ss.str());}}
  if(C==0){
    Czero++;
    bool allq=true; for(int r=1;r<m;r++) if(kk[r]!=q) allq=false;
    if(allq){Czero_T++;} else {Czero_nontriv++; if((int)examples.size()<20){ostringstream ss;ss<<"CZERO_NONTRIV m="<<m<<" q="<<q;examples.push_back(ss.str());}}
  }
}

static void dfs(int pos){
  if(pos==M){process();return;}
  for(int v=1;v<=QMAX;v++){
    kk[pos]=v;
    if(partial_ok(pos)) dfs(pos+1);
  }
  kk[pos]=0;
}

int main(int argc,char**argv){
  if(argc<4){ cerr<<"usage: scan_m4 mlo mhi QMAX\n"; return 2; }
  int mlo=atoi(argv[1]), mhi=atoi(argv[2]); QMAX=atoi(argv[3]);
  cout<<"SCAN mlo="<<mlo<<" mhi="<<mhi<<" QMAX="<<QMAX<<"\n";
  for(M=mlo; M<=mhi; M++){
    kk.assign(M+1,0);
    i64 btotal=total, bcs=delta_lt_q_s2, bCz=Czero;
    dfs(1);
    cout<<"M="<<M<<" box_rows="<<(total-btotal)<<" cum_rows="<<total
        <<" box_delta_lt_q_s2="<<(delta_lt_q_s2-bcs)
        <<" cum_delta_lt_q_s2="<<delta_lt_q_s2
        <<" box_Czero="<<(Czero-bCz)<<" cum_Czero="<<Czero<<"\n";
  }
  for(auto &x:examples) cout<<x<<"\n";
  cout<<"TOTAL rows="<<total
      <<" ident_fail="<<ident_fail
      <<" lemma_checked="<<lemma_checked<<" lemma_fail="<<lemma_fail
      <<" lemma_a_checked="<<lemma_a_checked<<" lemma_a_fail="<<lemma_a_fail
      <<" lemma_b_checked="<<lemma_b_checked<<" lemma_b_fail="<<lemma_b_fail
      <<" delta_lt_q_s2="<<delta_lt_q_s2
      <<" delta_lt_q_s2_with_Delta_qminus1="<<delta_lt_q_s2_sharp_Delta
      <<" Cneg="<<Cneg<<" Czero="<<Czero
      <<" Czero_T="<<Czero_T<<" Czero_nontriv="<<Czero_nontriv<<"\n";
  if(ident_fail||lemma_fail||lemma_a_fail||lemma_b_fail||Cneg||Czero_nontriv){
    cout<<"SCAN_M4_FAILED\n"; return 1;
  }
  cout<<"SCAN_M4_OK\n";
  return 0;
}
