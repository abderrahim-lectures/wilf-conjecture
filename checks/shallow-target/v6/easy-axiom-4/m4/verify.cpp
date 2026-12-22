// Exact exhaustive Kunz-box verifier for the improved node-1 quadratic range.
// Pure 64-bit integer arithmetic; no floating point.
//
// Usage: ./verify mlo mhi QMAX
// Enumerates all valid Kunz vectors k_1,...,k_{m-1} in [1,QMAX].
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

static int M, QMAX;
static vector<int> kk;
static i64 total=0, ident_fail=0, lemma_checked=0, lemma_fail=0;
static i64 rat_rows=0, rat_viol=0, clean_rows=0, clean_viol=0, strict_viol=0, eq_restrict_viol=0;
static i64 old_rows=0, new_not_old=0, node_viol=0, node_eq_q4s2=0;

static bool partial_ok(int r){
    // Kunz inequalities whose target is r or whose larger summand is r.
    for(int i=1;i<r;i++){int j=r-i; if(j>=i && j<r && kk[i]+kk[j] < kk[r]) return false;}
    for(int i=1;i<r;i++){int j=r+M-i; if(i<=j && j<r && kk[i]+kk[j]+1 < kk[r]) return false;}
    for(int j=1;j<=r;j++){int ss=r+j-M; if(ss>=1 && ss<=r && kk[r]+kk[j]+1 < kk[ss]) return false;}
    return true;
}

static void process(){
    const int m=M;
    int q=0; for(int r=1;r<m;r++) q=max(q,kk[r]);
    // full Kunz validity check
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int t=(i+j)%m; if(t==0) continue;
        int eps=(i+j>=m)?1:0;
        if(kk[i]+kk[j]+eps < kk[t]){ cerr<<"KUNZ_INVALID\n"; abort(); }
    }
    vector<int> w(m); w[0]=0;
    for(int r=1;r<m;r++) w[r]=r+m*kk[r];
    int maxw=0; for(int r=1;r<m;r++) maxw=max(maxw,w[r]);
    int c=maxw-m+1;
    int rho=q*m-c;
    int rmax=0; for(int r=1;r<m;r++) if(kk[r]==q) rmax=r;
    if(rho != m-1-rmax) ident_fail++;
    // decomposable nonzero Apery elements
    vector<char> dec(m,0);
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int v=w[i]+w[j]; int r=v%m;
        if(r!=0 && v==w[r]) dec[r]=1;
    }
    int s=0; for(int r=1;r<m;r++) s+=dec[r];
    int e=m-s;
    // direct |L| count
    i64 ell=0;
    for(int r=0;r<m;r++){
        int wr=(r==0)?0:w[r];
        if(wr<c) ell += (c-1-wr)/m + 1;
    }
    i64 D=0; for(int r=1;r<m;r++) D += q-kk[r];
    i64 W=(i64)e*ell-c;
    i64 slack=(i64)e*D-(i64)s*q;
    // exact identities
    if(slack != W + (i64)(e-1)*rho) ident_fail++;
    if(D != ell - q + rho) ident_fail++;
    if(W != (i64)e*(ell-q) - (i64)s*q + rho) ident_fail++;
    total++;
    if(s>=2 && q>=2){
        lemma_checked++;
        // Lemma: 8(q-1)s <= (2D+1)^2
        if((i128)8*(q-1)*s > (i128)(2*D+1)*(2*D+1)) lemma_fail++;
    }
    if(s>=2 && q>=4){
        if(slack<0) node_viol++;
        if(slack==0) node_eq_q4s2++;
        // main rational criterion: 8(q-1)s e^2 > (2sq+e-2)^2 => node holds
        i128 lhs=(i128)8*(q-1)*s*e*e;
        i128 rhs=(i128)(2*s*q+e-2)*(2*s*q+e-2);
        if(lhs>rhs){ rat_rows++; if(slack<0) rat_viol++; }
        // Corollary 4a: e^2 >= s(q-1) => e D_q >= s q (non-strict)
        if((i64)e*e >= (i64)s*(q-1)){
            clean_rows++;
            if(slack<0) clean_viol++;
        }
        // Corollary 4b: e^2 >= s q => strict e D_q > s q
        if((i64)e*e >= (i64)s*q){
            if(slack<=0) strict_viol++;
        }
        // equality restriction: e D_q = s q => e^2 < s q
        if(slack==0 && (i64)e*e >= (i64)s*q) eq_restrict_viol++;
        if((i64)e*e >= (i64)s*(2*q+3)) old_rows++;
        if(((i64)e*e >= (i64)s*(q-1)) && !((i64)e*e >= (i64)s*(2*q+3))) new_not_old++;
    }
}

static void dfs(int pos){
    if(pos==M){ process(); return; }
    for(int v=1;v<=QMAX;v++){
        kk[pos]=v;
        if(partial_ok(pos)) dfs(pos+1);
    }
    kk[pos]=0;
}

int main(int argc,char**argv){
    if(argc<4){ cerr<<"usage: verify mlo mhi QMAX\n"; return 2; }
    int mlo=atoi(argv[1]), mhi=atoi(argv[2]); QMAX=atoi(argv[3]);
    for(M=mlo; M<=mhi; M++){
        kk.assign(M+1,0);
        i64 btotal=total;
        dfs(1);
        cout<<"M="<<M<<" cum_total="<<total<<" box_rows="<<(total-btotal)
            <<" cum_ident_fail="<<ident_fail<<" cum_lemma_checked="<<lemma_checked
            <<" cum_lemma_fail="<<lemma_fail<<"\n";
    }
    cout<<"TOTAL total="<<total<<" ident_fail="<<ident_fail
        <<" lemma_checked="<<lemma_checked<<" lemma_fail="<<lemma_fail
        <<" node_viol="<<node_viol<<" node_eq(q>=4,s>=2)="<<node_eq_q4s2<<"\n";
    cout<<"RATIONAL rat_rows="<<rat_rows<<" rat_viol="<<rat_viol
        <<" CLEAN_minus1 rows="<<clean_rows<<" viol="<<clean_viol
        <<" STRICT_q viol="<<strict_viol<<" EQ_RESTRICT_viol="<<eq_restrict_viol
        <<" OLD old_rows="<<old_rows<<" NEW_not_OLD="<<new_not_old<<"\n";
    if(ident_fail||lemma_fail||node_viol||rat_viol||clean_viol||strict_viol||eq_restrict_viol){
        cout<<"VERIFY_FAILED\n"; return 1;
    }
    cout<<"VERIFY_OK\n";
    return 0;
}
