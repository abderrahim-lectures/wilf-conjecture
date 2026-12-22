// Exact exhaustive Kunz-box verifier for the boundary D_q=q theorem and
// equality classification of e D_q = s q.  Pure integer arithmetic (64-bit).
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

static int M, QMAX;
static vector<int> kk;
static i64 total=0, q1rows=0;
static i64 eq_slack=0, eq_s0=0, eq_e2=0, eq_other=0;
static i64 bnd_rows=0, bnd_eq=0, bnd_s2=0, bnd_s3=0, bnd_e_lt_s=0;
static i64 node_viol=0, dq_lt_q_s_ge2=0;
static i64 ident_fail=0;
static vector<string> bnd_eq_examples;
static string box_id;

static bool partial_ok(int r){
    // check all Kunz inequalities whose target index is <= r
    for(int i=1;i<r;i++){
        int j=r-i;
        if(j>=i && j<r && kk[i]+kk[j] < kk[r]) return false;
    }
    for(int i=1;i<r;i++){
        int j=r+M-i;
        if(i<=j && j<r && kk[i]+kk[j]+1 < kk[r]) return false;
    }
    for(int j=1;j<=r;j++){
        int ss=r+j-M;
        if(ss>=1 && ss<=r){
            if(kk[r]+kk[j]+1 < kk[ss]) return false;
        }
    }
    return true;
}

static void process(){
    const int m=M;
    int q=0; for(int r=1;r<m;r++) q=max(q,kk[r]);
    if(q==1) q1rows++;
    // Kunz validity already guaranteed by pruning; recompute full as a sanity check
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int t=(i+j)%m; if(t==0) continue;
        int eps=(i+j>=m)?1:0;
        if(kk[i]+kk[j]+eps < kk[t]) { cerr<<"KUNZ_INVALID\n"; abort(); }
    }
    vector<int> w(m); w[0]=0;
    for(int r=1;r<m;r++) w[r]=r+m*kk[r];
    int maxw=w[0]; for(int r=1;r<m;r++) maxw=max(maxw,w[r]);
    int c=maxw-m+1;
    int rho=q*m-c;
    int rmax=0; for(int r=1;r<m;r++) if(kk[r]==q) rmax=r;
    if(rho != m-1-rmax) { ident_fail++; return; }
    vector<char> dec(m,0);
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int v=w[i]+w[j]; int r=v%m;
        if(r!=0 && v==w[r]) dec[r]=1;
    }
    int s=0; for(int r=1;r<m;r++) s+=dec[r];
    int e=m-s;
    // |L| = number of nonnegative elements < c; use exact identity from Apery or direct count
    // direct count of S cap [0,c): sum over residues of count of values r+m*k < c (including r=0)
    i64 ell = (c + m - 1)/m; // multiples of m in [0,c): 0,m,..., floor((c-1)/m)m => floor((c-1)/m)+1
    // correct exact formula:
    ell = 0;
    for(int r=0;r<m;r++){
        int wr = (r==0)?0:w[r];
        if(wr < c) ell += (c - 1 - wr)/m + 1;
    }
    i64 Dq=0; for(int r=1;r<m;r++) Dq += q-kk[r];
    i64 W=(i64)e*ell-c;
    i64 slack=(i64)e*Dq-(i64)s*q;
    // exact identities
    if(slack != W + (i64)(e-1)*rho) ident_fail++;
    if(Dq != ell - q + rho) ident_fail++;
    if(W != (i64)e*Dq - (i64)s*q - (i64)(e-1)*rho) ident_fail++;
    if(W != (i64)e*(ell-q) - (i64)s*q + rho) ident_fail++;
    total++;
    if(slack<0) node_viol++;
    if(Dq<q && s>=2) dq_lt_q_s_ge2++;
    if(slack==0){
        eq_slack++;
        if(s==0 && Dq==0) eq_s0++;
        else if(e==2 && rho==0) eq_e2++;
        else { eq_other++; }
    }
    if(s>=2 && Dq==q){
        bnd_rows++;
        // support of d_r=q-k_r
        vector<int> supp;
        for(int r=1;r<m;r++) if(q-kk[r]>0) supp.push_back(r);
        bool ok = (supp.size()==2);
        if(ok){
            int x=supp[0], y=supp[1];
            int dx=q-kk[x], dy=q-kk[y];
            if(dx+dy != q) ok=false;
            if(s<2 || s>3) ok=false;
            if(e < s){ bnd_e_lt_s++; ok=false; }
            // every decomposable residue is a sum of two elements of {x,y}
            int sums[3] = { (2*x)%m, (x+y)%m, (2*y)%m };
            for(int r=1;r<m;r++) if(dec[r]){
                bool found=false; for(int t=0;t<3;t++) if(sums[t]==r) found=true;
                if(!found) ok=false;
            }
            if(s==2) bnd_s2++;
            if(s==3) bnd_s3++;
            if(s==3 && e!=m-3) ok=false;
            if(e==s){
                // only possible: s=e=2, m=4, k=(t,2t,3t), q=3t, rho=0
                bool fam = (s==2 && e==2 && m==4 && rho==0 && q%3==0 &&
                            kk[1]==q/3 && kk[2]==2*(q/3) && kk[3]==q);
                if(!fam) ok=false;
                else {
                    bnd_eq++;
                    if(bnd_eq_examples.size()<12){
                        char b[200]; snprintf(b,200,"%s|m=4,q=%d,k=(%d,%d,%d),s=%d,e=%d,Dq=%lld",box_id.c_str(),q,kk[1],kk[2],kk[3],s,e,Dq);
                        bnd_eq_examples.push_back(b);
                    }
                }
            }
        }
        if(!ok){
            cerr<<"BOUNDARY_THEOREM_FAIL m="<<m<<" q="<<q<<" s="<<s<<" e="<<e<<" Dq="<<Dq<<"\n";
            abort();
        }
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
    if(argc<4){ cerr<<"usage: verify_boundary mlo mhi Qmax\n"; return 2; }
    int mlo=atoi(argv[1]), mhi=atoi(argv[2]); QMAX=atoi(argv[3]);
    for(M=mlo; M<=mhi; M++){
        total=eq_slack=eq_s0=eq_e2=eq_other=0;
        bnd_rows=bnd_eq=bnd_s2=bnd_s3=bnd_e_lt_s=0; node_viol=dq_lt_q_s_ge2=ident_fail=0;
        bnd_eq_examples.clear();
        char bid[64]; snprintf(bid,64,"m=%d..%d,Q=%d",mlo,mhi,QMAX); box_id=bid;
        kk.assign(M+1,0);
        dfs(1);
        cout<<"BOX "<<box_id<<" M="<<M<<" total="<<total<<" ident_fail="<<ident_fail
            <<" eq_slack="<<eq_slack<<" eq_s0="<<eq_s0<<" eq_e2="<<eq_e2<<" eq_other="<<eq_other
            <<" bnd_rows="<<bnd_rows<<" bnd_s2="<<bnd_s2<<" bnd_s3="<<bnd_s3
            <<" bnd_e_lt_s="<<bnd_e_lt_s<<" bnd_eq="<<bnd_eq
            <<" node_viol="<<node_viol<<" Dq_lt_q_s_ge2="<<dq_lt_q_s_ge2<<"\n";
        for(auto &z:bnd_eq_examples) cout<<"BND_EQ "<<z<<"\n";
        if(ident_fail||eq_other||bnd_e_lt_s||node_viol||dq_lt_q_s_ge2) return 1;
    }
    return 0;
}
