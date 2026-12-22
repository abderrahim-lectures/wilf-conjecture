// Exact exhaustive Kunz scan for Easy-axiom V member m3 (direction D7).
// Checks:
//  (1) u = #{r : k_r = 1} <= e-1;
//  (2) if s >= 2 then D_q >= q + rho - 1  (Lemma 1);
//  (3) for every L0 in [2,m] with A(L0) <= s, the eta=1 predicted margin
//      G_eta1(L0) = (e + m - A(L0))*(ell + 1) - 2*c satisfies G_eta1 >= 4
//      (Theorem 3), where A(L0)=#{1<=i<L0 : k_i=1}.
// All arithmetic is exact 64/128-bit integer, no floating point.
// Compile: g++ -O2 -std=c++17 -o scan scan.cpp
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
using i128 = __int128_t;

int M, Q;
vector<int> kk;
ll stat_sg=0, stat_rows=0, stat_viol=0, stat_eq4=0, stat_le4=0;
ll stat_lemma_rows=0, stat_lemma_min=(ll)1e18;
ll stat_minG=(ll)1e18;
string stat_exG, stat_exEq;

bool partial_ok(int r){
    for(int i=1;i<r;i++){int j=r-i; if(j>=i && j<r && kk[i]+kk[j] < kk[r]) return false;}
    for(int i=1;i<r;i++){int j=r+M-i; if(i<=j && j<r && kk[i]+kk[j]+1 < kk[r]) return false;}
    for(int j=1;j<=r;j++){int ss=r+j-M; if(ss>=1 && ss<=r && kk[r]+kk[j]+1 < kk[ss]) return false;}
    return true;
}

void process(){
    ll w[32]; w[0]=0;
    ll maxw=0;
    for(int r=1;r<M;r++){ w[r]=(ll)kk[r]*M+r; maxw=max(maxw,w[r]); }
    ll c=maxw-M+1;
    ll q=(c+M-1)/M;
    ll rho=q*M-c;
    // decomposable residues
    vector<char> dec(M,0);
    for(int a=1;a<M;a++) for(int b=1;b<M;b++){
        ll ss=w[a]+w[b]; int r=(int)(ss%M);
        if(r!=0 && w[r]==ss) dec[r]=1;
    }
    int e=1; for(int r=1;r<M;r++) if(!dec[r]) e++;
    int s=M-e;
    ll g=0; for(int r=1;r<M;r++) g+=kk[r];
    ll ell=c-g;
    ll W=(ll)e*ell-c;
    ll Dq=0; for(int r=1;r<M;r++) Dq+=q-kk[r];
    int u=0; for(int r=1;r<M;r++) if(kk[r]==1) u++;
    // exact identities
    if(Dq != ell-q+rho) stat_viol++;
    if(W != (ll)e*Dq-(ll)s*q-(ll)(e-1)*rho) stat_viol++;
    if(u > e-1) stat_viol++;
    if(Dq < rho) stat_viol++;
    if(s==1 && 2*Dq < q) stat_viol++;
    if(s>=2){
        stat_lemma_rows++;
        ll v=Dq-q-rho+1;
        if(v<stat_lemma_min) stat_lemma_min=v;
        if(v<0) stat_viol++;
    }
    // eta=1 predicted margins for all L0 with A(L0)<=s
    int A=0;
    for(int L0=2; L0<=M; L0++){
        if(kk[L0-1]==1) A++;
        if(A<=s){
            ll r=M-A;
            i128 G=(i128)(e+r)*(ell+1)-(i128)2*c;
            stat_rows++;
            if(G < 4){ stat_viol++; if(G<stat_le4) stat_le4=(ll)G; }
            if(G==4){
                stat_eq4++;
                ll rho_dummy=q*M-c;
                if(stat_exEq.empty()){
                    stringstream ss; ss<<"m="<<M<<" k=[";
                    for(int i=0;i<M;i++){if(i)ss<<",";ss<<kk[i];}
                    ss<<"] L0="<<L0<<" e="<<e<<" r="<<r<<" ell="<<ell<<" c="<<c<<" G=4";
                    stat_exEq=ss.str();
                }
                (void)rho_dummy;
            }
            if((ll)G < stat_minG){
                stat_minG=(ll)G;
                if(stat_eq4==0 || (ll)G<4){
                    stringstream ss; ss<<"m="<<M<<" k=[";
                    for(int i=0;i<M;i++){if(i)ss<<",";ss<<kk[i];}
                    ss<<"] L0="<<L0<<" e="<<e<<" r="<<r<<" ell="<<ell<<" c="<<c<<" G="<<(ll)G;
                    stat_exG=ss.str();
                }
            }
        }
    }
    stat_sg++;
}

void dfs(int pos){
    if(pos==M){ process(); return; }
    for(int v=1; v<=Q; v++){
        kk[pos]=v;
        if(partial_ok(pos)) dfs(pos+1);
    }
    kk[pos]=0;
}

int main(int argc, char** argv){
    int MMAX = (argc>1)? atoi(argv[1]) : 12;
    int QMAX = (argc>2)? atoi(argv[2]) : 5;
    Q=QMAX;
    cout<<"SCAN_START MMAX="<<MMAX<<" QMAX="<<QMAX<<"\n";
    for(M=2; M<=MMAX; M++){
        kk.assign(M+1,0);
        ll before_sg=stat_sg, before_rows=stat_rows, before_viol=stat_viol;
        dfs(1);
        cout<<"M="<<M<<" cum_sg="<<stat_sg<<" box_sg="<<(stat_sg-before_sg)
            <<" cum_rows="<<stat_rows<<" box_rows="<<(stat_rows-before_rows)
            <<" cum_viol="<<stat_viol<<" box_viol="<<(stat_viol-before_viol)<<"\n";
    }
    cout<<"SCAN_TOTAL semigroups="<<stat_sg<<" rows="<<stat_rows
        <<" lemma_rows="<<stat_lemma_rows<<" min_Dq_minus_q_minus_rho_plus_1="<<stat_lemma_min
        <<" minG="<<stat_minG<<" eqG4="<<stat_eq4<<" viol="<<stat_viol<<"\n";
    cout<<"SCAN_EX_MIN "<<stat_exG<<"\n";
    cout<<"SCAN_EX_EQ4 "<<stat_exEq<<"\n";
    if(stat_viol!=0){ cout<<"SCAN_FAILED\n"; return 1; }
    cout<<"SCAN_OK\n";
    return 0;
}
