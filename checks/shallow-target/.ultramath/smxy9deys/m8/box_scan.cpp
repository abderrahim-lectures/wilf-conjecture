// Exact exhaustive Kunz-box scanner for the auxiliary conjectures.
// All arithmetic is exact 64-bit integer arithmetic; no floating point.
// For every valid proper Kunz vector with multiplicity m in [mmin,mmax]
// and 1 <= k_r <= kmax (and q=max k_r >= 4), recomputes from the definition:
//   w_r = r + m k_r, c = max w - m + 1, q = ceil(c/m), rho = q m - c,
//   decomposability, e, s=m-e, n, p_q, alpha_j, |L|, W_0, W, D_alpha,
//   D_q = sum(q-k_r), Delta = |L|-q.
// Checks exact identities and records counterexamples/minima for:
//   T: W_0 >= -p_q                         (slack W_0+p_q)
//   C1: e D_q >= s q                       (slack e D_q - s q)
//   C2a: q alpha_q <= e D_alpha+q(n-1)+rho (the completion-note Criterion C)
//   C2s: q alpha_q <= e s+q(n-1)+rho       (the task-brief D=m-e variant)
//   W >= 0                                 (Wilf)
// and the proved lemma Delta >= q-1 when s >= 1, and the sufficient
// condition ((n-s)(q-1)+rho+p_q >= s) => Tslack >= 0.
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;

static int M, KMAX;
static int kk[40];
static long long total = 0;
static long long violT=0, violC1=0, violC2a=0, violC2s=0, violW=0;
static long long eqT=0, eqT_p=0, eqC1=0, eqC2a=0, eqC2s=0, eqW=0;
static long long Dlt=0, Deq=0, Dgt=0; // # rows D_alpha <,=,> s
static long long lemmaDeltaChecked=0, lemmaDeltaViol=0;
static long long suffChecked=0, suffViol=0;
static i64 minT=LLONG_MAX, minC1=LLONG_MAX, minC2a=LLONG_MAX, minC2s=LLONG_MAX, minW=LLONG_MAX;
static i64 minTpos=LLONG_MAX, minTDelta2=LLONG_MAX;

struct Rec { int m,q,e,s,n,p,rho,L,Dq; i64 W,W0,T,C1,C2a,C2s; vector<int> k; vector<i64> alpha; };
static Rec bestT, bestTpos, bestTDelta2, bestC1, bestC2a, bestC2s, bestW;
static bool hasBestT=false, hasBestTpos=false, hasBestTDelta2=false, hasBestC1=false, hasBestC2a=false, hasBestC2s=false, hasBestW=false;

static bool partial_ok(int r){
    for(int i=1;i<r;i++){ int j=r-i; if(j>=i && j<r && kk[i]+kk[j] < kk[r]) return false; }
    for(int i=1;i<r;i++){ int j=r+M-i; if(i<=j && j<r && kk[i]+kk[j]+1 < kk[r]) return false; }
    for(int j=1;j<=r;j++){ int ss=r+j-M; if(ss>=1 && ss<=r){ if(kk[r]+kk[j]+1 < kk[ss]) return false; } }
    return true;
}
static bool full_ok(){
    for(int i=1;i<M;i++) for(int j=i;j<M;j++){
        int ss=i+j;
        if(ss<M){ if(kk[i]+kk[j]<kk[ss]) return false; }
        else if(ss>M){ if(kk[i]+kk[j]+1<kk[ss-M]) return false; }
    }
    return true;
}
static void setRec(Rec &b,bool &has,int m,int q,int e,int s,int n,int p,int rho,int L,int Dq,
                   i64 W,i64 W0,i64 T,i64 C1,i64 C2a,i64 C2s,const vector<i64>&alpha){
    has=true; b.m=m;b.q=q;b.e=e;b.s=s;b.n=n;b.p=p;b.rho=rho;b.L=L;b.Dq=Dq;
    b.W=W;b.W0=W0;b.T=T;b.C1=C1;b.C2a=C2a;b.C2s=C2s;
    b.k.assign(kk+1,kk+m); b.alpha=alpha;
}
static void process(){
    if(!full_ok()) return;
    const int m=M;
    int q=0; for(int r=1;r<m;r++) q=max(q,kk[r]);
    if(q<4) return;
    vector<int> w(m); w[0]=0;
    for(int r=1;r<m;r++) w[r]=r+m*kk[r];
    int maxw=*max_element(w.begin(),w.end());
    int c=maxw-m+1, rho=q*m-c;
    // sanity: q equals ceil(c/m)
    if(!(c> (q-1)*m && c<=q*m)){ cerr<<"q mismatch\n"; exit(2); }
    vector<char> dec(m,0);
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int ss=w[i]+w[j]; int r=ss%m;
        if(r!=0 && ss==w[r]) dec[r]=1;
    }
    int sdec=0; for(int r=1;r<m;r++) sdec+=dec[r];
    int e=m-sdec;
    int alpha[64]={0}; alpha[0]=1;
    int n=1, p=0;
    for(int r=1;r<m;r++){
        int lev=(w[r]+rho)/m;
        if(lev<0 || lev>q){ cerr<<"bad level\n"; exit(2); }
        if(lev<q) alpha[lev]++;
        else if(lev==q && dec[r]) alpha[q]++;
        if(!dec[r]){
            if(w[r]<c) n++; else if(w[r]<c+m) p++;
        }
    }
    if(e!=n+p){ cerr<<"e!=n+p\n"; exit(2); }
    int L=0; for(int i=0;i<=q-1;i++) L+=(q-i)*alpha[i];
    i64 genus=0; for(int r=1;r<m;r++) genus+=kk[r];
    if(L!=c-genus){ cerr<<"L mismatch\n"; exit(2); }
    i64 Dq=0; for(int r=1;r<m;r++) Dq+=q-kk[r];
    i64 Delta=L-q;
    i64 W=(i64)e*L-c;
    i64 W0=(i64)n*L-(i64)q*(m-p)+rho;
    i64 T=W0+p;
    i64 C1=(i64)e*Dq-(i64)sdec*q;
    i64 Dalpha=0; for(int i=1;i<=q-2;i++) Dalpha+=(i64)(q-1-i)*alpha[i];
    i64 C2a=(i64)e*Dalpha+(i64)q*(n-1)+rho-(i64)q*alpha[q];
    i64 C2s=(i64)e*sdec+(i64)q*(n-1)+rho-(i64)q*alpha[q];
    // exact identities
    if(Dq!=Delta+rho){ cerr<<"Dq mismatch\n"; exit(2); }
    if(W != (i64)e*Delta+rho-(i64)sdec*q){ cerr<<"W identity1\n"; exit(2); }
    if(W != (i64)e*Dq-(i64)sdec*q-(i64)(e-1)*rho){ cerr<<"W identity2\n"; exit(2); }
    if(q*W != (i64)L*W0-Delta*((i64)n*L-c)){ cerr<<"completion identity\n"; exit(2); }
    if(L!=q+Dalpha){
        // Sigma+Dalpha = L-q ; Sigma = sum alpha[1..q-1]
        i64 Sigma=0; for(int i=1;i<=q-1;i++) Sigma+=alpha[i];
        if(Sigma+Dalpha!=Delta){ cerr<<"profile L mismatch\n"; exit(2); }
    } else {
        i64 Sigma=0; for(int i=1;i<=q-1;i++) Sigma+=alpha[i];
        if(Sigma+Dalpha!=Delta){ cerr<<"profile L mismatch2\n"; exit(2); }
    }
    {
        i64 Sigma=0; for(int i=1;i<=q-1;i++) Sigma+=alpha[i];
        if(m!=1+Sigma+alpha[q]+p){ cerr<<"m profile mismatch\n"; exit(2); }
        if(W!=(i64)(e-q)*Sigma+(i64)e*Dalpha+(i64)q*(n-1-alpha[q])+rho){ cerr<<"profile W mismatch\n"; exit(2); }
        if(sdec!=1+Sigma+alpha[q]-n){ cerr<<"s profile mismatch\n"; exit(2); }
    }
    total++;
    // lemma: s==1 => Delta >= floor(q/2); s>=2 => Delta >= q-1.
    if(sdec==1){ lemmaDeltaChecked++; if(Delta < q/2) lemmaDeltaViol++; }
    if(sdec>=2){ lemmaDeltaChecked++; if(Delta < q-1) lemmaDeltaViol++; }
    // sufficient condition (s>=2): ((n-s)(q-1)+rho+p >= s) => T>=0
    if(sdec>=2 && (i64)(n-sdec)*(q-1)+rho+p>=sdec){ suffChecked++; if(T<0) suffViol++; }
    // s==1 and n>=3 automatically implies T>=0 (3*floor(q/2) >= q)
    if(sdec==1 && n>=3){ suffChecked++; if(T<0) suffViol++; }
    if(T<0) violT++; if(C1<0) violC1++; if(C2a<0) violC2a++; if(C2s<0) violC2s++; if(W<0) violW++;
    if(T==0){ eqT++; if(p>0) eqT_p++; }
    if(C1==0) eqC1++; if(C2a==0) eqC2a++; if(C2s==0) eqC2s++; if(W==0) eqW++;
    if(Dalpha<sdec) Dlt++; else if(Dalpha==sdec) Deq++; else Dgt++;
    if(T<minT) minT=T; if(T<0) {} // keep count
    if(C1<minC1) minC1=C1; if(C2a<minC2a) minC2a=C2a; if(C2s<minC2s) minC2s=C2s; if(W<minW) minW=W;
    if(p>0 && T<minTpos) minTpos=T;
    if(Delta>=2 && T<minTDelta2) minTDelta2=T;
    vector<i64> al(q+1); for(int i=0;i<=q;i++) al[i]=alpha[i];
    if(!hasBestT || T<bestT.T) setRec(bestT,hasBestT,m,q,e,sdec,n,p,rho,L,(int)Dq,W,W0,T,C1,C2a,C2s,al);
    if(p>0 && (!hasBestTpos || T<bestTpos.T)) setRec(bestTpos,hasBestTpos,m,q,e,sdec,n,p,rho,L,(int)Dq,W,W0,T,C1,C2a,C2s,al);
    if(Delta>=2 && (!hasBestTDelta2 || T<bestTDelta2.T)) setRec(bestTDelta2,hasBestTDelta2,m,q,e,sdec,n,p,rho,L,(int)Dq,W,W0,T,C1,C2a,C2s,al);
    if(!hasBestC1 || C1<bestC1.C1) setRec(bestC1,hasBestC1,m,q,e,sdec,n,p,rho,L,(int)Dq,W,W0,T,C1,C2a,C2s,al);
    if(!hasBestC2a || C2a<bestC2a.C2a) setRec(bestC2a,hasBestC2a,m,q,e,sdec,n,p,rho,L,(int)Dq,W,W0,T,C1,C2a,C2s,al);
    if(!hasBestC2s || C2s<bestC2s.C2s) setRec(bestC2s,hasBestC2s,m,q,e,sdec,n,p,rho,L,(int)Dq,W,W0,T,C1,C2a,C2s,al);
    if(!hasBestW || W<bestW.W) setRec(bestW,hasBestW,m,q,e,sdec,n,p,rho,L,(int)Dq,W,W0,T,C1,C2a,C2s,al);
}
static void rec(int r){
    if(r==M){ process(); return; }
    for(int v=1;v<=KMAX;v++){ kk[r]=v; if(partial_ok(r)) rec(r+1); }
    kk[r]=0;
}
static void printRec(const char* name,const Rec &b){
    cout << name << ": m="<<b.m<<" q="<<b.q<<" e="<<b.e<<" s="<<b.s<<" n="<<b.n<<" p="<<b.p
         <<" rho="<<b.rho<<" L="<<b.L<<" Dq="<<b.Dq<<" W="<<b.W<<" W0="<<b.W0
         <<" T="<<b.T<<" C1="<<b.C1<<" C2a="<<b.C2a<<" C2s="<<b.C2s<<" k=";
    for(size_t i=0;i<b.k.size();i++) cout<<b.k[i]<<(i+1==b.k.size()?"":" ");
    cout<<" alpha=";
    for(size_t i=0;i<b.alpha.size();i++) cout<<b.alpha[i]<<(i+1==b.alpha.size()?"\n":" ");
}
int main(int argc,char**argv){
    if(argc<4){ cerr<<"usage: box_scan mmin mmax kmax\n"; return 2; }
    int mmin=stoi(argv[1]), mmax=stoi(argv[2]); KMAX=stoi(argv[3]);
    for(M=mmin;M<=mmax;M++){ long long before=total; rec(1); cerr<<"  m="<<M<<" rows="<<(total-before)<<"\n"; }
    cout<<"SEGMENT m="<<mmin<<".."<<mmax<<" kmax="<<KMAX<<" total="<<total<<"\n";
    cout<<"VIOLATIONS T="<<violT<<" C1="<<violC1<<" C2a="<<violC2a<<" C2s="<<violC2s<<" W="<<violW<<"\n";
    cout<<"LEMMA (s=1: Delta>=floor(q/2); s>=2: Delta>=q-1): checked="<<lemmaDeltaChecked<<" violations="<<lemmaDeltaViol<<"\n";
    cout<<"SUFFICIENT (s>=2 condition or s=1,n>=3 => T>=0): checked="<<suffChecked<<" violations="<<suffViol<<"\n";
    cout<<"D_alpha vs s: less="<<Dlt<<" equal="<<Deq<<" greater="<<Dgt<<"\n";
    cout<<"EQUALITIES T="<<eqT<<" (with p>0: "<<eqT_p<<") C1="<<eqC1<<" C2a="<<eqC2a<<" C2s="<<eqC2s<<" W="<<eqW<<"\n";
    cout<<"MIN T="<<minT<<" C1="<<minC1<<" C2a="<<minC2a<<" C2s="<<minC2s<<" W="<<minW
        <<" T(p>0)="<<minTpos<<" T(Delta>=2)="<<minTDelta2<<"\n";
    printRec("BEST_T",bestT); printRec("BEST_T_p_gt_0",bestTpos); printRec("BEST_T_Delta_ge_2",bestTDelta2);
    printRec("BEST_C1",bestC1); printRec("BEST_C2a",bestC2a); printRec("BEST_C2s",bestC2s); printRec("BEST_W",bestW);
    return 0;
}
