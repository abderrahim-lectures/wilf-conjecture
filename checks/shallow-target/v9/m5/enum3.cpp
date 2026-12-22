// Exact Kunz-vector enumerator + profile-coordinate certificate checks for
// "Profile-coordinate reduction of Target (T): the T=0 slice and pair accounting".
// Usage: enum3 M qmin qmax outfile
// Dumps all open-region rows; prints a summary line with exact counters.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int M,QMIN,QMAX; FILE* OUT; FILE* OUT2;
ll total_valid=0, t0_rows=0, open_rows=0, t0_open=0;
ll minTp_open=LLONG_MAX, minTp_t0open=LLONG_MAX, minTp_t0=LLONG_MAX;
ll viol_open=0, viol_t0=0, eq_open=0, t0eq=0, t0eq_open=0;
ll fail_ident=0, fail_lemB=0, fail_cap=0, fail_genident=0, fail_lemmaA=0, fail_B1=0, fail_t0pair=0;
ll hsum=0;
vector<int> K; int mcur,qcur;
void compute(){
    int m=mcur, q=qcur;
    ll w[160]; w[0]=0; ll maxw=0;
    for (int r=1;r<m;r++){ w[r]= r + (ll)m*K[r]; maxw=max(maxw,w[r]); }
    ll c = maxw - m + 1; if (c<=0) return;
    ll qa = (c + m - 1)/m; if (qa != q) return;
    ll rho = (ll)q*m - c; if (rho < 0 || rho > m-2) return;
    auto inS = [&](ll x)->bool{ return x >= w[x % m]; };
    vector<char> dec(m,0);
    for (int r=1;r<m;r++) for (int i=1;i<m;i++){ ll d=w[r]-w[i]; if (d>0 && inS(d)){ dec[r]=1; break; } }
    ll s=0; for(int r=1;r<m;r++) s+=dec[r];
    ll e = m - s;
    ll ell=0; for (ll x=0;x<c;x++) if (inS(x)) ell++;
    ll n=0, pq=0;
    for (int r=1;r<m;r++) if (!dec[r]){ if (w[r]<c) n++; else if (w[r]<c+m) pq++; }
    if (m<c) n++;
    ll r0 = m-1-rho;
    ll Delta=0,h=0,D=0,T=0,aq=0,VT=0,Lpp=0;
    vector<ll> xd; vector<int> Hset;
    for (int r=1;r<m;r++){
        ll b=(r<=r0)?q:q-1; ll dr=b-K[r]; Delta+=dr;
        if (dr>0){h++; D+=dr-1; xd.push_back(dr); Hset.push_back(r);}
        if (dec[r]){ if (dr>0){T++; VT+=dr;} else aq++; }
        if (!dec[r]){ int lev=(int)((w[r]+rho)/m); if (lev<=q-1) Lpp += (lev-1); }
    }
    if (m<c){ int levm=(int)((m+rho)/m); if (levm<=q-1) Lpp += (levm-1); }
    ll W=e*ell-c, W0=n*ell-(ll)q*(m-pq)+rho, Tp=W0+pq;
    // --- identity checks ---
    if (ell-q!=Delta || s!=T+aq || n!=1+h-T || m!=1+h+pq+aq) fail_ident++;
    ll prof = rho+pq+n*(n-1)*(ll)(q-1)-n*Lpp+n*VT-(ll)q*s;
    if (prof!=Tp) fail_ident++;
    if (Delta != (ll)(q-1)*(n-1)-Lpp+VT) fail_ident++;
    // Lemma A: W0+pq >= rho+pq+n(n-1)+(n-q)T-q*aq
    ll LA = rho+pq+n*(n-1)+(n-q)*T-(ll)q*aq;
    if (LA > Tp) fail_lemmaA++;
    total_valid++; hsum += rho;
    if (T==0){ t0_rows++; if (Tp<minTp_t0) minTp_t0=Tp; }
    if (Tp < pq && T==0) viol_t0++;
    if (Tp == pq && T==0){ t0eq++; if(OUT2) fprintf(OUT2,"m=%d q=%d rho=%lld s=%lld n=%lld pq=%lld h=%lld T=%lld aq=%lld D=%lld Delta=%lld W0=%lld Tp=%lld\n",m,q,rho,s,n,pq,h,T,aq,D,Delta,W0,Tp); }
    // --- general pair accounting over H (size h), deficits xd ---
    // all pairs (with repetition)
    ll sumall=0; ll nsmall=0, sumsmall=0;
    for (size_t i=0;i<xd.size();i++) for (size_t j=i;j<xd.size();j++){
        ll dd=xd[i]+xd[j]; sumall += dd;
        if (dd <= q-2){ nsmall++; sumsmall += dd; }
    }
    if (sumall != (h+1)*Delta) fail_genident++;
    // chosen witness pairs for all s decomposable nonzero Apery elements
    ll sumchosen=0, cp1=0, cm1=0;
    for (int r=1;r<m;r++) if (dec[r]){
        bool found=false;
        for (int i=1;i<m && !found;i++) for (int j=i;j<m && !found;j++){
            if (w[i]+w[j]==w[r]){
                int lamr=(int)((w[r]+rho)/m), lami=(int)((w[i]+rho)/m), lamj=(int)((w[j]+rho)/m);
                int kap = lamr-lami-lamj;
                found=true;
                sumchosen += ( (ll)q - (lami) ) ; // placeholder, replaced below
            }
        }
    }
    // recompute chosen sums exactly in deficit terms
    sumchosen=0; cp1=0; cm1=0;
    for (int r=1;r<m;r++) if (dec[r]){
        int found_i=-1, found_j=-1;
        for (int i=1;i<m && found_i<0;i++) for (int j=i;j<m;j++){
            if (w[i]+w[j]==w[r]){ found_i=i; found_j=j; break; }
        }
        if (found_i<0){ fail_genident++; continue; }
        int lamr=(int)((w[r]+rho)/m), lami=(int)((w[found_i]+rho)/m), lamj=(int)((w[found_j]+rho)/m);
        int kap = lamr-lami-lamj;
        int dri=(int)((r<=r0?q:q-1)-K[found_i]), drj=(int)((found_i<=r0?q:q-1)-K[found_j]);
        (void)dri;(void)drj;
        // d values from xd via w: d_x = q - lam_x
        ll da = q - lami, db = q - lamj;
        sumchosen += da+db;
        if (kap==1) cp1++;
        if (kap==-1) cm1++;
        if (kap<-1||kap>1) fail_genident++;
    }
    ll sumunch = sumall - sumchosen;
    if (sumunch < 0) fail_genident++;
    ll rhs = rho+pq - T*Delta + VT + sumunch + cp1 - cm1;
    if (rhs != Tp) fail_genident++;
    if (cm1 > rho) fail_cap++;
    // B1 bound: Tp >= pq + VT + (sumsmall + 2*max(0,unch-nsmall)) - T*Delta
    ll unch = h*(h+1)/2 - s;
    ll sumunch_lb = sumsmall + 2*max(0LL, unch - nsmall);
    ll B1 = pq + VT + sumunch_lb - T*Delta;
    if (B1 > Tp) fail_B1++;
    // T=0 congruence: W0+pq = rho+pq+n*Delta_B - q*aq ; equality Tp==pq iff ...
    if (T==0){
        // every decomposable is a 2-sum of two elements of B (primitives in levels 1..q-1 except m)
        vector<int> Bset;
        for (int r=1;r<m;r++) if (!dec[r] && w[r]<c && w[r]!=m) Bset.push_back(r);
        if ((ll)Bset.size() != n-1) fail_lemB++;
        for (int r=1;r<m;r++) if (dec[r]){
            bool ok=false;
            for (size_t i=0;i<Bset.size() && !ok;i++) for (size_t j=i;j<Bset.size() && !ok;j++)
                if (w[Bset[i]]+w[Bset[j]]==w[r]) ok=true;
            if (!ok) fail_t0pair++;
        }
    }
    bool open = (s>=2 && n>=3 && n<s && h>=4);
    if (open){
        open_rows++;
        if (Tp<minTp_open) minTp_open=Tp;
        if (Tp<0) viol_open++;
        if (Tp==0){ eq_open++; }
        if (T==0){ t0_open++; if (Tp<minTp_t0open) minTp_t0open=Tp; if (Tp==pq) t0eq_open++; }
        if (OUT) fprintf(OUT,"m=%d q=%d rho=%lld s=%lld n=%lld pq=%lld h=%lld T=%lld aq=%lld D=%lld Delta=%lld W0=%lld Tp=%lld B1=%lld\n",
            m,q,rho,s,n,pq,h,T,aq,D,Delta,W0,Tp,B1);
    }
}
void dfs(int r){
    int m=mcur,q=qcur;
    if (r==m){ compute(); return; }
    for (int val=1; val<=q; val++){
        bool ok=true;
        for (int i=1;i<r;i++) if (i+r>m){ if (K[i]+val+1<K[i+r-m]){ok=false;break;} }
        if (ok && 2*r>m && 2*r!=m && 2*val+1<K[2*r-m]) ok=false;
        if (ok) for (int i=1;i<=r/2;i++){ int j=r-i; if (j>=1&&j<r&&K[i]+K[j]<val){ok=false;break;} }
        if (ok){ K[r]=val; dfs(r+1); K[r]=0; }
    }
}
int main(int argc,char**argv){
    M=atoi(argv[1]); QMIN=atoi(argv[2]); QMAX=atoi(argv[3]);
    OUT = strcmp(argv[4],"-")==0? nullptr : fopen(argv[4],"w"); OUT2 = nullptr;
    K.assign(M+3,0);
    for (int m=2;m<=M;m++) for (int q=QMIN;q<=QMAX&&q<=m;q++){ mcur=m;qcur=q; dfs(1); }
    printf("BOX M=%d q=[%d,%d] valid=%lld t0_rows=%lld open_rows=%lld t0_open=%lld minTp_open=%lld minTp_t0open=%lld minTp_t0=%lld viol_open=%lld viol_t0=%lld eq_open=%lld t0eq=%lld t0eq_open=%lld\n",
      M,QMIN,QMAX,total_valid,t0_rows,open_rows,t0_open,minTp_open,minTp_t0open,minTp_t0,viol_open,viol_t0,eq_open,t0eq,t0eq_open);
    printf("CHECKS fail_ident=%lld fail_lemA=%lld fail_genident=%lld fail_cap=%lld fail_B1=%lld fail_lemB=%lld fail_t0pair=%lld\n",
      fail_ident,fail_lemmaA,fail_genident,fail_cap,fail_B1,fail_lemB,fail_t0pair);
    if (OUT) fclose(OUT);
    return 0;
}
