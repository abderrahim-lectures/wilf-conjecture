// Fast exact sequential branch-and-bound search for concentrated depth-4
// forced-both signatures (K<=10, p4 given, dmax=0).
// Exact integer arithmetic only.
//
// Pruning predicates are those of .ultramath/smxy17cya/m5/work/search_k.cpp
// (defect 0, alpha2 bounds, exact carry-corrected U/V/W interval bounds,
//  triple/quad necessary bounds and max_last_value), plus the exact
// forced-both propagation that every pair sum s in [tau,T) must satisfy
// s-m not in {0} U Delta U D2_low (because every realization of a forced-both
// signature has alpha2+U=C(K+1,2)).
//
// CLI identical to inherited search_k.cpp:
//   search_k9_fast K a2 a3 a4 def rho_lo rho_hi p4target forced dmax nodecap allowfile
// Only forced=1, dmax=0, rho_lo==rho_hi is supported here.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static const int MAXK = 10;
static const int MAXS = 4096;

int K, tau_, T_, m_, rho_, a2_, a3_, a4_, p4t_;
int nallow=0;
int allowV[512], allowW[512];
int cur[MAXK+2];
ll nodes_cnt=0, leaves_cnt=0, found_cnt=0;
ll depth_nodes[MAXK+3];
ll node_cap=-1; bool capped=false;

// incremental pair/triple state
static bool pairMark[MAXS];
static bool inDelta[MAXS];
static int triCount[MAXS];
static int highTgood[MAXS];   // # distinct high triple sums s, target t=s-m in (0,tau), triple present, !pairMark[s]
static int badTarget[MAXS];   // # current high pair sums s with s-m == t, 0<t<tau
static int lowCount=0;
static int Vcur=0, Wcur=0;

inline int C2(int n){ return n*(n-1)/2; }
inline int C3(int n){ return n*(n-1)*(n-2)/6; }

// precomputed multiset counts for consecutive tails:
// F2[rem][k] = # 0<=a<=b<rem with a+b < k
// F3[rem][k] = # 0<=a<=b<=c<rem with a+b+c < k
// F4[rem][k] = # 0<=a<=b<=c<=d<rem with a+b+c+d < k
static int F2tab[16][64], F3tab[16][64], F4tab[16][64];
inline int f2(int rem,int k){
    if(rem<=0 || k<=0) return 0;
    if(k>=2*rem-1) return rem*(rem+1)/2;
    return F2tab[rem][k];
}
inline int f3(int rem,int k){
    if(rem<=0 || k<=0) return 0;
    if(k>=3*rem-2) return rem*(rem+1)*(rem+2)/6;
    return F3tab[rem][k];
}
inline int f4(int rem,int k){
    if(rem<=0 || k<=0) return 0;
    if(k>=4*rem-3) return rem*(rem+1)*(rem+2)*(rem+3)/24;
    return F4tab[rem][k];
}
void build_tables(){
    memset(F2tab,0,sizeof(F2tab)); memset(F3tab,0,sizeof(F3tab)); memset(F4tab,0,sizeof(F4tab));
    for(int rem=0;rem<=12;rem++){
        static int h2[64],h3[64],h4[64];
        memset(h2,0,sizeof(h2)); memset(h3,0,sizeof(h3)); memset(h4,0,sizeof(h4));
        for(int a=0;a<rem;a++)
          for(int b=a;b<rem;b++){
            if(a+b<63) h2[a+b]++;
            for(int c=b;c<rem;c++){
                if(a+b+c<63) h3[a+b+c]++;
                for(int d=c;d<rem;d++){
                    if(a+b+c+d<63) h4[a+b+c+d]++;
                }
            }
          }
        int s2=0,s3=0,s4=0;
        for(int k=0;k<63;k++){
            F2tab[rem][k]=s2; s2+=h2[k];
            F3tab[rem][k]=s3; s3+=h3[k];
            F4tab[rem][k]=s4; s4+=h4[k];
        }
    }
}

inline int count4_lt_prefix(const int* A, int n, int limit){
    int cnt=0;
    for(int i=0;i<n;i++){ int ai=A[i]; if(4*ai>=limit) break;
      for(int j=i;j<n;j++){ int s1=ai+A[j]; if(s1+2*A[j]>=limit) break;
        for(int l=j;l<n;l++){ int s2=s1+A[l]; if(s2+A[l]>=limit) break;
          for(int q=l;q<n;q++){ if(s2+A[q]>=limit) break; cnt++; } } } }
    return cnt;
}
inline int count3_lt(const int* A, int n, int limit){
    int cnt=0;
    for(int i=0;i<n;i++){ int ai=A[i]; if(3*ai>=limit) break;
      for(int j=i;j<n;j++){ int s=ai+A[j]; if(s+A[j]>=limit) break;
        for(int l=j;l<n;l++){ if(s+A[l]>=limit) break; cnt++; } } }
    return cnt;
}
// count 4-multisets of prefix[0..nk-1] + consecutive tail next..next+rem-1 with sum < limit
inline int count4_lt_tail(const int* prefix, int nk, int next, int rem, int limit){
    int cnt = count4_lt_prefix(prefix, nk, limit);
    // r=3 tail + 1 prefix
    for(int i=0;i<nk;i++) cnt += f3(rem, limit - prefix[i] - 3*next);
    // r=2 tail + 2 prefix
    for(int i=0;i<nk;i++) for(int j=i;j<nk;j++)
        cnt += f2(rem, limit - prefix[i] - prefix[j] - 2*next);
    // r=1 tail + 3 prefix
    for(int i=0;i<nk;i++) for(int j=i;j<nk;j++) for(int l=j;l<nk;l++){
        int k0 = limit - next - prefix[i] - prefix[j] - prefix[l];
        if(k0>0) cnt += (k0<rem?k0:rem);
    }
    // r=4 tail
    cnt += f4(rem, limit - 4*next);
    return cnt;
}

// ---- incremental updates of Vcur, Wcur ----
inline int Bval(int t){ return (inDelta[t]?1:0)+(pairMark[t]?1:0)+(triCount[t]>0?1:0); }
inline void updateB(int t, int oldB, int newB){
    if(t<=0 || t>=tau_) return;
    if(oldB==0 && newB>0) Wcur -= highTgood[t];
    else if(oldB>0 && newB==0) Wcur += highTgood[t];
}
inline void setInDelta(int t, bool val){
    if(inDelta[t]==val) return;
    int oldB=Bval(t);
    if(t>0 && t<tau_ && triCount[t]>0 && !pairMark[t]){
        if(val) Vcur--; else Vcur++;
    }
    inDelta[t]=val;
    updateB(t, oldB, Bval(t));
}
inline void setPairMark(int s, bool val){
    if(pairMark[s]==val) return;
    if(s<tau_){
        int oldB=Bval(s);
        if(s>0 && triCount[s]>0 && !inDelta[s]){
            if(val) Vcur--; else Vcur++;
        }
        pairMark[s]=val;
        updateB(s, oldB, Bval(s));
    } else if(s>=tau_ && s<T_){
        if(s<m_){
            if(triCount[s]>0){ if(val) Wcur--; else Wcur++; }
        } else {
            int t=s-m_;
            if(t>0 && t<tau_ && triCount[s]>0){
                if(val){ highTgood[t]--; if(Bval(t)==0) Wcur--; }
                else { highTgood[t]++; if(Bval(t)==0) Wcur++; }
            }
        }
        pairMark[s]=val;
    } else {
        pairMark[s]=val;
    }
}
// change triCount[s] by delta (+1/-1), updating Vcur/Wcur when presence crosses 0
inline void toggleTriple(int s, int delta){
    int oldc=triCount[s];
    triCount[s]=oldc+delta;
    bool po=oldc>0, pn=(oldc+delta)>0;
    if(po==pn) return;
    if(s>0 && s<tau_){
        int oldB=Bval(s); // triCount[s] was just updated above; recompute oldB explicitly
        oldB = (inDelta[s]?1:0)+(pairMark[s]?1:0)+(po?1:0);
        if(!inDelta[s] && !pairMark[s]){ if(pn) Vcur++; else Vcur--; }
        updateB(s, oldB, Bval(s));
    } else if(s>=tau_ && s<T_){
        if(s<m_){
            if(!pairMark[s]){ if(pn) Wcur++; else Wcur--; }
        } else {
            int t=s-m_;
            if(t>0 && t<tau_ && !pairMark[s]){
                if(pn){ highTgood[t]++; if(Bval(t)==0) Wcur++; }
                else { highTgood[t]--; if(Bval(t)==0) Wcur--; }
            }
        }
    }
}

inline int max_last_value(int k){
    int rem=K-k;
    int next = k? cur[k-1]+1 : 1;
    int A[MAXK+1];
    for(int i=0;i<k;i++) A[i]=cur[i];
    for(int t=0;t<rem;t++) A[k+t]=next+t;
    if(A[K-1]>=tau_) return tau_-1;
    int zmax=count4_lt_tail(cur,k,next,rem,tau_);
    int req=a4_-zmax; if(req<=0) return tau_-1;
    int lo=next+rem-1;
    if(lo>=tau_) return tau_-1;
    // P = cur[0..k-1] + next..next+rem-2 (length K-1)
    int P[MAXK+1], np=0;
    for(int i=0;i<k;i++) P[np++]=cur[i];
    for(int t=0;t<rem-1;t++) P[np++]=next+t;
    int fixed = count3_lt(P,K-1,T_);
    int need = req - fixed;
    if(need<=0) return tau_-1;
    int thr[64], m=0;
    for(int i=0;i<np;i++) for(int j=i;j<np;j++) thr[m++] = T_-1-(P[i]+P[j]);
    for(int i=0;i<np;i++) thr[m++] = (T_-1-P[i])/2;
    thr[m++] = (T_-1)/3;
    if(need>m) return lo-1;
    nth_element(thr, thr+(m-need), thr+m);
    int maxv = thr[m-need];
    if(maxv>tau_-1) maxv=tau_-1;
    return maxv;
}

inline void leaf_eval(){
    leaves_cnt++;
    int m=m_, rho=rho_;
    static unsigned char lev[2048];
    for(int i=0;i<m;i++) lev[i]=99;
    lev[rho % m]=0;
    int idx;
    for(int i=0;i<K;i++){ int s=cur[i]; int j=1+(s+rho)/m; if(j<=4){ idx=(s+rho)%m; if(j<lev[idx]) lev[idx]=(unsigned char)j; } }
    for(int i=0;i<K;i++) for(int j=i;j<K;j++){ int s=cur[i]+cur[j]; int lv=2+(s+rho)/m; if(lv<=4){ idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=(unsigned char)lv; } }
    for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int l=j;l<K;l++){ int s=cur[i]+cur[j]+cur[l]; int lv=3+(s+rho)/m; if(lv<=4){ idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=(unsigned char)lv; } }
    for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int l=j;l<K;l++) for(int q=l;q<K;q++){ int s=cur[i]+cur[j]+cur[l]+cur[q]; int lv=4+(s+rho)/m; if(lv<=4){ idx=(s+rho)%m; if(lv<lev[idx]) lev[idx]=(unsigned char)lv; } }
    if(lev[m-1]<=3) return;
    int a2=0,a3=0,a4=0,p4=0;
    for(int r=0;r<m;r++){ int j=lev[r]; if(j==2)a2++; else if(j==3)a3++; else if(j==4)a4++; else if(j>4)p4++; }
    if(p4==p4t_ && a2==a2_ && a3==a3_ && a4==a4_){
        found_cnt++;
        if(found_cnt<=5){
            printf("FOUND K=%d sig=(%d,%d,%d) p4=%d m=%d rho=%d D=(", K,a2_,a3_,a4_,p4t_,m_,rho_);
            for(int i=0;i<K;i++) printf("%d%s",cur[i],i+1<K?",":"");
            printf(")\n"); fflush(stdout);
        }
    }
}

inline void undo_add(int k, int v, int nps, int* ps, int nts, int* ts, int nbad, int* bads);


inline void fut_triple_counts_g(const int* Cpre, int nk, const int* g, int rem, int& fv, int& fw){
    fv=0; fw=0;
    // r=1: one future + pair prefix
    for(int a=0;a<rem;a++){
        int ga=g[a];
        for(int i=0;i<nk;i++) for(int j=i;j<nk;j++){
            int s=ga+Cpre[i]+Cpre[j];
            if(s<tau_) fv++;
            if(s<T_) fw++;
        }
    }
    // r=2: two future + one prefix
    for(int a=0;a<rem;a++) for(int b=a;b<rem;b++){
        int sab=g[a]+g[b];
        for(int i=0;i<nk;i++){
            int s=sab+Cpre[i];
            if(s<tau_) fv++;
            if(s<T_) fw++;
        }
    }
    // r=3: three future
    for(int a=0;a<rem;a++) for(int b=a;b<rem;b++) for(int c=b;c<rem;c++){
        int s=g[a]+g[b]+g[c];
        if(s<tau_) fv++;
        if(s<T_) fw++;
    }
}


// Slot/matching upper bounds on how many new distinct V/W triple sums future triples can add.
// Uses elementwise lower bound g on the future completion; every future triple multiset has
// minimal possible sum = same multiset with future slots replaced by g.
static int histV[MAXS], histW[MAXS], seenstamp[MAXS], stampcnt=0;
inline void compute_future_slot_bounds(const int* cur,int nk,const int* g,int rem,
                                       int Vcur,int Wcur,int& Vslot_ub,int& Wslot_ub){
    int K_=K;
    int Z[MAXK+2];
    for(int i=0;i<nk;i++) Z[i]=cur[i];
    for(int t=0;t<rem;t++) Z[nk+t]=g[t];
    int st=++stampcnt;
    if(stampcnt>2000000000){ memset(seenstamp,0,sizeof(seenstamp)); stampcnt=1; st=1; }
    for(int i=0;i<K_;i++) for(int j=i;j<K_;j++) for(int l=j;l<K_;l++){
        if(l<nk) continue;
        int s=Z[i]+Z[j]+Z[l];
        if(s<=0) continue;
        if(s<tau_){
            if(seenstamp[s]!=st){seenstamp[s]=st;histV[s]=0;histW[s]=0;}
            histV[s]++;
        }
        if(s<T_){
            int Lw = s>tau_? s : tau_;
            if(Lw<T_){
                if(seenstamp[Lw]!=st){seenstamp[Lw]=st;histV[Lw]=0;histW[Lw]=0;}
                histW[Lw]++;
            }
        }
    }
    int matchedV=0, ps=tau_-1;
    for(int L=tau_-1; L>=1; L--){
        if(seenstamp[L]!=st || histV[L]==0) continue;
        int cnt=histV[L];
        while(cnt>0 && ps>=L){
            int s=ps--;
            if(triCount[s]==0 && !inDelta[s] && !pairMark[s]){ matchedV++; cnt--; }
        }
    }
    int matchedW=0; ps=T_-1;
    for(int L=T_-1; L>=tau_; L--){
        if(seenstamp[L]!=st || histW[L]==0) continue;
        int cnt=histW[L];
        while(cnt>0 && ps>=L){
            int s=ps--;
            bool good=false;
            if(triCount[s]==0 && !pairMark[s]){
                if(s<m_) good=true;
                else {
                    int t=s-m_;
                    if(t>0 && t<tau_ && !inDelta[t] && !pairMark[t] && triCount[t]==0) good=true;
                }
            }
            if(good){ matchedW++; cnt--; }
        }
    }
    Vslot_ub = Vcur + matchedV;
    Wslot_ub = Wcur + matchedW;
}

inline bool try_add(int k, int v, int& nps, int* ps, int& nts, int* ts, int& nbad, int* bads){
    nps=nts=nbad=0;
    if(k>0 && v<=cur[k-1]) return false;
    if(v==tau_-1) return false; // c-1=3m+tau-1 becomes representable
    if(pairMark[v]) return false;
    if(badTarget[v]>0) return false;
    ps[nps++]=2*v;
    for(int i=0;i<k;i++) ps[nps++]=v+cur[i];
    for(int i=0;i<nps;i++){ if(pairMark[ps[i]]) return false; if(ps[i]==tau_-1) return false; }
    int nlow=0, newLow[MAXK+2];
    for(int i=0;i<nps;i++){
        int s=ps[i];
        if(s<tau_){ if(badTarget[s]>0) return false; newLow[nlow++]=s; }
    }
    if(lowCount+nlow>a2_) return false;
    for(int i=0;i<nps;i++){
        int s=ps[i];
        if(s>=tau_){
            int t=s-m_;
            if(t==0) return false;
            if(t>0 && t<tau_){
                if(inDelta[t]) return false;
                if(pairMark[t]) return false;
                if(t==v) return false;
                for(int j=0;j<nlow;j++) if(newLow[j]==t) return false;
            }
        }
    }
    int nk=k+1, rem=K-nk, next=v+1;
    if(next+rem-1 > tau_-1) return false;
    int A[MAXK+1], B[MAXK+1];
    for(int i=0;i<k;i++){ A[i]=cur[i]; B[i]=cur[i]; }
    A[k]=v; B[k]=v;
    for(int t=0;t<rem;t++){ A[nk+t]=next+t; B[nk+t]=tau_-rem+t; }
    int minAdd=0, maxAdd=0;
    for(int i=0;i<K;i++) for(int j=i;j<K;j++){
        if(i>=nk || j>=nk){
            if(A[i]+A[j]<tau_) maxAdd++;
            if(B[i]+B[j]<tau_) minAdd++;
        }
    }
    if(lowCount+nlow+minAdd>a2_) return false;
    if(lowCount+nlow+maxAdd<a2_) return false;
    // construct triple sums and enforce conductor condition tau-1 not in D1 U D2 U D3
    ts[nts++]=3*v;
    for(int i=0;i<k;i++) ts[nts++]=2*v+cur[i];
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) ts[nts++]=v+cur[i]+cur[j];
    for(int i=0;i<nts;i++) if(ts[i]==tau_-1) return false;
    // ---- commit ----
    setInDelta(v, true);
    for(int i=0;i<nps;i++) setPairMark(ps[i], true);
    for(int i=0;i<nps;i++){
        int s=ps[i];
        if(s<tau_) lowCount++;
        else {
            int t=s-m_;
            if(t>0 && t<tau_){ badTarget[t]++; bads[nbad++]=t; }
        }
    }
    for(int i=0;i<nts;i++) toggleTriple(ts[i], +1);
    cur[k]=v;
    // ---- prune checks at new state size nk ----
    int newpairs_lt=0, newpairs_ge_max=0, futV=0, futWT=0;
    if(rem>0){
        int Cpre[MAXK+1];
        for(int i=0;i<nk;i++) Cpre[i]=cur[i];
        // future pair multisets from A (minimal completion tail next..next+rem-1)
        newpairs_lt = f2(rem, tau_ - 2*next);
        for(int i=0;i<nk;i++){
            int k0 = tau_ - next - Cpre[i];
            if(k0>0) newpairs_lt += (k0<rem?k0:rem);
        }
        // future pair multisets from B (maximal completion tail tau-rem..tau-1)
        int bt = tau_-rem;
        int hi = T_ - 2*bt;      // rho+2rem
        int lo2 = tau_ - 2*bt;   // 2rem-tau
        newpairs_ge_max = f2(rem, hi) - f2(rem, lo2);
        for(int i=0;i<nk;i++) newpairs_ge_max += (Cpre[i]<rem ? Cpre[i] : rem);
        // future triple multisets (at least one tail element) in A, sums < tau and < T
        futV  = f3(rem, tau_ - 3*next);
        futWT = f3(rem, T_  - 3*next);
        for(int i=0;i<nk;i++){
            int c=Cpre[i];
            futV  += f2(rem, tau_ - c - 2*next);
            futWT += f2(rem, T_  - c - 2*next);
        }
        for(int i=0;i<nk;i++) for(int j=i;j<nk;j++){
            int sp=Cpre[i]+Cpre[j];
            int k1 = tau_ - next - sp;
            if(k1>0) futV += (k1<rem?k1:rem);
            int k2 = T_ - next - sp;
            if(k2>0) futWT += (k2<rem?k2:rem);
        }
    }
    int V_ub = Vcur + futV;
    int V_lb = Vcur - rem - newpairs_lt; if(V_lb<0) V_lb=0;
    int W_ub = Wcur + futWT;
    int W_lb = Wcur - newpairs_ge_max - rem - newpairs_lt - futV; if(W_lb<0) W_lb=0;
    if(rem==0){ V_lb=V_ub=Vcur; W_lb=W_ub=Wcur; }
    bool okallow=false;
    for(int i=0;i<nallow;i++){
        if(allowV[i]>=V_lb && allowV[i]<=V_ub && allowW[i]>=W_lb && allowW[i]<=W_ub){ okallow=true; break; }
    }
    if(!okallow){ undo_add(k,v,nps,ps,nts,ts,nbad,bads); return false; }
    if(rem>0){
        // Tighter sound upper bounds on futV/futWT using the low-pair budget.
        int rbudget = a2_ - lowCount;
        if(rbudget<0){ undo_add(k,v,nps,ps,nts,ts,nbad,bads); return false; }
        int r0=0;
        while((r0+1)*(r0+2)/2 <= rbudget) r0++;
        int LB[MAXK+2];
        for(int t=0;t<rem;t++) LB[t]=next+t;
        // Golomb-ruler (distinct positive differences <=> all pair sums distinct incl doubles):
        // any t+1 future elements have span >= t(t+1)/2 (distinct differences in [1,span]).
        for(int t=0;t<rem;t++){ int lbg=next+t*(t+1)/2; if(LB[t]<lbg) LB[t]=lbg; }
        // w prefix-element low pairs consume w units of the budget
        for(int w=1;w<=nk;w++){
            int idx = rbudget / w;
            if(idx<rem){
                int th = tau_ - cur[w-1];
                if(LB[idx]<th) LB[idx]=th;
            }
        }
        if(r0<rem){
            int th2 = (tau_+1)/2;
            if(LB[r0]<th2) LB[r0]=th2;
        }
        int g[MAXK+2]; int prevv=cur[nk-1]; bool gfeas=true;
        for(int t=0;t<rem;t++){
            int val = LB[t] > prevv+1 ? LB[t] : prevv+1;
            while(val<tau_ && (pairMark[val] || badTarget[val]>0 || val==tau_-1)) val++;
            if(val>=tau_){ gfeas=false; break; }
            g[t]=val; prevv=val;
        }
        if(!gfeas){ undo_add(k,v,nps,ps,nts,ts,nbad,bads); return false; }
        int fvg,fwg;
        fut_triple_counts_g(cur,nk,g,rem,fvg,fwg);
        if(fvg<futV) futV=fvg;
        if(fwg<futWT) futWT=fwg;
        V_ub = Vcur + futV;
        W_ub = Wcur + futWT;
        int Vslot,Wslot;
        compute_future_slot_bounds(cur,nk,g,rem,Vcur,Wcur,Vslot,Wslot);
        if(Vslot<V_ub) V_ub=Vslot;
        if(Wslot<W_ub) W_ub=Wslot;
        if(V_ub<V_lb) V_ub=V_lb;
        if(W_ub<W_lb) W_ub=W_lb;
        okallow=false;
        for(int i=0;i<nallow;i++){
            if(allowV[i]>=V_lb && allowV[i]<=V_ub && allowW[i]>=W_lb && allowW[i]<=W_ub){ okallow=true; break; }
        }
        if(!okallow){ undo_add(k,v,nps,ps,nts,ts,nbad,bads); return false; }
    }
    if( (C2(K+1)-a2_) + V_ub < a3_){ undo_add(k,v,nps,ps,nts,ts,nbad,bads); return false; }
    if(W_ub < a4_){
        int zmax = count4_lt_tail(cur,nk,next,rem,tau_);
        if(W_ub + zmax < a4_){ undo_add(k,v,nps,ps,nts,ts,nbad,bads); return false; }
    }
    return true;
}

inline void undo_add(int k, int v, int nps, int* ps, int nts, int* ts, int nbad, int* bads){
    cur[k]=0;
    for(int i=nts-1;i>=0;i--) toggleTriple(ts[i], -1);
    for(int i=0;i<nbad;i++) badTarget[bads[i]]--;
    for(int i=nps-1;i>=0;i--){
        int s=ps[i];
        if(s<tau_) lowCount--;
        setPairMark(s, false);
    }
    setInDelta(v, false);
}

void dfs(int k){
    nodes_cnt++; depth_nodes[k]++;
    if(node_cap>=0 && nodes_cnt>=node_cap){ capped=true; return; }
    if(k==K){ leaf_eval(); return; }
    int rem=K-k;
    int low=k? cur[k-1]+1 : 1;
    int high=tau_-1-(rem-1);
    if(k>=1){
        int ml=max_last_value(k);
        if(k==K-1) high=min(high,ml);
        else high=min(high,ml-(rem-1));
    }
    if(low>high) return;
    for(int v=low; v<=high; v++){
        int nps,nts,nbad;
        int ps[MAXK+2], ts[80], bads[MAXK+2];
        if(!try_add(k,v,nps,ps,nts,ts,nbad,bads)) continue;
        dfs(k+1);
        undo_add(k,v,nps,ps,nts,ts,nbad,bads);
        if(capped) return;
    }
}



struct CaseResult { ll nodes, leaves, found; ll depth[MAXK+2]; double sec; bool capped; };
CaseResult run_case(int K_,int a2,int a3,int a4,int rho,int p4,
                    ll node_cap_, const vector<pair<int,int>>& allow){
    K=K_; a2_=a2; a3_=a3; a4_=a4; p4t_=p4;
    node_cap=node_cap_;
    nallow=0;
    for(auto &vw : allow){ if(nallow<512){ allowV[nallow]=vw.first; allowW[nallow]=vw.second; nallow++; } }
    for(int i=0;i<MAXS;i++){ pairMark[i]=false; inDelta[i]=false; triCount[i]=0; highTgood[i]=0; badTarget[i]=0; }
    Vcur=Wcur=0; lowCount=0;
    m_ = K+1+a2_+a3_+a4_+p4t_;
    rho_=rho; tau_=m_-rho; T_=2*m_-rho;
    nodes_cnt=leaves_cnt=found_cnt=0; capped=false;
    for(int i=0;i<=MAXK+1;i++) depth_nodes[i]=0;
    auto t0=chrono::steady_clock::now();
    if(nallow>0 && tau_-1>=K) dfs(0);
    auto t1=chrono::steady_clock::now();
    CaseResult r;
    r.nodes=nodes_cnt; r.leaves=leaves_cnt; r.found=found_cnt; r.sec=chrono::duration<double>(t1-t0).count(); r.capped=capped;
    for(int i=0;i<=MAXK+1;i++) r.depth[i]=depth_nodes[i];
    return r;
}

int main(int argc,char**argv){
    build_tables();
    if(argc>=5 && string(argv[1])=="--batch10"){
        // usage: search_k10_batch --batch10 casesfile allowfile outfile [shard_idx num_shards] [nodecap]
        string casesfile=argv[2], allowfile=argv[3], outfile=argv[4];
        int shard_idx=0, num_shards=1; ll cap=-1;
        if(argc>=7){ shard_idx=atoi(argv[5]); num_shards=atoi(argv[6]); }
        if(argc>=8){ cap=atoll(argv[7]); }
        // preload allowed rows grouped by key (a2,a3,a4,rho,p4)
        unordered_map<string, vector<pair<int,int>>> allowmap;
        {
            ifstream af(allowfile);
            int aa,bb,cc,rr,dd,uu,vv,ww; string cat;
            while(af >> aa >> bb >> cc >> rr >> dd >> cat >> uu >> vv >> ww){
                if(uu != C2(11)-aa){ fprintf(stderr,"unexpected U=%d for a2=%d\n",uu,aa); return 3; }
                string key=to_string(aa)+" "+to_string(bb)+" "+to_string(cc)+" "+to_string(rr)+" "+to_string(dd);
                allowmap[key].push_back({vv,ww});
            }
        }
        // read existing complete keys for resume (ignore CAPPED lines)
        set<string> done;
        {
            ifstream old(outfile);
            string line;
            while(getline(old,line)){
                if(line.rfind("CASE10 ",0)==0 && line.find("CAPPED")==string::npos){
                    istringstream iss(line); string tag; int aa,bb,cc,de,rr,dd;
                    iss>>tag>>aa>>bb>>cc>>de>>rr>>dd;
                    done.insert(to_string(aa)+" "+to_string(bb)+" "+to_string(cc)+" "+to_string(de)+" "+to_string(rr)+" "+to_string(dd));
                }
            }
        }
        ofstream out(outfile, ios::app);
        ifstream cf(casesfile);
        string line; int idx=0, processed=0, skipped=0, nocase=0;
        while(getline(cf,line)){
            if(line.empty()) continue;
            int curidx=idx++;
            if(num_shards>1 && curidx % num_shards != shard_idx) continue;
            istringstream iss(line);
            string cat; int a2,a3,a4,def,rho,p4,cnt;
            if(!(iss>>cat>>a2>>a3>>a4>>def>>rho>>p4>>cnt)) continue;
            string key=to_string(a2)+" "+to_string(a3)+" "+to_string(a4)+" "+to_string(rho)+" "+to_string(p4);
            string resumekey=to_string(a2)+" "+to_string(a3)+" "+to_string(a4)+" "+to_string(def)+" "+to_string(rho)+" "+to_string(p4);
            if(done.count(resumekey)){ skipped++; continue; }
            auto it=allowmap.find(key);
            vector<pair<int,int>> empty;
            const vector<pair<int,int>>& al = (it==allowmap.end())? empty : it->second;
            CaseResult r=run_case(10,a2,a3,a4,rho,p4,cap,al);
            if(r.found>0){ fprintf(stderr,"FOUND CASE a2=%d a3=%d a4=%d rho=%d p4=%d found=%lld\n",a2,a3,a4,rho,p4,r.found); }
            if(r.leaves>0){ fprintf(stderr,"LEAVES>0 CASE a2=%d a3=%d a4=%d rho=%d p4=%d leaves=%lld\n",a2,a3,a4,rho,p4,r.leaves); }
            if(al.empty()) nocase++;
            out << "CASE10 " << a2 << " " << a3 << " " << a4 << " " << def << " " << rho << " " << p4
                << " nodes=" << r.nodes << " leaves=" << r.leaves << " found=" << r.found << " D=[";
            for(int i=0;i<=10;i++) out << (i?",":"") << r.depth[i];
            out << "]" << (r.capped?" CAPPED":"") << "\n";
            out.flush();
            processed++;
            if(processed%100==0){ fprintf(stderr,"progress shard %d: processed=%d skipped=%d nocase=%d\n",shard_idx,processed,skipped,nocase); fflush(stderr); }
        }
        fprintf(stderr,"shard %d done: processed=%d skipped=%d nocase=%d\n",shard_idx,processed,skipped,nocase);
        return 0;
    }
    // single-case mode
    if(argc<12){ fprintf(stderr,"usage: %s --batch10 cases allow out [shard n] [cap]\n       %s K a2 a3 a4 def rho rho p4 forced dmax nodecap allowfile\n",argv[0],argv[0]); return 1; }
    int K_=atoi(argv[1]); int a2=atoi(argv[2]); int a3=atoi(argv[3]); int a4=atoi(argv[4]);
    int def=atoi(argv[5]); int rho_lo=atoi(argv[6]); int rho_hi=atoi(argv[7]);
    int p4=atoi(argv[8]); int forced=atoi(argv[9]); int dmax=atoi(argv[10]);
    ll node_cap_=atoll(argv[11]);
    string allowfile = argc>12 ? argv[12] : "";
    if(forced!=1 || dmax!=0 || rho_lo!=rho_hi){ fprintf(stderr,"only forced=1 dmax=0 single-rho supported\n"); return 1; }
    if(K_>MAXK){ fprintf(stderr,"K too large\n"); return 1; }
    vector<pair<int,int>> allow;
    if(!allowfile.empty()){
        ifstream af(allowfile);
        int aa,bb,cc,rr,dd,uu,vv,ww; string cat;
        while(af >> aa >> bb >> cc >> rr >> dd >> cat >> uu >> vv >> ww){
            if(aa==a2 && bb==a3 && cc==a4 && rr==rho_lo && dd==p4){
                if(uu != C2(K_+1)-a2){ fprintf(stderr,"unexpected U=%d\n",uu); exit(3); }
                allow.push_back({vv,ww});
            }
        }
    }
    CaseResult r=run_case(K_,a2,a3,a4,rho_lo,p4,node_cap_,allow);
    if(nallow==0){ printf("NO_ALLOWED for sig=(%d,%d,%d) rho=%d p4=%d\n",a2,a3,a4,rho_lo,p4); return 2; }
    printf("CASE m=%d rho=%d nodes=%lld leaves=%lld found=%lld%s D=[",m_,rho_lo,r.nodes,r.leaves,r.found,r.capped?" CAPPED":"");
    for(int i=0;i<=K_;i++) printf("%s%lld",i?",":"",r.depth[i]);
    printf("]\n");
    printf("TOTAL K=%d sig=(%d,%d,%d) def=%d p4=%d forced=%d cases=1 nodes=%lld leaves=%lld found=%lld time=%.2f%s\n",
        K_,a2,a3,a4,def,p4,forced,r.nodes,r.leaves,r.found,r.sec,r.capped?" CAPPED":"");
    return 0;
}
