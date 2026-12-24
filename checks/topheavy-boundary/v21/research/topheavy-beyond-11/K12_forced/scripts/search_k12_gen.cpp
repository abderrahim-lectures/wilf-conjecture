// General exact sequential branch-and-bound search for concentrated depth-4
// K=11 realizations (generalized from the K=10 engine search_k10_gen.cpp; same
// inherited pruning rules with K=11 constants) with prescribed signature
// (alpha2,alpha3,alpha4), rho, p4,
// allowing pair collisions / absorbed pair sums / bad high pair sums with
// exact pair-loss budget dmax. Exact integer arithmetic only.
// State is incremental: pair multiplicities, triples, carry-corrected U,V,W,
// conductor condition tau-1 not in D1 u D2 u D3, and safe lower/upper bounds.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static const int MAXK = 12;
static const int MAXS = 4096;

int K, tau_, T_, m_, rho_, a2_, a3_, a4_, p4t_, dmax_;
int nallow=0;
int allowU[1024], allowV[1024], allowW[1024];
int cur[MAXK+2];
ll nodes_cnt=0, leaves_cnt=0, found_cnt=0;
ll depth_nodes[MAXK+3];
ll node_cap=-1; bool capped=false;
bool IGNORE_ALLOW=false;

static int pairCount[MAXS];
static bool pairMark[MAXS];
static bool inDelta[MAXS];
static int triCount[MAXS];
static int highTgood[MAXS];
// counters
int coll_cnt=0;
int lowPairDistinct=0, highPairDistinct=0, inDlow=0, badHigh=0;
int lowPairMult=0;
int Vcur=0, Wcur=0;

inline int C2(int n){ return n*(n-1)/2; }
inline int C3(int n){ return n*(n-1)*(n-2)/6; }
inline int clamp(int x,int lo,int hi){ return x<lo?lo:(x>hi?hi:x); }

// precomputed multiset counts for consecutive tails
static int F2tab[16][80], F3tab[16][80], F4tab[16][80];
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
        static int h2[80],h3[80],h4[80];
        memset(h2,0,sizeof(h2)); memset(h3,0,sizeof(h3)); memset(h4,0,sizeof(h4));
        for(int a=0;a<rem;a++)
          for(int b=a;b<rem;b++){
            if(a+b<79) h2[a+b]++;
            for(int c=b;c<rem;c++){
                if(a+b+c<79) h3[a+b+c]++;
                for(int d=c;d<rem;d++){
                    if(a+b+c+d<79) h4[a+b+c+d]++;
                }
            }
          }
        int s2=0,s3=0,s4=0;
        for(int k=0;k<79;k++){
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
inline int count4_lt_tail(const int* prefix, int nk, int next, int rem, int limit){
    int cnt = count4_lt_prefix(prefix, nk, limit);
    for(int i=0;i<nk;i++) cnt += f3(rem, limit - prefix[i] - 3*next);
    for(int i=0;i<nk;i++) for(int j=i;j<nk;j++)
        cnt += f2(rem, limit - prefix[i] - prefix[j] - 2*next);
    for(int i=0;i<nk;i++) for(int j=i;j<nk;j++) for(int l=j;l<nk;l++){
        int k0 = limit - next - prefix[i] - prefix[j] - prefix[l];
        if(k0>0) cnt += (k0<rem?k0:rem);
    }
    cnt += f4(rem, limit - 4*next);
    return cnt;
}

// ---- carry-corrected exact partial counters ----
inline int Bval(int t){ return (inDelta[t]?1:0)+(pairMark[t]?1:0)+(triCount[t]>0?1:0); }
inline int badU_high(int s){
    if(s==m_) return 1;
    if(s>m_){ int t=s-m_; if(t>0 && t<tau_) return (inDelta[t]||pairMark[t])?1:0; }
    return 0;
}
inline void updateB(int t, int oldB, int newB){
    if(t<=0 || t>=tau_) return;
    if(oldB==0 && newB>0) Wcur -= highTgood[t];
    else if(oldB>0 && newB==0) Wcur += highTgood[t];
}
inline void setInDeltaCore(int t, bool val){
    if(inDelta[t]==val) return;
    int oldB=Bval(t);
    if(t>0 && t<tau_ && triCount[t]>0 && !pairMark[t]){
        if(val) Vcur--; else Vcur++;
    }
    inDelta[t]=val;
    updateB(t, oldB, Bval(t));
}
inline void setPairMarkCore(int s, bool val){
    if(pairMark[s]==val) return;
    if(s<tau_){
        int oldB=Bval(s);
        if(s>0 && triCount[s]>0 && !inDelta[s]){
            if(val) Vcur--; else Vcur++;
        }
        pairMark[s]=val;
        updateB(s, oldB, Bval(s));
    } else if(s<T_){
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
inline void toggleTripleCore(int s, int delta){
    int oldc=triCount[s]; int newc=oldc+delta; triCount[s]=newc;
    bool po=oldc>0, pn=newc>0;
    if(po==pn) return;
    if(s>0 && s<tau_){
        int oldB = (inDelta[s]?1:0)+(pairMark[s]?1:0)+(po?1:0);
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

// full transitions updating loss counters
inline void changeInDelta(int v, bool val){
    if(inDelta[v]==val) return;
    int H=m_+v;
    int oldBadH=0; bool hpair = (H>=tau_ && H<T_ && pairMark[H]);
    if(hpair) oldBadH=badU_high(H);
    bool inDpair = (v<tau_ && pairMark[v]);
    setInDeltaCore(v,val);
    if(inDpair){ if(val) inDlow++; else inDlow--; }
    if(hpair){ int newBadH=badU_high(H); badHigh += newBadH-oldBadH; }
}
inline void addPairMultiset(int s){
    int oldc=pairCount[s];
    if(oldc>0){ pairCount[s]=oldc+1; coll_cnt++; return; }
    pairCount[s]=1;
    int H=m_+s;
    int oldBadH=0; bool hpair=(s>0 && s<tau_ && H>=tau_ && H<T_ && pairMark[H]);
    if(hpair) oldBadH=badU_high(H);
    setPairMarkCore(s,true);
    if(s<tau_){ lowPairDistinct++; lowPairMult++; if(inDelta[s]) inDlow++; }
    else if(s<T_){ highPairDistinct++; if(badU_high(s)) badHigh++; }
    if(hpair){ int newBadH=badU_high(H); badHigh += newBadH-oldBadH; }
}
inline void removePairMultiset(int s){
    int oldc=pairCount[s];
    if(oldc>1){ pairCount[s]=oldc-1; coll_cnt--; return; }
    pairCount[s]=0;
    int H=m_+s;
    int oldBadH=0; bool hpair=(s>0 && s<tau_ && H>=tau_ && H<T_ && pairMark[H]);
    if(hpair) oldBadH=badU_high(H);
    setPairMarkCore(s,false);
    if(s<tau_){ lowPairDistinct--; lowPairMult--; if(inDelta[s]) inDlow--; }
    else if(s<T_){ highPairDistinct--; if(badU_high(s)) badHigh--; }
    if(hpair){ int newBadH=badU_high(H); badHigh += newBadH-oldBadH; }
}
inline void addTriple(int s){ if(s<T_) toggleTripleCore(s,+1); }
inline void removeTriple(int s){ if(s<T_) toggleTripleCore(s,-1); }

// ---- upper/lower bounds helpers ----
inline int minLowB_future(const int* Cpre, int nk, int rem){
    if(rem<=0) return 0;
    int cnt=0;
    for(int i=0;i<nk;i++) for(int j=i;j<nk;j++){
        int x=rem-(Cpre[i]+Cpre[j]);
        if(x>0) cnt += (x<rem?x:rem);
    }
    for(int i=0;i<nk;i++) cnt += f2(rem, 2*rem - tau_ - Cpre[i]);
    cnt += f3(rem, 3*rem - 2*tau_);
    return cnt;
}
inline int W_range_bound(const int* Cpre,int nk,int rem){
    if(nk==0) return 1000000;
    int emin=Cpre[0];
    int emax=(rem==0)? Cpre[nk-1] : (tau_-2);
    if(emax<emin) return 0;
    int lo=3*emin; if(lo<tau_) lo=tau_;
    int hi=3*emax; if(hi>T_-1) hi=T_-1;
    return hi-lo+1>0? hi-lo+1:0;
}
inline int W_blocked_range_bound(const int* Cpre,int nk,int rem){
    if(nk==0) return 1000000;
    int emin=Cpre[0];
    int emax=(rem==0)? Cpre[nk-1] : (tau_-2);
    if(emax<emin) return 0;
    int lo=3*emin; if(lo<tau_) lo=tau_;
    int hi=3*emax; if(hi>T_-1) hi=T_-1;
    if(hi<lo) return 0;
    int blocked=0;
    for(int s=lo;s<=hi;s++){
        if(pairMark[s]){ blocked++; continue; }
        if(s==m_){ blocked++; continue; }
        if(s>m_){ int t=s-m_; if(t>0&&t<tau_){ if(inDelta[t]||pairMark[t]||triCount[t]>0){ blocked++; continue; } } }
    }
    int r=hi-lo+1-blocked;
    return r>0?r:0;
}
inline int stuckLowCount(int nk,int rem,int v,int next){
    if(nk==0) return 0;
    int cur0=cur[0];
    int cnt=0;
    for(int s=1;s<tau_;s++){
        if(triCount[s]>0 && !inDelta[s] && !pairMark[s]){
            bool r1=(s>v && s<=tau_-2);
            bool r2=(rem>=1 && s>=next+cur0);
            if(!r1 && !r2) cnt++;
        }
    }
    return cnt;
}

inline int max_last_value(int k){
    int rem=K-k;
    int next = k? cur[k-1]+1 : 1;
    int A[MAXK+1];
    for(int i=0;i<k;i++) A[i]=cur[i];
    for(int t=0;t<rem;t++) A[k+t]=next+t;
    if(A[K-1]>tau_-2) return tau_-2;
    int zmax=count4_lt_tail(cur,k,next,rem,tau_);
    int req=a4_-zmax; if(req<=0) return tau_-2;
    int lo=next+rem-1;
    if(lo>tau_-2) return tau_-2;
    int P[MAXK+1], np=0;
    for(int i=0;i<k;i++) P[np++]=cur[i];
    for(int t=0;t<rem-1;t++) P[np++]=next+t;
    int fixed=count3_lt(P,K-1,T_);
    int need=req-fixed;
    if(need<=0) return tau_-2;
    int thr[256], m=0;
    for(int i=0;i<np;i++) for(int j=i;j<np;j++) thr[m++]=T_-1-(P[i]+P[j]);
    for(int i=0;i<np;i++) thr[m++]=(T_-1-P[i])/2;
    thr[m++]=(T_-1)/3;
    if(need>m) return lo-1;
    nth_element(thr,thr+(m-need),thr+m);
    int maxv=thr[m-need];
    if(maxv>tau_-2) maxv=tau_-2;
    return maxv;
}

inline void leaf_eval(){
    leaves_cnt++;
    int m=m_, rho=rho_;
    static unsigned char lev[MAXS];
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
            printf("FOUND K=%d sig=(%d,%d,%d) p4=%d m=%d rho=%d D=(",K,a2_,a3_,a4_,p4t_,m_,rho_);
            for(int i=0;i<K;i++) printf("%d%s",cur[i],i+1<K?",":"");
            printf(")\n"); fflush(stdout);
        }
    }
}

inline void fut_triple_counts_g(const int* Cpre,int nk,const int* g,int rem,int& fv,int& fw){
    fv=0; fw=0;
    for(int a=0;a<rem;a++){
        int ga=g[a];
        for(int i=0;i<nk;i++) for(int j=i;j<nk;j++){
            int s=ga+Cpre[i]+Cpre[j];
            if(s<tau_) fv++;
            if(s<T_) fw++;
        }
    }
    for(int a=0;a<rem;a++) for(int b=a;b<rem;b++){
        int sab=g[a]+g[b];
        for(int i=0;i<nk;i++){ int s=sab+Cpre[i]; if(s<tau_) fv++; if(s<T_) fw++; }
    }
    for(int a=0;a<rem;a++) for(int b=a;b<rem;b++) for(int c=b;c<rem;c++){
        int s=g[a]+g[b]+g[c]; if(s<tau_) fv++; if(s<T_) fw++;
    }
}


// Slot/matching upper bounds on how many new distinct V/W triple sums future
// triples can add. Uses elementwise lower bound g on the future completion;
// every future triple multiset has minimal possible sum = same multiset with
// future slots replaced by g. Valid for nonforced search because current bad
// sets (Delta, D2, D3_low) only grow.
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

inline bool try_add(int k,int v){
    if(k>0 && v<=cur[k-1]) return false;
    if(v==tau_-1) return false;
    if(max(v,0)>=MAXS) return false;
    // new pair sums
    int ps[MAXK+3]; int nps=0;
    ps[nps++]=2*v;
    for(int i=0;i<k;i++) ps[nps++]=v+cur[i];
    for(int i=0;i<nps;i++){ if(ps[i]==tau_-1) return false; if(ps[i]<0) return false; }
    // new triple sums (conductor + updates)
    int ts[128]; int nts=0;
    ts[nts++]=3*v;
    for(int i=0;i<k;i++) ts[nts++]=2*v+cur[i];
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) ts[nts++]=v+cur[i]+cur[j];
    for(int i=0;i<nts;i++) if(ts[i]==tau_-1) return false;
    // defect/loss budget: adding pair multisets may increase coll/inDlow/badHigh
    // commit incrementally; undo on failure
    changeInDelta(v,true);
    for(int i=0;i<nps;i++) addPairMultiset(ps[i]);
    for(int i=0;i<nts;i++) addTriple(ts[i]);
    cur[k]=v;
    int nk=k+1, rem=K-nk, next=v+1;
    bool ok=true;
    if(rem<0) ok=false;
    if(ok && next+rem-1 > tau_-2) ok=false;
    if(ok && coll_cnt+inDlow+badHigh > dmax_) ok=false;
    int U_lb=0,U_ub=0,V_lb=0,V_ub=0,W_lb=0,W_ub=0;
    int alpha2cur=lowPairDistinct-inDlow;
    if(ok){
        int alpha2_lb=alpha2cur-rem; if(alpha2_lb<0) alpha2_lb=0;
        int alpha2_ub=alpha2cur;
        if(rem>0){
            int newpairs_lt = f2(rem, tau_ - 2*next);
            for(int i=0;i<nk;i++){ int k0=tau_-next-cur[i]; if(k0>0) newpairs_lt += (k0<rem?k0:rem); }
            alpha2_ub += newpairs_lt;
        }
        if(a2_<alpha2_lb || a2_>alpha2_ub) ok=false;
    }
    if(ok){
        if(rem==0){
            U_lb=U_ub=highPairDistinct-badHigh;
            V_lb=V_ub=Vcur;
            W_lb=W_ub=Wcur;
        } else {
            // pair bounds
            int newpairs_lt = f2(rem, tau_ - 2*next);
            for(int i=0;i<nk;i++){ int k0=tau_-next-cur[i]; if(k0>0) newpairs_lt += (k0<rem?k0:rem); }
            int bt=tau_-rem;
            int hi=T_-2*bt;
            int lo2=tau_-2*bt;
            int newpairs_ge_max=f2(rem,hi)-f2(rem,lo2);
            for(int i=0;i<nk;i++) newpairs_ge_max += (cur[i]<rem?cur[i]:rem);
            // triple max counts under minimal completion A
            int futV=f3(rem, tau_-3*next);
            int futWT=f3(rem, T_-3*next);
            for(int i=0;i<nk;i++){
                int c=cur[i];
                futV += f2(rem, tau_-c-2*next);
                futWT += f2(rem, T_-c-2*next);
            }
            for(int i=0;i<nk;i++) for(int j=i;j<nk;j++){
                int sp=cur[i]+cur[j];
                int k1=tau_-next-sp; if(k1>0) futV += (k1<rem?k1:rem);
                int k2=T_-next-sp; if(k2>0) futWT += (k2<rem?k2:rem);
            }
            int minLowB=minLowB_future(cur,nk,rem);
            int futWT_high=futWT-minLowB; if(futWT_high<0) futWT_high=0;
            U_lb=highPairDistinct-badHigh-rem-newpairs_lt; if(U_lb<0) U_lb=0;
            U_ub=highPairDistinct-badHigh+newpairs_ge_max;
            int maxa_=K*(K+1)/2; if(U_ub>maxa_) U_ub=maxa_;
            V_lb=Vcur-rem-newpairs_lt; if(V_lb<0) V_lb=0;
            int stuck=stuckLowCount(nk,rem,v,next); if(stuck>V_lb) V_lb=stuck;
            V_ub=Vcur+futV;
            W_lb=Wcur-newpairs_ge_max-rem-newpairs_lt-futV; if(W_lb<0) W_lb=0;
            W_ub=Wcur+futWT_high;
            int Wrng=W_range_bound(cur,nk,rem);
            if(W_ub>Wrng) W_ub=Wrng;
            if(W_ub>=a4_){ int Wblk=W_blocked_range_bound(cur,nk,rem); if(Wblk<W_ub) W_ub=Wblk; }
            // cheap signature necessary bounds
            if(U_lb>a3_ || V_lb>a3_ || U_ub+V_ub<a3_) ok=false;
            if(W_lb>a4_) ok=false;
            if(ok && W_ub<a4_){
                int zmax=count4_lt_tail(cur,nk,next,rem,tau_);
                if(W_ub+zmax<a4_) ok=false;
            }
            if(ok){
                // tighter g vector from low-pair multiset budget
                int rbudget=a2_+dmax_-lowPairMult;
                if(rbudget<0) ok=false;
                else {
                    int r0=0; while((r0+1)*(r0+2)/2<=rbudget) r0++;
                    int LB[MAXK+2];
                    for(int t=0;t<rem;t++) LB[t]=next+t;
                    for(int w=1;w<=nk;w++){
                        int idx=rbudget/w;
                        if(idx<rem){ int th=tau_-cur[w-1]; if(LB[idx]<th) LB[idx]=th; }
                    }
                    if(r0<rem){ int th2=(tau_+1)/2; if(LB[r0]<th2) LB[r0]=th2; }
                    if(dmax_==0){
                        // loss=0 is forced: all pair sums distinct => Golomb span bound
                        for(int t=0;t<rem;t++){
                            int lbg=next+t*(t+1)/2;
                            if(LB[t]<lbg) LB[t]=lbg;
                        }
                    }
                    int g[MAXK+2]; int prevv=cur[nk-1]; bool gfeas=true;
                    for(int t=0;t<rem;t++){
                        int val=LB[t]>prevv+1?LB[t]:prevv+1;
                        while(val<tau_ && (val==tau_-1 || (dmax_==0 && pairMark[val]))) val++;
                        if(val>=tau_){ gfeas=false; break; }
                        g[t]=val; prevv=val;
                    }
                    if(!gfeas) ok=false;
                    else {
                        int fvg,fwg; fut_triple_counts_g(cur,nk,g,rem,fvg,fwg);
                        if(fvg<futV) futV=fvg;
                        if(fwg<futWT) futWT=fwg;
                        int fwg_high=fwg-minLowB; if(fwg_high<0) fwg_high=0;
                        if(fwg_high<futWT_high) futWT_high=fwg_high;
                        V_ub=Vcur+futV;
                        W_ub=Wcur+futWT_high;
                        if(W_ub>Wrng) W_ub=Wrng;
                        if(W_ub>=a4_){ int Wblk2=W_blocked_range_bound(cur,nk,rem); if(Wblk2<W_ub) W_ub=Wblk2; }
                        int Vslot,Wslot;
                        compute_future_slot_bounds(cur,nk,g,rem,Vcur,Wcur,Vslot,Wslot);
                        if(Vslot<V_ub) V_ub=Vslot;
                        if(Wslot<W_ub) W_ub=Wslot;
                        if(V_ub<V_lb) V_ub=V_lb;
                        if(W_ub<W_lb) W_ub=W_lb;
                        if(U_lb>a3_ || V_lb>a3_ || U_ub+V_ub<a3_) ok=false;
                        if(W_lb>a4_) ok=false;
                        if(ok && W_ub<a4_){
                            int zmax=count4_lt_tail(cur,nk,next,rem,tau_);
                            if(W_ub+zmax<a4_) ok=false;
                        }
                    }
                }
            }
        }
    }
    if(ok){
        bool okallow=IGNORE_ALLOW;
        if(!okallow) for(int i=0;i<nallow;i++){
            if(allowU[i]>=U_lb && allowU[i]<=U_ub &&
               allowV[i]>=V_lb && allowV[i]<=V_ub &&
               allowW[i]>=W_lb && allowW[i]<=W_ub){ okallow=true; break; }
        }
        if(!okallow) ok=false;
    }
    if(!ok){
        // undo
        for(int i=nts-1;i>=0;i--) removeTriple(ts[i]);
        for(int i=nps-1;i>=0;i--) removePairMultiset(ps[i]);
        changeInDelta(v,false);
        cur[k]=0;
        return false;
    }
    return true;
}
inline void undo_add(int k,int v){
    int nps=0, ps[MAXK+3]; ps[nps++]=2*v; for(int i=0;i<k;i++) ps[nps++]=v+cur[i];
    int nts=0, ts[128]; ts[nts++]=3*v; for(int i=0;i<k;i++) ts[nts++]=2*v+cur[i];
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) ts[nts++]=v+cur[i]+cur[j];
    cur[k]=0;
    for(int i=nts-1;i>=0;i--) removeTriple(ts[i]);
    for(int i=nps-1;i>=0;i--) removePairMultiset(ps[i]);
    changeInDelta(v,false);
}

void dfs(int k){
    nodes_cnt++; depth_nodes[k]++;
    if(node_cap>=0 && nodes_cnt>=node_cap){ capped=true; return; }
    if(k==K){ leaf_eval(); return; }
    int rem=K-k;
    int low=k? cur[k-1]+1 : 1;
    int high=tau_-2-(rem-1);
    if(k>=1){
        int ml=max_last_value(k);
        if(k==K-1) high=min(high,ml);
        else high=min(high,ml-(rem-1));
    }
    if(low>high) return;
    for(int v=low;v<=high;v++){
        if(!try_add(k,v)) continue;
        dfs(k+1);
        undo_add(k,v);
        if(capped) return;
    }
}

struct CaseResult { ll nodes,leaves,found; ll depth[MAXK+2]; double sec; bool capped; };

CaseResult run_case(int K_,int a2,int a3,int a4,int def,int rho,int p4,int dmax,ll node_cap_,
                    const vector<array<int,3>>& al){
    K=K_; a2_=a2; a3_=a3; a4_=a4; p4t_=p4; dmax_=dmax; node_cap=node_cap_;
    nallow=0;
    for(auto &t: al){ if(nallow<1024){ allowU[nallow]=t[0]; allowV[nallow]=t[1]; allowW[nallow]=t[2]; nallow++; } }
    for(int i=0;i<MAXS;i++){ pairCount[i]=0; pairMark[i]=false; inDelta[i]=false; triCount[i]=0; highTgood[i]=0; }
    coll_cnt=lowPairDistinct=highPairDistinct=inDlow=badHigh=lowPairMult=0;
    Vcur=Wcur=0;
    m_=K_+1+a2_+a3_+a4_+p4t_;
    rho_=rho; tau_=m_-rho; T_=2*m_-rho;
    if(K_<1 || K_>MAXK || tau_<1 || T_>=MAXS || 2*tau_>=MAXS){ fprintf(stderr,"bounds abort K=%d m=%d rho=%d tau=%d T=%d MAXS=%d\n",K_,m_,rho_,tau_,T_,MAXS); exit(9); }
    nodes_cnt=leaves_cnt=found_cnt=0; capped=false;
    for(int i=0;i<=MAXK+1;i++) depth_nodes[i]=0;
    auto t0=chrono::steady_clock::now();
    if((nallow>0 || IGNORE_ALLOW) && tau_-2>=K) dfs(0);
    auto t1=chrono::steady_clock::now();
    CaseResult r;
    r.nodes=nodes_cnt; r.leaves=leaves_cnt; r.found=found_cnt;
    r.sec=chrono::duration<double>(t1-t0).count(); r.capped=capped;
    for(int i=0;i<=MAXK+1;i++) r.depth[i]=depth_nodes[i];
    return r;
}

int main(int argc,char**argv){
    build_tables();
    int ai=1, Krun=12;
    if(argc>=2 && string(argv[1])=="--batchK"){
        if(argc<3){ fprintf(stderr,"usage: %s [--batchK K] --batch casesfile allowfile outfile [shard_idx num_shards] [nodecap]\n",argv[0]); return 1; }
        Krun=atoi(argv[2]); ai=3;
    }
    if(Krun<2 || Krun>MAXK){ fprintf(stderr,"invalid K=%d (supported 2..%d)\n",Krun,MAXK); return 1; }
    if(argc>=ai+4 && string(argv[ai])=="--batch"){
        string casesfile=argv[ai+1], allowfile=argv[ai+2], outfile=argv[ai+3];
        int shard_idx=0,num_shards=1; ll cap=-1;
        if(argc>=ai+6){ shard_idx=atoi(argv[ai+4]); num_shards=atoi(argv[ai+5]); }
        if(argc>=ai+7){ cap=atoll(argv[ai+6]); }
        if(allowfile=="NONE") IGNORE_ALLOW=true;
        // load allowed by key (cat,a2,a3,a4,rho,p4) -- cat distinguishes control groups
        map<tuple<string,int,int,int,int,int>, vector<array<int,3>>> allowMap;
        {
            ifstream af(allowfile);
            int aa,bb,cc,rr,dd,uu,vv,ww; string cat;
            while(af >> aa >> bb >> cc >> rr >> dd >> cat >> uu >> vv >> ww){
                allowMap[{cat,aa,bb,cc,rr,dd}].push_back({uu,vv,ww});
            }
        }
        set<string> done;
        {
            ifstream old(outfile);
            string line;
            string tagpre="CASE"+to_string(Krun)+" ";
            while(getline(old,line)){
                if(line.rfind(tagpre,0)==0 && line.find("CAPPED")==string::npos){
                    istringstream iss(line); string tag; int aa,bb,cc,de,rr,dd;
                    iss>>tag>>aa>>bb>>cc>>de>>rr>>dd;
                    done.insert(to_string(aa)+" "+to_string(bb)+" "+to_string(cc)+" "+to_string(de)+" "+to_string(rr)+" "+to_string(dd));
                }
            }
        }
        ofstream out(outfile, ios::app);
        ifstream cf(casesfile);
        string line; int idx=0, processed=0, skipped=0;
        while(getline(cf,line)){
            if(line.empty()) continue;
            int curidx=idx++;
            if(num_shards>1 && curidx % num_shards != shard_idx) continue;
            istringstream iss(line);
            string cat; int a2,a3,a4,def,rho,p4,dmax,nallow_file;
            if(!(iss>>cat>>a2>>a3>>a4>>def>>rho>>p4>>dmax>>nallow_file)) continue;
            // fallback if no dmax column
            string key=to_string(a2)+" "+to_string(a3)+" "+to_string(a4)+" "+to_string(def)+" "+to_string(rho)+" "+to_string(p4);
            if(done.count(key)){ skipped++; continue; }
            auto kv=allowMap.find({cat,a2,a3,a4,rho,p4});
            vector<array<int,3>> al;
            if(kv!=allowMap.end()) al=kv->second;
            CaseResult r=run_case(Krun,a2,a3,a4,def,rho,p4,dmax,cap,al);
            out << "CASE" << Krun << " " << a2 << " " << a3 << " " << a4 << " " << def << " " << rho << " " << p4
                << " dmax=" << dmax << " nodes=" << r.nodes << " leaves=" << r.leaves << " found=" << r.found << " D=[";
            for(int i=0;i<=Krun;i++) out << (i?"," : "") << r.depth[i];
            out << "]" << (r.capped?" CAPPED":"") << "\n";
            out.flush();
            processed++;
            if(processed%100==0){ fprintf(stderr,"progress shard %d: processed=%d skipped=%d\n",shard_idx,processed,skipped); fflush(stderr); }
        }
        fprintf(stderr,"shard %d done: processed=%d skipped=%d\n",shard_idx,processed,skipped);
        return 0;
    }
    fprintf(stderr,"usage: %s [--batchK K] --batch casesfile allowfile outfile [shard_idx num_shards] [nodecap]\n",argv[0]);
    return 1;
}
