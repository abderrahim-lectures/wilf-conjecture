// Exact sequential branch-and-bound search for concentrated depth-4 realizations
// with prescribed K, signature (alpha2,alpha3,alpha4), p4=0, conductor c=4m-rho.
// Exact C++ integer arithmetic only.
// Safe pruning generalizing search_p4.cpp (K=7) + forced-both Sidon pruning.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static const int MAXK = 10;
int K=8;
int tau_, T_, m_, rho_, a2_, a3_, a4_, p4t_;
int forced_; // 1 if signature forced-both
int dmax_=0; // max allowed pair-sum defect 36-(alpha2+U)
int allow_U[512], allow_V[512], allow_W[512], nallow=0;
int cur[MAXK+1];
ll nodes_cnt=0, leaves_cnt=0, found_cnt=0;
ll depth_nodes[MAXK+3];
ll node_cap = -1; bool capped=false;

inline int C2(int n){ return n*(n-1)/2; }
inline int C3(int n){ return n*(n-1)*(n-2)/6; } // C(n,3) with n=k+1? careful

// number of 4-multisets from A[0..n-1] (sorted nondecreasing) with sum < limit
inline int count4_lt(const int* A, int n, int limit){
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

// Partial defect: (pair multisets) - (distinct pair sums) + |distinct pair sums cap Delta|
inline int defect_partial(int k){
    int ps[64], np=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) ps[np++]=cur[i]+cur[j];
    sort(ps,ps+np);
    int nd=0;
    for(int i=0;i<np;i++) if(i==0||ps[i]!=ps[i-1]) ps[nd++]=ps[i];
    int coll=np-nd;
    int inD=0;
    for(int t=0;t<nd;t++){ for(int i=0;i<k;i++) if(cur[i]==ps[t]){inD++;break;} }
    return coll+inD;
}
// Forced-both check on partial cur[0..k-1]: all pair sums distinct, not in cur, none in [tau,T)? all <T automatic; count<tau <= a2
inline bool forced_partial_ok(int k){
    if(!forced_) return true;
    int ps[64], np=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++){
        int s=cur[i]+cur[j];
        // must not equal any cur element
        for(int l=0;l<k;l++) if(cur[l]==s) return false;
        ps[np++]=s;
    }
    sort(ps,ps+np);
    for(int i=1;i<np;i++) if(ps[i]==ps[i-1]) return false;
    int cntlt=0;
    for(int i=0;i<np;i++){ if(ps[i]<tau_) cntlt++; else if(ps[i]>=T_) return false; }
    if(cntlt>a2_) return false;
    int rem=K-k;
    if(rem>0){
        int next = k? cur[k-1]+1 : 1;
        if(next + rem - 1 > tau_-1) return false;
        // max additional pairs <tau: minimal future values next..next+rem-1
        int A[MAXK+1], na=0;
        for(int i=0;i<k;i++) A[na++]=cur[i];
        for(int t=0;t<rem;t++) A[na++]=next+t;
        int maxadd=0;
        for(int i=0;i<K;i++) for(int j=i;j<K;j++) if(A[i]+A[j]<tau_) maxadd++;
        maxadd -= cntlt; // only pairs involving at least one future (cur pairs counted)
        // min additional pairs <tau: maximal future values tau-rem..tau-1
        int B[MAXK+1], nb=0;
        for(int i=0;i<k;i++) B[nb++]=cur[i];
        for(int t=0;t<rem;t++) B[nb++]=tau_-rem+t;
        int minadd=0;
        for(int i=0;i<K;i++) for(int j=i;j<K;j++) if(B[i]+B[j]<tau_) minadd++;
        minadd -= cntlt;
        // pairs within cur counted in both totals; B may reorder relative? B is sorted since tau-rem>=next>cur[k-1]
        if(cntlt+maxadd < a2_) return false;
        if(cntlt+minadd > a2_) return false;
    }
    return true;
}

inline int W_upper_partial(int k){
    int total_triples = C3(k+2); // C(k+2,3)
    int total_all = C3(K+2);
    if(k<=2) return total_all - total_triples;
    int s3[200], n3=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) for(int l=j;l<k;l++) s3[n3++]=cur[i]+cur[j]+cur[l];
    sort(s3,s3+n3); n3=unique(s3,s3+n3)-s3;
    int s2[64], n2=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) s2[n2++]=cur[i]+cur[j];
    sort(s2,s2+n2); n2=unique(s2,s2+n2)-s2;
    int good=0;
    for(int t=0;t<n3;t++){ int s=s3[t]; if(s<tau_||s>=T_) continue; if(binary_search(s2,s2+n2,s)) continue; good++; }
    return good + (total_all - total_triples);
}
inline int V_upper_partial(int k){
    int total_triples = C3(k+2);
    int total_all = C3(K+2);
    if(k<=2) return total_all - total_triples;
    int s3[200], n3=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) for(int l=j;l<k;l++) s3[n3++]=cur[i]+cur[j]+cur[l];
    sort(s3,s3+n3); n3=unique(s3,s3+n3)-s3;
    int s2[64], n2=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) s2[n2++]=cur[i]+cur[j];
    sort(s2,s2+n2); n2=unique(s2,s2+n2)-s2;
    int good=0;
    for(int t=0;t<n3;t++){ int s=s3[t]; if(s<=0||s>=tau_) continue;
        bool inD=false; for(int i=0;i<k;i++) if(cur[i]==s){inD=true;break;}
        if(inD) continue; if(binary_search(s2,s2+n2,s)) continue; good++; }
    return good + (total_all - total_triples);
}
// P1 lower bound on alpha2 (general, safe)
inline bool alpha2_lb_ok(int k){
    int rem=K-k;
    int next = k? cur[k-1]+1 : 1;
    int buf[100], nb=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++){ int s=cur[i]+cur[j]; if(s<tau_) buf[nb++]=s; }
    sort(buf,buf+nb);
    int nu=0; for(int i=0;i<nb;i++) if(i==0||buf[i]!=buf[i-1]) buf[nu++]=buf[i];
    int cannot=0, can=0;
    for(int t=0;t<nu;t++){ int s=buf[t]; bool inC=false; for(int i=0;i<k;i++) if(cur[i]==s){inC=true;break;}
        if(inC) continue; if(s<next) cannot++; else can++; }
    return cannot + max(0, can-rem) <= a2_;
}
// P1 upper bound on alpha2 (safe): current distinct <tau not in cur + all future pair multisets
inline bool alpha2_ub_ok(int k){
    int buf[100], nb=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++){ int s=cur[i]+cur[j]; if(s<tau_) buf[nb++]=s; }
    sort(buf,buf+nb);
    int nu=0; for(int i=0;i<nb;i++) if(i==0||buf[i]!=buf[i-1]) buf[nu++]=buf[i];
    int curcnt=0;
    for(int t=0;t<nu;t++){ int s=buf[t]; bool inC=false; for(int i=0;i<k;i++) if(cur[i]==s){inC=true;break;}
        if(!inC) curcnt++; }
    int newpairs = C2(K+1)-C2(k+1);
    return curcnt + newpairs >= a2_;
}
inline int count4_lt_ctx(int k);
// Combined safe bounds with exact carry corrections:
//  U = |X_3 cap 2X_1| = pair sums s in [tau,T) excluding BadU=m+({0} U Delta U D2_low)
//  V = |D3 cap (0,tau) \ (Delta U D2_low)| (raw; overlap o handled by alpha3 target/allowed)
//  W = |D3_high \ D2| excluding BadW=m+({0} U Delta U D2_low U D3_low)
inline bool combined_bounds_ok(int k){
    int rem=K-k;
    int next = k? cur[k-1]+1 : 1;
    // pair sums
    int ps[64], np=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++) ps[np++]=cur[i]+cur[j];
    sort(ps,ps+np);
    int d2[64], n2=0;
    for(int i=0;i<np;i++) if(i==0||ps[i]!=ps[i-1]) d2[n2++]=ps[i];
    int nd2low=0;
    while(nd2low<n2 && d2[nd2low]<tau_) nd2low++;
    // U current
    int Ucur_all=0, Ucur_good=0;
    for(int i=nd2low;i<n2;i++){
        int s=d2[i];
        if(s>=T_) continue;
        Ucur_all++;
        bool bad=false;
        if(s==m_) bad=true;
        else if(s>m_){
            int t=s-m_;
            if(t>0 && t<tau_){
                for(int j=0;j<k;j++) if(cur[j]==t){bad=true;break;}
                if(!bad && binary_search(d2,d2+nd2low,t)) bad=true;
            }
        }
        if(!bad) Ucur_good++;
    }
    // pair exceptional new counts under completions
    int newpairs_lt=0, newpairs_ge_max=0;
    if(rem>0){
        int A[MAXK+1], na=0;
        for(int i=0;i<k;i++) A[na++]=cur[i];
        for(int t=0;t<rem;t++) A[na++]=next+t;
        for(int i=0;i<K;i++) for(int j=i;j<K;j++) if((i>=k||j>=k) && A[i]+A[j]<tau_) newpairs_lt++;
        int B[MAXK+1], nb=0;
        for(int i=0;i<k;i++) B[nb++]=cur[i];
        for(int t=0;t<rem;t++) B[nb++]=tau_-rem+t;
        if(k==0 || tau_-rem>=next){
            for(int i=0;i<K;i++) for(int j=i;j<K;j++) if(i>=k||j>=k){
                int s=B[i]+B[j];
                if(s>=tau_ && s<T_) newpairs_ge_max++;
            }
        } else newpairs_ge_max=rem*(rem+1)/2 + k*rem; // no completion, overcount
    }
    int U_ub = Ucur_all + newpairs_ge_max;
    int U_lb = Ucur_good - rem - newpairs_lt; if(U_lb<0) U_lb=0;
    // triple sums
    int Vcur=0, Wcur=0;
    int ts[220], nt=0;
    int D3low[220], n3low=0;
    if(k>=1){
        for(int i=0;i<k;i++) for(int j=i;j<k;j++) for(int l=j;l<k;l++) ts[nt++]=cur[i]+cur[j]+cur[l];
        sort(ts,ts+nt);
        int nd=0;
        for(int i=0;i<nt;i++) if(i==0||ts[i]!=ts[i-1]) ts[nd++]=ts[i];
        nt=nd;
        for(int t=0;t<nt;t++){ int s=ts[t]; if(s>0 && s<tau_) D3low[n3low++]=s; }
        for(int t=0;t<nt;t++){
            int s=ts[t];
            if(s<=0) continue;
            if(s<tau_){
                bool blocked=binary_search(d2,d2+nd2low,s);
                if(!blocked) for(int j=0;j<k;j++) if(cur[j]==s){blocked=true;break;}
                if(!blocked) Vcur++;
            } else if(s<T_){
                if(binary_search(d2,d2+n2,s)) continue;
                bool bad=false;
                if(s>=m_){
                    int t=s-m_;
                    if(t==0) bad=true;
                    else if(t>0 && t<tau_){
                        for(int j=0;j<k;j++) if(cur[j]==t){bad=true;break;}
                        if(!bad && binary_search(d2,d2+nd2low,t)) bad=true;
                        if(!bad && binary_search(D3low,D3low+n3low,t)) bad=true;
                    }
                }
                if(!bad) Wcur++;
            }
        }
    }
    // future triple potentials using minimal completion A
    int futV=0, futWT=0;
    if(rem>0){
        int A[MAXK+1], na=0;
        for(int i=0;i<k;i++) A[na++]=cur[i];
        for(int t=0;t<rem;t++) A[na++]=next+t;
        for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int l=j;l<K;l++) if(i>=k||j>=k||l>=k){
            int s=A[i]+A[j]+A[l];
            if(s<tau_) futV++;
            if(s<T_) futWT++;
        }
    }
    int V_ub = Vcur + futV;
    int V_lb = Vcur - rem - newpairs_lt; if(V_lb<0) V_lb=0;
    int W_ub = Wcur + futWT;
    int W_lb = Wcur - newpairs_ge_max - rem - newpairs_lt - futV; if(W_lb<0) W_lb=0;
    if(nallow>0){
        bool ok=false;
        for(int i=0;i<nallow;i++){
            if(allow_U[i]>=U_lb && allow_U[i]<=U_ub &&
               allow_V[i]>=V_lb && allow_V[i]<=V_ub &&
               allow_W[i]>=W_lb && allow_W[i]<=W_ub){ ok=true; break; }
        }
        if(!ok) return false;
    }
    if((C2(K+1)-a2_) + V_ub < a3_) return false;
    if(W_ub + count4_lt_ctx(k) < a4_) return false;
    return true;
}
inline int count4_lt_ctx(int k){
    int rem=K-k; int next=k?cur[k-1]+1:1;
    int A[MAXK+1];
    for(int i=0;i<k;i++) A[i]=cur[i];
    for(int t=0;t<rem;t++) A[k+t]=next+t;
    return count4_lt(A,K,tau_);
}
inline int max_last_value(int k){
    int A[MAXK+1];
    int rem=K-k;
    int next = k? cur[k-1]+1 : 1;
    for(int i=0;i<k;i++) A[i]=cur[i];
    for(int t=0;t<rem;t++) A[k+t]=next+t;
    if(A[K-1]>=tau_) return tau_-1;
    int zmax=count4_lt(A,K,tau_);
    int req=a4_-zmax; if(req<0) req=0;
    if(req==0) return tau_-1;
    int lo=next+rem-1;
    if(lo>=tau_) return tau_-1;
    auto ok=[&](int v)->bool{
        int B[MAXK+1];
        for(int i=0;i<k;i++) B[i]=cur[i];
        for(int t=0;t<rem-1;t++) B[k+t]=next+t;
        B[K-1]=v;
        if(rem>=2 && B[K-2]>=v) return false;
        return count3_lt(B,K,T_) >= req;
    };
    if(!ok(lo)) return lo-1;
    int hi=tau_-1;
    if(ok(hi)) return hi;
    while(lo<hi){ int mid=(lo+hi+1)/2; if(ok(mid)) lo=mid; else hi=mid-1; }
    return lo;
}
inline bool upper_bound_ok(int k){
    int rem=K-k;
    int next = k? cur[k-1]+1 : 1;
    int Amin[MAXK+1];
    for(int i=0;i<k;i++) Amin[i]=cur[i];
    for(int t=0;t<rem;t++) Amin[k+t]=next+t;
    if(Amin[K-1]>=tau_) return false;
    int n4tau_max=count4_lt(Amin,K,tau_);
    int Wub=W_upper_partial(k);
    if(Wub + n4tau_max < a4_) return false;
    int Vub=V_upper_partial(k);
    if((C2(K+1)-a2_) + Vub < a3_) return false;
    return true;
}
inline void leaf_eval(){
    leaves_cnt++;
    int m=m_, rho=rho_;
    unsigned char lev[500];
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
// If every element of P_ge (distinct pair sums <tau not in cur and >=next) is mandatory
// (need == |P_ge|), then next element cannot exceed min(P_ge); if rem==need it must equal min.
inline void mandatory_bounds(int k, int& low, int& high){
    if(k==0 || k>=K) return;
    int rem=K-k;
    int next=cur[k-1]+1;
    int buf[100], nb=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++){ int s=cur[i]+cur[j]; if(s<tau_) buf[nb++]=s; }
    sort(buf,buf+nb);
    int nu=0; for(int i=0;i<nb;i++) if(i==0||buf[i]!=buf[i-1]) buf[nu++]=buf[i];
    int pge=0, pmin=INT_MAX, plt=0;
    for(int t=0;t<nu;t++){ int s=buf[t]; bool inC=false; for(int i=0;i<k;i++) if(cur[i]==s){inC=true;break;}
        if(inC) continue;
        if(s<next) plt++; else { pge++; if(s<pmin) pmin=s; }
    }
    int need=(plt+pge)-a2_;
    if(need>0 && need==pge && pge>0){
        if(rem==need){ low=max(low,pmin); high=min(high,pmin); }
        else { high=min(high,pmin); }
    }
}
void dfs(int k){
    nodes_cnt++; depth_nodes[k]++;
    if(node_cap>=0 && nodes_cnt>=node_cap){ capped=true; return; }
    if(k==K){ leaf_eval(); return; }
    int rem=K-k;
    int low=k? cur[k-1]+1 : 1;
    int high=tau_-1-(rem-1);
    if(k>=1){
        mandatory_bounds(k,low,high);
        int ml=max_last_value(k);
        if(k==K-1) high=min(high,ml);
        else high=min(high,ml-(rem-1));
        if(low>high) return;
    }
    for(int v=low;v<=high;v++){
        cur[k]=v;
        if(defect_partial(k+1) > dmax_) continue;
        if(forced_ && !forced_partial_ok(k+1)) continue;
        if(!alpha2_lb_ok(k+1)) continue;
        if(!alpha2_ub_ok(k+1)) continue;
        if(!combined_bounds_ok(k+1)) continue;
        dfs(k+1);
        if(capped) return;
    }
}
struct Case{int a2,a3,a4,def,m0,rmax;};
int main(int argc,char**argv){
    // args: a2 a3 a4 def rho_lo rho_hi p4target forced
    if(argc<8){ fprintf(stderr,"usage: %s K a2 a3 a4 def rho_lo rho_hi p4target forced [nodecap]\n",argv[0]); return 1; }
    K=atoi(argv[1]); a2_=atoi(argv[2]); a3_=atoi(argv[3]); a4_=atoi(argv[4]);
    int def=atoi(argv[5]); int rho_lo=atoi(argv[6]); int rho_hi=atoi(argv[7]);
    p4t_=atoi(argv[8]); forced_=atoi(argv[9]);
    dmax_ = argc>10 ? atoi(argv[10]) : (forced_?0:8);
    if(argc>11) node_cap=atoll(argv[11]);
    string allowfile = argc>12 ? argv[12] : "";
    int rho_load = rho_lo;
    if(!allowfile.empty()){
        ifstream af(allowfile);
        int aa,bb,cc,rr,dd,uu,vv,ww; string cat;
        while(af >> aa >> bb >> cc >> rr >> dd >> cat >> uu >> vv >> ww){
            if(aa==a2_ && bb==a3_ && cc==a4_ && rr==rho_load){
                if(nallow<512){ allow_U[nallow]=uu; allow_V[nallow]=vv; allow_W[nallow]=ww; nallow++; }
            }
        }
        if(nallow==0){ printf("NO_ALLOWED for sig=(%d,%d,%d) rho=%d\n",a2_,a3_,a4_,rho_load); return 2; }
    }
    int m0=K+1+a2_+a3_+a4_+p4t_;
    ll tot_nodes=0, tot_leaves=0, tot_found=0; int cases=0;
    bool anycapped=false;
    auto t0=chrono::steady_clock::now();
    for(int rho=rho_lo; rho<=rho_hi; rho++){
        m_=m0; rho_=rho; tau_=m_-rho_; T_=2*m_-rho_;
        if(tau_-1<K) continue;
        nodes_cnt=leaves_cnt=found_cnt=0; capped=false; for(int i=0;i<=MAXK+1;i++) depth_nodes[i]=0;
        dfs(0);
        if(capped) anycapped=true;
        printf("CASE m=%d rho=%d nodes=%lld leaves=%lld found=%lld%s D=[",m_,rho,nodes_cnt,leaves_cnt,found_cnt,capped?" CAPPED":""); for(int i=0;i<=K;i++) printf("%s%lld",i?",":"",depth_nodes[i]); printf("]\n");
        fflush(stdout);
        tot_nodes+=nodes_cnt; tot_leaves+=leaves_cnt; tot_found+=found_cnt; cases++;
        if(anycapped) break;
    }
    auto t1=chrono::steady_clock::now();
    double sec=chrono::duration<double>(t1-t0).count();
    printf("TOTAL K=%d sig=(%d,%d,%d) def=%d p4=%d forced=%d cases=%d nodes=%lld leaves=%lld found=%lld time=%.2f%s\n",
        K,a2_,a3_,a4_,def,p4t_,forced_,cases,tot_nodes,tot_leaves,tot_found,sec,anycapped?" CAPPED":"");
    return 0;
}
