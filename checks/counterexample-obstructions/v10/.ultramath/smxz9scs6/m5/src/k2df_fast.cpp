#include <bits/stdc++.h>
using namespace std;
using ll = long long;

static int Q, T;
static ll Delta;
static ll bestVal; // min over shapes of min_f
static vector<int> bestShape;

static bool admissible(int q,int a,int b,int c){
    if(c<0 || c>q-1) return false;
    int s0=a+b-q;
    int d=c-s0;
    if(d<-1 || d>1) return false;
    if(d==1 && (a==q-1 || b==q-1)) return false;
    return true;
}

struct PC { int h; ll Pany,Ppos,Zpos; };

static PC pair_counts(const vector<int>& lam, int q){
    int h=(int)lam.size();
    map<int,int> mult;
    for(int x: lam) mult[x]++;
    vector<int> supp;
    for(auto &kv: mult) supp.push_back(kv.first);
    int ns=supp.size();
    ll Pany=0,Ppos=0;
    vector<ll> occ(ns,0);
    for(int i=0;i<ns;i++){
        for(int j=i;j<ns;j++){
            int a=supp[i], b=supp[j];
            ll cnt;
            if(i==j) cnt=(ll)mult[a]*(mult[a]+1)/2;
            else cnt=(ll)mult[a]*mult[b];
            int s0=a+b-q;
            bool any=false,pos=false;
            for(int d=-1;d<=1;d++){
                int c=s0+d;
                if(c<0 || c>q-1) continue;
                if(d==1 && (a==q-1 || b==q-1)) continue;
                if(c==0) any=true;
                else {
                    // is c in supp?
                    if(binary_search(supp.begin(),supp.end(),c)){
                        any=true; pos=true;
                        auto it=lower_bound(supp.begin(),supp.end(),c);
                        int idx=it-supp.begin();
                        occ[idx]+=cnt;
                    }
                }
            }
            if(any) Pany+=cnt;
            if(pos) Ppos+=cnt;
        }
    }
    ll Zpos=0;
    for(int i=0;i<ns;i++){
        Zpos += min<ll>(mult[supp[i]], occ[i]);
    }
    return {h,Pany,Ppos,Zpos};
}

static pair<ll,int> min_f_refined(int q,int t,int h,ll pa,ll pp,ll zp){
    ll Delta = 2LL*q+t;
    int m0=max(20,h+1);
    ll cmin=min(pp,zp);
    ll mstar=(ll)pa-cmin+h+1;
    vector<ll> cands;
    cands.push_back(m0);
    for(ll m: {mstar-1,mstar,mstar+1}) if(m>=m0) cands.push_back(m);
    ll best=LLONG_MAX; int bestm=-1;
    for(ll m: cands){
        ll B4=min(pa, min(pp+m-1-h, (m-1-h)+zp));
        ll val=m*Delta - B4*(q+Delta);
        if(val<best){best=val;bestm=(int)m;}
    }
    ll mtail=max<ll>(m0,max<ll>(mstar,1));
    ll B4tail=min(pa, min(pp+mtail-1-h, (mtail-1-h)+zp));
    if(B4tail!=pa){ cerr<<"assert tail\n"; exit(1);}
    ll hi=min<ll>(mtail+50, m0+400);
    for(ll m=m0;m<=hi;m++){
        ll B4=min(pa, min(pp+m-1-h, (m-1-h)+zp));
        ll val=m*Delta - B4*(q+Delta);
        if(val<best){ cerr<<"assert min\n"; exit(1);}
    }
    return {best,bestm};
}

static ll totalShapes=0, closureFailing=0, checked=0, killed=0, survivors=0, pruned=0;
static map<int,ll> checkedByQ;
static ll minB4=LLONG_MAX, argminQ=-1,argminA1=-1,argminA2=-1,argminM=0,argminH=0;
static ll argminPa=0,argminPp=0,argminZp=0;
static vector<int> curRest;

static void processShape(int q,int t,int A1,int A2){
    checked++;
    checkedByQ[q]++;
    vector<int> lam;
    lam.push_back(q-A1); lam.push_back(q-A2);
    for(int x: curRest) lam.push_back(x);
    PC pc=pair_counts(lam,q);
    auto [mn,marg]=min_f_refined(q,t,pc.h,pc.Pany,pc.Ppos,pc.Zpos);
    if(mn<0){
        survivors++;
        if(survivors<=20){
            cout<<"SURV q="<<q<<" A1="<<A1<<" A2="<<A2<<" rest=";
            for(int x:curRest) cout<<x<<",";
            cout<<" h="<<pc.h<<" pa="<<pc.Pany<<" pp="<<pc.Ppos<<" zp="<<pc.Zpos<<" min="<<mn<<" marg="<<marg<<"\n";
        }
    } else killed++;
    if(mn<minB4){
        minB4=mn; argminQ=q; argminA1=A1; argminA2=A2;
        argminM = curRest.empty()?0:curRest[0]; argminH=pc.h;
        argminPa=pc.Pany; argminPp=pc.Ppos; argminZp=pc.Zpos;
    }
}

static void genParts(int rem,int maxp,int minFirst,int q,int t,int A1,int A2){
    if(rem==0){
        if(minFirst<=1){
            processShape(q,t,A1,A2);
        }
        return;
    }
    if(maxp>rem) maxp=rem;
    int lo=minFirst;
    for(int first=maxp; first>=lo; --first){
        curRest.push_back(first);
        genParts(rem-first, first, 1, q,t,A1,A2);
        curRest.pop_back();
    }
}

// count partitions of n with parts <= maxp (for pre-count optional)
static long long p_le(int n,int maxp, map<pair<int,int>,ll>& memo){
    if(n==0) return 1;
    if(n<0||maxp<=0) return 0;
    int k=min(maxp,n);
    auto key=make_pair(n,k);
    auto it=memo.find(key);
    if(it!=memo.end()) return it->second;
    ll v=p_le(n,k-1,memo)+p_le(n-k,k,memo);
    memo[key]=v;
    return v;
}
static long long count_parts_ge(int n,int maxp,int T, map<pair<int,int>,ll>& memo){
    if(n==0) return 0;
    maxp=min(maxp,n);
    if(T<=1) return p_le(n,maxp,memo);
    if(T>maxp) return 0;
    return p_le(n,maxp,memo)-p_le(n,min(maxp,T-1),memo);
}

int main(int argc,char**argv){
    if(argc<2){ cerr<<"usage: k2df_fast t [qmax]\n"; return 1;}
    T=atoi(argv[1]);
    int qmax = argc>2 ? atoi(argv[2]) : 10000;
    // compute A1kill as in scan_k2df
    int A1kill=0;
    for(int A1=2;A1<10000;A1++){
        if((9*(A1-1)+2*(T+5))/(A1-1) <= 13){ A1kill=A1; break;}
        // exact floor of 9 + 2(t+5)/(A1-1) <=13  <=> 2(t+5) <=4(A1-1)
    }
    // fix formula: need floor(9 + 2(T+5)/(A1-1)) <= 13 => 9 + floor(2(T+5)/(A1-1)) <=13
    A1kill=0;
    for(int A1=2;A1<10000;A1++){
        if(9 + (2*(T+5))/(A1-1) <= 13){ A1kill=A1; break;}
    }
    int A1max=A1kill-1;
    int Amax_max=2*A1max+2;
    int Rmax=T+A1max+Amax_max;
    int q_closure=max({41,A1max+Amax_max+Rmax+2,2*A1max+Rmax+2});
    q_closure=min(q_closure,qmax+1);
    map<pair<int,int>,ll> memo;
    ll total_fail=0,total_checked=0;
    for(int q=41;q<q_closure;q++){
        int qAmax=(q+1)/2;
        int maxrest=(q-2)/2;
        for(int A1=1;A1<A1kill;A1++){
            for(int A2=A1; A2<=min(2*A1+2,qAmax); A2++){
                int R=T+A1+A2;
                ll n_all=p_le(R,maxrest,memo);
                if(n_all==0) continue;
                int Tfail=min(q-A1-A2-1, q-2*A1-1);
                ll n_fail=count_parts_ge(R,maxrest,max(1,Tfail),memo);
                totalShapes+=n_all;
                closureFailing+=n_fail;
                if(n_fail==0) continue;
                // ub_prune
                ll ub;
                if(A1==1){
                    if(A2==1) ub=3+2LL*R;
                    else ub=3+R+R/(A2-1);
                } else if(A1==A2) ub=3+2*(R/(A1-1));
                else ub=3+R/(A1-1)+R/(A2-1);
                if(ub<14){ pruned+=n_fail; continue; }
                // enumerate
                curRest.clear();
                genParts(R,maxrest,max(1,Tfail),q,T,A1,A2);
            }
        }
    }
    cout<<"t="<<T<<" A1kill="<<A1kill<<" q_closure_effective="<<q_closure
        <<" total_shapes="<<totalShapes<<" closure_failing="<<closureFailing
        <<" ub_pruned="<<pruned<<" checked="<<checked<<" killed="<<killed
        <<" survivors="<<survivors<<" min_B4_bound="<<minB4<<"\n";
    cout<<"argmin q="<<argminQ<<" A1="<<argminA1<<" A2="<<argminA2
        <<" M="<<argminM<<" h="<<argminH<<" pa="<<argminPa<<" pp="<<argminPp<<" zp="<<argminZp<<"\n";
    return 0;
}
