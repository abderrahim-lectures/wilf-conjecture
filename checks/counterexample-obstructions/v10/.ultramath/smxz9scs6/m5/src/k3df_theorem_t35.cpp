// Exact k=3 dominance-failing branch scan for sparse t=35 with new
// order-3-closure + third-source theorem.
// Usage: ./k3df_theorem_t35 t
#include <bits/stdc++.h>
using namespace std;
using ll=long long;

static int T;
static ll total_cases=0, killed_theorem=0, killed_B4=0, survivors=0;
static ll closure_true_C1_false=0, closure_false=0;
static ll maxpa=0;
static bool MEMB[8192];
static int POSVAL[8192];
static ll ADMOCC[8192];

static inline bool admissible(int q,int a,int b,int c){
    if(c<0||c>q-1) return false;
    int s0=a+b-q;
    int d=c-s0;
    if(d<-1||d>1) return false;
    if(d==1 && (a==q-1||b==q-1)) return false;
    return true;
}
static void pair_counts_vals(const vector<int>& lam,int q,int &h,ll &pa,ll &pp,ll &pm,ll &zp){
    h=(int)lam.size();
    vector<int> vals=lam;
    sort(vals.begin(),vals.end());
    vals.erase(unique(vals.begin(),vals.end()),vals.end());
    int ns=vals.size();
    for(int x:vals) MEMB[x]=true;
    vector<int> mult(ns);
    for(int x:lam){
        int idx=lower_bound(vals.begin(),vals.end(),x)-vals.begin();
        mult[idx]++;
    }
    pa=pp=0;
    for(int i=0;i<ns;i++){
        for(int j=i;j<ns;j++){
            int a=vals[i],b=vals[j];
            ll occ=(a==b)?(ll)mult[i]*(mult[i]+1)/2:(ll)mult[i]*mult[j];
            int s0=a+b-q;
            bool any=false,pos=false;
            for(int d=-1;d<=1;d++){
                int c=s0+d;
                if(c<0||c>q-1) continue;
                if(d==1 && (a==q-1||b==q-1)) continue;
                if(c==0) any=true;
                else if(MEMB[c]){ any=true; pos=true; POSVAL[c]=1; ADMOCC[c]+=occ; }
            }
            if(any) pa+=occ;
            if(pos) pp+=occ;
        }
    }
    pm=0; zp=0;
    for(int i=0;i<ns;i++){
        int x=vals[i];
        if(x>0 && POSVAL[x]){
            pm+=mult[i];
            zp+=min<ll>(mult[i],ADMOCC[x]);
        }
    }
    for(int x:vals){ MEMB[x]=false; POSVAL[x]=false; ADMOCC[x]=0; }
}
static ll min_f_refined(int q,int t,int h,ll pa,ll pp,ll pm,ll zp){
    ll Delta=2LL*q+t;
    ll m0=max(20,h+1);
    vector<ll> cand;
    cand.push_back(m0);
    for(ll base:{pa-pp+h+1, pa-pm+h+1, pa-zp+h+1}){
        for(ll m:{base-1,base,base+1}) if(m>=m0) cand.push_back(m);
    }
    ll best=LLONG_MAX;
    for(ll m:cand){
        ll B4=min(pa,min(pp+m-1-h,(m-1-h)+min(pm,zp)));
        ll val=m*Delta-B4*(q+Delta);
        best=min(best,val);
    }
    return best;
}

static int Q,A1,A2,A3;
static vector<int> curparts;
static void leaf(){
    total_cases++;
    int Mmu=curparts.empty()?0:curparts[0];
    int M0=max(Q-A3,Mmu);
    bool closure=(Q-A1-A2-1>M0)&&(Q-2*A1-1>M0);
    bool c1=(A3-1>Mmu);
    if(closure && c1){
        killed_theorem++;
        return;
    }
    if(closure) closure_true_C1_false++; else closure_false++;
    vector<int> lam;
    lam.reserve(3+curparts.size());
    lam.push_back(Q-A1); lam.push_back(Q-A2); lam.push_back(Q-A3);
    for(int x:curparts) lam.push_back(x);
    int h; ll pa,pp,pm,zp;
    pair_counts_vals(lam,Q,h,pa,pp,pm,zp);
    if(pa>maxpa) maxpa=pa;
    ll mn=min_f_refined(Q,T,h,pa,pp,pm,zp);
    if(mn<0){
        survivors++;
        if(survivors<=30){
            cout<<"SURV q="<<Q<<" A=("<<A1<<","<<A2<<","<<A3<<") mu=(";
            for(size_t i=0;i<curparts.size();i++) cout<<(i?",":"")<<curparts[i];
            cout<<") h="<<h<<" pa="<<pa<<" pp="<<pp<<" pm="<<pm<<" zp="<<zp<<" minf="<<mn<<"\n";
        }
    } else killed_B4++;
}
static void gen(int rem,int maxp){
    if(rem==0){ leaf(); return; }
    if(maxp>rem) maxp=rem;
    for(int first=maxp; first>=1; --first){
        curparts.push_back(first);
        gen(rem-first,first);
        curparts.pop_back();
    }
}
int main(int argc,char**argv){
    if(argc<2){ cerr<<"usage: k3df_theorem_t35 t\n"; return 1; }
    T=atoi(argv[1]);
    ll RAn=3LL*2+T-18, R0=3LL*20+T-18;
    // max proof filter exactly as smallq_branches run_k3 (computed dynamically)
    int maxp=0;
    for(int a=2;a<500;a++){
        ll RA=3LL*a+T-18;
        ll RB=a+T+1;
        ll Rnum=min(RA,RB);
        if(Rnum<0) continue;
        int fl=(int)(Rnum/(a-1));
        maxp=max(maxp,6+3*fl);
    }
    if(maxp<=13){ cout<<"K3DF_THEOREM maxp="<<maxp<<" cases=0\n"; return 0; }
    int qmax=2*T+11;
    int A1max=(T+4)/2+1;
    for(int q=41;q<=qmax;q++){
        for(int a1=2;a1<=A1max;a1++){
            ll RAnum=6LL*a1+2LL*T+5-q;
            ll RB=a1+T+1;
            if(RAnum<=2*RB){
                if(RAnum<0) continue;
                if(6+3*((ll)RAnum/(2LL*(a1-1)))<=13) continue;
            } else {
                if(RB<0) continue;
                if(6+3*(RB/(a1-1))<=13) continue;
            }
            for(int a2=a1;a2<=2*a1+2;a2++){
                for(int a3=a2;a3<=(q+1)/2;a3++){
                    int R=a1+a2+a3-q+T;
                    if(R<0) continue;
                    if(6 + R/(a1-1) + R/(a2-1) + R/(a3-1) <= 13) continue;
                    int maxrest=(q-2)/2;
                    Q=q; A1=a1; A2=a2; A3=a3;
                    curparts.clear();
                    gen(R,maxrest);
                }
            }
        }
    }
    cout<<"K3DF_THEOREM t="<<T<<" total_cases="<<total_cases
        <<" killed_theorem(closure+C1)="<<killed_theorem
        <<" closure_true_C1_false="<<closure_true_C1_false
        <<" closure_false="<<closure_false
        <<" killed_B4="<<killed_B4<<" survivors="<<survivors
        <<" maxpa_B4checked="<<maxpa<<"\n";
    return 0;
}
