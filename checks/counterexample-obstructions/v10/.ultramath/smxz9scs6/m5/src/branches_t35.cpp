// Exact small-q branch scan for sparse t=35 (m5 / direction d6).
// Modes: k3dh, k4, k4dh, k5. Exact 64-bit integers only.
// K3DH survivors are checked against the new involution-pair lemma (L2).
// K4DH survivors are checked against the new odd-set involution lemma (L3).
#include <bits/stdc++.h>
using namespace std;
using ll=long long;

static int T,Q;
static int A_[8];
static vector<int> curparts;

static ll cases=0, b4killed=0, thm_killed=0, survivors=0, residual=0;
static ll maxpa=0;

static bool MEMB[8192];
static int POSVAL[8192];
static ll ADMOCC[8192];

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
static void print_surv(const char* tag){
    cout<<tag<<" q="<<Q<<" A=(";
    for(int i=0;i<8;i++){
        if(A_[i]<0) break;
        if(i) cout<<",";
        cout<<A_[i];
    }
    cout<<") mu=(";
    for(size_t i=0;i<curparts.size();i++) cout<<(i?",":"")<<curparts[i];
    cout<<")\n";
}
static void print_rec(const char* tag,int h,ll pa,ll pp,ll pm,ll zp,ll mn){
    cout<<tag<<" q="<<Q<<" A=(";
    for(int i=0;i<8;i++){
        if(A_[i]<0) break;
        if(i) cout<<",";
        cout<<A_[i];
    }
    cout<<") mu=(";
    for(size_t i=0;i<curparts.size();i++) cout<<(i?",":"")<<curparts[i];
    cout<<") h="<<h<<" pa="<<pa<<" pp="<<pp<<" pm="<<pm<<" zp="<<zp<<" minf="<<mn<<"\n";
}
static void compute_common(int h,ll pa,ll pp,ll pm,ll zp,ll &mn){
    mn=min_f_refined(Q,T,h,pa,pp,pm,zp);
    if(pa>maxpa) maxpa=pa;
}

// -------------------- K3DH --------------------
static bool leaf_k3dh(){
    bool has=false;
    for(int x:curparts) if(x>=A_[1]-1){ has=true; break; }
    if(!has) return false;
    vector<int> lam;
    lam.reserve(3+curparts.size());
    for(int i=0;i<3;i++) lam.push_back(Q-A_[i]);
    for(int x:curparts) lam.push_back(x);
    int h; ll pa,pp,pm,zp;
    pair_counts_vals(lam,Q,h,pa,pp,pm,zp);
    cases++;
    ll mn; compute_common(h,pa,pp,pm,zp,mn);
    if(mn>=0){ b4killed++; return false; }
    print_rec("K3DH_REC",h,pa,pp,pm,zp,mn);
    // Survivor: test Theorem L2.
    int A1=A_[0], A2=A_[1], A3=A_[2];
    int Mmu=curparts.empty()?0:curparts[0];
    int Mother=max({Q-A2,Q-A3,Mmu});
    bool inv = (Q - 2*A1 - 1 > Mother);
    int Trest=0; for(int x:curparts) if(x>=A2-1) Trest++;
    bool t2 = (Trest==1);
    // smallest allowed even m >= max(20,h+1)
    ll m0=max(20,h+1); if(m0%2) m0++;
    ll Dbound=m0/2+4;
    bool boundpos = (m0*(2LL*Q+T) - Dbound*(3LL*Q+T) >= 0);
    if(inv && t2 && boundpos){
        thm_killed++;
        return false;
    }
    survivors++; residual++;
    print_surv("K3DH_SURV");
    return true;
}
static void gen_k3dh(int n,int maxp,bool has){
    if(!has && maxp < A_[1]-1) return;
    if(n==0){ leaf_k3dh(); return; }
    if(maxp>n) maxp=n;
    if(!has && maxp < A_[1]-1) return;
    for(int first=maxp; first>=1; --first){
        curparts.push_back(first);
        gen_k3dh(n-first,first, has || (first >= A_[1]-1));
        curparts.pop_back();
    }
}
static void run_k3dh(){
    int qmax=4*T+1;
    for(int q=41;q<=qmax;q++){
        int Amax=(q+1)/2, maxrest=(q-2)/2;
        for(int A1=1;A1<=Amax;A1++)
        for(int A2=2*A1+3;A2<=Amax;A2++)
        for(int A3=A2;A3<=Amax;A3++){
            int R=-q+T+A1+A2+A3;
            if(R<0) continue;
            Q=q; A_[0]=A1;A_[1]=A2;A_[2]=A3;A_[3]=-1;
            curparts.clear();
            gen_k3dh(R,maxrest,false);
        }
    }
}

// -------------------- K4 dominance-failing boundary --------------------
static void leaf_k4(){
    vector<int> lam;
    lam.reserve(4+curparts.size());
    for(int i=0;i<4;i++) lam.push_back(Q-A_[i]);
    for(int x:curparts) lam.push_back(x);
    int h; ll pa,pp,pm,zp;
    pair_counts_vals(lam,Q,h,pa,pp,pm,zp);
    cases++;
    ll mn; compute_common(h,pa,pp,pm,zp,mn);
    if(mn>=0){ b4killed++; return; }
    survivors++; residual++;
    print_surv("K4_SURV");
}
static void gen_k4(int n,int maxp){
    if(n==0){ leaf_k4(); return; }
    if(maxp>n) maxp=n;
    for(int first=maxp; first>=1; --first){
        curparts.push_back(first);
        gen_k4(n-first,first);
        curparts.pop_back();
    }
}
static void run_k4(){
    for(int q=41;q<=2*T+5;q++){
        int Amax=(q+1)/2, maxrest=(q-2)/2;
        for(int A1=1;A1<=Amax;A1++)
        for(int A2=A1;A2<=min(2*A1+2,Amax);A2++)
        for(int A3=A2;A3<=Amax;A3++)
        for(int A4=A3;A4<=Amax;A4++){
            int R=-2*q+T+A1+A2+A3+A4;
            if(R<0 || R>T+2) continue;
            if(A1-1>R) continue;
            Q=q; A_[0]=A1;A_[1]=A2;A_[2]=A3;A_[3]=A4;A_[4]=-1;
            curparts.clear();
            gen_k4(R,maxrest);
        }
    }
}

// -------------------- K4DH --------------------
static void leaf_k4dh(){
    vector<int> lam;
    lam.reserve(4+curparts.size());
    for(int i=0;i<4;i++) lam.push_back(Q-A_[i]);
    for(int x:curparts) lam.push_back(x);
    int h; ll pa,pp,pm,zp;
    pair_counts_vals(lam,Q,h,pa,pp,pm,zp);
    cases++;
    ll mn; compute_common(h,pa,pp,pm,zp,mn);
    if(mn>=0){ b4killed++; return; }
    print_rec("K4DH_REC",h,pa,pp,pm,zp,mn);
    // Survivor: test Theorem L3 (odd-set involution obstruction).
    int A1=A_[0];
    int Mmu=curparts.empty()?0:curparts[0];
    int Mother=max({Q-A_[1],Q-A_[2],Q-A_[3],Mmu});
    bool inv=(Q-2*A1-1>Mother);
    bool targ=true;
    for(int i=1;i<4;i++) if(!(Q-A1-A_[i]-1 > Mmu)) targ=false;
    if(inv && targ){ thm_killed++; return; }
    survivors++; residual++;
    print_surv("K4DH_SURV");
}
static void gen_k4dh(int n,int maxp){
    if(n==0){ leaf_k4dh(); return; }
    if(maxp>n) maxp=n;
    for(int first=maxp; first>=1; --first){
        curparts.push_back(first);
        gen_k4dh(n-first,first);
        curparts.pop_back();
    }
}
static void run_k4dh(){
    int qmax=4*T+1;
    for(int q=41;q<=qmax;q++){
        int Amax=(q+1)/2, maxrest=(q-2)/2;
        for(int A1=1;A1<=Amax;A1++)
        for(int A2=2*A1+3;A2<=Amax;A2++)
        for(int A3=A2;A3<=Amax;A3++)
        for(int A4=A3;A4<=Amax;A4++){
            int R=-2*q+T+A1+A2+A3+A4;
            if(R<0) continue;
            Q=q; A_[0]=A1;A_[1]=A2;A_[2]=A3;A_[3]=A4;A_[4]=-1;
            curparts.clear();
            gen_k4dh(R,maxrest);
        }
    }
}

// -------------------- K5 --------------------
static void leaf_k5(){
    vector<int> lam;
    lam.reserve(5+curparts.size());
    for(int i=0;i<5;i++) lam.push_back(Q-A_[i]);
    for(int x:curparts) lam.push_back(x);
    int h; ll pa,pp,pm,zp;
    pair_counts_vals(lam,Q,h,pa,pp,pm,zp);
    cases++;
    ll mn; compute_common(h,pa,pp,pm,zp,mn);
    if(mn>=0){ b4killed++; return; }
    survivors++;
    print_rec("K5_REC",h,pa,pp,pm,zp,mn);
}
static void gen_k5(int n,int maxp){
    if(n==0){ leaf_k5(); return; }
    if(maxp>n) maxp=n;
    for(int first=maxp; first>=1; --first){
        curparts.push_back(first);
        gen_k5(n-first,first);
        curparts.pop_back();
    }
}
static void run_k5(){
    for(int q=41;q<=2*T+5;q++){
        int Amax=(q+1)/2, maxrest=(q-2)/2;
        for(int A1=1;A1<=Amax;A1++)
        for(int A2=A1;A2<=Amax;A2++)
        for(int A3=A2;A3<=Amax;A3++)
        for(int A4=A3;A4<=Amax;A4++)
        for(int A5=A4;A5<=Amax;A5++){
            int R=2*q+T-5*q+A1+A2+A3+A4+A5;
            if(R<0 || R>T+2) continue;
            Q=q; A_[0]=A1;A_[1]=A2;A_[2]=A3;A_[3]=A4;A_[4]=A5;A_[5]=-1;
            curparts.clear();
            gen_k5(R,maxrest);
        }
    }
}

int main(int argc,char**argv){
    if(argc<3){ cerr<<"usage: branches_t35 t mode(k3dh|k4|k4dh|k5)\n"; return 1; }
    T=atoi(argv[1]);
    string mode=argv[2];
    if(mode=="k3dh") run_k3dh();
    else if(mode=="k4") run_k4();
    else if(mode=="k4dh") run_k4dh();
    else if(mode=="k5") run_k5();
    else { cerr<<"bad mode\n"; return 1; }
    cout<<"SUMMARY mode="<<mode<<" t="<<T<<" cases="<<cases
        <<" b4killed="<<b4killed<<" thm_killed="<<thm_killed
        <<" survivors="<<survivors<<" residual="<<residual
        <<" maxpa="<<maxpa<<"\n";
    return 0;
}
