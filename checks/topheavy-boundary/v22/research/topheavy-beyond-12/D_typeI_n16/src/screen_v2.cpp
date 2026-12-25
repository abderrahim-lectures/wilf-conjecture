// Exact screening of q=4 residual type-I signatures (n = 7,8,9,...).
// All arithmetic uses 64-bit integers; no floating point.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;

static ll comb(ll a, ll b){
    if(b<0||b>a||a<0) return 0;
    ll r=1; for(ll i=0;i<b;i++){ r = r*(a-i)/(i+1); }
    return r;
}
static ll ceil_div(ll a, ll b){ // b>0, exact ceiling
    if(a>=0) return (a+b-1)/b;
    return -((-a)/b);
}

struct Row {
    int n,p1,p2,p3,al1,al2,al3,A,P,H,delta,LT,L,m,e,rho,WT,W0T,cap4;
};

// unrefined carry capacity (2.4)
ll carry_capacity(int q, int b1,int b2,int b3, int j, ll rho, ll m){
    int b[4]={0,b1,b2,b3};
    ll total=0;
    for(int c1=0;c1<=q;c1++) for(int c2=0;c2+c1<=q;c2++) for(int c3=0;c1+c2+c3<=q;c3++){
        int r=c1+c2+c3; if(r<2||r>q) continue;
        ll mult=1;
        int cs[4]={0,c1,c2,c3};
        bool ok=true;
        for(int i=1;i<=3;i++){ if(cs[i]>0){ if(b[i]==0){ok=false;break;} mult*=comb(b[i]+cs[i]-1,cs[i]); } }
        if(!ok) continue;
        int ssum=c1+2*c2+3*c3;
        ll lo=max((ll)(j-ssum)*m-rho, -(ll)r*rho);
        ll hi=min((ll)(j+1-ssum)*m-rho, (ll)r*(m-rho));
        if(hi>lo) total += min(mult, hi-lo);
    }
    return total;
}

// sharpened (2.4)'
ll cap_primitive_sharp(int q, int b1,int b2,int b3, int j, ll rho, ll m){
    int b[4]={0,b1,b2,b3};
    ll rstar=m-1-rho;
    ll total=0;
    for(int c1=0;c1<=q;c1++) for(int c2=0;c2+c1<=q;c2++) for(int c3=0;c1+c2+c3<=q;c3++){
        int r=c1+c2+c3; if(r<2||r>q) continue;
        int cs[4]={0,c1,c2,c3};
        ll prodC=1; bool ok=true;
        for(int i=1;i<=3;i++){ if(cs[i]>0){ if(b[i]==0){ok=false;break;} prodC*=comb(b[i]+cs[i]-1,cs[i]); } }
        if(!ok) continue;
        int ssum=c1+2*c2+3*c3;
        ll lo=max((ll)(j-ssum)*m-rho, (ll)c1-(ll)(r-c1)*rho);
        ll hi=min((ll)(j+1-ssum)*m-rho, (ll)r*rstar+1);
        if(hi>lo) total += min(prodC, hi-lo);
    }
    return total;
}

// ---------- cached capacity tables (exact, same formulas) ----------
struct CapTerm { int r, ssum, c1; ll mult; };
struct CapTable { vector<CapTerm> cc[5], sh[5]; };
static unordered_map<int, CapTable> cap_cache;
static CapTable& get_cap_table(int b1,int b2,int b3){
    int key=(b1+1)*1000000+(b2+1)*1000+(b3+1);
    auto it=cap_cache.find(key);
    if(it!=cap_cache.end()) return it->second;
    CapTable T;
    int b[4]={0,b1,b2,b3};
    for(int j=2;j<=4;j++){
        for(int c1=0;c1<=4;c1++) for(int c2=0;c1+c2<=4;c2++) for(int c3=0;c1+c2+c3<=4;c3++){
            int r=c1+c2+c3; if(r<2||r>4) continue;
            int cs[4]={0,c1,c2,c3};
            ll prod=1; bool ok=true;
            for(int i=1;i<=3;i++){ if(cs[i]>0){ if(b[i]==0){ok=false;break;} prod*=comb(b[i]+cs[i]-1,cs[i]); } }
            if(!ok||prod<=0) continue;
            CapTerm t; t.r=r; t.ssum=c1+2*c2+3*c3; t.c1=c1; t.mult=prod;
            T.cc[j].push_back(t); T.sh[j].push_back(t);
        }
    }
    auto res=cap_cache.emplace(key, std::move(T));
    return res.first->second;
}
static inline ll carry_fast(const CapTable&T, int j, ll rho, ll m){
    ll total=0;
    for(auto&t:T.cc[j]){
        int r=t.r, ssum=t.ssum;
        ll lo=max((ll)(j-ssum)*m-rho, -(ll)r*rho);
        ll hi=min((ll)(j+1-ssum)*m-rho, (ll)r*(m-rho));
        if(hi>lo) total += min(t.mult, hi-lo);
    }
    return total;
}
static inline ll sharp_fast(const CapTable&T, int j, ll rho, ll m){
    ll rstar=m-1-rho; ll total=0;
    for(auto&t:T.sh[j]){
        int r=t.r, ssum=t.ssum, c1=t.c1;
        ll lo=max((ll)(j-ssum)*m-rho, (ll)c1-(ll)(r-c1)*rho);
        ll hi=min((ll)(j+1-ssum)*m-rho, (ll)r*rstar+1);
        if(hi>lo) total += min(t.mult, hi-lo);
    }
    return total;
}

// N5 refined level-pair capacity
void cap_alpha_pair_refined(ll a1,ll a2,ll a3, ll rho, ll m, ll out[5]){
    ll a[4]={0,a1,a2,a3};
    auto C2=[](ll x){ return x*(x+1)/2; };
    for(int s=2;s<=4;s++){
        ll tot=0;
        for(int kap=-1;kap<=1;kap++){
            ll sm=0;
            for(int i=1;i<=3;i++){
                int j=s-kap-i;
                if(j<i||j>=4||j<1) continue;
                if(kap==-1 && (i==1||j==1)) continue;
                ll lo,hi;
                if(i==1&&j==1){ lo=2*rho+2; hi=2*m-2; }
                else if(i==1||j==1){ lo=rho+1; hi=2*m-2; }
                else { lo=0; hi=2*m-2; }
                ll L,H;
                if(kap==-1){ L=0; H=rho-1; }
                else if(kap==0){ L=rho; H=rho+m-1; }
                else { L=rho+m; H=2*m-2; }
                lo=max(lo,L); hi=min(hi,H);
                ll rawlen = max(0LL, hi-lo+1);
                ll mult = (i==j)? C2(a[i]) : a[i]*a[j];
                sm += min(mult, rawlen);
            }
            tot += sm;
        }
        out[s]=tot;
    }
}

bool kneser_q4_ok(ll m, ll rho, ll a1, ll a2, ll a3){
    // Valid necessary condition: Kneser constrains the actual stabilizer;
    // use the minimum over allowed divisors (m7 audit).
    ll L1=1+a1, L3=1+a1+a2+a3, rstar=m-1-rho;
    bool any=false; ll minrhs=LLONG_MAX;
    for(ll d=1; d*d<=m; d++){
        if(m%d) continue;
        ll ds[2]={d, m/d};
        for(int t=0;t<2;t++){
            ll dd=ds[t];
            if(t==1 && ds[1]==ds[0]) continue;
            if(dd>=m) continue;
            if(rstar % (m/dd) != 0){
                ll rhs = dd*(2*ceil_div(L1,dd)-1);
                any=true; minrhs=min(minrhs,rhs);
            }
        }
    }
    return (!any) || (L3 >= minrhs);
}

// ---------- alpha_2 = 0 closure test ----------
// Exists A subset of [1..r] with |A|=k, closed under sums <= r,
// no a+b = rstar (a,b in A), and |F3(A)| <= al3.
// r = rstar-1.
struct A2Zero {
    int r, rstar, k, al3; ll m;
    vector<int> A;
    vector<char> inA;
    long long nodes;
    long long node_limit;
    bool found;
    bool timeout;

    void add_forced(int x, unordered_set<int>& F3, vector<int>& forced){
        if(x>=1 && x<=r+1 && !inA[x]) { if(F3.insert(x).second) forced.push_back(x); }
        else if(x>r && x<m && !inA[x]) { if(F3.insert(x).second) forced.push_back(x); }
    }
    // simply recompute F3 over pairs at leaf with incremental prune
    bool leaf_ok(){
        // inA positions 1..r
        unordered_set<int> F3;
        for(size_t ii=0; ii<A.size(); ii++){
            for(size_t jj=ii; jj<A.size(); jj++){
                int s=A[ii]+A[jj];
                if(s==rstar) return false;
                if(s<=r) continue; // closed ensures s in A
                if(s==m) continue;
                if(s<m){ F3.insert(s); if((int)F3.size()>al3) return false; }
                else {
                    int c=s-m;
                    if(c>=1 && c<=r && inA[c]) continue;
                    F3.insert(c); if((int)F3.size()>al3) return false;
                }
            }
        }
        return (int)F3.size() <= al3;
    }
    // generate closed sets A of size k in [1,r] containing current closure;
    // standard increasing recursion: at each step add smallest element greater
    // than last added generator not yet in closure, then close.
    void rec(int start, vector<int>& C, vector<char>& inC){
        if(found||timeout) return;
        if(++nodes > node_limit){ timeout=true; return; }
        if((int)C.size()==k){
            // check leaf
            fill(inA.begin(), inA.end(), 0);
            for(int x:C) inA[x]=1;
            A.clear(); for(int x:C) A.push_back(x);
            sort(A.begin(),A.end());
            if(leaf_ok()) found=true;
            return;
        }
        if((int)C.size() + (r - start + 1) < k) return;
        // try adding g from start..r
        for(int g=start; g<=r; g++){
            if(inC[g]) continue;
            // check possible: need enough remaining
            if((int)C.size() + (r - g + 1) < k) break;
            // add g and close under sums <= r
            vector<int> C2=C;
            vector<char> inC2=inC;
            inC2[g]=1; C2.push_back(g);
            bool bad=false;
            size_t qhead=0;
            while(qhead<C2.size() && !bad){
                int x=C2[qhead++];
                for(size_t yi=0; yi<C2.size(); yi++){
                    int y=C2[yi];
                    int s=x+y;
                    if(s>r) continue;
                    if(s==rstar){ bad=true; break; }
                    if(!inC2[s]){ inC2[s]=1; C2.push_back(s); if((int)C2.size()>k){bad=true;break;} }
                }
            }
            if(bad) continue;
            if((int)C2.size()>k) continue;
            if(C2.size()==C.size()) continue; // g already implied? (inC[g] handled)
            // also check sums equal rstar among all pairs (closure may skip rstar>r? rstar=r+1)
            for(size_t ii=0; ii<C2.size() && !bad; ii++) for(size_t jj=ii; jj<C2.size(); jj++)
                if(C2[ii]+C2[jj]==rstar){ bad=true; break; }
            if(bad) continue;
            sort(C2.begin(), C2.end());
            rec(g+1, C2, inC2);
            if(found||timeout) return;
        }
    }
    int solve(){
        if(k==0) return 1;
        if(r<1) return 0;
        if(k>r) return 0;
        nodes=0; found=false; timeout=false;
        inA.assign(r+2,0);
        vector<int> C; vector<char> inC(r+2,0);
        rec(1, C, inC);
        if(timeout) return -1;
        return found?1:0;
    }
};

unordered_map<string,int> a2cache;
int alpha2_zero_possible(ll m, ll rho, int al1, int al3){
    if(getenv("SKIPA2")) return 1;
    char key[64]; snprintf(key,64,"%lld,%lld,%d,%d",m,rho,al1,al3);
    auto it=a2cache.find(key); if(it!=a2cache.end()) return it->second;
    int res;
    int rstar=(int)(m-1-rho);
    int r=rstar-1;
    if(al1==0) res=1;
    else if(al1>r || r<1) res=0;
    else if(al1 <= (r+1)/2 && al3 >= al1*(al1+1)/2) res=1; // A in (r/2,r]
    else {
        A2Zero solver; solver.r=r; solver.rstar=rstar; solver.k=al1; solver.al3=al3; solver.m=m;
        solver.node_limit=1000000; // safeguard; timeouts reported separately
        res=solver.solve();
    }
    a2cache[key]=res;
    return res;
}

// ---------- strengthened depth-four bounds (m2 Lemma 3.1) ----------
// returns lower bound on M = W0 + C(n,3)
ll strengthened_lb(int n,int p1,int p2,int p3,ll m,ll rho){
    if(p1==1){
        ll a=p2,b=p3;
        ll C=comb(n,3);
        ll LB0=rho + C + b*(b+1-a);
        // N/12 with N = a(a-1)(2a-1)+6ab(a-1)+6ab^2+2b^3+12b^2+16b+6
        ll num = a*(a-1)*(2*a-1) + 6*a*b*(a-1) + 6*a*b*b + 2*b*b*b + 12*b*b + 16*b + 6;
        ll LB1 = ceil_div(num,12);
        return min(LB0, LB1);
    }
    if(p2==0 && p3>0){
        ll k=p1,s=p3;
        ll lb = rho + s*(1+s);
        for(ll j=0;j<s;j++) lb += comb(k+j,2);
        return lb;
    }
    if(p2==0 && p3==0) return rho;
    ll k=p1+p2;
    ll lbC;
    if(2*rho<=m){
        ll K2=(p1-1)*comb(p2+1,2);
        ll K3=comb(p2+2,3);
        ll Q=K3+K2-min(rho,K2);
        lbC = ceil_div((k+1)*rho - (k+1)*k*p2 + (k+4)*Q, k+1);
    } else {
        ll Hbound=comb(k+2,3)-2*k*p2;
        lbC = ceil_div(Hbound+2*rho-m,2);
    }
    if(p3>0){
        ll s=p3;
        ll lb=lbC + s*(1+s-p2);
        for(ll j=0;j<s;j++) lb += comb(k+j,2);
        return lb;
    }
    return lbC;
}

// ---------- exact Macaulay raise (same convention as m2 core_exclusion) ----------
bool central_feasible(int p1,int p2,int al2,int al3,int A,int rho,int m);
ll mac_raise(ll mm, int rr);
bool gapk13_feasible(int k, int a2, int a3, int A, int m, int rho);

// ---------- concentrated gap-k13 Hilbert/Macaulay feasibility ----------
// k = n = p1;  a=alpha_2, b=alpha_3, A=alpha_4.
// Auxiliary: u,v,o,w,q0; a3 = u+v-o, A = w+q0.
// H1=(1,k-1,a+u,v+w,z), H2=(1,k-1,a,v-o,q0) standard graded; z>=q0.
bool gapk13_feasible(int k, int a2, int a3, int A, int m, int rho){
    ll Ck2=comb(k,2);
    if(a2>Ck2) return false;
    ll max3=comb(k+1,3);
    ll max4=comb(k+2,4);
    // level-4 window bound for w = |X_4 cap D cap 3X_1| when a2=0
    // (2 min Delta >= tau; triple sums t in [tau, m+tau) necessarily t>=3 ceil(tau/2))
    ll wwindow=-1;
    if(a2==0){
        ll tau=m-rho;
        // saturated case a2+u=C(k,2) below: 2 min(Delta)>=tau, so 3 min Delta >= 3 ceil(tau/2)
        ll amin=((tau+1)/2);
        ll lower=max(tau, 3*amin);
        ll upper=min((ll)m+tau-1, 3*(tau-1));
        wwindow=max(0LL, upper-lower+1);
    }
    for(int u=0; u<=min((ll)a3,Ck2); u++){
        ll h2=a2+u;
        if(h2>Ck2) continue;
        ll h3max=min({max3, mac_raise(h2,2), (ll)(k+1)*h2/3});
        for(int v=0; v<=a3+u; v++){
            int o=u+v-a3;
            if(o<0 || o>min(u,v)) continue;
            int rv=v-o;
            if(rv>mac_raise(a2,2)) continue;
            if(3LL*rv > (ll)(k+1)*a2) continue;
            // H1''=(1,k-1,a2+u,v,z) degree-3 constraints (v<=h3max already)
            if(v>mac_raise(h2,2)) continue;
            if(3LL*v > (ll)(k+1)*h2) continue;
            ll q0max=min(mac_raise(rv,3), (ll)k*(a2+rv)/4);
            // need h3=v+w=v+A-q0 <= h3max  => q0 >= v+A-h3max
            int qlo=max(0, (int)(v + (ll)A - h3max));
            int qhi=min(A, (int)q0max);
            if(qlo>qhi) continue;
            // monotone: smallest admissible q0 is optimal
            int q0=qlo; int w=A-q0;
            if(wwindow>=0 && a2+u==Ck2 && w>wwindow) continue;
            ll h3=v+w;
            ll zmax=min({mac_raise(h3,3), (ll)k*(h2+h3)/4, max4, (ll)A});
            if(q0>zmax) continue;
            // H1'' degree-4: z=q0 <= mac_raise(v,3), 4z <= k(h2+v)
            if(q0>mac_raise(v,3)) continue;
            if(4LL*q0 > (ll)k*(h2+v)) continue;
            return true;
        }
    }
    return false;
}

// ---------- U-reduction feasibility for p3>0 ----------
bool U_feasible_S(int n_,int p1,int p2,int p3,int L,int m,int rho,int P){
    int k=p1+p2;
    int LU=L-p3;
    int rhs=LU-4-3*(p1-1);
    if(rhs<0) return false;
    for(int p4U=P; p4U<=P+p3*k; p4U++){
        for(int al2U=p2; 2*al2U<=rhs; al2U++){
            int al3U=rhs-2*al2U;
            int al4U=m-p1-al2U-al3U-p4U;
            if(al4U<0) continue;
            ll W0U=(ll)k*LU - 4LL*(m-p4U)+rho;
            ll MU=W0U+comb(k,3);
            ll lb=strengthened_lb(k,p1,p2,0,m,rho);
            if(MU<lb) continue;
            if(p1>=2 && p2>=1 && !central_feasible(p1,p2,al2U,al3U,al4U,rho,m)) continue;
            if(p2==0 && p1>=4 && !gapk13_feasible(p1,al2U,al3U,al4U,m,rho)) continue;
            return true;
        }
    }
    return false;
}

// ---------- exact Macaulay raise (precomputed table) ----------
static ll MR2[6001], MR3[6001], MR4[6001];
static bool mr_init_done=false;
ll mac_raise_raw(ll mm, int rr){
    ll rem=mm; int prev=100000; ll res=0;
    for(int i=rr;i>=1 && rem>0;i--){
        ll lo=i, hi=prev-1;
        if(hi<lo) continue;
        while(lo<hi){
            ll mid=(lo+hi+1)/2;
            if(comb(mid,i)<=rem) lo=mid; else hi=mid-1;
        }
        if(comb(lo,i)<=rem){ rem-=comb(lo,i); res+=comb(lo+1,i+1); prev=(int)lo; }
    }
    return res;
}
void init_mr(){
    if(mr_init_done) return;
    for(int m=0;m<=6000;m++){ MR2[m]=mac_raise_raw(m,2); MR3[m]=mac_raise_raw(m,3); MR4[m]=mac_raise_raw(m,4); }
    mr_init_done=true;
}
ll mac_raise(ll mm, int rr){
    if(mm<=6000){
        if(!mr_init_done) init_mr();
        return rr==2?MR2[mm]:(rr==3?MR3[mm]:MR4[mm]);
    }
    return mac_raise_raw(mm,rr);
}

bool central_feasible(int p1,int p2,int al2,int al3,int A,int rho,int m){
    int n=p1+p2;
    int a=al2-p2;
    if(a<0 || a>comb(p1,2)) return false;
    ll U=comb(n,2), max3=comb(n+1,3), max4=comb(n+2,4);
    ll Cbound=-1;
    if(2LL*rho<=m){
        ll K2=(ll)(p1-1)*comb(p2+1,2);
        ll K3=comb(p2+2,3);
        ll Q=K3+K2-min((ll)rho,K2);
        Cbound=comb(n+1,3)-Q;
    }
    for(int u=0;u<=al3;u++){
        int r=al3-u;
        if(r>mac_raise(a,2)) continue;
        if(3LL*r > (ll)(p1+1)*a) continue;
        ll h2p=a+u;
        if(h2p>U) continue;
        // H1''=(1,n-1,a+u,v,z) with v=r (ov3=0 optimal)
        if(r>mac_raise(h2p,2)) continue;
        if(3LL*r > (ll)(n+1)*h2p) continue;
        ll baseW=min({mac_raise(h2p,2), (ll)(n+1)*h2p/3, max3});
        if(Cbound>=0) baseW=min(baseW,Cbound);
        int b2max=(int)min((ll)A, U-h2p);
        for(int b2=0;b2<=b2max;b2++){
            ll h2=h2p+b2;
            ll Wmax=min({baseW, mac_raise(h2,2), (ll)(n+1)*h2/3});
            ll b3max=min((ll)A-b2, Wmax-r);
            if(b3max<0) continue;
            ll b3=b3max;
            ll b4=A-b2-b3;
            if(b4>mac_raise(r,3)) continue;
            if(4*b4 > (ll)p1*(a+r)) continue;
            ll h3=r+b3;
            ll zmax=min({mac_raise(h3,3), (ll)n*(h2+h3)/4, max4, (ll)A,
                        mac_raise(r,3), (ll)n*(h2p+r)/4});
            if(b4<=zmax) return true;
        }
    }
    return false;
}

int main(int argc, char** argv){
    init_mr();
    int n = argc>1? atoi(argv[1]) : 9;
    int part = argc>2? atoi(argv[2]) : 0;
    int nparts = argc>3? atoi(argv[3]) : 1;
    char SUF[64]; if(nparts>1) snprintf(SUF,64,"_p%dof%d",part,nparts); else SUF[0]=0;
    int stage_print = 1;
    ll C3 = comb(n,3);
    vector<Row> stage;
    map<string,ll> fail;
    long long orig_count=0, strict_count=0;
    // enumerate exactly as enum_residual_q4.py (streamed into stage)
    for(int p1=1;p1<=n;p1++) for(int p2=0;p2<=n-p1;p2++){
        if(p1 % nparts != part) continue;
        int p3=n-p1-p2;
        int al1=p1-1;
        ll maxL=C3/2+4;
        for(int al2=p2; ; al2++){
            ll rem=maxL-4-3LL*al1-2LL*al2;
            if(rem<0) break;
            for(int al3=p3; al3<=rem; al3++){
                int H=1+al1+al2+al3;
                int delta=2*al1+al2;
                int LT=3+delta;
                int L=H+LT;
                if(L<18) continue;
                for(int P=2; (ll)P*(L-4)<=C3; P++){
                    if((ll)P*(L-4)>C3) break;
                    ll C0=4LL*H+4LL*P-(ll)(n+P)*L-1;
                    ll Alo=max(1LL, (-C0+3)/4);
                    ll Ahi=(H+P-2-C0)/3;
                    for(ll A=Alo;A<=Ahi;A++){
                        ll m=H+A+P, e=n+P;
                        ll rho=4*m-e*L-1;
                        if(!(0<=rho && rho<=m-2)) continue;
                        if(m<20 || 3*e>=m) continue;
                        ll WT=(e+A)*LT-(3*m-rho);
                        if(WT<0) continue;
                        ll p3T=p3+P+A;
                        ll W0T=WT-p3T*delta;
                        if(W0T<0) continue;
                        if(2*(m-e)*(L-1) < (ll)(n-1)*(e+1)) continue;
                        CapTable& CT = get_cap_table(al1,p2,p3);
                        if(al2-p2 > carry_fast(CT,2,rho,m)) continue;
                        if(al3-p3 > carry_fast(CT,3,rho,m)) continue;
                        ll c4=carry_fast(CT,4,rho,m);
                        if(A>c4) continue;
                        orig_count++;
                        if((ll)P*(L-4) > C3-1) continue;
                        strict_count++;
                        Row r; r.n=n;r.p1=p1;r.p2=p2;r.p3=p3;r.al1=al1;r.al2=al2;r.al3=al3;
                        r.A=(int)A;r.P=(int)P;r.H=H;r.delta=delta;r.LT=LT;r.L=L;r.m=(int)m;r.e=(int)e;
                        r.rho=(int)rho;r.WT=(int)WT;r.W0T=(int)W0T;r.cap4=(int)c4;
                        ll cp[5]={0,0,0,0,0};
                        bool ok=true;
                        CapTable& CT2 = get_cap_table(r.al1,r.p2,r.p3);
                        if(r.al2-r.p2 > sharp_fast(CT2,2,r.rho,r.m)) ok=false;
                        else if(r.al3-r.p3 > sharp_fast(CT2,3,r.rho,r.m)) ok=false;
                        else if(r.A > sharp_fast(CT2,4,r.rho,r.m)) ok=false;
                        if(!ok){ fail["sharp"]++; continue; }
                        cap_alpha_pair_refined(r.al1,r.al2,r.al3,r.rho,r.m,cp);
                        if(!(r.al2-r.p2<=cp[2] && r.al3-r.p3<=cp[3] && r.A<=cp[4])){ fail["N5ref"]++; continue; }
                        if(!kneser_q4_ok(r.m,r.rho,r.al1,r.al2,r.al3)){ fail["kneser"]++; continue; }
                        stage.push_back(r);
                    }
                }
            }
        }
    }
    cerr<<"n="<<n<<" orig="<<orig_count<<"\n";
    cerr<<"strict="<<strict_count<<"\n";
    cerr<<"stage_rho="<<stage.size()<<"\n";
    for(auto&kv:fail) cerr<<"  fail "<<kv.first<<"="<<kv.second<<"\n";
    long long stage_count=stage.size();
    // alpha2 at rho
    vector<Row> a2v;
    ll timeout_cnt=0;
    for(auto&r:stage){
        if(r.al2!=0){ a2v.push_back(r); continue; }
        int z=alpha2_zero_possible(r.m,r.rho,r.al1,r.al3);
        if(z==1) a2v.push_back(r);
        else if(z==0) fail["alpha2"]++;
        else { timeout_cnt++; a2v.push_back(r); }
    }
    cerr<<"after_alpha2="<<a2v.size()<<" timeouts="<<timeout_cnt<<"\n";
    long long a2_count=a2v.size();
    stage.clear(); stage.shrink_to_fit();
    // R-side
    vector<Row> survR;
    for(auto&r:a2v){
        if(r.rho > r.m-3){ fail["rho_R"]++; continue; }
        ll rhoR=r.rho+1;
        ll cp[5]={0,0,0,0,0};
        bool ok=true;
        CapTable& CT3 = get_cap_table(r.al1,r.p2,r.p3);
        if(r.al2-r.p2 > sharp_fast(CT3,2,rhoR,r.m)) ok=false;
        else if(r.al3-r.p3 > sharp_fast(CT3,3,rhoR,r.m)) ok=false;
        else if(r.A > sharp_fast(CT3,4,rhoR,r.m)) ok=false;
        if(!ok){ fail["sharp_R"]++; continue; }
        cap_alpha_pair_refined(r.al1,r.al2,r.al3,rhoR,r.m,cp);
        if(!(r.al2-r.p2<=cp[2] && r.al3-r.p3<=cp[3] && r.A<=cp[4])){ fail["N5ref_R"]++; continue; }
        if(!kneser_q4_ok(r.m,rhoR,r.al1,r.al2,r.al3)){ fail["kneser_R"]++; continue; }
        if(r.al2==0){ int z=alpha2_zero_possible(r.m,rhoR,r.al1,r.al3); if(z==0){ fail["alpha2_R"]++; continue; } if(z==-1) timeout_cnt++; }
        survR.push_back(r);
    }
    cerr<<"Rside="<<survR.size()<<" timeouts_total="<<timeout_cnt<<"\n";
    long long Rside_count=survR.size();
    a2v.clear(); a2v.shrink_to_fit();
    // profile bounds at rho and rho+1
    vector<Row> prof;
    for(auto&r:survR){
        ll M=C3-1-(ll)r.P*(r.L-4);
        ll lb=strengthened_lb(n,r.p1,r.p2,r.p3,r.m,r.rho);
        if(M<lb){ fail["prof_S"]++; continue; }
        ll lbR=strengthened_lb(n,r.p1,r.p2,r.p3,r.m,r.rho+1);
        if(M+1<lbR){ fail["prof_R"]++; continue; }
        prof.push_back(r);
    }
    cerr<<"profile="<<prof.size()<<"\n";
    long long prof_count=prof.size();
    {
        char fn[192]; snprintf(fn,192,"profile_survivors_n%d%s.txt",n,SUF);
        FILE* f=fopen(fn,"w");
        fprintf(f,"n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4\n");
        for(auto&r:prof) fprintf(f,"%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
            r.n,r.p1,r.p2,r.p3,r.al1,r.al2,r.al3,r.A,r.P,r.H,r.delta,r.LT,r.L,r.m,r.e,r.rho,r.WT,r.W0T,r.cap4);
        fclose(f);
    }
    survR.clear(); survR.shrink_to_fit();
    // central + concentrated gapk13 + U-reduction
    vector<Row> pre;
    for(auto&r:prof){
        if(r.p1>=2 && r.p2>=1 && r.p3==0){
            if(!central_feasible(r.p1,r.p2,r.al2,r.al3,r.A,r.rho,r.m)){ fail["central_infeas"]++; continue; }
        }
        pre.push_back(r);
    }
    long long pre_count=pre.size();
    {
        char fn[192]; snprintf(fn,192,"pre_survivors_n%d%s.txt",n,SUF);
        FILE* f=fopen(fn,"w");
        fprintf(f,"n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4\n");
        for(auto&r:pre) fprintf(f,"%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
            r.n,r.p1,r.p2,r.p3,r.al1,r.al2,r.al3,r.A,r.P,r.H,r.delta,r.LT,r.L,r.m,r.e,r.rho,r.WT,r.W0T,r.cap4);
        fclose(f);
    }
    vector<Row> surv;
    for(auto&r:pre){
        if(r.p2==0 && r.p3==0){
            if(!gapk13_feasible(r.p1,r.al2,r.al3,r.A,r.m,r.rho)){ fail["conc_gapk13"]++; continue; }
        }
        if(r.p3>0){
            if(!U_feasible_S(n,r.p1,r.p2,r.p3,r.L,r.m,r.rho,r.P)){ fail["p3_U"]++; continue; }
        }
        surv.push_back(r);
    }
    cerr<<"survivors="<<surv.size()<<"\n";
    prof.clear(); prof.shrink_to_fit();
    pre.clear(); pre.shrink_to_fit();
    for(auto&kv:fail) cout<<"FAIL "<<kv.first<<" "<<kv.second<<"\n";
    cout<<"SUMMARY n="<<n<<" orig="<<orig_count<<" strict="<<strict_count<<" stage="<<stage_count
        <<" a2="<<a2_count<<" Rside="<<Rside_count<<" profile="<<prof_count
        <<" pre="<<pre_count
        <<" survivors="<<surv.size()<<" alpha2_timeouts="<<timeout_cnt<<"\n";
    // write survivors file
    {
        char fn[192]; snprintf(fn,192,"survivors_n%d%s.txt",n,SUF);
        FILE* f=fopen(fn,"w");
        fprintf(f,"n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4\n");
        for(auto&r:surv) fprintf(f,"%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
            r.n,r.p1,r.p2,r.p3,r.al1,r.al2,r.al3,r.A,r.P,r.H,r.delta,r.LT,r.L,r.m,r.e,r.rho,r.WT,r.W0T,r.cap4);
        fclose(f);
    }
    return 0;
}
