#include <bits/stdc++.h>
using namespace std;
using ll=long long;
using i128=__int128_t;

ll gcdll(ll a,ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
struct Frac{
    ll n,d; // d>0
    Frac(ll n_=0,ll d_=1){ if(d_<0){n_=-n_;d_=-d_;} ll g=gcdll(n_,d_); if(g==0)g=1; n=n_/g; d=d_/g; }
};
Frac operator+(const Frac&a,const Frac&b){ ll g=gcdll(a.d,b.d); i128 num=(i128)a.n*(b.d/g)+(i128)b.n*(a.d/g); i128 den=(i128)a.d/g*b.d; if(num==0)return Frac(0,1); ll nn=(ll)num, dd=(ll)den; return Frac(nn,dd); }
Frac operator-(const Frac&a,const Frac&b){ return a+Frac(-b.n,b.d); }
Frac operator*(const Frac&a,const Frac&b){ i128 num=(i128)a.n*b.n, den=(i128)a.d*b.d; if(num==0)return Frac(0,1); return Frac((ll)num,(ll)den); }
Frac operator/(const Frac&a,const Frac&b){ if(b.n==0) throw runtime_error("div0"); i128 num=(i128)a.n*b.d, den=(i128)a.d*b.n; if(num==0)return Frac(0,1); return Frac((ll)num,(ll)den); }
bool operator==(const Frac&a,const Frac&b){ return a.n==b.n && a.d==b.d; }
bool operator<=(const Frac&a,const Frac&b){ return (i128)a.n*b.d <= (i128)b.n*a.d; }
bool operator<(const Frac&a,const Frac&b){ return (i128)a.n*b.d < (i128)b.n*a.d; }
string fs(const Frac&a){ return to_string(a.n)+"/"+to_string(a.d); }

int pairs[10][2];
map<pair<int,int>,int> pidx;
vector<vector<int>> pmaps;
int perms[24][4];

void init_pairs(){
    int k=0;
    for(int i=0;i<4;i++)for(int j=i;j<4;j++){ pairs[k][0]=i;pairs[k][1]=j;pidx[{i,j}]=k;k++; }
    vector<int> p={0,1,2,3};
    do{
        int idx=0;
        for(int i=0;i<4;i++)perms[idx][i]=p[i];
        vector<int> mp(10);
        for(int k=0;k<10;k++){
            int a=p[pairs[k][0]], b=p[pairs[k][1]]; if(a>b)swap(a,b);
            mp[k]=pidx[{a,b}];
        }
        pmaps.push_back(mp); idx++;
    }while(next_permutation(p.begin(),p.end()));
}

// state per pair: -1=U, -2=O, 0..3 positive target
vector<int> canon_state(const vector<int>& st){
    vector<int> best; bool first=true;
    for(auto&mp:pmaps){
        vector<int> ns(10);
        for(int k=0;k<10;k++) ns[mp[k]]=st[k];
        if(first||ns<best){best=ns;first=false;}
    }
    return best;
}

struct RREFData{
    int m,nv;
    vector<vector<Frac>> R; // rref of A
    vector<vector<Frac>> M; // row ops: M*A=R
    int r;
    vector<int> piv;
    vector<vector<int>> Lint; // left nullspace integer constraints on kappa (rows length m)
};

RREFData make_rref(const vector<vector<ll>>& A0,int m,int nv=5){
    vector<vector<Frac>> A(m,vector<Frac>(nv));
    for(int i=0;i<m;i++)for(int j=0;j<nv;j++)A[i][j]=Frac(A0[i][j]);
    vector<vector<Frac>> M(m,vector<Frac>(m));
    for(int i=0;i<m;i++)M[i][i]=Frac(1);
    int r=0; vector<int> piv;
    for(int c=0;c<nv;c++){
        int pr=-1;
        for(int i=r;i<m;i++) if(!(A[i][c]==Frac(0))){pr=i;break;}
        if(pr==-1)continue;
        swap(A[r],A[pr]); swap(M[r],M[pr]);
        Frac pv=A[r][c];
        for(int j=0;j<nv;j++)A[r][j]=A[r][j]/pv;
        for(int j=0;j<m;j++)M[r][j]=M[r][j]/pv;
        for(int i=0;i<m;i++) if(i!=r && !(A[i][c]==Frac(0))){
            Frac f=A[i][c];
            for(int j=0;j<nv;j++)A[i][j]=A[i][j]-f*A[r][j];
            for(int j=0;j<m;j++)M[i][j]=M[i][j]-f*M[r][j];
        }
        piv.push_back(c); r++;
    }
    // left nullspace: rows of M from r..m-1 are rational y with y^T A=0 => coeff of kappa
    RREFData out; out.m=m; out.nv=nv; out.R=A; out.M=M; out.r=r; out.piv=piv;
    for(int i=r;i<m;i++){
        // clear denominators of M[i]
        ll lcm=1;
        for(int j=0;j<m;j++){ ll d=M[i][j].d; lcm=lcm/gcdll(lcm,d)*d; }
        vector<int> row(m);
        for(int j=0;j<m;j++){ i128 val=(i128)M[i][j].n*(lcm/M[i][j].d); row[j]=(int)val; }
        out.Lint.push_back(row);
    }
    return out;
}

static int st_dbg[10], m_dbg; static vector<int> kap_dbg;
struct LinIneq{ vector<Frac> a; Frac c; }; // a . t >= c (t vector dim free)

// enumerate integer solutions in dim 0,1,2 of inequalities a·t >= c where t variables are free parameters such that x=part+B t; we'll instead directly form inequalities in free params t
struct OutRow{ vector<Frac> t; ll q; vector<ll> d; };

vector<OutRow> enum_solutions(const vector<Frac>& part,const vector<vector<Frac>>& basis,const vector<LinIneq>& ineqs){
    int dim=basis.size();
    vector<OutRow> res;
    if(dim==0){
        for(auto&in:ineqs){ Frac val(0); if(val<in.c) return res; }
        bool ok=true; for(int i=0;i<5;i++) if(part[i].d!=1) ok=false;
        if(!ok) return res;
        for(int i=1;i<=4;i++) if(part[i].n<1) ok=false;
        if(part[0].n<4) ok=false;
        if(!ok) return res;
        OutRow o; o.q=part[0].n; for(int i=1;i<=4;i++)o.d.push_back(part[i].n);
        res.push_back(o); return res;
    }
    // We'll handle dim1 and dim2 by rational bounds; compute using Fourier-Motzkin / vertex enumeration
    // First check feasibility/bounds. For dim1: each a*t >= c.
    if(dim==1){
        Frac lo(-1000000000,1), hi(1000000000,1); bool haslo=false,hashi=false;
        for(auto&in:ineqs){
            Frac a=in.a[0], c=in.c;
            if(a.n==0){ if(c.n>0) return res; continue; }
            if(a.n>0){ Frac v=c/a; if(!haslo||lo<v){lo=v;haslo=true;} }
            else { Frac v=c/a; if(!hashi||v<hi){hi=v;hashi=true;} }
        }
        if(haslo&&hashi&&hi<lo) return res;
        if(!haslo||!hashi){ cerr<<"UNBOUNDED_DIM1"; for(int k=0;k<10;k++) cerr<<" "<<st_dbg[k]; cerr<<" |"; for(int k=0;k<m_dbg;k++) cerr<<" "<<kap_dbg[k]; cerr<<" |"; for(int i=0;i<5;i++) cerr<<" "<<fs(part[i]); cerr<<" |"; for(int i=0;i<5;i++) cerr<<" "<<fs(basis[0][i]); cerr<<"\n"; return res; }
        long long tlo=(lo.n>=0)? (lo.n+lo.d-1)/lo.d : - ((-lo.n)/lo.d); // ceil
        long long thi=hi.n/hi.d; // floor (positive/negative careful)
        // correct floor for negatives:
        auto floor_div=[&](ll n,ll d){ if(n>=0)return n/d; return - ((-n + d -1)/d); };
        auto ceil_div=[&](ll n,ll d){ return -floor_div(-n,d); };
        tlo=ceil_div(lo.n,lo.d); thi=floor_div(hi.n,hi.d);
        for(ll t=tlo;t<=thi;t++){
            // check coords integral
            bool ok=true; vector<Frac> x(5);
            for(int i=0;i<5;i++){ x[i]=part[i]+basis[0][i]*Frac(t); if(x[i].d!=1) ok=false; }
            if(!ok||x[0].n<4) continue;
            bool okd=true; for(int i=1;i<=4;i++) if(x[i].n<1) okd=false;
            if(!okd) continue;
            OutRow o; o.t={Frac(t)}; o.q=x[0].n; for(int i=1;i<=4;i++)o.d.push_back(x[i].n);
            res.push_back(o);
        }
        return res;
    }
    if(dim==2){
        // Use Fourier-Motzkin to project onto t0 and find bounds? Enumerate rational polygon vertices plus check; simpler: use vertices of halfplanes intersection in bounded box detected via LP.
        // Determine recession: check if there exists direction v with a·v >=0 for all a (then unbounded). We'll just project via FM:
        // constraints a0 t0 + a1 t1 >= c.
        // Project out t1: for pairs with a1>0 (lower t1 >= (c-a0t0)/a1) and a1<0 (upper t1 <= (c-a0t0)/a1)
        // get constraints on t0. Also a1=0 direct. Then intersect t0 interval; for each integer t0, t1 interval enumerate.
        // Collect lower/upper bounds on t0 as linear expressions? Since dim2, each constraint t1 lower/upper is linear in t0; comparing gives linear inequalities in t0! Do directly:
        struct Line{Frac p,q;}; // t1 >= p t0 + q etc
        vector<pair<Line,bool>> up; // true means >= (lower)
        vector<Line> lower, upper, zero_t0; // zero_t0: ineq in t0: a0 t0 >= c
        vector<pair<Frac,Frac>> t0cons; // a0*t0 >= c
        for(auto&in:ineqs){
            Frac a0=in.a[0], a1=in.a[1], c=in.c;
            if(a1.n>0){ // t1 >= (c - a0 t0)/a1
                Line l; l.p=Frac(-a0.n,a1.n); l.q=c/a1; lower.push_back(l);
            } else if(a1.n<0){ // dividing flips: t1 <= (c - a0 t0)/a1 = p t0 + q
                Line l; l.p=Frac(-a0.n,a1.n); l.q=c/a1; // a1 negative, -a0/a1, c/a1
                upper.push_back(l);
            } else {
                t0cons.push_back({a0,c});
            }
        }
        // For every lower and upper, require lower <= upper: (pL-pU) t0 <= qU-qL  => (pU-pL) t0 >= qL-qU
        for(auto&l:lower)for(auto&u:upper){
            t0cons.push_back({u.p-l.p, l.q-u.q});
        }
        // Solve t0 interval from t0cons
        Frac lo(-1000000000,1),hi(1000000000,1); bool haslo=false,hashi=false;
        for(auto&[a,c]:t0cons){
            if(a.n==0){ if(c.n>0) return res; continue; }
            if(a.n>0){ Frac v=c/a; if(!haslo||lo<v){lo=v;haslo=true;} }
            else { Frac v=c/a; if(!hashi||v<hi){hi=v;hashi=true;} }
        }
        if(haslo&&hashi&&hi<lo) return res;
        if(!haslo||!hashi){ cerr<<"UNBOUNDED_DIM2 t0\n"; return res; }
        auto floor_div=[&](ll n,ll d){ if(n>=0)return n/d; return - ((-n + d -1)/d); };
        auto ceil_div=[&](ll n,ll d){ return -floor_div(-n,d); };
        ll t0lo=ceil_div(lo.n,lo.d), t0hi=floor_div(hi.n,hi.d);
        cerr<<"dim2 range "<<t0lo<<".."<<t0hi<<"\n";
        for(ll t0=t0lo;t0<=t0hi;t0++){
            // t1 bounds from lower/upper lines at t0
            Frac l1(-1000000000,1), h1(1000000000,1); bool hl=false,hh=false;
            for(auto&l:lower){ Frac v=l.p*Frac(t0)+l.q; if(!hl||l1<v){l1=v;hl=true;} }
            for(auto&u:upper){ Frac v=u.p*Frac(t0)+u.q; if(!hh||v<h1){h1=v;hh=true;} }
            if(!hl||!hh){ cerr<<"UNBOUNDED t1\n"; continue; }
            if(h1<l1) continue;
            ll t1lo=ceil_div(l1.n,l1.d), t1hi=floor_div(h1.n,h1.d);
            for(ll t1=t1lo;t1<=t1hi;t1++){
                bool ok=true; vector<Frac> x(5);
                for(int i=0;i<5;i++) x[i]=part[i]+basis[0][i]*Frac(t0)+basis[1][i]*Frac(t1);
                for(int i=0;i<5;i++) if(x[i].d!=1) ok=false;
                if(!ok) continue;
                OutRow o; o.t={Frac(t0),Frac(t1)}; o.q=x[0].n; for(int i=1;i<=4;i++)o.d.push_back(x[i].n);
                res.push_back(o);
            }
        }
        return res;
    }
    return res;
}

int main(int argc,char**argv){
    init_pairs();
    int T=argc>1?atoi(argv[1]):1;
    int smin=argc>2?atoi(argv[2]):T+2;
    int smax=argc>3?atoi(argv[3]):10;
    // generate structural orbit reps for T,s
    vector<pair<int,vector<int>>> structs; // s, state
    for(int s=smin;s<=smax;s++){
        set<vector<int>> seen;
        // generate all assignments: choose s pairs, assign T positives to distinct vertices
        vector<int> comb(10);
        // recursive choose chosen/outer/positive
        // generate via iterate over subsets of size s then choose T pairs and perm vertices
        vector<int> idxs(10); iota(idxs.begin(),idxs.end(),0);
        vector<int> sel(10,0);
        for(int mask=0; mask<(1<<10); mask++){
            if(__builtin_popcount(mask)!=s) continue;
            vector<int> chosen; for(int k=0;k<10;k++) if(mask>>k&1) chosen.push_back(k);
            // choose T positions among chosen
            vector<int> poscomb(s,0); for(int i=0;i<T;i++)poscomb[i]=1;
            // permutations of positions labels
            vector<int> posidx=chosen;
            // choose which T pairs are positive: iterate combinations of chosen indices size T
            vector<int> pick(s,0); for(int i=0;i<T;i++)pick[s-1-i]=1;
            do{
                vector<int> pospairs; for(int i=0;i<s;i++) if(pick[i]) pospairs.push_back(chosen[i]);
                // assign distinct vertices: permutations of 4 choose T: iterate perm array of vertices and take first T
                vector<int> vperm={0,1,2,3};
                do{
                    vector<int> st(10,-1); // -1 U
                    for(int k:chosen) st[k]=-2; // O
                    for(int a=0;a<T;a++) st[pospairs[a]]=vperm[a];
                    auto cs=canon_state(st);
                    if(seen.insert(cs).second){ structs.push_back({s,cs}); }
                }while(next_permutation(vperm.begin(),vperm.end()));
            }while(next_permutation(pick.begin(),pick.end()));
        }
        cerr<<"T="<<T<<" s="<<s<<" structs="<<structs.size()<<"\n";
    }
    // process
    long long total_consistent=0,total_with_sol=0,total_Wle0=0;
    vector<string> reports;
    for(auto &pr: structs){
        int s=pr.first; auto st=pr.second;
        // build A
        int m=s;
        vector<vector<ll>> A(m,vector<ll>(5));
        int row=0;
        vector<pair<int,int>> eqpairs; vector<int> eqtarget;
        for(int k=0;k<10;k++) if(st[k]!=-1){
            int i=pairs[k][0], j=pairs[k][1];
            A[row][0]=-1;
            A[row][1+i]+=1; A[row][1+j]+=1;
            if(st[k]>=0) A[row][1+st[k]]-=1;
            eqpairs.push_back({i,j}); eqtarget.push_back(st[k]);
            row++;
        }
        auto rd=make_rref(A,m,5);
        // enumerate kappa in {-1,0,1}^m satisfying Lint constraints
        vector<int> kap(m);
        function<void(int)> dfs=[&](int pos){
            if(pos<m){
                for(int v=-1;v<=1;v++){ kap[pos]=v; // quick partial prune? none
                    dfs(pos+1);
                }
                return;
            }
            for(auto&L:rd.Lint){ ll sum=0; for(int i=0;i<m;i++) sum+=(ll)L[i]*kap[i]; if(sum!=0) return; }
            total_consistent++;
            // compute b'=M*kap
            vector<Frac> bprime(rd.r);
            for(int i=0;i<rd.r;i++){
                Frac val(0);
                for(int j=0;j<m;j++) val=val+rd.M[i][j]*Frac(kap[j]);
                bprime[i]=val;
            }
            // particular solution free=0
            vector<Frac> part(5,Frac(0));
            vector<bool> ispiv(5,false);
            for(int i=0;i<rd.r;i++){ part[rd.piv[i]]=bprime[i]; ispiv[rd.piv[i]]=true; }
            vector<vector<Frac>> basis;
            for(int c=0;c<5;c++) if(!ispiv[c]){
                vector<Frac> v(5,Frac(0)); v[c]=Frac(1);
                for(int i=0;i<rd.r;i++) v[rd.piv[i]]=Frac(-rd.R[i][c].n,rd.R[i][c].d);
                basis.push_back(v);
            }
            // build inequalities in free params t:
            int dim=basis.size();
            // helper convert linear form coeff c (on x vars) >= const k => on t: sum_j (c·basis_j) t_j >= k - c·part
            vector<LinIneq> ineqs;
            auto add_x_ge=[&](const vector<Frac>& c,Frac rhs){ // c·x >= rhs
                LinIneq in; in.a.resize(dim); for(int j=0;j<dim;j++){ Frac sum(0); for(int v=0;v<5;v++) sum=sum+c[v]*basis[j][v]; in.a[j]=sum; }
                Frac cp(0); for(int v=0;v<5;v++) cp=cp+c[v]*part[v];
                in.c=rhs-cp; ineqs.push_back(in);
            };
            // q>=4
            { vector<Frac> c(5,Frac(0)); c[0]=Frac(1); add_x_ge(c,Frac(4)); }
            // d_i>=1
            for(int i=0;i<4;i++){ vector<Frac> c(5,Frac(0)); c[1+i]=Frac(1); add_x_ge(c,Frac(1)); }
            // d_i<=q-1 => q-d_i >=1
            for(int i=0;i<4;i++){ vector<Frac> c(5,Frac(0)); c[0]=Frac(1); c[1+i]=Frac(-1); add_x_ge(c,Frac(1)); }
            // strict parent for positive target pairs d_i,d_j >= d_k+1
            for(int r=0;r<m;r++) if(eqtarget[r]>=0){
                int k=eqtarget[r]; int i=eqpairs[r].first,j=eqpairs[r].second;
                for(int v:{i,j}){ vector<Frac> c(5,Frac(0)); c[1+v]=Frac(1); c[1+k]=Frac(-1); add_x_ge(c,Frac(1)); }
            }
            // W_base<=0: n(4+D)-qs = n*sum d_i - q*s <=0 => q*s - n*sum d_i >=0
            int n=5-T;
            { vector<Frac> c(5,Frac(0)); c[0]=Frac(s); for(int i=0;i<4;i++) c[1+i]=Frac(-n); add_x_ge(c,Frac(0)); }
            for(int k=0;k<10;k++) st_dbg[k]=st[k]; m_dbg=m; kap_dbg=kap;
            auto sols=enum_solutions(part,basis,ineqs);
            if(!sols.empty()){
                total_with_sol++;
                for(auto&o:sols){
                    // check W_base<=0 exactly and q,d ints
                    ll D=o.d[0]+o.d[1]+o.d[2]+o.d[3]-4;
                    ll Wbase=(ll)n*(4+D)-(ll)o.q*s;
                    if(Wbase<=0){
                        total_Wle0++;
                        char buf[300]; snprintf(buf,sizeof(buf),"T=%d s=%d state=",T,s);
                        string ss=buf;
                        for(int k=0;k<10;k++){ ss+= to_string(st[k]); ss+=","; }
                        ss+=" kap="; for(int k=0;k<m;k++){ ss+=to_string(kap[k]); ss+=","; }
                        ss+=" q="+to_string(o.q)+" d="; for(auto x:o.d) ss+=to_string(x)+",";
                        ss+=" Wbase="+to_string(Wbase);
                        reports.push_back(ss);
                    }
                }
            }
        };
        dfs(0);
    }
    cout<<"T="<<T<<" consistent="<<total_consistent<<" with_sol="<<total_with_sol<<" Wbase_le0="<<total_Wle0<<"\n";
    for(auto&s:reports) cout<<s<<"\n";
    return 0;
}
