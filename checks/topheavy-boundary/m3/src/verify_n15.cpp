// Exact verifier: type-I q=4 at n=15 has no realisable screen survivor.
// Reads data/survivors_n15_merged_3762rows.txt (saved screen output,
// SHA-256 2ed45b43e585ea2494df3c3e50f34258a78f7af0a2ed00c2024af888d0b9d36f).
//
// Part 1 (p3=1, 184 rows): corrected auxiliary Hilbert/Macaulay system
//   H1=(1,14,a+u+b2, r+ov3+b3+o, z), H1'=(1,14,a+u,r+ov3+b3+o,z),
//   H1''=(1,14,a+u,r+ov3,z), H2=(1,12,a,r,b4),
// with structural bounds u<=91, b2<=26, 0<=ov3<=u, 0<=o<=b2.
// 180 rows have no feasible tuple; the 4 rows with al2=1 (m=572..575)
// have 18 feasible (u,b2) boxes (b4=0), all killed by the triple-window
// bound with strict positive margin.
//
// Part 2 (p3=0, 3578 rows): corrected auxiliary enumeration (note 0<=ov3<=u
// and 0<=o<=b2, not the stronger restrictions min(u,r), b3) leaves exactly
// 4 open rows (p=(13,2), al2=2, al3=102, a=0, u=102, r=0, b4=0,
// A=520..523, m=639..642, rho=73..85) with 7 open (row,b2) cases.
// For these rows a refined structural bound (pair-count identity
// p+A2+B4+B5+E=3, closure a=0 => min Delta>rho => q2=0, and sharpened q1
// via V distinctness) gives a strict positive margin in all cases.
//
// All arithmetic is exact 64-bit integer arithmetic (comb/mac_raise use
// __int128 internally to avoid overflow).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef __int128 i128;

static i128 comb128(ll n,int r){
    if(r<0||n<r||n<0) return 0;
    if(r==0) return 1;
    i128 res=1;
    for(int i=0;i<r;i++) res=res*(n-i)/(i+1);
    return res;
}
static ll C(ll n,int r){ return (ll)comb128(n,r); }
static vector<ll> MR2, MR3;
static ll mac_raise_safe(ll mm,int rr){
    if(mm==0) return 0;
    ll rem=mm,res=0,prev=1000000LL;
    for(int i=rr;i>=1&&rem>0;i--){
        ll lo=i,hi=prev-1;
        if(hi<lo) continue;
        while(lo<hi){
            ll mid=(lo+hi+1)/2;
            if(comb128(mid,i)<=(i128)rem) lo=mid; else hi=mid-1;
        }
        if(comb128(lo,i)<=(i128)rem){
            rem-=(ll)comb128(lo,i);
            res+=(ll)comb128(lo+1,i+1);
            prev=lo;
        }
    }
    return res;
}

struct Row {
    int n,p1,p2,p3,al1,al2,al3,A,P,H,delta,LT,L,m,e,rho,WT,W0T,cap4;
};

static ll cmult(int n,int r){ if(r==0) return 1; if(n<=0) return 0; return C(n+r-1,r); }
struct Term { int c[4]; ll base,cnt; };

// Lemma 3.2 greedy packing bound N_Delta3(k,tau,rho,S), exact for S<=9
// (hmax = max{h : C(h+1,2)<=S} <= 3 there).
static ll ub_delta3_small(int k,int tau,int rho,int S){
    ll T0=(tau+1)/2, Wup=2LL*tau+rho;
    int hmax=0; while(hmax+1<=k && (ll)(hmax+1)*(hmax+2)/2<=S) hmax++;
    if(hmax>3){ cerr<<"ub_delta3_small: hmax>3 for S="<<S<<"\n"; exit(1); }
    ll best=0;
    for(int hh=0; hh<=hmax; hh++){
        int R=S-hh*(hh+1)/2;
        int mM=min(R,k-hh), mT=k-hh-mM;
        vector<Term> terms; vector<vector<int>> ms; vector<int> cur;
        for(int rP=0; rP<=3; rP++){
            ms.clear(); cur.clear();
            function<void(int,int)> gen=[&](int r,int start){
                if((int)cur.size()==r){ ms.push_back(cur); return; }
                for(int i=start;i<hh;i++){ cur.push_back(i); gen(r,i); cur.pop_back(); }
            };
            gen(rP,0);
            for(auto&I:ms) for(int rM=0; rM<=3-rP; rM++){
                int rT=3-rP-rM;
                ll cnt=cmult(mM,rM)*cmult(mT,rT);
                if(!cnt) continue;
                Term t; for(int j=0;j<4;j++) t.c[j]=0;
                for(int i:I) t.c[i]++;
                t.c[0]-=rT; t.base=(ll)rM*T0+(ll)rT*tau; t.cnt=cnt;
                terms.push_back(t);
            }
        }
        auto eval=[&](vector<int> vals)->ll{
            vector<pair<ll,ll>> arr;
            for(auto&t:terms){
                ll LB=t.base;
                for(int i=0;i<hh;i++) LB+=(ll)t.c[i]*vals[i];
                if(LB>=Wup) continue;
                if(LB<tau) LB=tau;
                arr.push_back({LB,t.cnt});
            }
            sort(arr.begin(),arr.end(),[](auto&a,auto&b){return a.first>b.first;});
            ll used=0;
            for(auto&pr:arr){ ll avail=Wup-pr.first-used; if(avail<=0) continue; used+=min(pr.second,avail); }
            used=min(used,C(k+2,3));
            ll glob=Wup-(hh>0?max((ll)tau,3LL*vals[0]):max((ll)tau,3LL*T0));
            if(glob<0) glob=0;
            return min(used,glob);
        };
        ll v=0;
        if(hh==0) v=min(C(k+2,3),max(0LL,Wup-3*T0));
        else if(hh==1){ for(int d1=1;d1<T0;d1++) v=max(v,eval({d1})); }
        else if(hh==2){ for(int d1=1;d1<T0;d1++) v=max(v,eval({d1,d1+1})); }
        else if(hh==3){ for(int d1=1;d1<T0;d1++) v=max(v,eval({d1,d1+1,d1+2})); }
        best=max(best,v);
    }
    return min(best,C(k+2,3));
}

static bool check_row_identities(const Row& R, string& why){
    if(R.n!=15) { why="n!=15"; return false; }
    if(R.p1+R.p2+R.p3!=15){ why="p1+p2+p3!=15"; return false; }
    if(R.al1!=R.p1-1){ why="al1!=p1-1"; return false; }
    if(R.H!=1+R.al1+R.al2+R.al3){ why="H identity"; return false; }
    if(R.delta!=2*R.al1+R.al2){ why="delta identity"; return false; }
    if(R.LT!=3+R.delta){ why="LT identity"; return false; }
    if(R.L!=R.H+R.LT){ why="L identity"; return false; }
    if(R.m!=R.H+R.A+R.P){ why="m identity"; return false; }
    if(R.e!=R.n+R.P){ why="e identity"; return false; }
    if(R.rho!=4LL*R.m-(ll)R.e*R.L-1){ why="rho identity"; return false; }
    ll W0=1LL*R.n*R.L-4LL*(R.m-R.P)+R.rho;
    if(W0!=-1-1LL*R.P*(R.L-4)){ why="W0 type-I identity"; return false; }
    if(R.WT!=1LL*(R.e+R.A)*R.LT-(3LL*R.m-R.rho)){ why="WT identity"; return false; }
    if(R.W0T!=R.WT-1LL*(R.p3+R.P+R.A)*R.delta){ why="W0T identity"; return false; }
    if(R.WT<0 || R.W0T<0){ why="WT/W0T sign"; return false; }
    if(R.rho<0 || R.rho>R.m-3){ why="rho range"; return false; }
    if(R.m<=3LL*R.rho){ why="m<=3rho"; return false; }
    if(R.P<2){ why="P<2"; return false; }
    return true;
}

int main(int argc,char**argv){
    string fn = argc>1 ? argv[1] : "data/survivors_n15_3742rows.txt";
    if(argc<=1) fn="data/survivors_n15_merged_3762rows.txt";
    MR2.resize(3000); MR3.resize(3000);
    for(int i=0;i<3000;i++){ MR2[i]=mac_raise_safe(i,2); MR3[i]=mac_raise_safe(i,3); }
    ifstream in(fn);
    if(!in){ cerr<<"cannot open "<<fn<<"\n"; return 1; }
    string hdr; getline(in,hdr);
    string exp="n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4";
    if(hdr!=exp){ cerr<<"bad header\n"; return 1; }
    Row R; vector<Row> all;
    while(in>>R.n>>R.p1>>R.p2>>R.p3>>R.al1>>R.al2>>R.al3>>R.A>>R.P>>R.H>>R.delta>>R.LT>>R.L>>R.m>>R.e>>R.rho>>R.WT>>R.W0T>>R.cap4){
        string why;
        if(!check_row_identities(R,why)){ cerr<<"row identity failure: "<<why<<"\n"; return 1; }
        all.push_back(R);
    }
    cout<<"Read "<<all.size()<<" rows; all row identities verified.\n";
    if(all.size()!=3762){ cerr<<"unexpected row count\n"; return 1; }

    // ---------------- Part 1: p3=1 rows ----------------
    int p1rows=0, p1_nosol=0, p1_feas_rows=0, p1_boxes=0, p1_open_boxes=0;
    ll p1_min_margin=LLONG_MAX, p1_max_S=0;
    for(auto&Ri:all){
        if(Ri.p3!=1) continue;
        p1rows++;
        if(!(Ri.p1==13 && Ri.p2==1 && Ri.p3==1 && Ri.al1==12 && Ri.P==2)){ cerr<<"unexpected p3=1 profile\n"; return 1; }
        int n=15,U=105,k=12,p1=13,p2=1,p3=1;
        int a=Ri.al2-p2;
        int R0=Ri.al3-p3; // u+r
        if(R0<0){ cerr<<"negative u+r\n"; return 1; }
        int A=Ri.A, tau=Ri.m-Ri.rho, rho=Ri.rho;
        if(a>(ll)p1*(p1-1)/2){ // H2 degree-2 impossible -> row has no solutions
            p1_nosol++; continue;
        }
        bool any=false, rowkilled=true; ll minsolmargin=LLONG_MAX;
        int umax=min({R0, (int)(C(k+1,2)+1LL*k*p2+C(p2+1,2))}); // u<=91
        for(int u=0;u<=umax;u++){
            int r=R0-u;
            if(r>MR2[a]) continue;
            if(3LL*r>(ll)(p1+1)*a) continue;
            int b2max=min({26, U-(a+u), A}); // level4 pair count <=26
            if(b2max<0) continue;
            ll U2=min((ll)MR2[a+u], (ll)((n+1LL)*(a+u)/3));
            int ov3max=min((ll)u, U2-r);
            if(ov3max<0) continue;
            ll b4_h2=min((ll)MR3[r], (ll)(p1*(a+r)/4));
            int vmax=r+ov3max;
            ll b4_h1pp=min((ll)MR3[vmax], (ll)(n*(a+u+vmax)/4));
            for(int b2=0;b2<=b2max;b2++){
                int h2=a+u+b2; if(h2>U) continue;
                ll U1=min({(ll)MR2[h2], (ll)((n+1LL)*h2/3), (ll)MR2[a+u], (ll)((n+1LL)*(a+u)/3)});
                ll b4_up=min({(ll)A-b2, b4_h2, b4_h1pp, (ll)MR3[U1], (ll)(n*(h2+U1)/4)});
                if(b4_up<0) continue;
                for(int b4=(int)b4_up;b4>=0;b4--){
                    int b3=A-b2-b4;
                    ll H0=(ll)r+b3;
                    if(H0>U1) break;
                    ll D=U1-H0;
                    int ov3=(int)min((ll)ov3max,D);
                    int o=(int)min((ll)b2,D-ov3);
                    int v=r+ov3, h3=(int)(H0+ov3+o);
                    ll zmax=min({(ll)A,(ll)MR3[h3],(ll)(n*(h2+h3)/4),(ll)MR3[v],(ll)(n*(a+u+v)/4)});
                    if(b4>zmax) continue;
                    // first feasible b4 from above = maximum feasible b4
                    any=true; p1_boxes++;
                    int S=U-u-b2;
                    p1_max_S=max(p1_max_S,(ll)S);
                    ll ub3 = (S<=9 ? ub_delta3_small(k,tau,rho,S) : C(k+2,3));
                    int hmax=0; while(hmax+1<=k && (ll)(hmax+1)*(hmax+2)/2<=S) hmax++;
                    ll q1=min((ll)C(k+1,2),(ll)S+rho);
                    ll q2=min((ll)hmax,(ll)max(0,rho-1));
                    ll bnd=ub3+q1+q2+b2+b4;
                    ll marg=(ll)A-bnd;
                    p1_min_margin=min(p1_min_margin,marg);
                    minsolmargin=min(minsolmargin,marg);
                    if(marg<=0){ rowkilled=false; p1_open_boxes++; }
                    break;
                }
            }
        }
        if(!any) p1_nosol++;
        else { p1_feas_rows++; if(!rowkilled){ cerr<<"p3=1 OPEN ROW\n"; return 1; } }
    }
    cout<<"PART1 p3=1: rows="<<p1rows<<" nosol_rows="<<p1_nosol
        <<" feasible_rows="<<p1_feas_rows<<" feasible_boxes="<<p1_boxes
        <<" open_boxes="<<p1_open_boxes<<" max_S="<<p1_max_S
        <<" min_margin="<<p1_min_margin<<"\n";
    if(p1rows!=184 || p1_nosol!=180 || p1_feas_rows!=4 || p1_boxes!=18 || p1_open_boxes!=0 || p1_min_margin<=0){
        cerr<<"PART1 count/margin failure\n"; return 1;
    }

    // ---------------- Part 2: p3=0 rows ----------------
    int p0rows=0, p0_killed=0, p0_nosol=0, p0_open=0;
    vector<pair<int,Row>> openrows; // (index among p3=0 rows, row)
    int p0idx=-1;
    for(auto&Ri:all){
        if(Ri.p3!=0) continue;
        p0idx++; p0rows++;
        int n=15,U=105,k=Ri.p1-1,p1=Ri.p1,p2=Ri.p2;
        int a=Ri.al2-p2, A=Ri.A, tau=Ri.m-Ri.rho, rho=Ri.rho;
        if(a>(ll)p1*(p1-1)/2){ p0_killed++; continue; } // H2 degree2 infeasible
        bool anysol=false,rowkilled=true;
        int umax=min((ll)Ri.al3, (ll)C(k+1,2)+(ll)k*p2+(ll)C(p2+1,2));
        for(int u=0;u<=umax && u<=Ri.al3;u++){
            int r=Ri.al3-u;
            if(r>MR2[a]) continue;
            if(3LL*r>(ll)(p1+1)*a) continue;
            int b2max=min({(int)((ll)k*p2+C(p2+1,2)), U-(a+u), A});
            if(b2max<0) continue;
            ll U2=min((ll)MR2[a+u], (ll)((n+1LL)*(a+u)/3));
            int ov3max=min((ll)u, U2-r);
            if(ov3max<0) continue;
            ll b4_h2=min((ll)MR3[r], (ll)(p1*(a+r)/4));
            int vmax=r+ov3max;
            ll b4_h1pp=min((ll)MR3[vmax], (ll)(n*(a+u+vmax)/4));
            for(int b2=0;b2<=b2max;b2++){
                int h2=a+u+b2; if(h2>U) continue;
                ll U1=min({(ll)MR2[h2], (ll)((n+1LL)*h2/3), (ll)MR2[a+u], (ll)((n+1LL)*(a+u)/3)});
                ll b4_up=min({(ll)A-b2, b4_h2, b4_h1pp, (ll)MR3[U1], (ll)(n*(h2+U1)/4)});
                if(b4_up<0) continue;
                for(int b4=(int)b4_up;b4>=0;b4--){
                    int b3=A-b2-b4;
                    ll H0=(ll)r+b3;
                    if(H0>U1) break;
                    ll D=U1-H0;
                    int ov3=(int)min((ll)ov3max,D);
                    int o=(int)min((ll)b2,D-ov3);
                    int v=r+ov3, h3=(int)(H0+ov3+o);
                    ll zmax=min({(ll)A,(ll)MR3[h3],(ll)(n*(h2+h3)/4),(ll)MR3[v],(ll)(n*(a+u+v)/4)});
                    if(b4>zmax) continue;
                    anysol=true;
                    int S=U-u-b2;
                    ll ub3=(S<=9 ? ub_delta3_small(k,tau,rho,S) : C(k+2,3));
                    int hmax=0; while(hmax+1<=k && (ll)(hmax+1)*(hmax+2)/2<=S) hmax++;
                    ll q1=(ll)p2*min((ll)C(k+1,2),(ll)S+rho);
                    ll q2=(ll)C(p2+1,2)*min((ll)hmax,(ll)max(0,rho-1));
                    ll bnd=ub3+q1+q2+b2+b4;
                    if((ll)A-bnd<=0) rowkilled=false;
                    break;
                }
            }
        }
        if(!anysol){ p0_nosol++; p0_killed++; }
        else if(rowkilled) p0_killed++;
        else { p0_open++; openrows.push_back({p0idx,Ri}); }
    }
    cout<<"PART2 p3=0 auxiliary: rows="<<p0rows<<" killed="<<p0_killed
        <<" open_rows="<<p0_open<<" nosol_rows="<<p0_nosol<<"\n";
    if(p0rows!=3578 || p0_open!=4 || openrows.size()!=4){ cerr<<"PART2 unexpected open set\n"; return 1; }

    // Refined structural bound for the 4 open p3=0 rows.
    int refined_cases=0; ll refined_min_margin=LLONG_MAX;
    for(auto& pr: openrows){
        int idx=pr.first; Row& Ri=pr.second;
        if(!(Ri.p1==13 && Ri.p2==2 && Ri.p3==0 && Ri.al1==12 &&
             Ri.al2==2 && Ri.al3==102 && Ri.P==2 && Ri.H==117 &&
             Ri.delta==26 && Ri.LT==29 && Ri.L==146 && Ri.e==17)){
            cerr<<"unexpected open-row profile\n"; return 1;
        }
        int a=Ri.al2-Ri.p2; // 0
        int k=Ri.p1-1; // 12
        int tau=Ri.m-Ri.rho, rho=Ri.rho, A=Ri.A;
        // closure inequality: d1 > (tau-1)/(p+2) > rho for p<=3
        for(int p=0;p<=3;p++){
            if(!((ll)tau-1 > (ll)rho*(p+2))){
                cerr<<"closure inequality failed\n"; return 1;
            }
        }
        // H2 with a=0: r<=MR2[0]=0 -> r=0,u=102; b4<=MR3[0]=0 -> b4=0
        if(MR2[0]!=0 || MR3[0]!=0 || 102+0!=Ri.al3) { cerr<<"reduction failed\n"; return 1; }
        int u=102, r=0, b4=0;
        int U=105;
        // feasible b2 values: h2=102+b2<=105 -> b2<=3; h3=ov3+b3+o<=MR2[102]=521
        cout<<"OPENP0 idx="<<idx<<" A="<<A<<" m="<<Ri.m<<" rho="<<rho<<" tau="<<tau
            <<" ub_table(p=0..3)=";
        for(int p=0;p<=3;p++) cout<<(p?" ":"")<<ub_delta3_small(k,tau,rho,p);
        cout<<"\n";
        for(int b2=0;b2<=3;b2++){
            int b3=A-b2-b4;
            // feasibility of (ov3,o): ov3+o <= 521 - b3 = 521-A+b2, ov3 in[0,102], o in[0,b2]
            ll rhs=(ll)MR2[102]-b3;
            bool feasible=(rhs>=0);
            if(!feasible) continue;
            refined_cases++;
            int S=U-u-b2; // =3-b2
            if(S<0||S!=3-b2){ cerr<<"bad S\n"; return 1; }
            ll casemin=LLONG_MAX; string bestcase;
            for(int p=0;p<=S;p++){
                ll ub=ub_delta3_small(k,tau,rho,p);
                for(int A2=0;A2<=3;A2++) for(int B4=0;B4<=3;B4++){
                    if(p+A2+B4>3) continue;      // p+A2+B4+B5+E=3
                    if(A2+B4<b2) continue;       // b2 <= A2+B4
                    ll q1;
                    if(A2>=1){
                        q1=min(78LL,(ll)p)+min(78LL,(ll)p+rho);
                    } else if(B4>=1){
                        q1=min(78LL,(ll)p+rho)+min(78LL,(ll)p+rho/2);
                    } else {
                        ll q1a=min(78LL,(ll)p+rho)+min(78LL,(ll)p+rho-1); // B5=0
                        ll q1b=min(78LL,(ll)p+rho)+min(78LL,(ll)p);       // B5>=1
                        q1=max(q1a,q1b);
                    }
                    ll bnd=ub+q1+b2; // b4=0, q2=0
                    ll marg=(ll)A-bnd;
                    if(marg<casemin){ casemin=marg; bestcase="p="+to_string(p)+",A2="+to_string(A2)+",B4="+to_string(B4)+",ub="+to_string(ub)+",q1="+to_string(q1)+",bnd="+to_string(bnd); }
                }
            }
            refined_min_margin=min(refined_min_margin,casemin);
            cout<<"  b2="<<b2<<" S="<<S<<" min_margin="<<casemin<<" at "<<bestcase<<"\n";
            if(casemin<=0){ cerr<<"REFINED BOUND FAILED\n"; return 1; }
        }
    }
    cout<<"PART2 refined: cases="<<refined_cases<<" min_margin="<<refined_min_margin<<"\n";
    if(refined_cases!=13 || refined_min_margin<=0){ cerr<<"refined count failure\n"; return 1; }
    cout<<"VERIFY_N15 PASSED\n";
    return 0;
}
