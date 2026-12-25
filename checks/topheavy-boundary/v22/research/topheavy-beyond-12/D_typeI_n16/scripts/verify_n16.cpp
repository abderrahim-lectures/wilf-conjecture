// Exact integer verifier for the n=16 type-I q=4 screen/obstruction package.
// All arithmetic is exact 64-bit/128-bit integer; no floating point.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef __int128 i128;

static i128 comb128(ll a, ll b){
    if(b<0 || b>a || a<0) return 0;
    i128 r=1;
    for(ll i=0;i<b;i++){ r = r*(a-i)/(i+1); }
    return r;
}
static ll comb_ll(ll a, ll b){
    return (ll)comb128(a,b);
}

static const int MRMAX=4500;
static ll MR2[MRMAX], MR3[MRMAX];

static ll mac_raise_raw(ll mm, int rr){
    if(mm==0) return 0;
    ll rem=mm; ll prev=1000000000LL; ll res=0;
    for(int i=rr;i>=1 && rem>0;i--){
        ll lo=i, hi=prev-1;
        if(hi<lo) continue;
        while(lo<hi){
            ll mid=(lo+hi+1)/2;
            if(comb128(mid,i)<=(i128)rem) lo=mid; else hi=mid-1;
        }
        i128 cc=comb128(lo,i);
        if(cc<=(i128)rem){
            rem-=(ll)cc;
            res+=(ll)comb128(lo+1,i+1);
            prev=lo;
        }
    }
    return res;
}
static ll mac_raise(ll mm, int rr){
    if(mm<MRMAX) return rr==2?MR2[mm]:MR3[mm];
    return mac_raise_raw(mm,rr);
}

static ll cmult(ll n, int r){
    if(r==0) return 1;
    if(n<=0) return 0;
    return comb_ll(n+r-1, r);
}

static map<array<int,4>, ll> ub_cache;

struct Term { vector<int> c; ll base; ll cnt; };

static ll ub_delta3_general(int k, int tau, int rho, int S){
    array<int,4> key={k,tau,rho,S};
    auto it=ub_cache.find(key);
    if(it!=ub_cache.end()) return it->second;
    int T0=(tau+1)/2;
    int Wup=2*tau+rho;
    int hmax=0;
    while(hmax+1<=k && (hmax+1)*(hmax+2)/2 <= S) hmax++;
    ll best=0;
    for(int hh=0; hh<=hmax; hh++){
        int R = S - hh*(hh+1)/2;
        int mM = min(R, k-hh);
        int mT = k-hh-mM;
        vector<Term> terms;
        // generate multisets I of size rP from [0,hh)
        for(int rP=0; rP<4; rP++){
            vector<vector<int>> Is;
            vector<int> cur;
            function<void(int,int)> gen = [&](int start,int need){
                if(need==0){ Is.push_back(cur); return; }
                for(int v=start; v<hh; v++){
                    cur.push_back(v); gen(v,need-1); cur.pop_back();
                }
            };
            if(rP==0){ Is.push_back({}); }
            else if(hh>0){ gen(0,rP); }
            for(auto &I: Is){
                for(int rM=0; rM<=3-rP; rM++){
                    int rT=3-rP-rM;
                    ll cnt=cmult(mM,rM)*cmult(mT,rT);
                    if(!cnt) continue;
                    Term t; t.c.assign(hh,0);
                    for(int idx: I) t.c[idx]++;
                    if(hh>0) t.c[0]-=rT;
                    t.base=(ll)rM*T0 + (ll)rT*tau;
                    t.cnt=cnt;
                    terms.push_back(t);
                }
            }
        }
        auto evalv = [&](const vector<int>& vals)->ll{
            vector<pair<int,ll>> arr;
            for(auto &t: terms){
                ll LB=t.base;
                for(int i=0;i<hh;i++) LB += (ll)t.c[i]*vals[i];
                if(LB>=Wup) continue;
                if(LB<tau) LB=tau;
                arr.push_back({(int)LB, t.cnt});
            }
            sort(arr.begin(), arr.end(), [](const pair<int,ll>&a,const pair<int,ll>&b){
                return a.first > b.first;
            });
            ll used=0;
            for(auto &pr: arr){
                ll avail=(ll)Wup - pr.first - used;
                if(avail<=0) continue;
                used += min(pr.second, avail);
            }
            used = min(used, comb_ll(k+2,3));
            ll glob = (hh>0) ? (ll)Wup - max(tau, 3*vals[0])
                             : (ll)Wup - max(tau, 3*T0);
            used = min(used, max(0LL, glob));
            return used;
        };
        ll v=0;
        if(hh==0){
            v = min(comb_ll(k+2,3), max(0LL, (ll)Wup - 3*T0));
        } else {
            for(int d1=1; d1<T0; d1++){
                vector<int> vals(hh);
                for(int i=0;i<hh;i++) vals[i]=d1+i;
                ll vv=evalv(vals);
                if(vv>v) v=vv;
            }
        }
        if(v>best) best=v;
    }
    ll res = min(best, comb_ll(k+2,3));
    ub_cache[key]=res;
    return res;
}

struct Row {
    int idx;
    int n,p1,p2,p3,al1,al2,al3,A,P,H,delta,LT,L,m,e,rho,WT,W0T,cap4;
};

static bool parse_row(const string &line, Row &r, bool with_idx){
    istringstream ss(line);
    if(with_idx){
        if(!(ss>>r.idx>>r.n>>r.p1>>r.p2>>r.p3>>r.al1>>r.al2>>r.al3>>r.A>>r.P>>r.H>>r.delta>>r.LT>>r.L>>r.m>>r.e>>r.rho>>r.WT>>r.W0T>>r.cap4)) return false;
    } else {
        if(!(ss>>r.n>>r.p1>>r.p2>>r.p3>>r.al1>>r.al2>>r.al3>>r.A>>r.P>>r.H>>r.delta>>r.LT>>r.L>>r.m>>r.e>>r.rho>>r.WT>>r.W0T>>r.cap4)) return false;
    }
    return true;
}

static ll TOTAL_BOXES=0;
struct RefinedWorst {
    bool valid=false;
    int p=0;
    string cs;
    ll margin=0,q1=0,q2=0,ub=0,b2=0,b4=0,S=0,u=0;
};

struct EvalResult {
    ll boxes=0;
    ll basic_min=LLONG_MAX/4;
    ll refined_min=LLONG_MAX/4;
    RefinedWorst rw;
};

static EvalResult eval_row(const Row &R){
    const int n=16, U=120;
    int k=R.p1-1, p2=R.p2, p3=R.p3, A=R.A, m=R.m, rho=R.rho;
    int tau=m-rho;
    int a=R.al2-p2;
    EvalResult out;
    if(a<0 || a>R.p1*(R.p1-1)/2) return out;
    int R0=R.al3-p3;
    int umax=min(R0, (int)(comb_ll(k+1,2) + (ll)k*p2 + comb_ll(p2+1,2)));
    int b2cap=(int)((ll)k*(p2+p3) + comb_ll(p2+1,2) + (ll)p2*p3);
    for(int u=0; u<=umax; u++){
        int r=R0-u;
        if(r>MR2[a]) continue;
        if(3LL*r > (ll)(R.p1+1)*a) continue;
        int b2max=min({b2cap, U-(a+u), A});
        if(b2max<0) continue;
        ll U2=min(MR2[a+u], (ll)(n+1)*(a+u)/3);
        ll ov3max=min((ll)u, U2-r);
        if(ov3max<0) continue;
        ll b4_h2=min(MR3[r], (ll)R.p1*(a+r)/4);
        int vmax=r+(int)ov3max;
        ll b4_h1pp=min(MR3[vmax], (ll)n*(a+u+vmax)/4);
        for(int b2=0; b2<=b2max; b2++){
            int h2=a+u+b2;
            if(h2>U) continue;
            ll U1=min({MR2[h2], (ll)(n+1)*h2/3, MR2[a+u], (ll)(n+1)*(a+u)/3});
            ll b4_up=min({(ll)(A-b2), b4_h2, b4_h1pp, MR3[U1], (ll)n*(h2+U1)/4});
            if(b4_up<0) continue;
            for(ll b4=b4_up; b4>=0; b4--){
                ll b3=A-b2-b4;
                ll H0=r+b3;
                if(H0>U1) break;
                ll D=U1-H0;
                ll ov3=min(ov3max,D);
                ll o=min((ll)b2, D-ov3);
                ll v=r+ov3;
                ll h3=H0+ov3+o;
                ll zmax=min({(ll)A, MR3[h3], (ll)n*(h2+h3)/4, MR3[v], (ll)n*(a+u+v)/4});
                if(b4>zmax) continue;
                // feasible box (largest feasible b4 for this u,b2)
                out.boxes++; TOTAL_BOXES++;
                int S=U-u-b2;
                int Stotal=U-u;
                ll Cap=comb_ll(k+1,2);
                ll ubS=ub_delta3_general(k,tau,rho,S);
                ll q1b=(p2>0)? (ll)p2*min(Cap, (ll)S+rho) : 0;
                ll q2b=0;
                if(p2>0){
                    int hmax=0;
                    while(hmax+1<=k && (hmax+1)*(hmax+2)/2 <= S) hmax++;
                    q2b=comb_ll(p2+1,2)*min((ll)hmax, (ll)max(0,rho-1));
                }
                ll bnd=ubS+q1b+q2b+b2+b4;
                ll marg=A-bnd;
                if(marg<out.basic_min) out.basic_min=marg;
                if(p3==0){
                    ll box_min=LLONG_MAX/4;
                    RefinedWorst bw;
                    for(int p=0; p<=S; p++){
                        ll qA2, qB4, qzero;
                        auto ms=[&](ll x)->ll{ return min(Cap,x); };
                        ll high=0;
                        for(int i=0;i<max(0,p2-1);i++) high += ms((ll)p+rho-i);
                        qA2=ms((ll)p)+high;
                        qB4=ms((ll)p+rho/2)+high;
                        qzero=0;
                        for(int i=0;i<p2;i++) qzero += ms((ll)p+rho-i);
                        ll cap_pair=(ll)Stotal-p;
                        if(cap_pair<b2) continue;
                        ll q1=-1; string cs="";
                        if(cap_pair>=max(1,b2)){ q1=qA2; cs="A2"; if(qB4>q1){ q1=qB4; cs="B4"; } }
                        if(b2==0 && qzero>q1){ q1=qzero; cs="zero"; }
                        if(q1<0) continue;
                        ll ub=ub_delta3_general(k,tau,rho,p);
                        ll q2;
                        if(a==0 && tau-1 > rho*(p+2)) q2=0;
                        else {
                            int hmax=0;
                            while(hmax+1<=k && (hmax+1)*(hmax+2)/2 <= p) hmax++;
                            q2=comb_ll(p2+1,2)*min((ll)hmax, (ll)max(0,rho-1));
                        }
                        ll marg2=A-(ub+q1+q2+b2+b4);
                        if(marg2<box_min){
                            box_min=marg2;
                            bw.valid=true; bw.p=p; bw.cs=cs; bw.margin=marg2;
                            bw.q1=q1; bw.q2=q2; bw.ub=ub; bw.b2=b2; bw.b4=b4; bw.S=S; bw.u=u;
                        }
                    }
                    if(box_min<out.refined_min){
                        out.refined_min=box_min;
                        out.rw=bw;
                    }
                }
                break; // largest feasible b4 suffices (margin decreases with b4)
            }
        }
    }
    return out;
}

int main(int argc,char**argv){
    string root = ".";
    if(argc>1) root=argv[1];
    // precompute Macaulay raise tables
    for(int i=0;i<MRMAX;i++){ MR2[i]=mac_raise_raw(i,2); MR3[i]=mac_raise_raw(i,3); }

    string merged_path=root+"/data/survivors_n16_merged.txt";
    ifstream mf(merged_path);
    if(!mf){ cerr<<"cannot open "<<merged_path<<"\n"; return 1; }
    string header;
    getline(mf,header);
    string exp_header="n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4";
    if(header!=exp_header){ cerr<<"bad header\n"; return 1; }
    vector<Row> rows; string line;
    while(getline(mf,line)){
        if(line.empty()) continue;
        Row r; if(!parse_row(line,r,false)){ cerr<<"parse fail\n"; return 1; }
        r.idx=(int)rows.size();
        rows.push_back(r);
    }
    if(rows.size()!=15668){ cerr<<"row count "<<rows.size()<<"\n"; return 1; }
    // row identity checks
    for(auto &r: rows){
        if(!(r.n==16 && r.p1+r.p2+r.p3==16 && r.al1==r.p1-1)){ cerr<<"identity fail idx "<<r.idx<<"\n"; return 1; }
        if(!(r.H==1+r.al1+r.al2+r.al3 && r.delta==2*r.al1+r.al2 && r.LT==3+r.delta && r.L==r.H+r.LT)){ cerr<<"identity2 fail "<<r.idx<<"\n"; return 1; }
        if(!(r.m==r.H+r.A+r.P && r.e==r.n+r.P && r.rho==4*r.m-r.e*r.L-1)){ cerr<<"identity3 fail "<<r.idx<<"\n"; return 1; }
        if(!(r.WT==(r.e+r.A)*r.LT-(3*r.m-r.rho) && r.W0T==r.WT-(r.p3+r.P+r.A)*r.delta)){ cerr<<"identity4 fail "<<r.idx<<"\n"; return 1; }
        if(!(r.WT>=0 && r.W0T>=0 && 0<=r.rho && r.rho<=r.m-3 && r.m>3*r.rho && r.P>=2)){ cerr<<"identity5 fail "<<r.idx<<"\n"; return 1; }
    }

    // verify 16 screen part summaries and survivor parts
    map<string,ll> tot, fail;
    vector<vector<string>> part_rows(16);
    for(int K=0;K<16;K++){
        char fn[256]; snprintf(fn,sizeof fn,"%s/data/screen_parts/summary_part%02d.out",root.c_str(),K);
        ifstream sf(fn); if(!sf){ cerr<<"missing "<<fn<<"\n"; return 1; }
        string l;
        while(getline(sf,l)){
            if(l.rfind("SUMMARY",0)==0){
                istringstream ss(l); string tok; ss>>tok;
                while(ss>>tok){
                    auto pos=tok.find('=');
                    if(pos==string::npos) continue;
                    string k=tok.substr(0,pos); string v=tok.substr(pos+1);
                    if(k=="n"){ if(stoi(v)!=16){ cerr<<"part n bad\n"; return 1; } tot["n"]=16; }
                    else tot[k]+=stoll(v);
                }
            } else if(l.rfind("FAIL ",0)==0){
                istringstream ss(l); string f,name; ll val; ss>>f>>name>>val; fail[name]+=val;
            }
        }
        char sfn[256]; snprintf(sfn,sizeof sfn,"%s/data/screen_parts/survivors_part%02d.txt",root.c_str(),K);
        ifstream pf(sfn); if(!pf){ cerr<<"missing "<<sfn<<"\n"; return 1; }
        string h; getline(pf,h);
        if(h!=exp_header){ cerr<<"part header bad "<<K<<"\n"; return 1; }
        string row; ll cnt=0;
        while(getline(pf,row)){
            if(row.empty()) continue;
            Row rr; if(!parse_row(row,rr,false)){ cerr<<"part parse fail\n"; return 1; }
            if(rr.p1%16!=K){ cerr<<"part p1 mod mismatch K="<<K<<" p1="<<rr.p1<<"\n"; return 1; }
            part_rows[K].push_back(row); cnt++;
        }
        if(cnt!=tot["survivors"] && K==15){ /* checked below per part via summary */ }
    }
    // expected screen totals
    ll exp_orig=495300413LL, exp_strict=490091427LL, exp_stage=110622626LL,
       exp_a2=110622626LL, exp_Rside=110413667LL, exp_profile=11021089LL,
       exp_pre=5406746LL, exp_surv=15668LL;
    if(tot["orig"]!=exp_orig || tot["strict"]!=exp_strict || tot["stage"]!=exp_stage ||
       tot["a2"]!=exp_a2 || tot["Rside"]!=exp_Rside || tot["profile"]!=exp_profile ||
       tot["pre"]!=exp_pre || tot["survivors"]!=exp_surv || tot["alpha2_timeouts"]!=0){
        cerr<<"screen totals mismatch\n"; return 1;
    }
    // merge equality and per-part survivor count
    ll merged_line=0;
    {
        ifstream mf2(merged_path); string h; getline(mf2,h);
        for(int K=0;K<16;K++) for(auto &row: part_rows[K]){
            string mr; if(!getline(mf2,mr) || mr!=row){ cerr<<"merged mismatch K="<<K<<"\n"; return 1; }
            merged_line++;
        }
        string extra; if(getline(mf2,extra)){ cerr<<"merged extra lines\n"; return 1; }
        if(merged_line!=exp_surv){ cerr<<"merged count\n"; return 1; }
    }
    // per-part summary survivor count check: recompute exact from summary lines already summed; check each part file count against its own summary
    for(int K=0;K<16;K++){
        char fn[256]; snprintf(fn,sizeof fn,"%s/data/screen_parts/summary_part%02d.out",root.c_str(),K);
        ifstream sf(fn); string l; ll ps=-1;
        while(getline(sf,l)) if(l.rfind("SUMMARY",0)==0){
            istringstream ss(l); string tok;
            while(ss>>tok){ auto pos=tok.find('='); if(pos!=string::npos && tok.substr(0,pos)=="survivors") ps=stoll(tok.substr(pos+1)); }
        }
        if(ps!= (ll)part_rows[K].size()){ cerr<<"part survivors count mismatch K="<<K<<" summary "<<ps<<" file "<<part_rows[K].size()<<"\n"; return 1; }
    }

    // classification
    vector<Row> p4rows; vector<ll> p4bmin, p4rmin, p4boxes; vector<RefinedWorst> p4rw;
    ll P1=0,P2=0,P3=0,P4=0;
    for(auto &r: rows){
        EvalResult er=eval_row(r);
        if(er.boxes==0){ P1++; continue; }
        if(er.basic_min>0){ P2++; continue; }
        if(r.p3==0 && er.refined_min>0){ P3++; continue; }
        P4++;
        p4rows.push_back(r);
        p4bmin.push_back(er.basic_min);
        p4rmin.push_back(er.refined_min);
        p4boxes.push_back(er.boxes);
        p4rw.push_back(er.rw);
    }
    printf("VERIFY_N16 row_identities=15668 screen_orig=%lld screen_strict=%lld screen_stage=%lld screen_a2=%lld screen_Rside=%lld screen_profile=%lld screen_pre=%lld screen_survivors=%lld alpha2_timeouts=0\n",
        exp_orig,exp_strict,exp_stage,exp_a2,exp_Rside,exp_profile,exp_pre,exp_surv);
    printf("PARTITION P1_nosol=%lld P2_basic_killed=%lld P3_refined_killed=%lld P4_candidates=%lld total=%lld total_boxes=%lld\n",
        P1,P2,P3,P4,P1+P2+P3+P4,TOTAL_BOXES);
    if(P1!=4865 || P2!=10659 || P3!=62 || P4!=82){
        cerr<<"unexpected partition\n"; return 1;
    }
    // compare generated residual lines with saved file
    string rpath=root+"/data/residual_candidates_82.txt";
    ifstream rf(rpath); if(!rf){ cerr<<"missing residual file\n"; return 1; }
    string rh; getline(rf,rh);
    string exp_rh="idx p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4 basic_min refined_min boxes worst_p worst_case worst_margin worst_q1 worst_q2 worst_ub3 worst_b2 worst_b4 worst_S worst_u";
    if(rh!=exp_rh){ cerr<<"residual header mismatch\n"; return 1; }
    for(size_t i=0;i<p4rows.size();i++){
        Row &r=p4rows[i]; RefinedWorst &w=p4rw[i];
        if(!w.valid){ cerr<<"no refined worst for residual\n"; return 1; }
        ostringstream os;
        os<<r.idx<<" "<<r.p1<<" "<<r.p2<<" "<<r.p3<<" "<<r.al1<<" "<<r.al2<<" "<<r.al3<<" "
          <<r.A<<" "<<r.P<<" "<<r.H<<" "<<r.delta<<" "<<r.LT<<" "<<r.L<<" "<<r.m<<" "<<r.e<<" "<<r.rho<<" "
          <<r.WT<<" "<<r.W0T<<" "<<r.cap4<<" "<<p4bmin[i]<<" "<<p4rmin[i]<<" "<<p4boxes[i]<<" "
          <<w.p<<" "<<w.cs<<" "<<w.margin<<" "<<w.q1<<" "<<w.q2<<" "<<w.ub<<" "<<w.b2<<" "<<w.b4<<" "<<w.S<<" "<<w.u;
        string got=os.str();
        string expected_line;
        if(!getline(rf,expected_line) || expected_line!=got){
            cerr<<"residual mismatch at line "<<i<<"\n got: "<<got<<"\n exp: "<<expected_line<<"\n"; return 1;
        }
    }
    string extra; if(getline(rf,extra)){ cerr<<"residual extra lines\n"; return 1; }
    // smallest candidate by m and idx
    int bestm_i=0;
    for(size_t i=1;i<p4rows.size();i++){
        if(p4rows[i].m < p4rows[bestm_i].m || (p4rows[i].m==p4rows[bestm_i].m && p4rows[i].idx<p4rows[bestm_i].idx)) bestm_i=(int)i;
    }
    Row &sm=p4rows[bestm_i]; RefinedWorst &sw=p4rw[bestm_i];
    printf("RESIDUAL_CANDIDATES %lld file_sha_note=see_sha256sums smallest_by_m: idx=%d p=(%d,%d,%d) al1=%d al2=%d al3=%d A=%d P=%d H=%d delta=%d LT=%d L=%d m=%d e=%d rho=%d WT=%d W0T=%d cap4=%d refined_min=%lld worst_p=%d worst_case=%s worst_margin=%lld\n",
        P4, sm.idx,sm.p1,sm.p2,sm.p3,sm.al1,sm.al2,sm.al3,sm.A,sm.P,sm.H,sm.delta,sm.LT,sm.L,sm.m,sm.e,sm.rho,sm.WT,sm.W0T,sm.cap4, p4rmin[bestm_i], sw.p, sw.cs.c_str(), sw.margin);
    printf("VERIFY_N16 PASSED\n");
    return 0;
}
