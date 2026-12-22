// Exact integer verifier for member m1 (swarm smxy8m0vs):
// direction d4 -- equality W0 = -p_q and the layer |L| = q.
// No floating point anywhere.  Compile: g++ -O3 -std=c++17 verify.cpp -o verify_bin
// Run: ./verify_bin certificate.json
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;

static string i128s(i128 x){ if(x==0) return "0"; bool neg=x<0; if(neg) x=-x; string s; while(x>0){ int d=(int)(x%10); s.push_back('0'+d); x/=10;} if(neg) s.push_back('-'); reverse(s.begin(),s.end()); return s; }
static string esc(const string&s){ string r; for(char c:s){ if(c=='"'||c=='\\'){r.push_back('\\');r.push_back(c);} else if(c=='\n'){r+="\\n";} else r.push_back(c);} return r; }

struct Inv {
    int m; i64 c; int q; i64 rho;
    int n,e,pq,dq; i64 L,W0,W,slack;
    bool ok; string why;
    vector<int> k;
};

// Analyse a Kunz vector k[1..m-1] (already valid).  Exact, allocation-free hot path.
static bool DEEP=false;
static int g_stamp=0;
static int g_seen[512];
static int g_pos[512];
static Inv analyze_kunz(int m, const vector<int>& k){
    Inv R{}; R.m=m; R.k=k; R.ok=true;
    i64 w[20]; w[0]=0;
    i64 wmax=0;
    for(int r=1;r<m;r++){ w[r]=(i64)r+(i64)m*k[r]; if(w[r]>wmax) wmax=w[r]; }
    i64 c=wmax-m+1;
    int q=(int)((c+m-1)/m);
    i64 rho=(i64)q*m-c;
    ++g_stamp;
    for(int r=1;r<m;r++){ g_seen[w[r]]=g_stamp; g_pos[w[r]]=r; }
    char dec[20]; for(int r=0;r<m;r++) dec[r]=0;
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        i64 s=w[i]+w[j];
        if(s<512 && g_seen[s]==g_stamp) dec[g_pos[s]]=1;
    }
    int primA=0; for(int r=1;r<m;r++) if(!dec[r]) primA++;
    int e=1+primA;
    i64 L=0;
    for(int r=0;r<m;r++) if(w[r]<c) L += (c-1-w[r])/m + 1;
    int n=0,pq=0;
    for(int r=1;r<m;r++) if(!dec[r]) { if(w[r]<c) n++; else if(w[r]<c+m) pq++; }
    if(c>m) n++;
    if(m>=c && m<c+m) pq++;
    int dq=m-pq;
    i64 W0=(i64)n*L - (i64)q*(i64)dq + rho;
    i64 W=(i64)e*L - c;
    i64 slack=W0+pq;
    auto chk=[&](bool cond,const string&msg){ if(!cond){ R.ok=false; R.why+=msg+";"; } };
    chk(W==(i64)e*L-c,"W");
    chk(W0==(i64)n*L-(i64)q*(i64)dq+rho,"W0-def");
    chk(W0==(i64)n*L-c+(i64)q*pq,"W0-c+qpq");
    chk(W==W0+(i64)pq*(L-q),"W=W0+pq(L-q)");
    chk(slack==(i64)n*L-c+(i64)(q+1)*pq,"slack=(q+1)pq-Delta");
    chk(dq==m-pq,"dq=m-pq");
    if(DEEP && q>=2){
        vector<int> alpha(q,0); alpha[0]=1;
        auto inI=[&](i64 x,int j){ return (i64)j*m-rho<=x && x<(i64)(j+1)*m-rho; };
        for(int r=1;r<m;r++) for(int j=1;j<=q-1;j++) if(inI(w[r],j)) alpha[j]++;
        i64 sumL=0; for(int j=0;j<=q-1;j++) sumL+=(i64)(q-j)*alpha[j];
        chk(sumL==L,"level formula |L|");
        int alphaq=0; for(int r=1;r<m;r++) if(inI(w[r],q) && dec[r]) alphaq++;
        int sumAlpha=0; for(int j=0;j<=q-1;j++) sumAlpha+=alpha[j];
        chk(sumAlpha+alphaq==dq,"dq=sum alpha");
    }
    R.c=c;R.q=q;R.rho=rho;R.n=n;R.e=e;R.pq=pq;R.dq=dq;R.L=L;R.W0=W0;R.W=W;R.slack=slack;
    return R;
}

static bool kunz_valid(int m,const vector<int>&k){
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){
        int s=i+j;
        if(s<m){ if(k[i]+k[j]<k[s]) return false; }
        else if(s>m){ if(k[i]+k[j]+1<k[s-m]) return false; }
    }
    return true;
}

// Direct semigroup analysis from generators and conductor: S = <gens> union [c,infty).
// Exact boolean reachability up to c+m+margin.
static Inv analyze_generators(vector<int> gens, i64 c){
    Inv R{}; R.ok=true; int m=*min_element(gens.begin(),gens.end()); R.m=m;
    i64 N=c+m+5;
    vector<char> S((size_t)N+1,0); S[0]=1;
    for(i64 x=c;x<=N;x++) S[(size_t)x]=1;
    for(i64 x=0;x<=N;x++) if(S[(size_t)x]) for(int g:gens) if(x+g<=N) S[(size_t)(x+g)]=1;
    vector<i64> w(m,-1);
    for(i64 x=0;x<=N;x++) if(S[(size_t)x]){ int r=(int)(x%m); if(w[r]<0) w[r]=x; }
    bool all=true; for(int r=0;r<m;r++) if(w[r]<0) all=false;
    auto chk=[&](bool cond,const string&msg){ if(!cond){ R.ok=false; R.why+=msg+";"; } };
    chk(all,"missing Apery");
    if(!all) return R;
    i64 wmax=0; for(int r=1;r<m;r++) wmax=max(wmax,w[r]);
    i64 cc=wmax-m+1;
    chk(cc==c,"conductor mismatch");
    int q=(int)((cc+m-1)/m); i64 rho=(i64)q*m-cc;
    unordered_map<i64,int> pos; for(int r=1;r<m;r++) pos[w[r]]=r;
    vector<char> dec(m,0);
    for(int i=1;i<m;i++) for(int j=i;j<m;j++){ i64 s=w[i]+w[j]; auto it=pos.find(s); if(it!=pos.end()) dec[it->second]=1; }
    int primA=0; for(int r=1;r<m;r++) if(!dec[r]) primA++;
    int e=1+primA;
    i64 L=0; for(i64 x=0;x<c;x++) if(S[(size_t)x]) L++;
    int n=0,pq=0;
    for(int r=1;r<m;r++) if(!dec[r]){ if(w[r]<cc) n++; else if(w[r]<cc+m) pq++; }
    if(cc>m) n++;
    if(m>=cc && m<cc+m) pq++;
    int dq=m-pq;
    i64 W0=(i64)n*L-(i64)q*(i64)dq+rho;
    i64 W=(i64)e*L-cc;
    i64 slack=W0+pq;
    chk(W==(i64)e*L-cc,"W gen");
    chk(W0==(i64)n*L-(i64)q*(i64)dq+rho,"W0 gen");
    chk(W==W0+(i64)pq*(L-q),"W=W0+... gen");
    R.c=cc;R.q=q;R.rho=rho;R.n=n;R.e=e;R.pq=pq;R.dq=dq;R.L=L;R.W0=W0;R.W=W;R.slack=slack;
    return R;
}

struct BoxStat {
    string name; int mmax, K; long long total=0, bad=0, eq=0, eqNonE2=0, eqPqPos=0;
    long long badQle3=0,badNle2=0,badStrictPos=0,badImp=0,badLq=0,badLq1W0pos=0,badKunzId=0;
    long long minSlack=LLONG_MAX, minSlackPqPos=LLONG_MAX, minSlackW0neg=LLONG_MAX;
    string exMin, exMinPos, exEq;
    long long LqCount=0, Lq1Count=0, Lq1W0=0, Lq1Eq=0;
};

static int Mglob,Kglob; static vector<int> Kvec; static BoxStat* curBox=nullptr;

static string kstr(const vector<int>&k){ ostringstream os; os<<"["; for(size_t i=1;i<k.size();i++) os<<k[i]<<(i+1<k.size()?",":""); os<<"]"; return os.str(); }

static void process_kunz(){
    Inv R=analyze_kunz(Mglob,Kvec);
    BoxStat &B=*curBox; B.total++;
    if(!R.ok) B.badKunzId++;
    i64 slack=R.slack;
    bool isEq=(R.W0==-R.pq);
    if(slack<0) B.bad++;
    if(isEq){
        B.eq++;
        if(!(R.e==2 && R.pq==0 && R.n==2 && R.W0==0 && R.W==0 && R.m>=3)) B.eqNonE2++;
        if(R.pq>0) B.eqPqPos++;
        if(B.exEq.empty()){ ostringstream os; os<<"{\"m\":"<<R.m<<",\"c\":"<<R.c<<",\"q\":"<<R.q<<",\"n\":"<<R.n<<",\"e\":"<<R.e<<",\"pq\":"<<R.pq<<",\"L\":"<<R.L<<",\"W0\":"<<R.W0<<",\"W\":"<<R.W<<",\"k\":"<<kstr(Kvec)<<"}"; B.exEq=os.str(); }
    }
    if(R.q<=3 && R.W0<0) B.badQle3++;
    if(R.n<=2 && R.W0<0) B.badNle2++;
    if(R.pq>0 && slack<1) B.badStrictPos++;
    // target => rho-free deficit inequality  q*s <= e*(Delta_K+rho), s=m-e, Delta_K=|L|-q
    if(slack>=0){
        i64 DeltaK=R.L-R.q; i64 s=R.m-R.e;
        i128 lhs=(i128)R.q*s;
        i128 rhs=(i128)R.e*(DeltaK+R.rho);
        if(lhs>rhs) B.badImp++;
    }
    if(slack<B.minSlack){ B.minSlack=slack; ostringstream os; os<<"{\"m\":"<<R.m<<",\"c\":"<<R.c<<",\"q\":"<<R.q<<",\"n\":"<<R.n<<",\"e\":"<<R.e<<",\"pq\":"<<R.pq<<",\"L\":"<<R.L<<",\"W0\":"<<R.W0<<",\"W\":"<<R.W<<",\"slack\":"<<R.slack<<",\"k\":"<<kstr(Kvec)<<"}"; B.exMin=os.str(); }
    if(R.pq>0 && slack<B.minSlackPqPos){ B.minSlackPqPos=slack; ostringstream os; os<<"{\"m\":"<<R.m<<",\"c\":"<<R.c<<",\"q\":"<<R.q<<",\"n\":"<<R.n<<",\"e\":"<<R.e<<",\"pq\":"<<R.pq<<",\"L\":"<<R.L<<",\"W0\":"<<R.W0<<",\"W\":"<<R.W<<",\"slack\":"<<R.slack<<",\"k\":"<<kstr(Kvec)<<"}"; B.exMinPos=os.str(); }
    if(R.W0<0 && slack<B.minSlackW0neg) B.minSlackW0neg=slack;
    // |L|=q classification checks
    if(R.L==R.q){
        B.LqCount++;
        bool good;
        if(R.q==1) good=(R.m>=2 && R.n==0 && R.e==R.m && R.pq==R.m && R.W0==0 && R.W==0 && slack==R.m);
        else good=(R.q>=2 && R.n==1 && R.e==R.m && R.pq==R.m-1 && R.W0==R.rho && R.W==R.rho && slack==R.rho+R.m-1);
        if(!good) B.badLq++;
    }
    if(R.L==R.q+1){
        B.Lq1Count++;
        if(R.W==0){ B.Lq1W0++; if(R.pq>0) B.badLq1W0pos++; }
        if(isEq) B.Lq1Eq++;
    }
}

static void dfs_kunz(int s){
    if(s==Mglob){ process_kunz(); return; }
    int ub=Kglob;
    for(int i=1;i<s;i++){ int j=s-i; if(j<i) break; ub=min(ub,Kvec[i]+Kvec[j]); }
    for(int v=1;v<=ub;v++){
        Kvec[s]=v; bool ok=true;
        for(int i=1;i<=s && ok;i++){ int sum=i+s; if(sum>Mglob){ int t=sum-Mglob; if(t<s && Kvec[i]+Kvec[s]+1<Kvec[t]) ok=false; } }
        if(ok && 2*s>Mglob){ int t=2*s-Mglob; if(t<s && 2*Kvec[s]+1<Kvec[t]) ok=false; }
        if(ok) dfs_kunz(s+1);
    }
}

static void run_box(BoxStat &B,int mmin,int mmax,int K){
    B.name=("m="+to_string(mmin)+".."+to_string(mmax)+", max_k<="+to_string(K)); B.mmax=mmax; B.K=K;
    curBox=&B;
    for(int m=mmin;m<=mmax;m++){
        Mglob=m; Kglob=K; Kvec.assign(m,0); dfs_kunz(1);
    }
}

int main(int argc,char**argv){
    string outfile = argc>1?argv[1]:"certificate.json";
    vector<BoxStat> boxes;
    // disjoint boxes (mmin,mmax,K).  Total 86,291,966 valid Kunz vectors; exact.
    boxes.push_back(BoxStat{}); run_box(boxes.back(),2,12,6);
    boxes.push_back(BoxStat{}); run_box(boxes.back(),13,13,5);
    boxes.push_back(BoxStat{}); run_box(boxes.back(),14,14,5);
    boxes.push_back(BoxStat{}); run_box(boxes.back(),15,15,3);
    boxes.push_back(BoxStat{}); run_box(boxes.back(),16,16,2);

    long long totalRows=0; bool all_ok=true;
    for(auto &B:boxes){
        totalRows+=B.total;
        bool ok=(B.bad==0 && B.badKunzId==0 && B.eqNonE2==0 && B.eqPqPos==0 && B.badQle3==0 && B.badNle2==0 && B.badStrictPos==0 && B.badImp==0 && B.badLq==0 && B.badLq1W0pos==0);
        if(!ok) all_ok=false;
    }

    // Deep identity pass on a small box (level formulas, alpha sums), exact.
    long long deepRows=0, deepBad=0;
    {
        DEEP=true;
        for(int m=2;m<=8;m++){
            Mglob=m; Kglob=5; Kvec.assign(m,0);
            // inline DFS with deep checking
            function<void(int)> dfs=[&](int s){
                if(s==Mglob){ Inv R=analyze_kunz(Mglob,Kvec); deepRows++; if(!R.ok) deepBad++; return; }
                int ub=Kglob;
                for(int i=1;i<s;i++){ int j=s-i; if(j<i) break; ub=min(ub,Kvec[i]+Kvec[j]); }
                for(int v=1;v<=ub;v++){
                    Kvec[s]=v; bool ok=true;
                    for(int i=1;i<=s&&ok;i++){ int sum=i+s; if(sum>Mglob){ int t=sum-Mglob; if(t<s && Kvec[i]+Kvec[s]+1<Kvec[t]) ok=false; } }
                    if(ok && 2*s>Mglob){ int t=2*s-Mglob; if(t<s && 2*Kvec[s]+1<Kvec[t]) ok=false; }
                    if(ok) dfs(s+1);
                }
            };
            dfs(1);
        }
        DEEP=false;
    }

    // Parametric |L|=q family S_{m,q,rho} = {0,m,...,(q-1)m} union [qm-rho,infty)
    long long paramCount=0,paramBad=0; vector<string> paramEx;
    for(int m=2;m<=20;m++){
        // q=1, rho=0
        {
            i64 c=m;
            // S = {0} union [m,infty): analyse as generators {m} plus conductor m
            Inv R=analyze_generators({m},c);
            paramCount++;
            bool good=R.ok && R.L==1 && R.q==1 && R.n==0 && R.e==m && R.pq==m && R.W0==0 && R.W==0 && R.slack==m;
            if(!good) paramBad++;
        }
        for(int q=2;q<=10;q++) for(int rho=0;rho<=m-2;rho++){
            i64 c=(i64)q*m-rho;
            // build generators: m and all nonmultiples of m in [c,c+m)
            vector<int> gens; gens.push_back(m);
            for(i64 x=c;x<c+m;x++) if(x % m != 0) gens.push_back((int)x);
            Inv R=analyze_generators(gens,c);
            paramCount++;
            bool good=R.ok && R.L==q && R.q==q && R.rho==rho && R.n==1 && R.e==m && R.pq==m-1 && R.W0==rho && R.W==rho && R.slack==rho+m-1;
            if(!good){ paramBad++; if(paramEx.size()<5){ ostringstream os; os<<"m="<<m<<" q="<<q<<" rho="<<rho<<" L="<<R.L<<" q'="<<R.q<<" n="<<R.n<<" e="<<R.e<<" pq="<<R.pq<<" W0="<<R.W0<<" W="<<R.W<<" slack="<<R.slack; paramEx.push_back(os.str()); } }
        }
    }

    // Two-generated family <m,b>, m>=3, gcd=1: W=0,pq=0,n=2, equality W0=-pq=0
    long long tgCount=0,tgBad=0; vector<string> tgEx;
    for(int m=3;m<=25;m++) for(int b=m+1;b<=m+25;b++){
        if(std::gcd(m,b)!=1) continue;
        i64 c=(i64)(m-1)*(b-1);
        Inv R=analyze_generators({m,b},c);
        tgCount++;
        bool good=R.ok && R.e==2 && R.n==2 && R.pq==0 && R.W0==0 && R.W==0 && R.L==c/2 && R.slack==0;
        if(!good){ tgBad++; if(tgEx.size()<5){ ostringstream os; os<<"m="<<m<<" b="<<b<<" c="<<R.c<<" e="<<R.e<<" n="<<R.n<<" pq="<<R.pq<<" L="<<R.L<<" W0="<<R.W0<<" W="<<R.W; tgEx.push_back(os.str()); } }
    }
    // m=2, <2,b>, b odd: pq=1, |L|=q, W0=W=0, slack=1, not equality
    long long tg2Count=0,tg2Bad=0;
    for(int b=3;b<=41;b+=2){
        i64 c=b-1;
        Inv R=analyze_generators({2,b},c);
        tg2Count++;
        bool good = (b==3)
            ? (R.ok && R.e==2 && R.n==0 && R.pq==2 && R.W0==0 && R.W==0 && R.L==1 && R.q==1 && R.slack==2)
            : (R.ok && R.e==2 && R.n==1 && R.pq==1 && R.W0==0 && R.W==0 && R.L==R.q && R.slack==1);
        if(!good) tg2Bad++;
    }

    // Explicit negative-W0 witnesses (generators / conductor exactly as in the repo records)
    struct Wit { string name; vector<int> gens; i64 c; };
    vector<Wit> wits={
        {"<14,22,23>_56",{14,22,23},56},
        {"<16,25,26>_64",{16,25,26},64},
        {"<17,26,28>_68",{17,26,28},68},
        {"<17,27,28>_68",{17,27,28},68},
        {"<19,26,27>_90",{19,26,27},90},
        {"<19,30,31>_106",{19,30,31},106},
        {"<14,36,37>_98",{14,36,37},98},
        {"<60,91,94,98>_240",{60,91,94,98},240},
        {"<71,122,123>_923",{71,122,123},923},
        {"<55,82,85,90,91>_219",{55,82,85,90,91},219},
        {"<58,84,91,95,96>_232",{58,84,91,95,96},232},
        {"<59,88,90,95,99>_235",{59,88,90,95,99},235},
        {"<144,209,224,225,231>_576",{144,209,224,225,231},576},
        {"<77,193,198,202,205>_539",{77,193,198,202,205},539}
    };
    // support-{1,2} family <14,14d+8,14d+9>_{14(3d+1)}, d=2..10 (d=2 duplicates above)
    for(int d=2;d<=10;d++) wits.push_back({"<14,14d+8,14d+9>_{14(3d+1)}, d="+to_string(d),{14,14*d+8,14*d+9},14LL*(3*d+1)});
    // Delgado even-depth family S^(p), p=4,6,...,20
    struct FamilyRow{ string name; Inv inv; };
    vector<FamilyRow> fam;
    for(int p=4;p<=20;p+=2){ int r=p/2; int mu=r*r+4*r+2; int gam=p*(p+7)/2; i64 c=(i64)p*mu; Inv R=analyze_generators({mu,gam,gam+1},c); fam.push_back({to_string(p),R}); }
    bool witOK=true; long long negWitCount=0; long long minSlackWit=LLONG_MAX; vector<string> witFail;
    for(auto &Wt:wits){ Inv R=analyze_generators(Wt.gens,Wt.c); if(!R.ok || !(R.W0<0) || R.slack<3){ witOK=false; witFail.push_back(Wt.name); } negWitCount++; minSlackWit=min(minSlackWit,R.slack); }
    long long delgadoBad=0;
    for(auto &fr:fam){ int p=stoi(fr.name); int r=p/2; i64 expW0=-(i64)r*(r-1)/2; i64 expPq=(i64)(r+2)*(r+1)/2-2; Inv &R=fr.inv; if(!(R.ok && R.W0==expW0 && R.pq==expPq && R.slack==p-1 && R.slack>=3)) delgadoBad++; }
    if(delgadoBad) witOK=false;

    // Recorded huge Bacher witnesses: exact integer consistency check (from research/bacher-farey-2/m5/audit_certificate.json)
    struct Huge{ string name; i64 m,c,q,rho,n,e,L,pq,dq,W0,W; };
    vector<Huge> huge={
        {"(q,n)=(18,10)",105046700315LL,1890840605670LL,18,0,10,105044657350LL,3363140LL,105044657340LL,2042975LL,-3142150LL,353277998079473330LL},
        {"(q,n)=(78,5)",29181738LL,2276175564LL,78,0,5,27828468LL,20777601LL,27828463LL,1353275LL,-1667445LL,578206528369704LL}
    };
    long long hugeBad=0;
    for(auto &H:huge){
        i128 ok1=(i128)H.W==(i128)H.e*H.L-H.c;
        i128 ok2=(i128)H.W0==(i128)H.n*H.L-(i128)H.q*H.dq+H.rho;
        i128 ok3=(i128)H.W0==(i128)H.n*H.L-H.c+(i128)H.q*H.pq;
        i128 ok4=(i128)H.dq==(i128)H.m-H.pq;
        i128 ok5=((i128)H.W==(i128)H.W0+(i128)H.pq*(H.L-H.q));
        i128 slack=(i128)H.W0+H.pq;
        if(!(ok1&&ok2&&ok3&&ok4&&ok5&&H.W0<0&&slack>=3)) hugeBad++;
    }
    if(hugeBad) witOK=false;

    bool globalOK = all_ok && deepBad==0 && paramBad==0 && tgBad==0 && tg2Bad==0 && witOK && hugeBad==0;

    // write JSON certificate
    ofstream out(outfile);
    out<<"{\n";
    out<<"  \"member\": \"m1\", \"swarm\": \"smxy8m0vs\", \"direction\": \"d4/equality_and_|L|=q\",\n";
    out<<"  \"exact_arithmetic\": true, \"all_checks_passed\": "<<(globalOK?"true":"false")<<",\n";
    out<<"  \"total_kunz_rows\": "<<totalRows<<",\n";
    out<<"  \"boxes\": [\n";
    for(size_t bi=0;bi<boxes.size();++bi){
        auto &B=boxes[bi];
        out<<"    {\"name\":\""<<esc(B.name)<<"\",\"mmax\":"<<B.mmax<<",\"K\":"<<B.K
           <<",\"valid_rows\":"<<B.total<<",\"target_violations\":"<<B.bad
           <<",\"identity_or_other_failures\":"<<B.badKunzId
           <<",\"equality_rows\":"<<B.eq<<",\"equality_not_e2_pq0\":"<<B.eqNonE2
           <<",\"equality_pq_pos\":"<<B.eqPqPos
           <<",\"min_slack\":"<<B.minSlack<<",\"min_slack_pq_pos\":"<<B.minSlackPqPos
           <<",\"min_slack_W0_neg\":"<<(B.minSlackW0neg==LLONG_MAX?string("null"):to_string(B.minSlackW0neg))
           <<",\"strict_pq_pos_violations\":"<<B.badStrictPos
           <<",\"q_le3_W0_neg\": "<<B.badQle3
           <<",\"n_le2_W0_neg\": "<<B.badNle2
           <<",\"target_implies_deficit_violations\":"<<B.badImp
           <<",\"L_eq_q_rows\":"<<B.LqCount<<",\"L_eq_q_violations\":"<<B.badLq
           <<",\"L_eq_q1_rows\":"<<B.Lq1Count<<",\"L_eq_q1_W0_rows\":"<<B.Lq1W0
           <<",\"L_eq_q1_W0_pq_pos_rows\":"<<B.badLq1W0pos
           <<",\"min_slack_example\":"<<(B.exMin.empty()?string("null"):B.exMin)
           <<",\"min_slack_pq_pos_example\":"<<(B.exMinPos.empty()?string("null"):B.exMinPos)
           <<",\"equality_example\":"<<(B.exEq.empty()?string("null"):B.exEq)<<"}"
           <<(bi+1<boxes.size()?",":"")<<"\n";
    }
    out<<"  ],\n";
    out<<"  \"deep_identity_box_m_le_8_K_le_5\": {\"rows\":"<<deepRows<<",\"violations\":"<<deepBad<<"},\n";
    out<<"  \"rho_range_lemma\": \"for S != N, q=1 has rho=0; q>=2 has 0<=rho<=m-2 (rho=m-1 is impossible since c-1=(q-1)m in S)\",\n";
    out<<"  \"param_L_eq_q_family\": {\"rows\":"<<paramCount<<",\"violations\":"<<paramBad<<"},\n";
    out<<"  \"two_generated_m_ge_3\": {\"rows\":"<<tgCount<<",\"violations\":"<<tgBad<<"},\n";
    out<<"  \"two_generated_m_eq_2\": {\"rows\":"<<tg2Count<<",\"violations\":"<<tg2Bad<<"},\n";
    out<<"  \"known_negative_W0_witnesses\": {\"rows\":"<<negWitCount<<",\"min_slack\":"<<minSlackWit<<",\"all_have_slack_ge_3\":"<<(witOK?"true":"false")<<"},\n";
    out<<"  \"delgado_family_p_4_to_20_violations\": "<<delgadoBad<<",\n";
    out<<"  \"bacher_huge_invariants_violations\": "<<hugeBad<<",\n";
    out<<"  \"conjectures\": {\n";
    out<<"    \"target\": \"W0(S) >= -p_q(S) for all numerical semigroups S != N\",\n";
    out<<"    \"strict_form\": \"p_q(S)>0 implies W0(S)+p_q(S)>=1 (equivalently W0(S)>-p_q(S))\",\n";
    out<<"    \"negative_W0_form\": \"W0(S)<0 implies W0(S)+p_q(S)>=3\",\n";
    out<<"    \"equality_classification_tested\": \"in all exact boxes equality W0=-p_q occurs exactly for two-generated S=<m,b>, 3<=m<b, gcd(m,b)=1 (p_q=0,W0=W=0); over |L|<=q+1 the complete proof gives exactly S=<3,4>,<3,5> in addition to |L|=q (none)\"\n";
    out<<"  }\n";
    out<<"}\n";
    out.close();

    cout<<"total_kunz_rows="<<totalRows<<" all_checks_passed="<<(globalOK?"true":"false")<<"\n";
    for(auto &B:boxes){
        cout<<B.name<<": valid="<<B.total<<" bad="<<B.bad<<" eq="<<B.eq<<" eqNonE2="<<B.eqNonE2<<" minSlack="<<B.minSlack<<" minSlackPqPos="<<B.minSlackPqPos<<" minSlackW0neg="<<(B.minSlackW0neg==LLONG_MAX?-999:B.minSlackW0neg)<<"\n";
    }
    cout<<"deepRows="<<deepRows<<" deepBad="<<deepBad<<" param="<<paramCount<<" bad="<<paramBad<<" tg="<<tgCount<<" bad="<<tgBad<<" tg2="<<tg2Count<<" bad="<<tg2Bad<<" wits="<<negWitCount<<" witOK="<<witOK<<" delgadoBad="<<delgadoBad<<" hugeBad="<<hugeBad<<"\n";
    return globalOK?0:1;
}
