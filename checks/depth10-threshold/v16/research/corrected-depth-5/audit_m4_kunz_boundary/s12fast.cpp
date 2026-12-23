// Exact support-{1,2} semigroup evaluator and subset sampler.
// Given m, rho, q, and sets of level-1 and level-2 generator offsets,
// builds S = (<m,gens> cap [0,c)) U [c,inf), computes Apery by Dijkstra,
// primitive set, profile, W0.  All integer arithmetic.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const ll INF = (ll)4e18;

struct Res {
    bool ok;
    int q, rho, n, pq, dq;
    ll L, W0;
    vector<int> prof; // length q-1
    vector<ll> w;
};

// candidates given canonical residue r in 1..m-1 with level 1 or 2:
// level1 candidate exists iff r <= m-rho-1, value m+r.
// level2 candidate exists for all r: if r<=m-rho-1 value 2m+r else value m+r.
Res eval_s12(int m, int rho, int q, const vector<int>& lv1_res, const vector<int>& lv2_res) {
    ll c = (ll)q * m - rho;
    vector<ll> gens;
    for (int r : lv1_res) gens.push_back((ll)m + r);
    for (int r : lv2_res) {
        if (r <= m - rho - 1) gens.push_back(2LL * m + r);
        else gens.push_back((ll)m + r);
    }
    // distinct generators, nonzero residues
    set<ll> gs(gens.begin(), gens.end());
    if ((int)gs.size() != (int)gens.size()) return {false,0,0,0,0,0,0,0,{}, {}};
    // Check selected generators primitive: no g is sum of two positive elements of S below c.
    // Since g < 3m and S positive elements >= m, only possible g = m + b' or b1+b2 with b' in B
    // and values below g.  Just test all pairs from {m} U gens with sum == g.
    vector<ll> gensv(gens.begin(), gens.end());
    for (ll g : gensv) {
        if (g <= 0) return {false,0,0,0,0,0,0,0,{}, {}};
        bool dec = false;
        for (ll a : gensv) if (a != g) { 
            ll b = g - a;
            if (b == m || (b != g && binary_search(gensv.begin(), gensv.end(), b))) { dec = true; break; }
        }
        if (!dec) { ll b = g - m; if (b == m || (b>0 && binary_search(gensv.begin(), gensv.end(), b))) dec = true; }
        if (dec) return {false,0,0,0,0,0,0,0,{}, {}};
    }
    // Dijkstra on residues (shortest value per residue)
    const ll INF = (ll)4e18;
    vector<ll> dist(m, INF);
    vector<ll> best(m, INF);
    for (ll g : gensv) { int r = g % m; if (r && g < best[r]) best[r] = g; }
    vector<pair<int,ll>> arcs;
    for (int r = 1; r < m; r++) if (best[r] < INF) arcs.push_back({r, best[r]});
    priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<pair<ll,int>>> pq;
    dist[0]=0; pq.push({0,0});
    while(!pq.empty()){
        auto [d,u]=pq.top(); pq.pop();
        if (d!=dist[u]) continue;
        for (auto [r,g]: arcs) {
            int v=u+r; if(v>=m) v-=m;
            ll nd=d+g;
            if (nd<dist[v]) { dist[v]=nd; pq.push({nd,v}); }
        }
    }
    // Build Apery, count alpha levels, profile primitives, top primitives
    vector<ll> w(m); w[0]=0;
    vector<int> alpha(q+1,0); alpha[0]=1;
    vector<int> prof(q-1,0);
    int pq_top=0;
    // m itself is primitive level 1; each B generator is primitive in profile
    prof[0] += 1;
    for (ll g : gensv) {
        int lv = (int)((g + rho)/m);
        if (lv < 1 || lv > q-1) return {false,0,0,0,0,0,0,0,{}, {}};
        prof[lv-1]++;
        if (g >= c) return {false,0,0,0,0,0,0,0,{}, {}};
    }
    for (int r=1;r<m;r++) {
        ll top = c + (((ll)r - c)%m + m)%m;
        ll x; bool isTop=false;
        if (dist[r] < top) { x=dist[r]; }
        else if (dist[r] == top) { x=top; isTop=true; }
        else { x=top; isTop=true; }
        w[r]=x;
        if (x==0) continue;
        int lv = (int)((x + rho)/m);
        if (lv < 1 || lv > q) return {false,0,0,0,0,0,0,0,{}, {}};
        if (!isTop) {
            alpha[lv]++;
        } else {
            if (lv != q) return {false,0,0,0,0,0,0,0,{}, {}};
            if (dist[r] > top) { pq_top++; }
            else { alpha[q]++; }
        }
    }
    // need conductor exactly c: max Apery == c+m-1? equivalent c-1 not in S
    // check w[(c-1)%m] > c-1 (should follow from alpha construction; do it explicitly)
    if (w[(c-1)%m] <= c-1) return {false,0,0,0,0,0,0,0,{}, {}};
    // d_q = sum alpha[0..q] should equal m - pq_top (primitive top count)
    int dq=0; for(int i=0;i<=q;i++) dq+=alpha[i];
    int n=0; for(int j=1;j<=q-1;j++) n+=prof[j-1];
    // p_q includes primitives in I_q not necessarily only top? pq_top computed; but m? 
    if (dq != m - pq_top) return {false,0,0,0,0,0,0,0,{}, {}};
    ll genus=0; for(int r=1;r<m;r++) genus += (w[r]-r)/m;
    ll L=c-genus;
    // verify |L| identity
    ll L2=0; for(int i=0;i<=q-1;i++) L2 += (ll)(q-i)*alpha[i];
    if (L!=L2) return {false,0,0,0,0,0,0,0,{}, {}};
    ll W0=(ll)n*L - (ll)q*dq + rho;
    Res R; R.ok=true; R.q=q; R.rho=rho; R.n=n; R.pq=pq_top; R.dq=dq; R.L=L; R.W0=W0; R.prof=prof; R.w=w;
    return R;
}

// exhaustive over all subsets of level1 candidates of size a and level2 size b
// for fixed m,rho,q.  Candidates indexed by residue lists.
vector<int> g_target_prof;
void exhaustive(int m, int rho, int q, int a, int b, ll &cnt, ll &bestW0, vector<int>& bestA, vector<int>& bestB, vector<int>& bestprof) {
    vector<int> A, B;
    for (int r = 1; r <= m - rho - 1; r++) A.push_back(r);
    for (int r = 1; r <= m - 1; r++) B.push_back(r);
    int na=A.size(), nb=B.size();
    if (a<0 || b<0 || a>na || b>nb) return;
    // enumerate combinations via masks if sizes small
    vector<int> idxA(a), idxB(b);
    function<void(int,int)> recB;
    vector<int> curA(a), curB(b);
    function<void(int,int)> recA;
    recB = [&](int pos, int start) {
        if (pos == b) {
            Res R = eval_s12(m, rho, q, curA, curB);
            if (R.ok && R.prof == g_target_prof) {
                cnt++;
                ll Wm = R.W0 - rho; // compare W0? store W0
                if (bestW0 == (ll)4e18 || R.W0 < bestW0) {
                    bestW0 = R.W0; bestA=curA; bestB=curB; bestprof=R.prof;
                }
            }
            return;
        }
        for (int i = start; i <= nb - (b - pos); i++) { curB[pos]=B[i]; recB(pos+1,i+1); }
    };
    recA = [&](int pos, int start) {
        if (pos == a) { recB(0,0); return; }
        for (int i = start; i <= na - (a - pos); i++) { curA[pos]=A[i]; recA(pos+1,i+1); }
    };
    recA(0,0);
}

int main(int argc, char** argv) {
    if (argc < 2) { cerr << "usage: search_s12 mode ...\n"; return 1; }
    string mode = argv[1];
    if (mode == "eval") {
        int m=atoi(argv[2]), rho=atoi(argv[3]), q=atoi(argv[4]);
        vector<int> A,B;
        int a=atoi(argv[5]), b=atoi(argv[6]);
        for (int i=0;i<a;i++) A.push_back(atoi(argv[7+i]));
        for (int i=0;i<b;i++) B.push_back(atoi(argv[7+a+i]));
        Res R=eval_s12(m,rho,q,A,B);
        if (!R.ok) { cout << "INVALID\n"; return 0; }
        cout << "q="<<R.q<<" rho="<<R.rho<<" n="<<R.n<<" pq="<<R.pq<<" dq="<<R.dq<<" L="<<R.L<<" W0="<<R.W0<<" prof=";
        for (int x:R.prof) cout<<x<<",";
        cout<<"\n";
    } else if (mode == "exh") {
        // exh q a b mmax [mmin]
        int q=atoi(argv[2]), a=atoi(argv[3]), b=atoi(argv[4]), mmax=atoi(argv[5]);
        int mmin = argc>6?atoi(argv[6]):2;
        g_target_prof.assign(q-1,0); g_target_prof[0]=a+1; if (q>2) g_target_prof[1]=b;
        ll totcnt=0, globalbest=(ll)4e18; ll bm=0,brho=0; vector<int> bA,bB,bprof;
        for (int m=mmin; m<=mmax; m++) {
            for (int rho=0; rho<m; rho++) {
                ll cnt=0,bestW0=(ll)4e18; vector<int> aA,aB,ap;
                exhaustive(m,rho,q,a,b,cnt,bestW0,aA,aB,ap);
                if (cnt) {
                    totcnt += cnt;
                    if (bestW0 < globalbest) { globalbest=bestW0; bm=m;brho=rho;bA=aA;bB=aB;bprof=ap; }
                    cout << "m="<<m<<" rho="<<rho<<" valid="<<cnt<<" minW0="<<bestW0<<" at A=["; for(int x:aA)cout<<x<<","; cout<<"] B=["; for(int x:aB)cout<<x<<","; cout<<"]\n";
                }
            }
        }
        cout << "TOTAL valid="<<totcnt<<" global_minW0="<<globalbest<<" m="<<bm<<" rho="<<brho<<" prof=";
        for(int x:bprof)cout<<x<<","; cout<<"\n";
    } else if (mode == "randp") {
        int q=atoi(argv[2]), a=atoi(argv[3]), b=atoi(argv[4]), mmin=atoi(argv[5]), mmax=atoi(argv[6]);
        long long samples=atoll(argv[7]); unsigned seed=atoi(argv[8]);
        vector<int> tprof(q-1,0); tprof[0]=a+1; if(q>2) tprof[1]=b;
        mt19937_64 rng(seed);
        ll valid=0; ll bestW0=(ll)4e18; vector<int> bestA,bestB,bestprof; ll bm=0,brho=0;
        for (ll t=0;t<samples;t++) {
            int m = mmin + (int)(rng()%(mmax-mmin+1));
            int rho = (int)(rng()%(m));
            vector<int> A,B;
            for (int r=1;r<=m-rho-1;r++) A.push_back(r);
            for (int r=1;r<=m-1;r++) B.push_back(r);
            if (a>(int)A.size() || b>(int)B.size()) continue;
            shuffle(A.begin(),A.end(),rng); shuffle(B.begin(),B.end(),rng);
            vector<int> ca(A.begin(),A.begin()+a), cb(B.begin(),B.begin()+b);
            Res R=eval_s12(m,rho,q,ca,cb);
            if (R.ok && R.prof==tprof) {
                valid++;
                if (R.W0 < bestW0) { bestW0=R.W0; bestA=ca; bestB=cb; bestprof=R.prof; bm=m;brho=rho; }
            }
        }
        cout << "samples="<<samples<<" valid="<<valid<<" minW0="<<bestW0<<" m="<<bm<<" rho="<<brho<<" prof=";
        for(int x:bestprof)cout<<x<<","; cout<<" A=["; for(int x:bestA)cout<<x<<","; cout<<"] B=["; for(int x:bestB)cout<<x<<","; cout<<"]\n";
    } else if (mode == "rand") {
        // rand q a b mmin mmax samples seed
        int q=atoi(argv[2]), a=atoi(argv[3]), b=atoi(argv[4]), mmin=atoi(argv[5]), mmax=atoi(argv[6]);
        long long samples=atoll(argv[7]); unsigned seed=atoi(argv[8]);
        mt19937_64 rng(seed);
        ll valid=0; ll bestW0=(ll)4e18; vector<int> bestA,bestB,bestprof; ll bm=0,brho=0;
        for (ll t=0;t<samples;t++) {
            int m = mmin + (int)(rng()%(mmax-mmin+1));
            int rho = (int)(rng()%(m));
            vector<int> A,B;
            for (int r=1;r<=m-rho-1;r++) A.push_back(r);
            for (int r=1;r<=m-1;r++) B.push_back(r);
            if (a>(int)A.size() || b>(int)B.size()) continue;
            shuffle(A.begin(),A.end(),rng); shuffle(B.begin(),B.end(),rng);
            vector<int> ca(A.begin(),A.begin()+a), cb(B.begin(),B.begin()+b);
            Res R=eval_s12(m,rho,q,ca,cb);
            if (R.ok) {
                valid++;
                if (R.W0 < bestW0) { bestW0=R.W0; bestA=ca; bestB=cb; bestprof=R.prof; bm=m;brho=rho; }
            }
        }
        cout << "samples="<<samples<<" valid="<<valid<<" minW0="<<bestW0<<" m="<<bm<<" rho="<<brho<<" prof=";
        for(int x:bestprof)cout<<x<<","; cout<<" A=["; for(int x:bestA)cout<<x<<","; cout<<"] B=["; for(int x:bestB)cout<<x<<","; cout<<"]\n";
    } else if (mode == "anneal") {
        // anneal q a b mmin mmax iters seed
        int q=atoi(argv[2]), a=atoi(argv[3]), b=atoi(argv[4]), mmin=atoi(argv[5]), mmax=atoi(argv[6]);
        long long iters=atoll(argv[7]); unsigned seed=atoi(argv[8]);
        vector<int> tprof(q-1,0); tprof[0]=a+1; if(q>2)tprof[1]=b;
        mt19937_64 rng(seed);
        ll bestW0=(ll)4e18; vector<int> bestA,bestB,bestprof; ll bm=0,brho=0;
        int curm=0,currho=0; vector<int> cA,cB; Res curR{}; bool have=false;
        for (long long it=0; it<iters; it++) {
            // occasional restart
            if (!have || (rng()%1000)<3) {
                int m = mmin + (int)(rng()%(mmax-mmin+1));
                int rho = (int)(rng()%(m));
                vector<int> A,B;
                for (int r=1;r<=m-rho-1;r++) A.push_back(r);
                for (int r=1;r<=m-1;r++) B.push_back(r);
                if (a>(int)A.size() || b>(int)B.size()) continue;
                shuffle(A.begin(),A.end(),rng); shuffle(B.begin(),B.end(),rng);
                vector<int> ca(A.begin(),A.begin()+a), cb(B.begin(),B.begin()+b);
                Res R=eval_s12(m,rho,q,ca,cb);
                if (R.ok && R.prof==tprof) { curm=m;currho=rho;cA=ca;cB=cb;curR=R;have=true;
                    if (R.W0<bestW0){bestW0=R.W0;bestA=ca;bestB=cb;bestprof=R.prof;bm=m;brho=rho;}
                } else have=false;
                continue;
            }
            // local move: copy and mutate one residue in A or B, or rho/m change small
            vector<int> A=cA,B=cB; int m=curm, rho=currho;
            int mv = (int)(rng()%10);
            if (mv==0) { // change rho
                rho = (int)(rng()%(m));
            } else if (mv==1 && m<mmax) { m++; }
            else if (mv==2 && m>mmin) { m--; if (rho>=m) rho=m-1; }
            else {
                // pick side with candidates; swap selected with unselected
                for (int attempt=0; attempt<8; attempt++) {
                    bool side = (rng()%2==0);
                    if (side && a>0) {
                        // candidate list for level1 at possibly new m,rho: recompute after m/rho
                    }
                    break;
                }
            }
            // rebuild candidate pools for current m,rho and preserve? Simpler:
            if (m!=curm || rho!=currho) {
                // just draw fresh compatible if needed: clamp/remove invalid residues
                vector<int> A2,B2;
                for(int r:cA) if (r<=m-rho-1 && r>=1) A2.push_back(r);
                for(int r:cB) if (r<=m-1 && r>=1) B2.push_back(r);
                while ((int)A2.size()<a) { int r=1+(int)(rng()%max(1,m-rho-1)); if(find(A2.begin(),A2.end(),r)==A2.end()) A2.push_back(r); else continue; }
                while ((int)B2.size()<b) { int r=1+(int)(rng()%(m-1)); if(find(B2.begin(),B2.end(),r)==B2.end()) B2.push_back(r); else continue; }
                A=A2; B=B2;
            } else if (mv>=3) {
                bool side = (rng()%2==0);
                if (side && a>0) {
                    int idx=(int)(rng()%a);
                    int rnew=1+(int)(rng()%max(1,m-rho-1));
                    bool used=false; for(int j=0;j<a;j++) if(j!=idx && A[j]==rnew) used=true;
                    if(!used) A[idx]=rnew;
                } else if (!side && b>0) {
                    int idx=(int)(rng()%b);
                    int rnew=1+(int)(rng()%(m-1));
                    bool used=false; for(int j=0;j<b;j++) if(j!=idx && B[j]==rnew) used=true;
                    if(!used) B[idx]=rnew;
                }
            }
            Res R=eval_s12(m,rho,q,A,B);
            if (R.ok && R.prof==tprof) {
                curm=m;currho=rho;cA=A;cB=B;curR=R;
                if (R.W0<bestW0){bestW0=R.W0;bestA=A;bestB=B;bestprof=R.prof;bm=m;brho=rho;}
            } else {
                // revert
                have = (curm!=0);
            }
        }
        cout<<"iters="<<iters<<" minW0="<<bestW0<<" m="<<bm<<" rho="<<brho<<" prof=";
        for(int x:bestprof)cout<<x<<","; cout<<" A=["; for(int x:bestA)cout<<x<<","; cout<<"] B=["; for(int x:bestB)cout<<x<<","; cout<<"]\n";
    }
    return 0;
}
