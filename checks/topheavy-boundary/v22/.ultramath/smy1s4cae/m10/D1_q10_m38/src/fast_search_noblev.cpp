// Positive-control audit variant: identical to fast_search.cpp except the
// inherited base top-count decrease bound (Lemma 2.3(4) Blev pruning) is
// disabled via mode>=2; used only to differential-test that pruning on
// genuine positive-control semigroups.  Not used for main searches.
// Exact integer arithmetic; int16_t distances (maxv < 30000 for q<=10,m<=128).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using ll = long long;
static const int INF = 30000;
static const int MAXM = 256;
static const int MAXQ = 14;

struct Search {
    int q, m, rho, rstar, c, maxv;
    int al[MAXQ], pn[MAXQ], pq, aq;
    int Blev[MAXQ], sufB[MAXQ+1];
    int tailv[MAXM];
    short dist0[MAXM];
    int Cum[MAXQ+1];
    ll nodes=0, leaves=0, valid=0, found=0;
    int useprune=0;

    inline void addPrim(const short * __restrict oldd, short * __restrict nd, int b, int rb, int &tc) {
        int K = maxv / b; if (K > m-1) K = m-1;
        int top=0;
        // precompute cur progression using explicit loop
        for (int s = 0; s < m; s++) {
            int best = oldd[s];
            int cur = s;
            for (int k = 1; k <= K; k++) {
                cur -= rb; if (cur < 0) cur += m;
                int ov = oldd[cur];
                if (ov < INF) {
                    int val = ov + k * b;
                    if (val < best) best = val;
                }
            }
            if (best > maxv) best = INF;
            nd[s] = (short)best;
            if (s && best > tailv[s]) top++;
        }
        tc = top;
    }

    inline int countTop(const short *d) const {
        int cnt=0;
        for(int r=1;r<m;r++) if(d[r]>tailv[r]) cnt++;
        return cnt;
    }

    inline bool cumOK(const short *d, int lev, int remLev, int &tc) const {
        int hist[MAXQ+2]; memset(hist,0,sizeof(hist));
        for (int r=1;r<m;r++) {
            int x;
            int dr=d[r];
            if (dr<INF) { x=(dr+rho)/m; if(x<1)x=1; if(x>q+1)x=q+1; }
            else x=q+1;
            hist[x]++;
        }
        tc=hist[q+1];
        if (tc<pq) return false;
        int cum=0;
        for(int j=1;j<=q;j++){ cum+=hist[j]; if(cum>Cum[j]) return false; }
        int pref[MAXQ+1]; pref[0]=0;
        for(int j=1;j<=q;j++) pref[j]=pref[j-1]+hist[j];
        int req=0;
        for(int L=q-1;L>=lev;L--){
            req += (L==lev?remLev:pn[L]);
            int avail=(m-1)-pref[L];
            if(req>avail) return false;
        }
        return true;
    }

    inline void leaf(const short *d) {
        leaves++;
        if (d[rstar] <= c-1) return;
        int top=countTop(d);
        if(top!=pq) return;
        valid++;
        int L=q;
        for(int j=1;j<q;j++) L += (q-j)*al[j];
        int e=1+pq;
        for(int j=1;j<q;j++) e += pn[j];
        int W=e*L-c;
        if(W<0){ found++; if(found<=3) cout<<"COUNTEREXAMPLE q="<<q<<" m="<<m<<" rho="<<rho<<" c="<<c<<" e="<<e<<" L="<<L<<" W="<<W<<"\n"; }
    }

    inline void choose(int lev, const int *cand, int ncand, int idx, int left, const short *d) {
        if (left==0) { dfs(lev+1,d); return; }
        if (ncand-idx < left) return;
        if (ncand-idx > left) choose(lev,cand,ncand,idx+1,left,d);
        nodes++;
        int r=cand[idx];
        int t=(r<=rstar)?r:r-m;
        int b=lev*m+t;
        short nd[MAXM];
        int tc;
        addPrim(d,nd,b,r,tc);
        if (tc < pq) return;
        int bound = left>0 ? (left-1)*Blev[lev] + sufB[lev+1] : sufB[lev+1];
        // wait: left includes current chosen slot; after choosing, remaining at lev = left-1
        if (useprune < 2 && tc - pq > bound) return;
        if (useprune) {
            int tc2;
            if (!cumOK(nd,lev,left-1,tc2)) return;
        }
        choose(lev,cand,ncand,idx+1,left-1,nd);
    }

    inline void dfs(int lev, const short *d) {
        if (lev==q) { leaf(d); return; }
        int tc;
        if (useprune) {
            if (!cumOK(d,lev,pn[lev],tc)) return;
        } else {
            tc=countTop(d);
            if (tc < pq) return;
        }
        if (useprune < 2 && tc - pq > pn[lev]*Blev[lev] + sufB[lev+1]) return;
        int base=0, ncand=0;
        int cand[MAXM];
        for(int r=1;r<m;r++){
            int x; int dr=d[r];
            if(dr<INF){ x=(dr+rho)/m; if(x<1)x=1; if(x>q+1)x=q+1; }
            else x=q+1;
            if(x==lev) base++;
            if(x>lev && (lev>1 || r<=rstar)) cand[ncand++]=r;
        }
        if (base != al[lev]-pn[lev]) return;
        int need=pn[lev];
        if(need==0){ dfs(lev+1,d); return; }
        if(need>ncand) return;
        choose(lev,cand,ncand,0,need,d);
    }

    void runRow(const vector<int>& v){
        int idx=1;
        for(int i=1;i<=q-1;i++) al[i]=v[idx++];
        for(int i=2;i<=q-1;i++) pn[i]=v[idx++];
        int n=v[idx++], D=v[idx++], delta=v[idx++];
        aq=v[idx++]; pq=v[idx++]; m=v[idx++];
        int e=v[idx++]; rho=v[idx++];
        (void)n;(void)D;(void)delta;(void)e;
        pn[1]=al[1];
        rstar=m-1-rho; c=q*m-rho; maxv=c+m-1;
        for(int l=1;l<q;l++){
            int jmax=min(q,q-l+1);
            int B=1;
            for(int j=1;j<=jmax;j++) B += (j<q? al[j] : (aq+pq));
            Blev[l]=B;
        }
        sufB[q]=0;
        for(int l=q-1;l>=1;l--) sufB[l]=sufB[l+1]+pn[l]*Blev[l];
        Cum[0]=0; int s=0;
        for(int j=1;j<=q-1;j++){ s+=al[j]; Cum[j]=s; }
        Cum[q]=s+aq;
        for(int r=0;r<m;r++){
            int64_t tt=c+(((r-c)%m)+m)%m;
            tailv[r]=(int)tt;
        }
        tailv[0]=0;
        for(int r=0;r<m;r++) dist0[r]=INF;
        dist0[0]=0;
        nodes=leaves=valid=found=0;
        dfs(1,dist0);
    }
};

int main(int argc,char**argv){
    // usage: fast_search q file [mode] [rowidx]
    if(argc<3){ cerr<<"usage: q file [mode] [rowidx]\n"; return 1; }
    int q=atoi(argv[1]);
    ifstream fin(argv[2]);
    int mode = argc>3? atoi(argv[3]):0;
    int only = argc>4? atoi(argv[4]):-1;
    vector<vector<int>> rows; string line;
    while(getline(fin,line)){
        if(line.empty()) continue;
        stringstream ss(line); vector<int> v; int x;
        while(ss>>x) v.push_back(x);
        if((int)v.size()<2*q+6) continue;
        rows.push_back(v);
    }
    if(only>=0){
        Search S; S.q=q; S.useprune=mode; S.runRow(rows[only]);
        cout<<"idx="<<only<<" m="<<S.m<<" rho="<<S.rho<<" nodes="<<S.nodes<<" leaves="<<S.leaves<<" valid="<<S.valid<<" found="<<S.found<<"\n";
        return 0;
    }
    ll tn=0,tl=0,tv=0,tf=0;
    double t0=omp_get_wtime();
    #pragma omp parallel for schedule(dynamic,1) reduction(+:tn,tl,tv,tf)
    for(int i=0;i<(int)rows.size();i++){
        Search S; S.q=q; S.useprune=mode; S.runRow(rows[i]);
        tn+=S.nodes; tl+=S.leaves; tv+=S.valid; tf+=S.found;
        if(S.valid>0||S.found>0){
            #pragma omp critical
            cout<<"ROW "<<i<<" m="<<S.m<<" rho="<<S.rho<<" nodes="<<S.nodes<<" leaves="<<S.leaves<<" valid="<<S.valid<<" found="<<S.found<<"\n";
        }
    }
    double t1=omp_get_wtime();
    cout<<"DONE q="<<q<<" rows="<<rows.size()<<" nodes="<<tn<<" leaves="<<tl<<" valid="<<tv<<" found="<<tf<<" time="<<fixed<<setprecision(1)<<(t1-t0)<<"s\n";
}
