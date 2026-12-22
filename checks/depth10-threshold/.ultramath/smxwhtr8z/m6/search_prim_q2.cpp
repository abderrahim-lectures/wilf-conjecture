#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef long long ll;
const int INF=30000;
const int MAXM=64, MAXQ=8;

struct Solver {
    int q,m,rho,rstar,c,MAXV;
    int16_t mv[MAXQ][MAXM];
    int16_t tailv[MAXM];
    int need[MAXQ], Talpha[MAXQ], Tprim[MAXQ], cumT[MAXQ];
    vector<pair<int,int>> cand[MAXQ];
    bool isch[MAXM];
    ll nodes=0, leaves=0, found=0, valid=0;
    int caseid=0;

    void leaf(int depth){
        leaves++;
        if(mv[depth][rstar] <= c-1) return;
        int cnt[MAXQ]={0,0,0,0,0,0,0,0};
        for(int r=1;r<m;r++){
            int wr=min((int)mv[depth][r],(int)tailv[r]);
            int lv=(wr+rho)/m; if(lv<1)lv=1; if(lv>q)lv=q;
            cnt[lv]++;
        }
        for(int i=1;i<=q;i++) if(cnt[i]!=Talpha[i]) return;
        int pc[MAXQ]={0,0,0,0,0,0,0,0};
        int e=1;
        for(int r=1;r<m;r++){
            int wr=min((int)mv[depth][r],(int)tailv[r]);
            bool prim = isch[r] || (wr==tailv[r] && mv[depth][r]>wr);
            if(prim){ int lv=(wr+rho)/m; if(lv<1)lv=1; if(lv>q)lv=q; pc[lv]++; e++; }
        }
        for(int i=1;i<=q;i++) if(pc[i]!=Tprim[i]) return;
        int L=q;
        for(int i=1;i<q;i++) L += (q-i)*cnt[i];
        int W=e*L-c;
        valid++;
        if(W<0){ found++; if(found<=5) printf("COUNTEREXAMPLE case=%d q=%d m=%d rho=%d c=%d e=%d L=%d W=%d\n",caseid,q,m,rho,c,e,L,W); }
    }

    void dfs(int lev, int idx, int depth){
        if(lev==q+1){ leaf(depth); return; }
        int ncan=cand[lev].size();
        if(idx>=ncan){ if(need[lev]==0) dfs(lev+1,0,depth); return; }
        int remaining=ncan-idx;
        if(need[lev]>remaining) return;
        if(need[lev]<remaining) dfs(lev,idx+1,depth);
        if(need[lev]>0){
            int b=cand[lev][idx].first, rb=cand[lev][idx].second;
            const int16_t* oldm=mv[depth];
            if(b < oldm[rb]){
                int16_t* newm=mv[depth+1];
                int K = min(m-1, MAXV / b);
                int pcnt[MAXQ]={0,0,0,0,0,0,0,0};
                for(int s=0;s<m;s++){
                    int best=oldm[s];
                    int cur=s;
                    for(int k=1;k<=K;k++){
                        cur -= rb; if(cur<0) cur+=m;
                        int ov=oldm[cur];
                        if(ov<INF){
                            int val=ov+k*b;
                            if(val<best) best=val;
                        }
                    }
                    newm[s]=(int16_t)best;
                    if(s>0){
                        int wr=min(best,(int)tailv[s]);
                        int lv=(wr+rho)/m; if(lv<1)lv=1; if(lv>q)lv=q;
                        pcnt[lv]++;
                    }
                }
                bool ok=true; int cp=0;
                for(int j=1;j<=q;j++){ cp+=pcnt[j]; if(cp>cumT[j]){ ok=false; break; } }
                if(ok){
                    isch[rb]=true; need[lev]--; nodes++;
                    dfs(lev,idx+1,depth+1);
                    need[lev]++; isch[rb]=false;
                }
            }
        }
    }

    void run(const vector<int>& v, int id){
        caseid=id;
        int idx=1;
        int av[MAXQ]={0}, pv[MAXQ]={0};
        for(int i=1;i<=q-1;i++) av[i]=v[idx++];
        for(int i=2;i<=q-1;i++) pv[i]=v[idx++];
        int n=v[idx++], D=v[idx++], delta=v[idx++], alpha=v[idx++], p5=v[idx++];
        m=v[idx++]; int e=v[idx++]; rho=v[idx++];
        rstar=m-1-rho; c=q*m-rho; MAXV=c+m-1;
        for(int i=1;i<=q-1;i++) Talpha[i]=av[i];
        Talpha[q]=alpha+p5;
        Tprim[1]=av[1];
        for(int i=2;i<=q-1;i++) Tprim[i]=pv[i];
        Tprim[q]=p5;
        need[1]=av[1];
        for(int i=2;i<=q-1;i++) need[i]=pv[i];
        need[q]=p5;
        cumT[0]=0; for(int j=1;j<=q;j++) cumT[j]=cumT[j-1]+Talpha[j];
        for(int lev=1;lev<=q;lev++) cand[lev].clear();
        for(int t=1;t<=rstar;t++) cand[1].push_back({m+t,t%m});
        for(int lev=2;lev<=q;lev++){
            for(int t=-rho;t<=-1;t++){ int r=((t%m)+m)%m; cand[lev].push_back({lev*m+t,r}); }
            for(int t=1;t<=rstar;t++) cand[lev].push_back({lev*m+t,t%m});
        }
        for(int r=0;r<m;r++) tailv[r]=(int16_t)(c+((r-c)%m+m)%m);
        for(int r=0;r<m;r++) mv[0][r]=INF; mv[0][0]=0;
        memset(isch,0,sizeof(isch));
        nodes=leaves=found=valid=0;
        dfs(1,0,0);
    }
};

int main(int argc,char**argv){
    if(argc<3){ printf("usage: q file\n"); return 1; }
    int q=atoi(argv[1]);
    ifstream fin(argv[2]);
    string line;
    vector<vector<int>> rows;
    set<vector<int>> seen;
    while(getline(fin,line)){
        if(line.empty()) continue;
        stringstream ss(line);
        vector<int> v; int x;
        while(ss>>x) v.push_back(x);
        if((int)v.size() < 2*q+8) continue;
        vector<int> key;
        key.push_back(v[2*q+3]); key.push_back(v[2*q+5]);
        for(int i=1;i<=q-1;i++) key.push_back(v[i]);
        key.push_back(v[2*q+1]); key.push_back(v[2*q+2]);
        for(int i=q;i<=2*q-2;i++) key.push_back(v[i]);
        if(seen.count(key)) continue;
        seen.insert(key);
        rows.push_back(v);
    }
    int n=rows.size();
    printf("q=%d unique signatures: %d\n",q,n); fflush(stdout);
    ll total_nodes=0,total_leaves=0,total_valid=0,total_found=0;
    double t0=omp_get_wtime();
    #pragma omp parallel for schedule(dynamic,1) reduction(+:total_nodes,total_leaves,total_valid,total_found)
    for(int i=0;i<n;i++){
        Solver S; S.q=q;
        double s0=omp_get_wtime();
        S.run(rows[i], i);
        double dt=omp_get_wtime()-s0;
        total_nodes+=S.nodes; total_leaves+=S.leaves; total_valid+=S.valid; total_found+=S.found;
        if(dt>20.0 || S.found>0 || S.valid>0){
            #pragma omp critical
            { printf("[row %d m=%d rho=%d time=%.2f nodes=%lld leaves=%lld valid=%lld found=%lld]\n",
                i,S.m,S.rho,dt,S.nodes,S.leaves,S.valid,S.found); fflush(stdout); }
        }
    }
    double t1=omp_get_wtime();
    printf("DONE q=%d rows=%d nodes=%lld leaves=%lld valid=%lld found=%lld time=%.1fs\n",q,n,total_nodes,total_leaves,total_valid,total_found,t1-t0);
    return 0;
}
