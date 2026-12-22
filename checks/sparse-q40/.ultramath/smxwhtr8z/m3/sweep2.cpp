#include <bits/stdc++.h>
using namespace std;

int Q;
bool feas(int a,int b,int c,int q,bool selfpair){
    int eta=a+b-c-q;
    if(eta<-1||eta>1) return false;
    auto deltas=[&](int d, vector<int>& out){ out.clear(); if(d==q-1) out.push_back(0); else {out.push_back(0); out.push_back(1);} };
    vector<int> da_v,db_v,dc_v; deltas(a,da_v); deltas(b,db_v); deltas(c,dc_v);
    for(int da: da_v){
        for(int db: db_v){
            if(selfpair && da!=db) continue;
            for(int dc: dc_v){
                for(int eps=0;eps<=1;eps++){
                    if(eta != eps+dc-da-db) continue;
                    if(eps==0 && da+db>=1 && dc!=1) continue;
                    if(eps==1 && !(da==1&&db==1) && dc!=0) continue;
                    return true;
                }
            }
        }
    }
    return false;
}

struct Dynuf { int n; vector<int> par; Dynuf(int n):n(n),par(n){iota(par.begin(),par.end(),0);} int find(int x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;} void un(int a,int b){a=find(a);b=find(b);if(a!=b)par[a]=b;} };

struct MaxFlow {
    struct E{int to,cap,rev;};
    vector<vector<E>> g; vector<int> lev,it;
    MaxFlow(int n):g(n),lev(n),it(n){}
    void add(int u,int v,int c){ g[u].push_back({v,c,(int)g[v].size()}); g[v].push_back({u,0,(int)g[u].size()-1}); }
    bool bfs(int s,int t){ fill(lev.begin(),lev.end(),-1); queue<int> q; lev[s]=0;q.push(s);
        while(!q.empty()){int u=q.front();q.pop(); for(auto&e:g[u]) if(e.cap>0&&lev[e.to]<0){lev[e.to]=lev[u]+1;q.push(e.to);} } return lev[t]>=0; }
    int dfs(int u,int t,int f){ if(u==t) return f; for(int &i=it[u]; i<(int)g[u].size(); ++i){ auto &e=g[u][i]; if(e.cap>0&&lev[e.to]==lev[u]+1){ int d=dfs(e.to,t,min(f,e.cap)); if(d>0){ e.cap-=d; g[e.to][e.rev].cap+=d; return d; } } } return 0; }
    int flow(int s,int t){ int fl=0; while(bfs(s,t)){ fill(it.begin(),it.end(),0); while(int f=dfs(s,t,1000000000)) fl+=f; } return fl; }
};

struct Part { vector<int> p; int h; vector<int> vals, cnts; int Ppos,Pany; };

// generate partitions of D with parts <= maxpart, nonincreasing
void genpart(int rem,int maxp, vector<int>& cur, vector<pair<int,int>>& out){ // out gets (D, vector)? do callback
    if(rem==0){ out.push_back({0,0}); return; }
}
// We'll generate and process on the fly to save memory.
int Dcur;
vector<Part> parts;

void gen(int rem,int maxp, vector<int>& cur){
    if(rem==0){
        Part P; P.p=cur; P.h=cur.size();
        map<int,int> mp; for(int x:cur) mp[x]++;
        for(auto&kv:mp){P.vals.push_back(kv.first);P.cnts.push_back(kv.second);} 
        P.Ppos=0; P.Pany=0;
        int nv=P.vals.size();
        for(int ai=0;ai<nv;ai++){
            int a=P.vals[ai], na=P.cnts[ai];
            // self pair
            {
                bool pos=false,zer=false;
                for(int c: P.vals) if(feas(a,a,c,Q,true)){pos=true;break;}
                if(!pos) zer=feas(a,a,0,Q,true);
                // careful: pos is "some positive c"; zero separately
                zer=feas(a,a,0,Q,true);
                if(pos) P.Ppos+=na;
                if(pos||zer) P.Pany+=na;
            }
            if(na>=2){
                int mult=na*(na-1)/2; bool pos=false,zer=false;
                for(int c: P.vals) if(feas(a,a,c,Q,false)){pos=true;break;}
                zer=feas(a,a,0,Q,false);
                if(pos)P.Ppos+=mult; if(pos||zer)P.Pany+=mult;
            }
            for(int bi=ai+1;bi<nv;bi++){
                int b=P.vals[bi], nb=P.cnts[bi], mult=na*nb; bool pos=false,zer=false;
                for(int c: P.vals) if(feas(a,b,c,Q,false)){pos=true;break;}
                zer=feas(a,b,0,Q,false);
                if(pos)P.Ppos+=mult; if(pos||zer)P.Pany+=mult;
            }
        }
        parts.push_back(move(P));
        return;
    }
    int top=min(rem,maxp);
    cur.push_back(0);
    for(int x=top;x>=1;x--){ cur.back()=x; gen(rem-x,x,cur); }
    cur.pop_back();
}

int match_bound(const Part& P,int q,int m){
    int h=P.h; if(h>m-2) return -1;
    int z=m-1-h;
    int nv=P.vals.size();
    // pair groups: (a,b,selfpair,cap)
    struct PG{int a,b,cap; bool sp; vector<char> okpos; bool okzero;};
    vector<PG> pgs;
    for(int ai=0;ai<nv;ai++){
        int a=P.vals[ai], na=P.cnts[ai];
        { PG g; g.a=a;g.b=a;g.sp=true;g.cap=na; g.okpos.assign(nv,0); for(int ci=0;ci<nv;ci++) g.okpos[ci]=feas(a,a,P.vals[ci],q,true); g.okzero=feas(a,a,0,q,true); pgs.push_back(g);}
        if(na>=2){ PG g; g.a=a;g.b=a;g.sp=false;g.cap=na*(na-1)/2; g.okpos.assign(nv,0); for(int ci=0;ci<nv;ci++) g.okpos[ci]=feas(a,a,P.vals[ci],q,false); g.okzero=feas(a,a,0,q,false); pgs.push_back(g);}
        for(int bi=ai+1;bi<nv;bi++){ int b=P.vals[bi]; PG g; g.a=a;g.b=b;g.sp=false;g.cap=na*P.cnts[bi]; g.okpos.assign(nv,0); for(int ci=0;ci<nv;ci++) g.okpos[ci]=feas(a,b,P.vals[ci],q,false); g.okzero=feas(a,b,0,q,false); pgs.push_back(g);}
    }
    // target groups: values 0..nv-1 positive targets, plus zero target if z>0
    int ng=pgs.size(); int nt=nv + (z>0?1:0);
    int S=0, Pbase=1, Tbase=1+ng, sink=1+ng+nt;
    MaxFlow mf(sink+1);
    for(int i=0;i<ng;i++) mf.add(S,1+i,pgs[i].cap);
    for(int j=0;j<nv;j++) mf.add(Tbase+j,sink,P.cnts[j]);
    if(z>0) mf.add(Tbase+nv,sink,z);
    for(int i=0;i<ng;i++){
        for(int j=0;j<nv;j++) if(pgs[i].okpos[j]) mf.add(1+i,Tbase+j,pgs[i].cap);
        if(pgs[i].okzero && z>0) mf.add(1+i,Tbase+nv,pgs[i].cap);
    }
    return mf.flow(S,sink);
}

void run(int q,int Dmax,int mmin){
    Q=q;
    for(int D=1;D<=Dmax;D++){
        parts.clear(); vector<int> cur; gen(D,q-1,cur);
        // P0
        int P0=0; for(auto&P:parts) P0=max(P0,P.Pany);
        int mcrit=max(3,(P0*(q+D)+D-1)/D);
        for(int m=mmin;m<mcrit;m++){
            long long floorv=(1LL*m*D)/(q+D);
            long long best=-1;
            vector<pair<int,vector<int>>> fails;
            for(auto&P:parts){
                if(P.h>m-2) continue;
                int b3=min(P.Pany, P.Ppos + m-1-P.h);
                if(b3<=floorv) continue;
                int v=match_bound(P,q,m);
                if(v>floorv){ fails.push_back({v,P.p}); if(v>best)best=v; }
            }
            if(!fails.empty()){
                sort(fails.begin(),fails.end());
                int minmax=100000, maxsecond=0;
                for(auto&f:fails){ auto &v=f.second; int mx=v.empty()?0:v[0]; int sec=v.size()>1?v[1]:0; minmax=min(minmax,mx); maxsecond=max(maxsecond,sec); }
                cout<<"FAIL q="<<q<<" D="<<D<<" m="<<m<<" floor="<<floorv<<" nfail="<<fails.size()<<" minmaxpart="<<minmax<<" maxsecond="<<maxsecond<<" top="<<fails.back().first<<" part=[";
                for(size_t i=0;i<fails.back().second.size();i++) cout<<(i?",":"")<<fails.back().second[i];
                cout<<"]"<<endl;
            }
        }
        cout<<"done q="<<q<<" D="<<D<<" #parts="<<parts.size()<<" P0="<<P0<<" mcrit="<<mcrit<<endl;
        cout.flush();
    }
}

int main(int argc,char**argv){
    int q=atoi(argv[1]); int Dmax=argc>2?atoi(argv[2]):2*q-1; int mmin=argc>3?atoi(argv[3]):20;
    run(q,Dmax,mmin);
}
