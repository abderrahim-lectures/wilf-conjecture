#include <bits/stdc++.h>
using namespace std;
bool feas(int a,int b,int c,int q,bool selfpair){
    int eta=a+b-c-q; if(eta<-1||eta>1) return false;
    auto deltas=[&](int d, vector<int>& out){ out.clear(); if(d==q-1) out.push_back(0); else {out.push_back(0); out.push_back(1);} };
    vector<int> da_v,db_v,dc_v; deltas(a,da_v); deltas(b,db_v); deltas(c,dc_v);
    for(int da: da_v) for(int db: db_v){ if(selfpair&&da!=db) continue; for(int dc: dc_v) for(int eps=0;eps<=1;eps++){
        if(eta != eps+dc-da-db) continue;
        if(eps==0 && da+db>=1 && dc!=1) continue;
        if(eps==1 && !(da==1&&db==1) && dc!=0) continue;
        return true; } }
    return false;
}
struct MaxFlow{ struct E{int to,cap,rev;}; vector<vector<E>> g; vector<int> lev,it; MaxFlow(int n):g(n),lev(n),it(n){}
 void add(int u,int v,int c){g[u].push_back({v,c,(int)g[v].size()});g[v].push_back({u,0,(int)g[u].size()-1});}
 bool bfs(int s,int t){fill(lev.begin(),lev.end(),-1);queue<int>q;lev[s]=0;q.push(s);while(!q.empty()){int u=q.front();q.pop();for(auto&e:g[u])if(e.cap>0&&lev[e.to]<0){lev[e.to]=lev[u]+1;q.push(e.to);}}return lev[t]>=0;}
 int dfs(int u,int t,int f){if(u==t)return f;for(int&i=it[u];i<(int)g[u].size();++i){auto&e=g[u][i];if(e.cap>0&&lev[e.to]==lev[u]+1){int d=dfs(e.to,t,min(f,e.cap));if(d>0){e.cap-=d;g[e.to][e.rev].cap+=d;return d;}}}return 0;}
 int flow(int s,int t){int fl=0;while(bfs(s,t)){fill(it.begin(),it.end(),0);while(int f=dfs(s,t,1000000000))fl+=f;}return fl;}
};
int match_bound(const vector<int>& p,int q,int m){
    int h=p.size(); if(h>m-2) return -1; int z=m-1-h;
    map<int,int> cnt; for(int x:p) cnt[x]++;
    vector<int> vals; for(auto&kv:cnt) vals.push_back(kv.first);
    int nv=vals.size();
    struct PG{int cap; vector<char> ok; bool zer;};
    vector<PG> pgs;
    for(int ai=0;ai<nv;ai++){
        int a=vals[ai], na=cnt[a];
        { PG g; g.cap=na; g.ok.assign(nv,0); for(int ci=0;ci<nv;ci++) g.ok[ci]=feas(a,a,vals[ci],q,true); g.zer=feas(a,a,0,q,true); pgs.push_back(g); }
        if(na>=2){ PG g; g.cap=na*(na-1)/2; g.ok.assign(nv,0); for(int ci=0;ci<nv;ci++) g.ok[ci]=feas(a,a,vals[ci],q,false); g.zer=feas(a,a,0,q,false); pgs.push_back(g); }
        for(int bi=ai+1;bi<nv;bi++){int b=vals[bi]; PG g; g.cap=na*cnt[b]; g.ok.assign(nv,0); for(int ci=0;ci<nv;ci++) g.ok[ci]=feas(a,b,vals[ci],q,false); g.zer=feas(a,b,0,q,false); pgs.push_back(g);}
    }
    int ng=pgs.size(), nt=nv+(z>0?1:0); int S=0,Pb=1,Tb=1+ng,sink=1+ng+nt;
    MaxFlow mf(sink+1);
    for(int i=0;i<ng;i++) mf.add(S,1+i,pgs[i].cap);
    for(int j=0;j<nv;j++) mf.add(Tb+j,sink,cnt[vals[j]]);
    if(z>0) mf.add(Tb+nv,sink,z);
    for(int i=0;i<ng;i++){ for(int j=0;j<nv;j++) if(pgs[i].ok[j]) mf.add(1+i,Tb+j,pgs[i].cap); if(pgs[i].zer&&z>0) mf.add(1+i,Tb+nv,pgs[i].cap);}
    return mf.flow(S,sink);
}
void gen_parts_upto(int rem,int maxp, vector<int>& cur, vector<vector<int>>& out){ if(!cur.empty()) out.push_back(cur); for(int x=min(rem,maxp);x>=1;x--){cur.push_back(x);gen_parts_upto(rem-x,x,cur,out);cur.pop_back();} }
int main(int argc,char**argv){
    int q0=atoi(argv[1]),q1=atoi(argv[2]),Amax=atoi(argv[3]),mmin=20,mmax=26;
    long long checked=0; int bad=0; int worstM=0;
    for(int q=q0;q<=q1;q++){
        for(int A=1;A<=Amax;A++){
            int a1=q-A; int lo=max(1,q-2*A-2);
            for(int a2=lo;a2<=a1;a2++){
                int remmax=2*q-1-a1-a2; if(remmax<0) continue;
                vector<vector<int>> parts; vector<int> cur;
                gen_parts_upto(remmax,a2,cur,parts);
                for(auto&small:parts){
                    vector<int> p=small; p.push_back(a2); p.push_back(a1); sort(p.rbegin(),p.rend());
                    int D=accumulate(p.begin(),p.end(),0);
                    int h=p.size();
                    for(int m=mmin;m<=mmax;m++){
                        if(h>m-2) continue;
                        checked++;
                        int M=match_bound(p,q,m);
                        long long floor=(1LL*m*D)/(q+D);
                        if(M>floor){ bad++; if(bad<20){cout<<"BAD q="<<q<<" A="<<A<<" a2="<<a2<<" m="<<m<<" D="<<D<<" floor="<<floor<<" M="<<M<<" p=[";for(size_t i=0;i<p.size();i++)cout<<(i?",":"")<<p[i];cout<<"]"<<endl;} }
                        if(M>worstM) worstM=M;
                    }
                }
            }
        }
    }
    cout<<"done checked="<<checked<<" bad="<<bad<<" worstM="<<worstM<<endl;
}
