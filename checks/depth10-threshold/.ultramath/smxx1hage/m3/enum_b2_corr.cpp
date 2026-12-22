#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
 int MMAX=argc>1?atoi(argv[1]):120;
 int QMAX=argc>2?atoi(argv[2]):30;
 int RHOMAX=argc>3?atoi(argv[3]):0; // 0 means rho=0 only; -1 all
 map<int, tuple<ll,int,int,int,int>> bestByQ; // q -> W0,m,rho,v1,v2
 for(int m=4;m<=MMAX;m++){
  for(int rho=0;rho<=m-2;rho++){
   if(RHOMAX==0 && rho!=0) break;
   int tau=m-rho;
   vector<int> pool;
   for(int v=-rho;v<=tau-1;v++) if(v!=0) pool.push_back(v);
   int L=pool.size();
   const ll INF=4e18;
   for(int i=0;i<L;i++) for(int j=i+1;j<L;j++){
    int v1=pool[i],v2=pool[j];
    int g1=2*m+v1, g2=2*m+v2;
    int r1=((v1%m)+m)%m, r2=((v2%m)+m)%m;
    vector<ll> dist(m,INF); dist[0]=0;
    priority_queue<pair<ll,int>,vector<pair<ll,int>>,greater<>> pq; pq.push({0,0});
    while(!pq.empty()){auto [d,u]=pq.top();pq.pop(); if(d!=dist[u])continue;
      int vv=(u+r1)%m; ll nd=d+g1; if(nd<dist[vv]){dist[vv]=nd;pq.push({nd,vv});}
      vv=(u+r2)%m; nd=d+g2; if(nd<dist[vv]){dist[vv]=nd;pq.push({nd,vv});}
    }
    // For each q candidate, top fill c=qm-rho; condition max X = c+m-1 iff dist[rstar]>=c+m-1
    int rstar=tau-1;
    ll Dstar=dist[rstar];
    for(int q=4;q<=QMAX;q++){
      ll c=(ll)q*m-rho;
      if(Dstar < c+m-1) break; // q increasing; once false, larger q false? Dstar fixed, c grows -> break
      // Build X=min(dist, top)
      vector<ll> X(m);
      for(int i=0;i<m;i++){ ll top=c+((i-c)%m+m)%m; X[i]=min(dist[i],top); }
      if(*max_element(X.begin(),X.end())!=c+m-1) continue;
      // decomposable residues: X[i] sum of two nonzero X
      // use map value->res; X distinct values? not necessarily Apéry values distinct yes residues distinct => values distinct.
      unordered_map<ll,int> byval; byval.reserve(m*2);
      for(int i=0;i<m;i++) byval[X[i]]=i;
      vector<char> dec(m,0);
      // O(m^2) too much; for b=2 can generate sums of B? Better decomposable iff X[i] = dist[i] and min length>=2; compute min length Dijkstra too.
      // For simplicity recompute min number B summands via Dijkstra on residues using dist equality? Do second Dijkstra tie-break length.
      // Here approximate: an Apéry element X[i] is primitive below c iff it's one of two generators g1,g2 (or m) and X[i]<c; top-fill primitive iff dist[i]>top.
      // Determine primitive flags directly:
      // residues r1,r2: primitive if X[r]==g (and g<c)
      vector<int> p(q+1,0); p[1]=1; // m
      bool ok=true;
      // collect which residues are decomposable: any i with X[i]=sum of two X nonzero; O(m^2) too slow. Use fact primitive below c only r1,r2; any other below c is decomposable? Since B has only two primitives, all nonzero X below c except g1,g2 are sums of B (because dist=<c and not generator). Yes.
      // Top primitive: dist[i]>c+m-1 (unattained); top decomposable if dist[i]<=max=c+m-1; but then X=dist (could be <c level<q or >=c level q).
      // Below c primitives exactly g1,g2 if X[r1]==g1 and X[r2]==g2; else one may be generated, then p2<2 -> skip.
      if(X[r1]!=g1 || X[r2]!=g2) continue; // keep p2=2
      p[2]=2;
      // all other residues: if dist[i]<=c+m-1 they are decomposable; level=(dist+rho)/m; if level<q -> contributes p[level]? No primitive, so not in p. If level>q impossible dist<=c+m-1=(q+1)m-rho-1 => floor((d+rho)/m)<=q.
      // top-fill primitives: dist[i]>c+m-1 -> X=top, primitive at level q.
      int pqcount=0;
      for(int i=1;i<m;i++){
        if(i==r1||i==r2) continue; // g1,g2 level2 primitives
        if(dist[i]>c+m-1) pqcount++; // top primitive
        // decomposable below or at top: profile p_j unaffected
      }
      if(!ok) continue;
      p[q]=pqcount; // note p[q] top primitives
      // verify p2=2 plus p1=1; all other p 0
      // alpha counts levels of X
      vector<ll> alpha(q+1,0); alpha[0]=1;
      for(int i=1;i<m;i++){int lev=(int)((X[i]+rho)/m); if(lev<=q) alpha[lev]++;}
      int dq=m-p[q];
      ll L=0; for(int i=0;i<q;i++) L+=(ll)(q-i)*alpha[i];
      ll W0=3*L-(ll)q*dq+rho;
      auto it=bestByQ.find(q);
      if(it==bestByQ.end() || W0<get<0>(it->second)) bestByQ[q]={W0,m,rho,v1,v2};
    }
   }
  }
  cerr<<"m="<<m<<" done\n";
 }
 for(auto &kv:bestByQ){int q=kv.first; auto [W0,m,rho,v1,v2]=kv.second; cout<<"q="<<q<<" minW0="<<W0<<" m="<<m<<" rho="<<rho<<" v=["<<v1<<","<<v2<<"]\n";}
}
