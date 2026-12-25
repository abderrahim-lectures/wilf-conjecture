// Randomized/exhaustive structured search for counterexamples to e*vm >= 2D.
// Exact integer Apéry/Kunz invariants; greedy matching lower bound screens safe cases.
// Any risky case is emitted for independent exact Python/networkx verification.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;

struct CaseOut {
  ll m; int p; bool special; int D,e,active,loops; int vm_lb; ll margin_lb;
  vector<ll> gens; vector<int> k;
};

void evaluate(ll m, vector<ll> gens, bool print_all, vector<CaseOut>& risky) {
  int mm=(int)m;
  // gens[0] = m; gens[1..p] positive generators
  vector<ll> dist(mm, LLONG_MAX/4); dist[0]=0;
  priority_queue<pair<ll,int>, vector<pair<ll,int>>, greater<pair<ll,int>>> pq;
  pq.push({0,0});
  while(!pq.empty()){
    auto [d,r]=pq.top(); pq.pop(); if(d!=dist[r]) continue;
    for(size_t t=1;t<gens.size();t++){
      ll g=gens[t]; int nr=(int)((r+g)%m); ll nd=d+g;
      if(nd<dist[nr]){ dist[nr]=nd; pq.push({nd,nr}); }
    }
  }
  vector<ll> maxw; for(int r=1;r<mm;r++) maxw.push_back(dist[r]);
  ll mx=*max_element(maxw.begin(),maxw.end());
  ll c=mx-m+1; ll q=(c+m-1)/m; ll rho=q*m-c;
  int p=(int)gens.size()-1;
  vector<int> k(mm,0); for(int r=1;r<mm;r++) k[r]=(int)((dist[r]-r)/m);
  bool special=(k[mm-1]==*max_element(k.begin()+1,k.end()));
  // Sorted values and index not needed: dist[r] is the unique Apéry value in residue r.
  vector<char> dec(mm,0), active(mm,0), loop(mm,0);
  vector<pair<int,int>> trueedges;
  // O(m^2) pair scan (m up to few hundred); equality with dist[(i+j)%m] is exact.
  for(int i=1;i<mm;i++) for(int j=i;j<mm;j++){
    int rt=i+j; if(rt>=mm) rt-=mm; if(rt==0) continue;
    if(dist[rt] != dist[i]+dist[j]) continue;
    dec[rt]=1; active[i]=active[j]=1; if(i==j) loop[i]=1;
    else trueedges.push_back({i,j});
  }
  int D=0; for(int r=1;r<mm;r++) D+=dec[r];
  int e=mm-D; int lam=0; vector<int> orig; vector<int> vid(mm,-1);
  for(int r=1;r<mm;r++){ if(active[r]){vid[r]=orig.size(); orig.push_back(r);} if(loop[r]) lam++; }
  int V=orig.size();
  // greedy max-weight matching: weights 2 for nonloop-nonloop, 1 otherwise; only weights>0
  vector<tuple<int,int,int>> te; // w, a, b
  for(auto [ri,rj]: trueedges){
    int wt=(loop[ri]?0:1)+(loop[rj]?0:1);
    if(wt>0) te.push_back({wt, vid[ri], vid[rj]});
  }
  sort(te.rbegin(), te.rend());
  vector<char> used(V,0); int gain=0;
  for(auto [wt,a,b]: te) if(!used[a]&&!used[b]){ used[a]=used[b]=1; gain+=wt; }
  int vm_lb=lam+gain;
  ll margin_lb=1LL*e*vm_lb-2LL*D;
  if(print_all || margin_lb<0){
    CaseOut co; co.m=m; co.p=p; co.special=special; co.D=D; co.e=e; co.active=V; co.loops=lam; co.vm_lb=vm_lb; co.margin_lb=margin_lb; co.gens=gens; co.k=k;
    risky.push_back(co);
    if(margin_lb<0){
      cerr<<"RISKY m="<<m<<" special="<<special<<" e="<<e<<" D="<<D<<" V="<<V<<" lam="<<lam<<" vm_lb="<<vm_lb<<" marg_lb="<<margin_lb<<" gens";
      for(auto g:gens) cerr<<" "<<g; cerr<<"\n";
    }
  }
}

int main(int argc,char**argv){
  // modes: exhaustive_p2 m rmax kmax ; random_p m trials seed rmax kmax pmax
  string mode=argc>1?argv[1]:"";
  if(mode=="exhaustive_p2"){
    int m=stoi(argv[2]), K=stoi(argv[3]);
    long long cnt=0; vector<CaseOut> risky;
    for(int a=1;a<m;a++) for(int b=a+1;b<m;b++){
      if(std::gcd(std::gcd(a,b),m)!=1) continue;
      for(int ka=1;ka<=K;ka++) for(int kb=1;kb<=K;kb++){
        vector<ll> gens={ (ll)m, (ll)a+(ll)m*ka, (ll)b+(ll)m*kb };
        evaluate(m,gens,false,risky); cnt++;
      }
    }
    cerr<<"DONE exhaustive_p2 m="<<m<<" K="<<K<<" cnt="<<cnt<<" risky="<<risky.size()<<"\n";
  } else if(mode=="random_p"){
    int trials=stoi(argv[2]); int seed=stoi(argv[3]); int rmax=stoi(argv[4]); int Kmax=stoi(argv[5]); int Pmax=stoi(argv[6]);
    mt19937_64 rng(seed); vector<CaseOut> risky; long long cnt=0;
    for(int t=0;t<trials;t++){
      int m=(rng()% (rmax-5+1))+6; int p=(rng()%Pmax)+1;
      if(p>=m) p=m-1;
      vector<ll> gens; gens.push_back(m);
      vector<int> usedres(m,0);
      for(int i=0;i<p;i++){
        int r; do {r=1+rng()%(m-1);} while(usedres[r]); usedres[r]=1;
        int kk=1+rng()%Kmax;
        gens.push_back((ll)r+(ll)m*kk);
      }
      // ensure gcd with m of residues =1
      int g=m; for(int i=1;i<(int)gens.size();i++) g=std::gcd(g,(int)(gens[i]%m));
      if(g!=1) {t--; continue;}
      evaluate(m,gens,false,risky); cnt++;
    }
    cerr<<"DONE random trials="<<trials<<" seed="<<seed<<" rmax="<<rmax<<" Kmax="<<Kmax<<" Pmax="<<Pmax<<" cnt="<<cnt<<" risky="<<risky.size()<<"\n";
  } else if(mode=="exhaustive_triples"){
    int m=stoi(argv[2]); int k1=stoi(argv[3]), k2=stoi(argv[4]), k3=stoi(argv[5]);
    long long cnt=0; vector<CaseOut> risky;
    for(int a=1;a<m;a++) for(int b=a+1;b<m;b++) for(int c=b+1;c<m;c++){
      if(std::gcd(std::gcd(std::gcd(a,b),c),m)!=1) continue;
      vector<ll> gens={ (ll)m, (ll)a+(ll)m*k1, (ll)b+(ll)m*k2, (ll)c+(ll)m*k3 };
      evaluate(m,gens,false,risky); cnt++;
    }
    cerr<<"DONE exhaustive_triples m="<<m<<" k="<<k1<<","<<k2<<","<<k3<<" cnt="<<cnt<<" risky="<<risky.size()<<"\n";
  } else if(mode=="list"){
    // read lines: m g1 ... gp from stdin
    ll m; while(cin>>m){ vector<ll> gs; ll x; while(cin.peek()!='\n' && cin>>x) gs.push_back(x); vector<ll> gens={m}; for(auto x:gs) gens.push_back(x); vector<CaseOut> r; evaluate(m,gens,true,r); for(auto&c:r){ cout<<"CASE m="<<c.m<<" special="<<c.special<<" e="<<c.e<<" D="<<c.D<<" V="<<c.active<<" lam="<<c.loops<<" vm_lb="<<c.vm_lb<<" marg_lb="<<c.margin_lb; } cout<<"\n"; }
  }
  return 0;
}
