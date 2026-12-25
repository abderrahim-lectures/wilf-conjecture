// Exact residue-injection search for 3-variable downsets (integer arithmetic only).
// Usage:
//   ./exact_search inj_wild  data/wild_D4.txt
//   ./exact_search ritm_wild data/wild_D4.txt
// Self-contained: builds candidate triples (a,b,c) mod M with a,b,c nonzero,
// pairwise distinct and gcd(a,b,c,M)=1, modulo the action of units u in (Z/M)^*.
// This is exact: for full-support X (0,e1,e2,e3 in X), injectivity mod M forces
// a,b,c nonzero and pairwise distinct; at the minimal injective modulus M>=|X|
// one necessarily has gcd(a,b,c,M)=1, and unit multiples preserve injectivity.
#include <bits/stdc++.h>
using namespace std;
struct Shape { int m,D,vm,marg; vector<array<int,3>> pts; };

static vector<array<int,3>> read_triples(const string& line, int m) {
  stringstream ss(line); int dummy; ss >> dummy >> dummy >> dummy >> dummy;
  vector<array<int,3>> pts; string tok;
  for (int i=0;i<m;i++) { ss >> tok; int a,b,c; sscanf(tok.c_str(), "%d,%d,%d", &a,&b,&c); pts.push_back({a,b,c}); }
  return pts;
}
static vector<Shape> load(const string& fn) {
  ifstream fin(fn); string line; vector<Shape> out;
  while (getline(fin,line)) if (!line.empty()) {
    stringstream ss(line); Shape s; ss >> s.m >> s.D >> s.vm >> s.marg;
    s.pts = read_triples(line, s.m); out.push_back(s);
  }
  return out;
}
static int MMAX = 90;
static vector<vector<array<int,3>>> build_cand() {
  vector<vector<array<int,3>>> cand(MMAX+1);
  vector<vector<int>> units(MMAX+1);
  for (int M=1;M<=MMAX;M++) for (int u=1;u<M;u++) if (std::gcd(u,M)==1) units[M].push_back(u);
  for (int M=2;M<=MMAX;M++) {
    auto &U=units[M]; auto &C=cand[M];
    for (int a=1;a<M;a++) for (int b=1;b<M;b++) { if (b==a) continue;
      for (int c=1;c<M;c++) { if (c==a||c==b) continue;
        if (std::gcd(std::gcd(a,b), std::gcd(c,M)) != 1) continue;
        array<int,3> cur={a,b,c}, best=cur;
        for (int u:U) { array<int,3> q={(u*a)%M,(u*b)%M,(u*c)%M}; if (q<best) best=q; }
        if (cur==best) C.push_back(cur);
      }
    }
  }
  return cand;
}
static bool find_map(const Shape& s, int M, const vector<array<int,3>>& C, array<int,3>& wit) {
  vector<unsigned char> seen(M);
  for (auto &t : C) {
    fill(seen.begin(), seen.end(), 0); bool good=true;
    for (auto &p : s.pts) {
      int r=(t[0]*p[0]+t[1]*p[1]+t[2]*p[2])%M;
      if (seen[r]) { good=false; break; }
      seen[r]=1;
    }
    if (good) { wit=t; return true; }
  }
  return false;
}
static Shape mk_shape(const vector<array<int,3>>& pts) {
  Shape s; s.m=pts.size(); s.pts=pts; s.D=s.vm=s.marg=0; return s;
}
static bool self_controls(const vector<vector<array<int,3>>>& cand) {
  // positive controls
  vector<Shape> pos;
  { vector<array<int,3>> p; for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<2;k++)p.push_back({i,j,k}); pos.push_back(mk_shape(p)); }
  { vector<array<int,3>> p; int r=3; for(int i=0;i<r;i++)for(int k=0;k<r-i;k++){p.push_back({i,0,k});p.push_back({0,i,k});}
    sort(p.begin(),p.end()); p.erase(unique(p.begin(),p.end()),p.end()); pos.push_back(mk_shape(p)); }
  { vector<array<int,3>> p={{0,0,0},{1,0,0},{2,0,0},{3,0,0},{0,1,0},{0,0,1}}; pos.push_back(mk_shape(p)); }
  for (auto &s: pos) { array<int,3> w; if (!find_map(s,s.m,cand[s.m],w)) return false; }
  // negative control: minimal wild m=13 orbit
  vector<array<int,3>> neg={{0,0,0},{0,0,1},{0,0,2},{0,0,3},{0,1,0},{0,1,1},{0,1,2},{0,2,0},{0,2,1},{0,3,0},{1,0,0},{1,0,1},{1,1,0}};
  Shape sn=mk_shape(neg); array<int,3> w;
  if (find_map(sn,13,cand[13],w)) return false;
  if (!find_map(sn,15,cand[15],w)) return false; // first injective modulus is 15
  return true;
}
int main(int argc, char** argv) {
  if (argc<3) { cerr << "usage: exact_search MODE FILE\n"; return 2; }
  string mode=argv[1], fn=argv[2];
  auto cand=build_cand();
  if (!self_controls(cand)) { cout << "SELF_CONTROL_FAILED\n"; return 1; }
  cout << "SELF_CONTROLS_OK\n";
  auto shapes=load(fn);
  if (mode=="inj_wild") {
    long long found=0;
    for (auto &s: shapes) { array<int,3> w; if (find_map(s,s.m,cand[s.m],w)) { found++; cout << "INJECTIVE m="<<s.m<<" D="<<s.D<<" vm="<<s.vm<<" marg="<<s.marg<<" wit="<<w[0]<<","<<w[1]<<","<<w[2]<<"\n"; } }
    cout << "INJ_SUMMARY checked="<<shapes.size()<<" found="<<found<<"\n";
    return found==0 ? 0 : 1;
  } else if (mode=="ritm_wild") {
    long long viol=0, done=0; map<int,int> hist;
    for (auto &s: shapes) {
      int m0=-1; array<int,3> w;
      for (int M=s.m; M<=MMAX; M++) if (find_map(s,M,cand[M],w)) { m0=M; break; }
      if (m0<0) { cout << "NO_MODULUS m="<<s.m<<" D="<<s.D<<"\n"; return 1; }
      int delta=m0-s.m; hist[delta]++;
      long long lhs=4LL*s.vm + 1LL*delta*s.vm, rhs=2LL*s.D;
      if (lhs<rhs) { viol++; cout << "RITM_VIOLATION m="<<s.m<<" D="<<s.D<<" vm="<<s.vm<<" m0="<<m0<<" lhs="<<lhs<<" rhs="<<rhs<<"\n"; }
      done++;
    }
    cout << "RITM_SUMMARY checked="<<done<<" violations="<<viol<<" max_delta="<<hist.rbegin()->first<<"\n";
    cout << "DELTA_HIST"; for (auto &kv: hist) cout << " " << kv.first << ":" << kv.second; cout << "\n";
    return viol==0 ? 0 : 1;
  }
  cerr << "unknown mode\n"; return 2;
}
