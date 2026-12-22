// Exact integer exhaustive scan for level-1 concentrated semigroups with W<0.
// S = <m, m+Delta> U [c,infty), c = q*m - rho, tau = m-rho,
// Delta subset of [1,tau-1] nonempty.  Exact integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;

struct Inv {
  int m,q,rho,c;
  vector<int> alpha,p;
  long long L,e,W,W0;
  int n;
  bool ok;
};

Inv compute_inv(int m, const vector<int>& Delta, int q, int rho) {
  int c = q*m - rho;
  vector<int> steps;
  for (int d : Delta) steps.push_back((m + d) % m);
  sort(steps.begin(), steps.end());
  steps.erase(unique(steps.begin(), steps.end()), steps.end());
  const long long INF = (1LL<<60);
  vector<long long> dist(m, INF); dist[0] = 0;
  priority_queue<pair<long long,int>, vector<pair<long long,int>>, greater<>> pq;
  pq.push({0,0});
  while (!pq.empty()) {
    auto [d,r] = pq.top(); pq.pop();
    if (d != dist[r]) continue;
    for (int s : steps) {
      int nr = (r + s) % m;
      long long nd = d + s + m;
      if (nd < dist[nr]) { dist[nr] = nd; pq.push({nd,nr}); }
    }
  }
  Inv inv; inv.m=m; inv.q=q; inv.rho=rho; inv.c=c; inv.ok=true;
  vector<long long> w(m);
  for (int r = 0; r < m; r++) {
    long long t = (r + rho) % m;
    w[r] = min(dist[r], (long long)c + t);
  }
  long long mx = *max_element(w.begin(), w.end());
  if (mx != (long long)c + m - 1) { inv.ok=false; return inv; }
  vector<long long> u(m);
  for (int r = 0; r < m; r++) u[r] = (r == 0 ? m : w[r]);
  auto is_prim = [&](long long x) -> bool {
    for (int a = 0; a < m; a++) {
      long long y = u[a];
      if (y >= x) continue;
      long long z = x - y;
      if (z >= w[z % m]) return false;
    }
    return true;
  };
  vector<int> alpha(q+1,0), p(q+1,0);
  alpha[0] = 1;
  for (int r = 0; r < m; r++) {
    long long x = w[r];
    if (x == 0) continue;
    int j = (int)((x + rho) / m);
    bool prim = is_prim(x);
    if (j < q) { alpha[j]++; if (prim) p[j]++; }
    else if (j == q) { if (prim) p[q]++; else alpha[q]++; }
    else { inv.ok=false; return inv; }
  }
  p[1] += 1; // m is primitive in I_1
  for (int j = 2; j < q; j++) if (p[j] != 0) { inv.ok=false; return inv; }
  if (p[1] != (int)Delta.size() + 1) { inv.ok=false; return inv; }
  long long L = 0;
  for (int i = 0; i < q; i++) L += (long long)(q-i)*alpha[i];
  int n = 0; for (int j = 1; j < q; j++) n += p[j];
  int e = 0; for (int j = 1; j <= q; j++) e += p[j];
  if ((long long)accumulate(alpha.begin(), alpha.end(), 0LL) + p[q] != m) { inv.ok=false; return inv; }
  long long W = (long long)e * L - c;
  long long dq = m - p[q];
  long long W0 = (long long)n * L - (long long)q * dq + rho;
  inv.alpha=alpha; inv.p=p; inv.L=L; inv.e=e; inv.W=W; inv.W0=W0; inv.n=n;
  return inv;
}

struct Stats { long long cases=0, wneg=0, weq=0; long long minW=LLONG_MAX; };

int main() {
  Stats s1, s2, s3;
  // Scan 1: m <= 16, q <= 10, all tau, all nonempty Delta
  for (int m = 3; m <= 16; m++)
    for (int tau = 2; tau <= m-1; tau++) {
      int rho = m - tau, T = tau - 1;
      for (int mask = 1; mask < (1 << T); mask++) {
        vector<int> D;
        for (int i = 0; i < T; i++) if (mask >> i & 1) D.push_back(i+1);
        for (int q = 4; q <= 10; q++) {
          Inv inv = compute_inv(m, D, q, rho);
          if (!inv.ok) continue;
          s1.cases++;
          if (inv.W < 0) s1.wneg++;
          if (inv.W == 0) s1.weq++;
          s1.minW = min(s1.minW, inv.W);
        }
      }
    }
  // Scan 2: tau <= 8, rho <= 120, q <= 8
  for (int tau = 2; tau <= 8; tau++) {
    int T = tau - 1;
    for (int mask = 1; mask < (1 << T); mask++) {
      vector<int> D;
      for (int i = 0; i < T; i++) if (mask >> i & 1) D.push_back(i+1);
      for (int rho = 0; rho <= 120; rho++) {
        int m = tau + rho;
        for (int q = 4; q <= 8; q++) {
          Inv inv = compute_inv(m, D, q, rho);
          if (!inv.ok) continue;
          s2.cases++;
          if (inv.W < 0) s2.wneg++;
          if (inv.W == 0) s2.weq++;
          s2.minW = min(s2.minW, inv.W);
        }
      }
    }
  }
  // Scan 3: A=1, m <= 50, q <= 12
  for (int m = 3; m <= 50; m++)
    for (int tau = 2; tau <= m; tau++) {
      int rho = m - tau;
      for (int d = 1; d < tau; d++) {
        vector<int> D = {d};
        for (int q = 4; q <= 12; q++) {
          Inv inv = compute_inv(m, D, q, rho);
          if (!inv.ok) continue;
          s3.cases++;
          if (inv.W < 0) s3.wneg++;
          if (inv.W == 0) s3.weq++;
          s3.minW = min(s3.minW, inv.W);
        }
      }
    }
  cout << "SCAN1 m<=16,q<=10: cases=" << s1.cases << " wneg=" << s1.wneg
       << " weq=" << s1.weq << " minW=" << s1.minW << "\n";
  cout << "SCAN2 tau<=8,rho<=120,q<=8: cases=" << s2.cases << " wneg=" << s2.wneg
       << " weq=" << s2.weq << " minW=" << s2.minW << "\n";
  cout << "SCAN3 A=1,m<=50,q<=12: cases=" << s3.cases << " wneg=" << s3.wneg
       << " weq=" << s3.weq << " minW=" << s3.minW << "\n";
  bool ok = (s1.wneg==0 && s2.wneg==0 && s3.wneg==0);
  ok = ok && (s1.cases==6665) && (s2.cases==16086) && (s2.weq==7) && (s2.minW==0)
          && (s3.cases==152005) && (s3.minW==0);
  cout << (ok ? "EXHAUSTIVE SCAN OK" : "EXHAUSTIVE SCAN MISMATCH") << "\n";
  return ok ? 0 : 1;
}
