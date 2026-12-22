// Independent exhaustive enumeration of ALL valid Kunz vectors with multiplicity m
// and 1 <= k_r <= q, max k_r = q (so q = ceil(c/m)), over 3<=m<=MAXM, 2<=q<=MAXQ.
// All invariants are recomputed directly from the Apery set w_r = r + m k_r.
// Exact integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;

int m_, q_;
int kvec[64];
ll total = 0, inreg = 0, viol = 0, eq = 0, eqCount = 0;
ll minF = LLONG_MAX, minFreg = LLONG_MAX;
ll byT[32], minByT[32], byTreg[32], minByTreg[32];

void evalKunz() {
  int m = m_, q = q_;
  int rmax = 0;
  for (int r = 1; r < m; r++) if (kvec[r] == q) rmax = r;
  if (rmax == 0) return;
  int rho = m - 1 - rmax;
  int w[64], maxw = 0;
  for (int r = 1; r < m; r++) { w[r] = r + m * kvec[r]; maxw = max(maxw, w[r]); }
  int c = maxw - m + 1;
  if (c != q * m - rho) { fprintf(stderr, "c mismatch\n"); exit(1); }
  bool dec[64] = {false};
  for (int i = 1; i < m; i++)
    for (int j = i; j < m; j++) {
      int ss = w[i] + w[j];
      int r = ss % m;
      if (r != 0 && ss == w[r]) dec[r] = true;
    }
  int T = 0, al = 0, pq = 0, n = 1, e = 1;
  for (int r = 1; r < m; r++) {
    int lev = (w[r] + rho) / m;
    if (lev == q) { if (dec[r]) al++; else pq++; }
    else if (!dec[r]) n++;
    if (!dec[r]) e++;
    if (dec[r] && lev < q) T++;
  }
  int s = m - e;
  if (T + al != s) { fprintf(stderr, "T+alpha != s\n"); exit(1); }
  ll sumk = 0;
  for (int r = 1; r < m; r++) sumk += kvec[r];
  int ell = c - (int)sumk;
  int Delta = ell - q;
  ll W0 = 1LL * n * ell - 1LL * q * (m - pq) + rho;
  ll F = W0 + pq;
  if (F != W0 + pq || W0 != 1LL * n * Delta - 1LL * q * s + rho ||
      W0 + 1LL * pq * Delta != 1LL * e * ell - c) {
    fprintf(stderr, "identity fail\n"); exit(1);
  }
  if (pq < 0) { fprintf(stderr, "pq negative\n"); exit(1); }
  total++;
  if (F == 0) {
    eqCount++;
    if (!(e == 2 && pq == 0 && m >= 3)) {
      fprintf(stderr, "NONSTD_EQ m=%d q=%d e=%d pq=%d F=%lld\n", m, q, e, pq, F);
    }
  }
  if (T < 32) { byT[T]++; if (F < minByT[T]) minByT[T] = F; }
  if (F < minF) minF = F;
  bool reg = (q >= 4 && n >= 3 && s >= 2 && n < s);
  if (reg) {
    inreg++;
    if (F < minFreg) minFreg = F;
    if (F < 0) viol++;
    if (F == 0) eq++;
    if (T < 32) { byTreg[T]++; if (F < minByTreg[T]) minByTreg[T] = F; }
  }
}

void dfs(int r) {
  int m = m_, q = q_;
  if (r == m) {
    bool hasq = false;
    for (int i = 1; i < m; i++) if (kvec[i] == q) hasq = true;
    if (hasq) evalKunz();
    return;
  }
  int lb = 1, ub = q;
  // Constraints with summand r and an already assigned j<r whose target t<r:
  // k_t <= k_r + k_j + carry  =>  k_r >= k_t - k_j - carry.
  for (int j = 1; j < r; j++) {
    int su = r + j;
    int carry = su >= m ? 1 : 0;
    int t = su >= m ? su - m : su;
    if (t == 0) continue;
    if (t < r) lb = max(lb, kvec[t] - kvec[j] - carry);
  }
  { // loop (r,r)
    int su = 2 * r;
    int carry = su >= m ? 1 : 0;
    int t = su >= m ? su - m : su;
    if (t != 0 && t < r) lb = max(lb, (kvec[t] - carry + 1) / 2);
  }
  // Constraints whose target is r and both summands are already assigned (<r).
  for (int i = 1; i < r; i++)
    for (int j = i; j < r; j++) {
      int su = i + j;
      int carry = su >= m ? 1 : 0;
      int t = su >= m ? su - m : su;
      if (t == r) ub = min(ub, kvec[i] + kvec[j] + carry);
    }
  lb = max(lb, 1);
  ub = min(ub, q);
  for (int v = lb; v <= ub; v++) { kvec[r] = v; dfs(r + 1); }
}

int main(int argc, char **argv) {
  int MAXM = argc > 1 ? atoi(argv[1]) : 9;
  int MAXQ = argc > 2 ? atoi(argv[2]) : 6;
  for (int t = 0; t < 32; t++) {
    byT[t] = byTreg[t] = 0;
    minByT[t] = minByTreg[t] = LLONG_MAX;
  }
  for (int m = 3; m <= MAXM; m++)
    for (int q = 2; q <= MAXQ; q++) { m_ = m; q_ = q; dfs(1); }
  cout << "ALLKUNZ m<=" << MAXM << " q<=" << MAXQ
       << " total=" << total << " region=" << inreg << " viol=" << viol
       << " eq=" << eq << " minF=" << minF << " minFreg=" << minFreg
       << " eqCount=" << eqCount << "\n";
  cout << "byT:";
  for (int t = 0; t < 12; t++) if (byT[t]) cout << " T" << t << ":" << byT[t] << "/min" << minByT[t];
  cout << "\nbyTreg:";
  for (int t = 0; t < 12; t++) if (byTreg[t]) cout << " T" << t << ":" << byTreg[t] << "/min" << minByTreg[t];
  cout << "\n";
  return 0;
}
