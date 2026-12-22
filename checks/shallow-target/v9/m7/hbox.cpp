// Exact profile/Kunz box search for |H|=h (deficit support size h).
// Enumerates all valid Kunz vectors with 4<=q<=MAXQ, 4<=m<=MAXM, fixed h:
// H subset of residues excluding r0=m-1-rho, deficits 1<=d_r<=b_r-1, and checks
// Kunz validity via the exact pair inequality d_i+d_j-d_target <= C_ij with
// C_ij = b_i+b_j-b_target+carry. Decomposability is exact equality.
// Exact integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
using ll = long long;

int Hval, MAXM, MAXQ;
ll leaves = 0, valid = 0, region = 0, neg = 0, eq = 0, low = 0;
ll minF = LLONG_MAX;
struct Ex { int m, q, rho, h, T, al, n, s, pq; ll F; vector<pair<int,int>> hd; };
vector<Ex> exs;

int main(int argc, char **argv) {
  Hval = argc > 1 ? atoi(argv[1]) : 4;
  MAXM = argc > 2 ? atoi(argv[2]) : 11;
  MAXQ = argc > 3 ? atoi(argv[3]) : 6;
  ll thresh = argc > 4 ? atoll(argv[4]) : 3;
  int h = Hval;
  for (int m = 4; m <= MAXM; m++)
    for (int rho = 0; rho <= m - 2; rho++) {
      int M0 = m - 1 - rho;
      for (int q = 4; q <= MAXQ; q++) {
        vector<int> res;
        for (int r = 1; r < m; r++) if (r != M0) res.push_back(r);
        if ((int)res.size() < h) continue;
        vector<int> idx(h);
        function<void(int,int)> recH = [&](int pos, int start) {
          if (pos == h) {
            int H[16], b[16], dmax[16];
            for (int i = 0; i < h; i++) {
              H[i] = res[idx[i]];
              b[i] = (H[i] < M0 ? q : q - 1); // H[i] != M0
              dmax[i] = b[i] - 1;
            }
            int Cij[16][16], tr[16][16], tgt[16][16];
            for (int i = 0; i < h; i++)
              for (int j = i; j < h; j++) {
                int su = H[i] + H[j];
                int carry = su >= m ? 1 : 0;
                int r = su >= m ? su - m : su;
                tr[i][j] = r;
                if (r == 0) { Cij[i][j] = INT_MAX; tgt[i][j] = -2; continue; }
                int bt = (r < M0 ? q : (r == M0 ? q : q - 1));
                Cij[i][j] = b[i] + b[j] - bt + carry;
                int ti = -1;
                for (int t = 0; t < h; t++) if (H[t] == r) ti = t;
                tgt[i][j] = ti;
              }
            int d[16];
            function<void(int)> recD = [&](int pos) {
              if (pos == h) {
                leaves++;
                bool decPos[16] = {false};
                bool decZero[256] = {false};
                for (int i = 0; i < h; i++)
                  for (int j = i; j < h; j++) {
                    if (tr[i][j] == 0) continue;
                    int ti = tgt[i][j];
                    int dt = (ti >= 0 ? d[ti] : 0);
                    int val = d[i] + d[j] - dt;
                    if (val > Cij[i][j]) return;
                    if (val == Cij[i][j]) {
                      if (ti >= 0) decPos[ti] = true;
                      else decZero[tr[i][j]] = true;
                    }
                  }
                int T = 0, al = 0;
                for (int i = 0; i < h; i++) if (decPos[i]) T++;
                for (int r = 1; r < m; r++) if (decZero[r]) al++;
                int pq = m - 1 - h - al;
                int n = 1 + h - T;
                int ss = T + al;
                int Delta = 0;
                for (int i = 0; i < h; i++) Delta += d[i];
                ll F = 1LL * n * Delta - 1LL * q * ss + rho + pq;
                valid++;
                bool inreg = (n >= 3 && ss >= 2 && n < ss && pq >= 0 && T <= h - 2);
                if (inreg) {
                  region++;
                  if (F < minF) minF = F;
                  if (F < 0) neg++;
                  if (F == 0) eq++;
                  if (F <= thresh) {
                    low++;
                    if (exs.size() < 100) {
                      Ex e; e.m = m; e.q = q; e.rho = rho; e.h = h;
                      e.T = T; e.al = al; e.n = n; e.s = ss; e.pq = pq; e.F = F;
                      for (int i = 0; i < h; i++) e.hd.push_back({H[i], d[i]});
                      exs.push_back(e);
                    }
                  }
                }
                return;
              }
              int maxd = dmax[pos];
              for (int v = 1; v <= maxd; v++) {
                d[pos] = v;
                bool ok = true;
                // Check every pair whose endpoints are assigned (both <= pos).
                for (int i = 0; i <= pos && ok; i++)
                  for (int j = i; j <= pos && ok; j++) {
                    if (tr[i][j] == 0) continue;
                    int ti = tgt[i][j];
                    if (ti >= 0 && ti > pos) {
                      int req = d[i] + d[j] - Cij[i][j];
                      if (req > dmax[ti]) ok = false;
                    } else if (ti >= 0) {
                      if (d[i] + d[j] - d[ti] > Cij[i][j]) ok = false;
                    } else {
                      if (d[i] + d[j] > Cij[i][j]) ok = false;
                    }
                  }
                if (ok) recD(pos + 1);
              }
            };
            recD(0);
            return;
          }
          for (int s = start; s < (int)res.size(); s++) { idx[pos] = s; recH(pos + 1, s + 1); }
        };
        recH(0, 0);
      }
    }
  cout << "h=" << Hval << " m<=" << MAXM << " q<=" << MAXQ
       << " leaves=" << leaves << " valid=" << valid << " region=" << region
       << " neg=" << neg << " eq=" << eq << " F<=" << thresh << ":" << low
       << " minF=" << minF << "\n";
  for (auto &e : exs) {
    cout << "ROW m=" << e.m << " q=" << e.q << " rho=" << e.rho << " H/d=";
    for (auto &p : e.hd) cout << p.first << ":" << p.second << ",";
    cout << " T=" << e.T << " al=" << e.al << " n=" << e.n << " s=" << e.s
         << " pq=" << e.pq << " F=" << e.F << "\n";
  }
  return 0;
}
