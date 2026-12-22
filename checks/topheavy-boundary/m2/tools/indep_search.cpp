// Independent exact level-freezing search for a signature list (q, m, rho, alpha, p, alpha_q, p_q).
// Written from the level-freezing lemma (Lemmas 2.1-2.3 of results/topheavy-beyond.md):
//   level-1 primitives are chosen among residues 1..m-1-rho;
//   at level lev, after closure of primitives of levels < lev, the number of residues
//   whose current distance has level exactly lev must equal alpha_lev - p_lev;
//   the level-lev primitives are any p_lev residues whose current level is > lev
//   (for lev=1 restricted to residues <= m-1-rho).
// At the leaf we require dist[r*] > c-1 and #top == p_q.
// All arithmetic is exact integer (int64 / int).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using ll = long long;

static const int INF = 30000;
static const int MAXM = 256;
static const int MAXQ = 12;

struct Search {
    int q, m, rho, rstar, c, maxv;
    int al[MAXQ], pn[MAXQ], pq, aq;
    ll nodes = 0, leaves = 0, valid = 0, found = 0;
    int tailv[MAXM];
    int dist0[MAXM];

    void addPrim(const int *oldd, int *nd, int b, int rb) {
        int K = min(m - 1, maxv / b);
        for (int s = 0; s < m; s++) {
            int best = oldd[s];
            int cur = s;
            for (int k = 1; k <= K; k++) {
                cur -= rb;
                if (cur < 0) cur += m;
                int ov = oldd[cur];
                if (ov < INF) {
                    int val = ov + k * b;
                    if (val < best) best = val;
                }
            }
            if (best > maxv) best = INF;
            nd[s] = best;
        }
    }

    int countTop(const int *d) const {
        int cnt = 0;
        for (int r = 1; r < m; r++)
            if (d[r] > tailv[r]) cnt++;
        return cnt;
    }

    int maxDecBound(int lev, int remainingAtLev) const {
        // safe upper bound on decrease of countTop from remaining primitives
        int bound = 0;
        for (int l = lev; l < q; l++) {
            int cnt = (l == lev ? remainingAtLev : pn[l]);
            if (cnt == 0) continue;
            int B = 1;
            int jmax = min(q, q - l + 1);
            for (int j = 1; j <= jmax; j++) {
                B += (j < q ? al[j] : (aq + pq));
            }
            bound += cnt * B;
        }
        return bound;
    }

    void leaf(const int *d) {
        leaves++;
        if (d[rstar] <= c - 1) return;
        int top = 0;
        for (int r = 1; r < m; r++)
            if (d[r] > tailv[r]) top++;
        if (top != pq) return;
        valid++;
        int L = q;
        for (int j = 1; j < q; j++) L += (q - j) * al[j];
        int e = 1 + pq;
        for (int j = 1; j < q; j++) e += pn[j];
        int W = e * L - c;
        if (W < 0) {
            found++;
            if (found <= 3)
                cout << "COUNTEREXAMPLE q=" << q << " m=" << m << " rho=" << rho
                     << " c=" << c << " e=" << e << " L=" << L << " W=" << W << "\n";
        }
    }

    void choose(int lev, const vector<int> &cand, int idx, int left, const int *d) {
        if (left == 0) { dfs(lev + 1, d); return; }
        if ((int)cand.size() - idx < left) return;
        if ((int)cand.size() - idx > left)
            choose(lev, cand, idx + 1, left, d);
        nodes++;
        int r = cand[idx];
        int t = (r <= rstar) ? r : r - m;
        int b = lev * m + t;
        int nd[MAXM];
        addPrim(d, nd, b, r);
        int tc = countTop(nd);
        if (tc < pq) return;
        if (tc - pq > maxDecBound(lev, left - 1)) return;
        choose(lev, cand, idx + 1, left - 1, nd);
    }

    void dfs(int lev, const int *d) {
        if (lev == q) { leaf(d); return; }
        int tc = countTop(d);
        if (tc < pq) return;
        if (tc - pq > maxDecBound(lev, pn[lev])) return;
        int base = 0;
        vector<int> cand;
        for (int r = 1; r < m; r++) {
            int x;
            if (d[r] < INF) {
                x = (d[r] + rho) / m;
                if (x < 1) x = 1;
                if (x > q + 1) x = q + 1;
            } else x = q + 1;
            if (x == lev) base++;
            if (x > lev && (lev > 1 || r <= rstar)) cand.push_back(r);
        }
        int want = al[lev] - pn[lev];
        if (base != want) return;
        int need = pn[lev];
        if (need == 0) { dfs(lev + 1, d); return; }
        if (need > (int)cand.size()) return;
        choose(lev, cand, 0, need, d);
    }

    void runRow(const vector<int> &v, int id) {
        int idx = 1;
        for (int i = 1; i <= q - 1; i++) al[i] = v[idx++];
        for (int i = 2; i <= q - 1; i++) pn[i] = v[idx++];
        int n = v[idx++], D = v[idx++], delta = v[idx++];
        aq = v[idx++]; pq = v[idx++]; m = v[idx++];
        int e = v[idx++]; rho = v[idx++];
        (void)D; (void)delta; (void)n; (void)e;
        // p_1 = alpha_1 + 1?  In the row format p_1 is not stored; p_1-1=alpha_1,
        // so pn[1] = al[1] (number of level-1 small primitives besides m).
        pn[1] = al[1];
        rstar = m - 1 - rho;
        c = q * m - rho;
        maxv = c + m - 1;
        if (m >= MAXM) { cerr << "m too large\n"; exit(1); }
        for (int r = 0; r < m; r++) {
            int64_t t = c + (((r - c) % m) + m) % m;
            tailv[r] = (int)t;
        }
        tailv[0] = 0;
        for (int r = 0; r < m; r++) dist0[r] = INF;
        dist0[0] = 0;
        nodes = leaves = valid = found = 0;
        dfs(1, dist0);
    }
};

int main(int argc, char **argv) {
    if (argc < 3) { cerr << "usage: q file [maxrows]\n"; return 1; }
    int q = atoi(argv[1]);
    ifstream fin(argv[2]);
    int maxrows = (argc >= 4 ? atoi(argv[3]) : 0);
    vector<vector<int>> rows;
    set<vector<int>> seen;
    string line;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        stringstream ss(line);
        vector<int> v; int x;
        while (ss >> x) v.push_back(x);
        if ((int)v.size() < 2 * q + 6) continue;
        // dedup on full signature (m, rho, alphas, p2.., aq, pq)
        vector<int> key;
        key.push_back(v[2 * q + 3]); // m
        key.push_back(v[2 * q + 5]); // rho
        for (int i = 1; i <= q - 1; i++) key.push_back(v[i]);
        for (int i = 2; i <= q - 1; i++) key.push_back(v[i + q - 2]);
        key.push_back(v[2 * q + 1]); // aq
        key.push_back(v[2 * q + 2]); // pq
        if (seen.count(key)) continue;
        seen.insert(key);
        rows.push_back(v);
    }
    if (maxrows > 0 && (int)rows.size() > maxrows) rows.resize(maxrows);
    ll tn = 0, tl = 0, tv = 0, tf = 0;
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:tn,tl,tv,tf)
    for (int i = 0; i < (int)rows.size(); i++) {
        Search S; S.q = q;
        S.runRow(rows[i], i);
        tn += S.nodes; tl += S.leaves; tv += S.valid; tf += S.found;
        if (S.valid > 0 || S.found > 0) {
            #pragma omp critical
            cout << "ROW " << i << " m=" << S.m << " rho=" << S.rho
                 << " nodes=" << S.nodes << " leaves=" << S.leaves
                 << " valid=" << S.valid << " found=" << S.found << "\n";
        }
    }
    double t1 = omp_get_wtime();
    cout << "DONE q=" << q << " rows=" << rows.size()
         << " nodes=" << tn << " leaves=" << tl
         << " valid=" << tv << " found=" << tf
         << " time=" << fixed << setprecision(1) << (t1 - t0) << "s\n";
    return 0;
}
