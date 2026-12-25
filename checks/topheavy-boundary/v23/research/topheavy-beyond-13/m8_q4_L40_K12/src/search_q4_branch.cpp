// Exact level-freezing search for top-heavy minimal-depth signatures.
// Derived from the accepted unpruned indep_search.cpp (smxy17cya/m2) and the
// sound future-multiset coverage pruning of search_v7.cpp (smxy17cya/m1).
// Exact integer arithmetic only.
//
// Usage: search_q4 <q> <mode> <start> <end> <sigfile>
//   mode 0 = unpruned level-freezing DFS
//   mode 1 = exact future-multiset coverage pruning
// Rows are 0-indexed input lines; [start,end) is processed.  Each row prints
// ROW <global_index> nodes=... leaves=... valid=... found=... .
#include <bits/stdc++.h>
using namespace std;
using ll = long long;

static const int INF = 1000000000;
static const int MAXM = 256;
static const int MAXQ = 12;

struct Search {
    int q = 0, m = 0, rho = 0, rstar = 0, c = 0, maxv = 0, mode = 0;
    int al[MAXQ]{}, pn[MAXQ]{}, pq = 0, aq = 0, branch_r = -1;
    ll nodes = 0, leaves = 0, valid = 0, found = 0;
    vector<int> tailv, dist0;

    // repTab[lev][left][B] = number of multisets of future primitives
    // (left remaining at level lev, pn[l] at each l>lev, l<q) with total
    // lower-bound cost <= B.  Counts are saturated to avoid overflow; for
    // q=4 and m<=86 they are tiny.
    vector<vector<vector<ll>>> repTab;

    static ll combRep(int n, int k) {
        if (k == 0) return 1;
        if (n <= 0) return 0;
        __int128 r = 1;
        for (int i = 1; i <= k; i++) {
            r = r * (n + i - 1) / i;
            if (r > (__int128)4e18) return (ll)4e18;
        }
        return (ll)r;
    }

    void repAccum(int lvlNow, int lev, int cost, ll ways,
                  vector<ll> &diff, const int *bmin) {
        if (lvlNow == q) {
            diff[cost] += ways;
            if (diff[cost] > (ll)4e18) diff[cost] = (ll)4e18;
            diff[maxv + 1] -= ways;
            if (diff[maxv + 1] < -(ll)4e18) diff[maxv + 1] = -(ll)4e18;
            return;
        }
        int slots = (lvlNow == lev ? 0 : pn[lvlNow]);
        int maxc = maxv / bmin[lvlNow];
        for (int c = 0; c <= maxc; c++) {
            ll w = combRep(slots, c);
            if (w == 0) continue;
            int nc = cost + c * bmin[lvlNow];
            if (nc > maxv) break;
            repAccum(lvlNow + 1, lev, nc, ways * w, diff, bmin);
        }
    }

    void buildRepTables() {
        int bmin[MAXQ]{};
        bmin[1] = m + 1;
        for (int l = 2; l < q; l++) bmin[l] = l * m - rho;
        repTab.assign(q, {});
        for (int lev = 1; lev < q; lev++) {
            repTab[lev].assign(pn[lev] + 1, vector<ll>(maxv + 1, 0));
            for (int left = 0; left <= pn[lev]; left++) {
                vector<ll> diff(maxv + 2, 0);
                int maxc = maxv / bmin[lev];
                for (int c = 0; c <= maxc; c++) {
                    ll w = combRep(left, c);
                    if (w == 0) continue;
                    int nc = c * bmin[lev];
                    if (nc > maxv) break;
                    repAccum(lev + 1, lev, nc, w, diff, bmin);
                }
                ll run = 0;
                for (int B = 0; B <= maxv; B++) {
                    run += diff[B];
                    repTab[lev][left][B] = run;
                }
            }
        }
    }

    ll coverageRepBound(const int *d, int lev, int left) const {
        if (lev >= q) return m - 1;
        if (left < 0) left = 0;
        if (left >= (int)repTab[lev].size())
            left = (int)repTab[lev].size() - 1;
        const auto &tab = repTab[lev][left];
        ll tot = 0;
        for (int s = 0; s < m; s++) {
            int ds = d[s];
            if (ds >= INF || ds > maxv) continue;
            tot += tab[maxv - ds];
            if (tot > (ll)4e18 / 2) { tot = (ll)4e18 / 2; break; }
        }
        if (tot > 0) tot--;  // residue 0 via (s=0, empty multiset)
        if (tot > m - 1) tot = m - 1;
        return tot;
    }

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
        if (W < 0) found++;
    }

    void choose(int lev, const vector<int> &cand, int idx, int left,
                const int *d) {
        if (mode == 1 && coverageRepBound(d, lev, left) < (m - 1) - pq)
            return;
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
        choose(lev, cand, idx + 1, left - 1, nd);
    }

    void dfs(int lev, const int *d) {
        if (lev == q) { leaf(d); return; }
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

    void runRow(const vector<int> &v, int mode_) {
        mode = mode_;
        int idx = 1;
        for (int i = 1; i <= q - 1; i++) al[i] = v[idx++];
        for (int i = 2; i <= q - 1; i++) pn[i] = v[idx++];
        int n = v[idx++], D = v[idx++], delta = v[idx++];
        aq = v[idx++]; pq = v[idx++]; m = v[idx++];
        int e = v[idx++]; rho = v[idx++];
        (void)n; (void)D; (void)delta; (void)aq; (void)e;
        pn[1] = al[1];  // p_1 = alpha_1 + 1; m is the omitted residue-0 primitive
        rstar = m - 1 - rho;
        c = q * m - rho;
        maxv = c + m - 1;
        if (q >= MAXQ || m >= MAXM || m <= 0 || rstar < 0) {
            cerr << "row parameter out of range\n"; exit(2);
        }
        tailv.assign(m, 0);
        for (int r = 0; r < m; r++) {
            int64_t t = c + (((r - c) % m) + m) % m;
            tailv[r] = (int)t;
        }
        tailv[0] = 0;
        dist0.assign(m, INF);
        dist0[0] = 0;
        nodes = leaves = valid = found = 0;
        if (mode == 1) buildRepTables();
        if (al[1] != 1) { cerr << "branch runner requires alpha_1=1\n"; exit(2); }
        if (mode == 1 && coverageRepBound(dist0.data(), 1, 1) < (m - 1) - pq) {
            // whole level-1 choose is pruned: zero nodes
        } else {
            if (branch_r < 1 || branch_r > rstar) { cerr << "branch_r out of range\n"; exit(2); }
            nodes = 1;
            int nd[MAXM];
            addPrim(dist0.data(), nd, m + branch_r, branch_r);
            dfs(2, nd);
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 6) {
        cerr << "usage: search_q4_branch <q> <mode> <row_index> <branch_r> <sigfile>\n";
        return 1;
    }
    int q = atoi(argv[1]);
    int mode = atoi(argv[2]);
    int row_index = atoi(argv[3]);
    int branch_r = atoi(argv[4]);
    if (mode != 0 && mode != 1) { cerr << "bad mode\n"; return 1; }
    ifstream fin(argv[5]);
    if (!fin) { cerr << "cannot open " << argv[5] << "\n"; return 1; }
    vector<vector<int>> rows;
    string line;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        stringstream ss(line);
        vector<int> v; int x;
        while (ss >> x) v.push_back(x);
        if ((int)v.size() != 2 * q + 8) { cerr << "bad row length\n"; return 1; }
        rows.push_back(v);
    }
    if (row_index < 0 || row_index >= (int)rows.size()) { cerr << "bad row index\n"; return 1; }
    Search S;
    S.q = q;
    S.branch_r = branch_r;
    S.runRow(rows[row_index], mode);
    cout << "BRANCH row=" << row_index << " r=" << branch_r
         << " nodes=" << S.nodes
         << " leaves=" << S.leaves << " valid=" << S.valid
         << " found=" << S.found << "\n";
    return 0;
}
