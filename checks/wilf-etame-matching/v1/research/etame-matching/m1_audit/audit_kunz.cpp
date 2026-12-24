// Independent audit reimplementation for the Kunz-box enumeration of hypothesis (star)
// e*vm(G(S)) >= 2*|X \cap D|.
// Differences from semigroup_tame_kunz.cpp:
//  - validity checked directly on w_i=i+m*k_i: w_i+w_j >= w_{(i+j) mod m} for all i,j (no eps formula)
//  - depth q and conductor c computed from max(w), asserted to match the enumerated q;
//    special condition checked as q*m == c (not merely k_{m-1}==q)
//  - D computed by directly testing w_i+w_j == w_{(i+j)%m} and value membership in X
//  - e computed as 1 + number of non-decomposable nonzero Apéry elements
//  - vm computed by direct vertex-subset DP on the loopy graph (max covered vertices),
//    not via the loop-baseline + maximum-weight-matching reduction
//  - NO greedy pruning: every valid Kunz vector is exactly evaluated.
#include <bits/stdc++.h>
using namespace std;

static int m, q, mode;
static vector<int> karr;
static long long total = 0, bad = 0, eqcnt = 0, errors = 0;
static long long err_closure=0, err_apery=0, err_depth=0, err_special=0, err_mx=0, err_e=0;
static long long skipped_invalid=0, skipped_lowmax=0;
static long long cnt_D0=0, cnt_Dpos=0, cnt_V0=0, cnt_allloop=0, cnt_dp=0, cnt_dp_states=0;
static long long best_marg = LLONG_MAX;
static long long eq_by_type[200][200]; // placeholder not used
static map<tuple<int,int,int>, long long> eq_types; // (e,D,vm)->count
static map<tuple<int,int,int>, vector<int>> best_example;

// direct vm DP over vertices 0..V-1 using loop flags and adjacency matrix
static int vm_direct(const vector<char>& loop, const vector<vector<char>>& adj) {
    int V = loop.size();
    if (V == 0) return 0;
    int full = (1 << V) - 1;
    vector<int8_t> memo(1 << V, -1);
    function<int(int)> go = [&](int mask) -> int {
        if (mask == 0) return 0;
        int8_t &res = memo[mask];
        if (res != -1) return res;
        int i = __builtin_ctz((unsigned)mask);
        int rest = mask & ~(1 << i);
        int best = go(rest); // leave vertex i unmatched
        if (loop[i]) best = max(best, 1 + go(rest));
        for (int j = i + 1; j < V; j++) if ((rest >> j) & 1) {
            if (adj[i][j]) best = max(best, 2 + go(rest & ~(1 << j)));
        }
        // also edges to j < i? impossible in mask since i is lowest set bit
        return res = (int8_t)best;
    };
    return go(full);
}

static void process() {
    int mm = m;
    vector<int> w(mm);
    w[0] = 0;
    for (int i = 1; i < mm; i++) w[i] = i + mm * karr[i];

    // depth-box general mode: discard vectors whose max Kunz coordinate is < q (original process does this before total++)
    int mx = 0; for (int i = 1; i < mm; i++) mx = max(mx, karr[i]);
    if (mode == 0 && mx != q) { skipped_lowmax++; return; }
    // 1. direct value closure on Apéry values
    bool ok = true;
    for (int i = 1; i < mm && ok; i++) for (int j = 1; j < mm; j++) {
        int r = (i + j) % mm;
        if (w[i] + w[j] < w[r]) { ok = false; break; }
    }
    if (!ok) { skipped_invalid++; return; }
    // nonzero Apéry values strictly positive and >= m (from k>=1)
    for (int i = 1; i < mm; i++) if (w[i] < mm || w[i] % mm != i) { errors++; err_apery++; return; }

    // 2. conductor/depth/special consistency
    int maxW = 0; for (int x : w) maxW = max(maxW, x);
    int c = maxW - mm + 1;
    int qdepth = (c + mm - 1) / mm;
    int rho = qdepth * mm - c;
    if (qdepth != q) { errors++; err_depth++; return; }
    if (mode == 1 && rho != 0) { errors++; err_special++; return; }
    if (mode == 0 && ((karr[mm-1] == q) != (rho == 0))) { errors++; err_special++; return; }
    // sanity: max kunz coordinate = qdepth
    if (mx != q) { errors++; err_mx++; return; }

    // 3. D via direct value sum w_i+w_j == w_r
    vector<char> loop(mm, 0), active(mm, 0), dec(mm, 0);
    for (int i = 1; i < mm; i++) for (int j = i; j < mm; j++) {
        int s = w[i] + w[j];
        if (s > maxW) continue;
        int r = s % mm;
        if (r == 0) continue; // multiple of m, not in X
        if (w[r] == s) {
            dec[r] = 1; active[i] = active[j] = 1;
            if (i == j) loop[i] = 1;
        }
    }
    int D = 0; for (int r = 1; r < mm; r++) D += dec[r];
    int e = 1 + (mm - 1 - D);
    if (e != mm - D) { errors++; err_e++; return; }
    if (D == 0) cnt_D0++; else cnt_Dpos++;

    // 4. graph and direct vm
    vector<int> orig, vid(mm, -1);
    for (int i = 1; i < mm; i++) if (active[i]) { vid[i] = (int)orig.size(); orig.push_back(i); }
    int V = (int)orig.size();
    if (V == 0) cnt_V0++;
    vector<char> vloop(V, 0);
    vector<vector<char>> adj(V, vector<char>(V, 0));
    int nloopy = 0;
    for (int a = 0; a < V; a++) { vloop[a] = loop[orig[a]]; if (!vloop[a]) nloopy++; }
    for (int a = 0; a < V; a++) for (int b = a + 1; b < V; b++) {
        int i = orig[a], j = orig[b];
        int s = w[i] + w[j];
        if (s <= maxW) {
            int r = s % mm;
            if (r != 0 && w[r] == s) adj[a][b] = adj[b][a] = 1;
        }
    }
    int vm;
    if (V == 0) vm = 0;
    else if (nloopy == 0) { cnt_allloop++; vm = V; }
    else { cnt_dp++; vm = vm_direct(vloop, adj); }
    long long marg = 1LL * e * vm - 2LL * D;
    total++;
    if (marg < 0) {
        bad++;
        if (bad <= 5) {
            cout << "BAD m " << mm << " q " << q << " e " << e << " D " << D << " vm " << vm << " marg " << marg << " k";
            for (int i = 1; i < mm; i++) cout << " " << karr[i];
            cout << "\n";
        }
    }
    if (marg == 0) {
        eqcnt++;
        eq_types[{e, D, vm}]++;
    }
    if (marg < best_marg) best_marg = marg;
}

static void enum_all(int pos) {
    if (pos == m) { process(); return; }
    if (mode == 1 && pos == m - 1) { process(); return; }
    for (int v = 1; v <= q; v++) {
        karr[pos] = v;
        // prune only when a full triple (i,j,r) with all indices <=pos becomes assigned;
        // sound because any extension must satisfy it. We check direct value form:
        // w_r <= w_i+w_j where r=(i+j)%m, whenever i,j,r <= pos.
        bool good = true;
        // check all pairs i,j in 1..pos with r=(i+j)%m in 1..pos (or r==0 trivial)
        for (int i = 1; i <= pos && good; i++) for (int j = i; j <= pos; j++) {
            int t = i + j, r = t % m;
            if (r == 0 || r > pos) continue;
            // direct value inequality: r + m*k_r <= i+m*k_i + j+m*k_j  (+ m automatically handled by t)
            long long lhs = r + 1LL * m * karr[r];
            long long rhs = i + 1LL * m * karr[i] + j + 1LL * m * karr[j];
            if (lhs > rhs) { good = false; break; }
        }
        if (good) enum_all(pos + 1);
    }
    karr[pos] = 0;
}

int main(int argc, char** argv) {
    if (argc < 4) { cerr << "usage: audit_kunz m q mode\n"; return 1; }
    m = stoi(argv[1]); q = stoi(argv[2]); mode = stoi(argv[3]);
    karr.assign(m, 0);
    if (mode == 1) karr[m - 1] = q;
    if (mode == 1 && m == 1) { process(); }
    else enum_all(1);
    cout << "AUDIT mode " << mode << " m " << m << " q " << q
         << " total " << total << " bad " << bad << " eq " << eqcnt
         << " errors " << errors << " skipped " << skipped_invalid << "," << skipped_lowmax
         << " D0 " << cnt_D0 << " Dpos " << cnt_Dpos << " V0 " << cnt_V0 << " allloop " << cnt_allloop << " dp " << cnt_dp
         << " errs " << err_closure << "," << err_apery << "," << err_depth << "," << err_special << "," << err_mx << "," << err_e << " min_marg " << (total ? best_marg : -999) << " eqtypes";
    for (auto &kv : eq_types) {
        cout << " [" << get<0>(kv.first) << "," << get<1>(kv.first) << "," << get<2>(kv.first) << ":" << kv.second << "]";
    }
    cout << "\n";
    return 0;
}
