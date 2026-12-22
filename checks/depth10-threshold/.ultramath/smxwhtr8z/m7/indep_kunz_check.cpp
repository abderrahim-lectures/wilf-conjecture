// Independent exhaustive Kunz enumeration for q=4, rho=0 (k_r in {1,2,3,4},
// k_{m-1}=4) and comparison with the algebraic signature lists of m6.
// Signature components are computed FROM THE DEFINITION (decomposability in
// the Apery set, via w_a + w_b = w_r), not via the sumset formulas.
#include <bits/stdc++.h>
using namespace std;

int m;
int k[64];
long long leaves = 0, matched = 0;
bool dump = false;
bool allq = false;
map<array<int,7>, int> realized;      // (a1,a2,a3,a4,d2,d3,d4) -> count
set<array<int,7>> targets;

static bool kunz_ok_partial(int r) {
    for (int i = 1; i <= r; i++)
        for (int j = 1; j <= r; j++) {
            int s = i + j;
            if (s <= r) { if (k[i] + k[j] < k[s]) return false; }
            else if (s > m && s - m <= r) { if (k[i] + k[j] + 1 < k[s - m]) return false; }
        }
    return true;
}

static void process() {
    // Apery elements w_r = r + m*k_r (r=1..m-1), w_0 = 0
    vector<long long> w(m);
    w[0] = 0;
    for (int r = 1; r < m; r++) w[r] = r + 1LL * m * k[r];
    int a[5] = {0,0,0,0,0};
    for (int r = 1; r < m; r++) a[k[r]]++;
    // decomposable counts per level (from definition: w_r = w_x + w_y, x,y in 1..m-1)
    map<long long,int> index;
    for (int r = 1; r < m; r++) index[w[r]] = r;
    int dec[5] = {0,0,0,0,0};
    for (int r = 1; r < m; r++) {
        bool d = false;
        for (int x = 1; x < m && !d; x++) {
            long long rem = w[r] - w[x];
            if (rem <= 0) continue;
            if (index.count(rem) && index[rem] != 0) d = true;
        }
        if (d) dec[k[r]]++;
    }
    array<int,7> sig = {a[1],a[2],a[3],a[4],dec[2],dec[3],dec[4]};
    realized[sig]++;
    if (dump) {
        static set<pair<int,array<int,7>>> seen;
        pair<int,array<int,7>> key{m, sig};
        if (seen.insert(key).second) {
            printf("%d %d %d %d %d %d %d %d\n", m, a[1],a[2],a[3],a[4],dec[2],dec[3],dec[4]);
        }
    }
    if (targets.count(sig)) { matched++; }
}

static void dfs(int r) {  // assign k[1..m-1]
    if (r == m) { leaves++; process(); return; }
    for (int v = 1; v <= 4; v++) {
        if (!allq && r == m - 1 && v != 4) continue;   // q=4, rho=0  <=> k_{m-1}=4
        k[r] = v;
        if (kunz_ok_partial(r)) dfs(r + 1);
    }
}

int main(int argc, char** argv) {
    int mmax = argc > 1 ? atoi(argv[1]) : 12;
    for (int i = 1; i < argc; i++) { if (string(argv[i]) == "--dump") dump = true; if (string(argv[i]) == "--all") allq = true; }
    // read target signature lists: lines "m a1 a2 a3 a4 d2 d3 d4"
    for (int f = 1; f < argc; f++) {
        if (string(argv[f]) == "--dump" || string(argv[f]) == "--all") continue; if (f == 1 && atoi(argv[f]) > 0) continue;
        ifstream in(argv[f]);
        int mm, a1,a2,a3,a4,d2,d3,d4;
        while (in >> mm >> a1 >> a2 >> a3 >> a4 >> d2 >> d3 >> d4)
            targets.insert({a1,a2,a3,a4,d2,d3,d4});
    }
    for (m = 4; m <= mmax; m++) {
        dfs(1);
    }
    cout << "mmax=" << mmax << " leaves=" << leaves
         << " distinct_realized_signatures=" << realized.size()
         << " matched_targets=" << matched
         << " targets_loaded=" << targets.size() << "\n";
    return 0;
}
