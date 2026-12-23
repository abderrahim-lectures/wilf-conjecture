// Exact checker of the repTab int64 overflow certificate for the q=7 row list.
// For every row, the future-primitive multiset table entries are bounded by
//   C(slots + maxocc, maxocc),  slots = alpha_1 + sum_{j=2}^{q-1} p_j,
//   maxocc = floor((c+m-1)/(m+1)),  c = q*m - rho.
// All arithmetic exact long long / __int128.  No floating point.
// Usage: check_rep_bound q file
#include <bits/stdc++.h>
using namespace std;
using i64 = long long;
using i128 = __int128_t;
static i128 choose(int n, int k) {
    if (k < 0 || k > n) return 0;
    i128 r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}
int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: check_rep_bound q file\n"); return 2; }
    int Q = atoi(argv[1]);
    ifstream fin(argv[2]);
    if (!fin) { perror("open"); return 2; }
    string line;
    i64 rows = 0, max_slots = 0, max_occ = 0;
    i128 max_bound = 0;
    i64 arg_m = 0, arg_rho = 0, arg_slots = 0, arg_occ = 0;
    while (getline(fin, line)) {
        if (line.empty()) continue;
        stringstream ss(line);
        vector<i64> v; i64 x;
        while (ss >> x) v.push_back(x);
        if ((int)v.size() != 2 * Q + 8) { printf("FAIL field_count rows=%lld\n", rows); return 1; }
        i64 slots = v[1];
        for (int j = 2; j <= Q - 1; j++) slots += v[Q + j - 2];
        i64 m = v[2 * Q + 3], rho = v[2 * Q + 5];
        i64 maxv = (i64)Q * m - rho + m - 1;
        i64 occ = maxv / (m + 1);
        i128 b = choose((int)(slots + occ), (int)occ);
        if (slots > max_slots) max_slots = slots;
        if (occ > max_occ) max_occ = occ;
        if (b > max_bound) { max_bound = b; arg_m = m; arg_rho = rho; arg_slots = slots; arg_occ = occ; }
        rows++;
    }
    if (max_bound >= (i128(1) << 63)) { printf("FAIL int64_overflow_bound\n"); return 1; }
    if (max_slots > 10 || max_occ > 7 || max_bound > 19448) { printf("FAIL bound_constants\n"); return 1; }
    printf("REP_BOUND PASS q=%d rows=%lld max_slots=%lld max_occ=%lld max_bound=%lld arg_m=%lld arg_rho=%lld\n",
           Q, rows, max_slots, max_occ, (i64)max_bound, arg_m, arg_rho);
    return 0;
}
